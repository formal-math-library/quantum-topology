/-
The local models of defects are oriented by the manifold on their top strata.
-/
import Canon.Lemmas.OrientedStratified.TopOriented
import Canon.Geometry.Manifold.Stratified.Oriented.Cone

/-!
# The top strata of the local models

The top strata of every local neighbourhood and of every defect sphere carry the orientation of
the manifold, and so do those of whatever is modelled on local neighbourhoods.

* `OrientedStratified.Stratification.isOrientedIsoAt_cone_radial`: radially the product of an
  oriented sphere with the line is the cone without its origin.
* `OrientedStratified.isTopOriented_of_mem_localNeighbourhoods`,
  `OrientedStratified.isTopOriented_of_mem_defectSphereSet`,
  `OrientedStratified.IsDefectObject.isTopOriented`: the three statements.
-/

open Set Filter Topology TopologicalSpace SignedModel

noncomputable section

namespace OrientedStratified

namespace Stratification

variable {n : ℕ} {X : Type} [TopologicalSpace X]

/-- A top stratum whose structure is a restriction of that of the manifold has its orientation. -/
theorem topOrientedAt_of_restrict {C : ∀ j, Set (Fin j → ℝ)} {S : Stratification C n X}
    (a : MaximalAtlas (smoothGroupoid (C n)) X) (ha : a.charts ⊆ S.orientation.charts) {x : X}
    (h : ∀ hx : x ∈ S.stratum n, (S.strataAtlas n).IsIsoAt a Subtype.val ⟨x, hx⟩) :
    TopOrientedAt S x := by
  intro hx
  obtain ⟨c, hc, c', hc', hxc, hm, heq⟩ := h hx
  exact ⟨c, hc, hxc, c', ha hc', hm hxc,
    eventually_of_mem (c.open_source.mem_nhds hxc) fun y hy => heq hy⟩

/-- The product with the line keeps the top orientation. -/
theorem TopOrientedAt.prodLine {S : Stratification fullSpace n X} {x : X} (h : TopOrientedAt S x)
    (t : (univ : Set ℝ)) : TopOrientedAt S.prodLine (x, t) := by
  intro hp
  obtain ⟨e, he, hx, d, hd, hdx, hde⟩ := h (mem_stratumOf_prodSkeleton.1 hp)
  let ψ := prodStratumHomeomorph S.skeleton univ n
  let A := (S.strataAtlas n).prod univ (G' := smoothGroupoid (lastIn n (univ : Set ℝ)))
    fun _ => liftPartial_mem_smoothGroupoid univ
  refine ⟨ψ.toOpenPartialHomeomorph.trans (MaximalAtlas.prodChart univ e), ?_,
    ⟨trivial, ⟨hx, trivial⟩, trivial⟩, MaximalAtlas.prodChart univ d,
    MaximalAtlas.prodChart_mem_prod (G' := degreeGroupoid (lastIn n (univ : Set ℝ))) S.orientation
      (fun _ => liftPartial_mem_degreeGroupoid univ) hd, ⟨⟨hdx, trivial⟩, trivial⟩, ?_⟩
  · show _ ∈ (A.comap ψ ψ.isLocalHomeomorph).charts
    unfold MaximalAtlas.comap
    exact MaximalAtlas.subset_generate _ _ ⟨_,
      MaximalAtlas.prodChart_mem_prod (S.strataAtlas n) _ he, fun q hq => hq.2, fun q _ => rfl⟩
  · filter_upwards [(continuous_fst.comp ψ.continuous).continuousAt.eventually hde] with y hy
    show (prodModel n univ) (d y.1.1, y.1.2) = (prodModel n univ) (e (ψ y).1, (ψ y).2)
    rw [show d y.1.1 = e (ψ y).1 from hy]
    rfl

/-- Reading a manifold without boundary in a half space keeps the top orientation. -/
theorem TopOrientedAt.toHalf {S : Stratification fullSpace n X} {x : X} (h : TopOrientedAt S x) :
    TopOrientedAt S.toHalf x := by
  intro hx
  obtain ⟨e, he, hxe, d, hd, hdx, hde⟩ := h hx
  exact ⟨_, MaximalAtlas.trans_mem_push _ _ (interiorChange_source n)
      (toHalf_mem_smoothGroupoid n) he, ⟨hxe, by rw [interiorChange_source]; trivial⟩, _,
    MaximalAtlas.trans_mem_push _ _ (interiorChange_source n) (toHalf_mem_degreeGroupoid n) hd,
    ⟨hdx, by rw [interiorChange_source]; trivial⟩,
    hde.mono fun y hy => congrArg (fun q => (interiorChange n) q) hy⟩

/-- Radially the product of an oriented sphere with the line is the cone without its origin. -/
theorem isOrientedIsoAt_cone_radial (S : Stratification fullSpace n (UnitSphere n))
    (hS : S.IsSphereOriented) (ε : ℤˣ) (p : UnitSphere n × (univ : Set ℝ)) :
    S.prodLine.IsOrientedIsoAt (S.cone ε)
      (fun q => Real.exp q.2.1 • (q.1 : Euc (n + 1))) p := by
  refine ⟨hS p, Eventually.of_forall fun q j => ?_, fun j hj => ?_⟩
  · cases j with
    | zero => exact iff_of_false (exp_smul_ne_zero _ _) id
    | succ j =>
      exact ⟨fun h => (direction_exp_smul q.2.1 q.1).subst (motive := (· ∈ S.skeleton j))
          (h (exp_smul_ne_zero _ _)),
        fun h _ => (direction_exp_smul q.2.1 q.1).symm.subst (motive := (· ∈ S.skeleton j)) h⟩
  · cases j with
    | zero => exact absurd hj.1 id
    | succ j =>
      let ψ := prodStratumHomeomorph S.skeleton univ j
      let ψ' := coneStratumHomeomorph S.skeleton j
      let φ : S.prodLine.stratum (j + 1) → (S.cone ε).stratum (j + 1) := fun q => ψ'.symm (ψ q)
      let A := (S.strataAtlas j).prod univ (G' := smoothGroupoid (lastIn j (univ : Set ℝ)))
        fun _ => liftPartial_mem_smoothGroupoid univ
      have hA : (S.prodLine.strataAtlas (j + 1)).IsIsoAt A ψ ⟨p, hj⟩ :=
        MaximalAtlas.isIsoAt_comap A ψ ψ.isLocalHomeomorph _
      have hB : ((S.cone ε).strataAtlas (j + 1)).IsIsoAt A ψ' (φ ⟨p, hj⟩) :=
        MaximalAtlas.isIsoAt_comap A ψ' ψ'.isLocalHomeomorph _
      refine ⟨φ, Eventually.of_forall fun q => rfl, hB.of_comp_left (f := φ)
        (hA.congr (Eventually.of_forall fun q => ψ'.apply_symm_apply (ψ q)))
        (ψ'.symm.continuous.comp ψ.continuous).continuousAt⟩

/-- The cone over an oriented sphere with top strata oriented by the sphere is such. -/
theorem IsTopOriented.cone {S : Stratification fullSpace n (UnitSphere n)}
    (hS : S.IsSphereOriented) (h : S.IsTopOriented) (ε : ℤˣ) : (S.cone ε).IsTopOriented :=
  isTopOriented_of_forall fun y => by
    intro hy
    have hne : y ≠ 0 := (mem_stratumOf_coneSkeleton.1 hy).1
    have hyp : Real.exp (Real.log ‖y‖) • ((direction y hne : UnitSphere n) : Euc (n + 1)) = y := by
      simp [direction, smul_smul, Real.exp_log (norm_pos_iff.2 hne), hne]
    have := ((h.topOrientedAt (direction y hne)).prodLine ⟨Real.log ‖y‖, trivial⟩).map
      (isOrientedIsoAt_cone_radial S hS ε _)
    exact (hyp ▸ this) hy

/-- The product with the line, read in Euclidean space, keeps the top orientation. -/
theorem IsTopOriented.lineCylinder {S : Stratification fullSpace n (Euc n)} (h : S.IsTopOriented) :
    S.lineCylinder.IsTopOriented :=
  isTopOriented_of_forall fun y =>
    ((h.topOrientedAt (eucProdHomeomorph n y).1).prodLine (eucProdHomeomorph n y).2).of_map
      (isOrientedIsoAt_comap S.prodLine _ (eucProdHomeomorph n).isOpenEmbedding y)

/-- The top stratum of a line with at most one point is oriented by the line. -/
theorem isTopOriented_pointedLine (D : Set (Euc 1)) (hD : D ⊆ {0}) (ε : ℤˣ) :
    (pointedLine D hD ε).IsTopOriented :=
  isTopOriented_of_forall fun _ => topOrientedAt_of_restrict (eucAtlas 1 _)
    (fun e he => by
      show e ∈ (eucAtlas 1 _).charts
      unfold eucAtlas singleChartAtlas at he ⊢
      exact fun g hg => smoothGroupoid_le_degreeGroupoid (he g hg))
    fun _ => MaximalAtlas.isIsoAt_comap _ Subtype.val
      (((stratumOf_lineSkeleton_one D).symm ▸ ((finite_singleton (0 : Euc 1)).subset
        hD).isClosed.isOpen_compl :
          IsOpen (stratumOf (lineSkeleton D) 1)).isOpenEmbedding_subtypeVal.isLocalHomeomorph) _

/-- What is modelled everywhere on models with oriented top strata is such. -/
theorem isTopOriented_of_isModelledAt {C : ∀ j, Set (Fin j → ℝ)}
    {N : Set (Stratification C n (Euc n))} {S : Stratification C n X}
    (hN : ∀ T ∈ N, T.IsTopOriented) (h : ∀ x, S.IsModelledAt N x) : S.IsTopOriented :=
  isTopOriented_of_forall fun x => by
    obtain ⟨T, hT, f, -, ⟨y, rfl⟩, hfi⟩ := h x
    exact ((hN T hT).topOrientedAt y).map (hfi y)

end Stratification

open Stratification

/-- The top strata of a local neighbourhood carry the orientation of Euclidean space. -/
theorem isTopOriented_of_mem_localNeighbourhoods : ∀ {n : ℕ}
    {T : Stratification fullSpace (n + 1) (Euc (n + 1))},
    T ∈ localNeighbourhoods n → T.IsTopOriented
  | 0, _, hT => by
    rcases hT with rfl | rfl | rfl <;> exact isTopOriented_pointedLine _ _ _
  | n + 1, T, hT => by
    rcases hT with ⟨T', hT', rfl⟩ | ⟨S, hS, ε, rfl⟩
    · exact (isTopOriented_of_mem_localNeighbourhoods hT').lineCylinder
    · refine IsTopOriented.cone ?_ ?_ ε
      · cases n <;> exact hS.2.1
      · cases n with
        | zero => exact hS.2.2
        | succ n =>
          exact isTopOriented_of_isModelledAt
            (fun _ h => isTopOriented_of_mem_localNeighbourhoods h) hS.2.2

/-- The top strata of a defect sphere carry the orientation of the sphere. -/
theorem isTopOriented_of_mem_defectSphereSet : ∀ {n : ℕ}
    {S : Stratification fullSpace (n + 1) (UnitSphere (n + 1))},
    S ∈ defectSphereSet n → S.IsTopOriented
  | 0, _, hS => hS.2.2
  | _ + 1, _, hS =>
    isTopOriented_of_isModelledAt (fun _ => isTopOriented_of_mem_localNeighbourhoods) hS.2.2

/-- The top strata of an object of defect bordisms carry the orientation of the manifold. -/
theorem IsDefectObject.isTopOriented : ∀ {n : ℕ} {M : Closed.{0} n},
    IsDefectObject M → M.strat.IsTopOriented
  | 0, _, hM => hM
  | _ + 1, _, hM => isTopOriented_of_isModelledAt (fun _ => isTopOriented_of_mem_localNeighbourhoods) hM

/-- At an interior point of a defect bordism the top stratum carries the orientation of the
bordism. -/
theorem Bord.IsDefect.topOrientedAt : ∀ {n : ℕ} {M N : Closed.{0} n} {W : Bord M N},
    W.IsDefect → ∀ x ∈ W.strat.interior, TopOrientedAt W.strat x
  | 0, _, _, _, hW, x, _ => IsTopOriented.topOrientedAt hW x
  | _ + 1, _, _, _, hW, x, hx => by
    obtain ⟨_, ⟨T, hT, rfl⟩, f, -, ⟨y, rfl⟩, hfi⟩ := hW x hx
    exact (((isTopOriented_of_mem_localNeighbourhoods hT).topOrientedAt y).toHalf).map (hfi y)

end OrientedStratified

end
