/-
The open product with the line inside the product with the half line.
-/
import Canon.Geometry.Manifold.Stratified.Oriented.Cone
import Canon.Lemmas.OrientedStratified.Collar

/-!
# The interior of a product with the half line

* `OrientedStratified.Stratification.isOrientedIsoAt_expHalf`: `(x, t) ↦ (x, exp t)` is an
  isomorphism of the product with the line onto its image in the product with the half line.
* `OrientedStratified.Stratification.isOpenEmbedding_expHalf`,
  `OrientedStratified.Stratification.range_expHalf`: it is an open embedding and its image is the
  interior of the product with the half line.
-/

open Set Filter Topology TopologicalSpace SignedModel

noncomputable section

namespace OrientedStratified

namespace Stratification

variable {n : ℕ} {X : Type} [TopologicalSpace X]

/-- `(x, t) ↦ (x, exp t)`. -/
def expHalf (p : X × (univ : Set ℝ)) : X × (Ici 0 : Set ℝ) :=
  (p.1, ⟨Real.exp p.2, mem_Ici.2 (Real.exp_pos _).le⟩)

/-- The product with the line is the interior of the product with the half line. -/
theorem isOrientedIsoAt_expHalf (S : Stratification fullSpace n X) (p : X × (univ : Set ℝ)) :
    S.prodLine.toHalf.IsOrientedIsoAt S.prodHalf expHalf p := by
  refine ⟨?_, Eventually.of_forall fun q j => ?_, fun j hj => ?_⟩
  · obtain ⟨e, he, hx⟩ := S.orientation.exists_mem_source p.1
    have h1 : MaximalAtlas.prodChart univ e ∈ S.prodLine.orientation.charts :=
      MaximalAtlas.prodChart_mem_prod (G' := degreeGroupoid (lastIn n univ)) S.orientation
        (fun _ => liftPartial_mem_degreeGroupoid univ) he
    refine ⟨_, MaximalAtlas.trans_mem_push _ _ (interiorChange_source (n + 1))
      (toHalf_mem_degreeGroupoid (n + 1)) h1, MaximalAtlas.prodChart (Ici 0) e,
      MaximalAtlas.prodChart_mem_prod (G' := degreeGroupoid (lastIn n (Ici 0))) S.orientation
        (fun _ => liftPartial_mem_degreeGroupoid (Ici 0)) he,
      ⟨⟨⟨hx, trivial⟩, trivial⟩, trivial⟩, fun q hq => ⟨⟨hq.1.1.1, trivial⟩, trivial⟩,
      fun q _ => Prod.ext rfl (Subtype.ext ?_)⟩
    show (Fin.snoc ((e q.1).2 : Fin n → ℝ) (Real.exp q.2) : Fin (n + 1) → ℝ) =
      mapLast n Real.exp (Fin.snoc ((e q.1).2 : Fin n → ℝ) (q.2 : ℝ) : Fin (n + 1) → ℝ)
    simp [mapLast, snocEquiv_apply, snocEquiv_symm_apply]
  · cases j with
    | zero => exact Iff.rfl
    | succ j => exact Iff.rfl
  · cases j with
    | zero => exact absurd hj.1 id
    | succ j =>
      let ψ := prodStratumHomeomorph S.skeleton univ j
      let ψ' := prodStratumHomeomorph S.skeleton (Ici 0) j
      let φ : S.prodLine.toHalf.stratum (j + 1) → S.prodHalf.stratum (j + 1) := fun q =>
        ψ'.symm ((ψ q).1, ⟨Real.exp q.1.2, mem_Ici.2 (Real.exp_pos _).le⟩)
      obtain ⟨e, he, hx⟩ := (S.strataAtlas j).exists_mem_source (ψ ⟨p, hj⟩).1
      let A := (S.strataAtlas j).prod univ (G' := smoothGroupoid (lastIn j (univ : Set ℝ)))
        fun _ => liftPartial_mem_smoothGroupoid univ
      let B := (S.strataAtlas j).prod (Ici 0) (G' := smoothGroupoid (lastIn j (Ici (0 : ℝ))))
        fun _ => liftPartial_mem_smoothGroupoid (Ici 0)
      have h1 : ψ.toOpenPartialHomeomorph.trans (MaximalAtlas.prodChart univ e) ∈
          (S.prodLine.strataAtlas (j + 1)).charts := by
        show _ ∈ (A.comap ψ ψ.isLocalHomeomorph).charts
        unfold MaximalAtlas.comap
        exact MaximalAtlas.subset_generate _ _ ⟨_,
          MaximalAtlas.prodChart_mem_prod (S.strataAtlas j) _ he, fun q hq => hq.2, fun _ _ => rfl⟩
      have h2 : ψ'.toOpenPartialHomeomorph.trans (MaximalAtlas.prodChart (Ici 0) e) ∈
          (S.prodHalf.strataAtlas (j + 1)).charts := by
        show _ ∈ (B.comap ψ' ψ'.isLocalHomeomorph).charts
        unfold MaximalAtlas.comap
        exact MaximalAtlas.subset_generate _ _ ⟨_,
          MaximalAtlas.prodChart_mem_prod (S.strataAtlas j) _ he, fun q hq => hq.2, fun _ _ => rfl⟩
      refine ⟨φ, Eventually.of_forall fun _ => rfl, _,
        MaximalAtlas.trans_mem_push _ _ (interiorChange_source (j + 1))
          (toHalf_mem_smoothGroupoid (j + 1)) h1, _, h2,
        ⟨⟨trivial, ⟨hx, trivial⟩, trivial⟩, trivial⟩,
        fun q hq => ⟨trivial, ⟨hq.1.2.1.1, trivial⟩, trivial⟩,
        fun q _ => Prod.ext rfl (Subtype.ext ?_)⟩
      show (Fin.snoc ((e (ψ q).1).2 : Fin j → ℝ) (Real.exp q.1.2) : Fin (j + 1) → ℝ) =
        mapLast j Real.exp (Fin.snoc ((e (ψ q).1).2 : Fin j → ℝ) ((ψ q).2 : ℝ) : Fin (j + 1) → ℝ)
      simp [mapLast, snocEquiv_apply, snocEquiv_symm_apply, ψ, prodStratumHomeomorph]

/-- `(x, t) ↦ (x, exp t)` is an open embedding. -/
theorem isOpenEmbedding_expHalf (S : Stratification fullSpace n X) :
    IsOpenEmbedding (expHalf : X × (univ : Set ℝ) → X × (Ici 0 : Set ℝ)) :=
  isOpenEmbedding_of_isOrientedIsoAt
    (fun a b h => Prod.ext (congrArg Prod.fst h :) (Subtype.ext
      (Real.exp_injective (congrArg (fun r : X × (Ici 0 : Set ℝ) => (r.2 : ℝ)) h :))))
    S.isOrientedIsoAt_expHalf

/-- The image of `(x, t) ↦ (x, exp t)` is the interior of the product with the half line. -/
theorem range_expHalf (S : Stratification fullSpace n X) :
    range (expHalf : X × (univ : Set ℝ) → X × (Ici 0 : Set ℝ)) = S.prodHalf.interior := by
  ext q
  rw [mem_interior_prodHalf_iff]
  exact ⟨fun ⟨p, hp⟩ => hp ▸ Real.exp_pos _,
    fun hq => ⟨(q.1, ⟨Real.log q.2, trivial⟩), Prod.ext rfl (Subtype.ext (Real.exp_log hq))⟩⟩

end Stratification

end OrientedStratified
