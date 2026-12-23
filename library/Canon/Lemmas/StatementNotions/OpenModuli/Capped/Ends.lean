/-
The ends of the surfaces of a family.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.CutOpen
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.HalfTurn
import Canon.Lemmas.StatementNotions.OpenModuli.EmbeddingFamilies

/-!
# The ends of a surface with open boundaries

The collars of a surface with open boundaries are its ends, the outgoing ones after the half-turn
`-8 / z`. So the surface is a compact surface without half discs, and it has a cut system.

## Main definitions

* `StatementNotions.OpenModuli.SurfaceFamily.ends`: the ends.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.isEnds`: they run out of the surface.
* `StatementNotions.OpenModuli.SurfaceFamily.exists_isCutSystem`: the cut system.
-/

open Set Filter Function Topology Manifold OpenClosedTFT ChainFactorization
open scoped ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

/-- A point of the half-plane as a point of the half-annulus, if it lies there. -/
def toHalfAnnulus (z : EuclideanHalfSpace 2) : halfAnnulus :=
  open scoped Classical in if h : z ∈ halfAnnulus then ⟨z, h⟩ else middlePoint 0

/-- The points of the half-annulus stay where they are. -/
theorem coe_toHalfAnnulus {z : EuclideanHalfSpace 2} (h : z ∈ halfAnnulus) :
    (toHalfAnnulus z : EuclideanHalfSpace 2) = z := by
  rw [toHalfAnnulus, dif_pos h]

/-- The points of the half-annulus are read smoothly. -/
theorem isLocalDiffeomorphAt_toHalfAnnulus {z : EuclideanHalfSpace 2} (h : z ∈ halfAnnulus) :
    IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ toHalfAnnulus z := by
  have h1 : Subtype.val ∘ toHalfAnnulus =ᶠ[𝓝 z] id :=
    eventually_of_mem (halfAnnulus.isOpen.mem_nhds h) fun y hy => coe_toHalfAnnulus hy
  refine .of_comp_left (IsInducing.subtypeVal.continuousAt_iff.2
    (continuousAt_id.congr h1.symm)) (isLocalDiffeomorph_subtype_val halfAnnulus _) ?_
  exact isLocalDiffeomorphAt_congr_of_eventuallyEq
    ((Diffeomorph.refl (𝓡∂ 2) (EuclideanHalfSpace 2) ∞).isLocalDiffeomorph z) h1.symm

namespace SurfaceFamily

variable {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ} (X : SurfaceFamily α β n)
  (b : ExtendedSimplex n)

/-- The ends of a surface: its incoming collars, and its outgoing collars after a half-turn. -/
def ends : Fin α.numOpen ⊕ Fin β.numOpen → EuclideanHalfSpace 2 → X.carrier :=
  Sum.elim (fun i => X.incoming i b ∘ toHalfAnnulus)
    fun j => X.outgoing j b ∘ toHalfAnnulus ∘ halfTurn

/-- The surfaces of a family are oriented by their complex structures. -/
theorem exists_isComplexOrientation :
    ∃ o : Manifold.Orientation (𝓡∂ 2) X.carrier, IsComplexOrientation o (X.J b) :=
  StatementNotions.OpenModuli.exists_isComplexOrientation (X.isComplexFamily.comp_self b)
    (X.isComplexFamily.contMDiff.continuous.comp (Continuous.prodMk_right b))

variable {X b} {c : ExtendedSimplex n → halfAnnulus → X.carrier} {E : Set halfAnnulus}
  {z : EuclideanHalfSpace 2}

/-- The collars are local diffeomorphisms. -/
theorem isLocalDiffeomorphAt_collar (hc : IsCollar X.J c E) (hz : z ∈ halfAnnulus) :
    IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (c b ∘ toHalfAnnulus) z :=
  IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_toHalfAnnulus hz)
    (hc.isEmbeddingFamily.isLocalDiffeomorph_apply b _)

/-- The collars preserve orientation. -/
theorem preservesAt_collar {o : Manifold.Orientation (𝓡∂ 2) X.carrier}
    (ho : IsComplexOrientation o (X.J b)) (hc : IsCollar X.J c E) (hz : z ∈ halfAnnulus) :
    planeOrientation.PreservesAt o (c b ∘ toHalfAnnulus) z := by
  have h1 : 0 < complexSign planeI := by
    show 0 < (EuclideanSpace.single 1 1 : Plane) 1
    simp
  have h2 : IsComplexOrientation (planeOrientation.restrictOpens halfAnnulus) fun _ => planeI :=
    fun x => isComplexOrientation_planeOrientation h1 x.1
  have h3 : ∀ v, planeI (planeI v) = -v := fun v => by
    ext i
    fin_cases i <;> simp [planeI]
  have h4 := isLocalDiffeomorphAt_toHalfAnnulus hz
  have h5 := hc.isEmbeddingFamily.isLocalDiffeomorph_apply b (toHalfAnnulus z)
  refine .comp (h2.preservesAt ho (fun _ => h3) (X.isComplexFamily.comp_self b)
    (h5.mfderivToContinuousLinearEquiv (by simp)).injective fun v => ⟨0, 1, one_pos, ?_⟩) ?_
    (h5.mdifferentiableAt (by simp)) (h4.mdifferentiableAt (by simp))
  · rw [zero_smul, one_smul, zero_add]
    exact hc.holomorphic b _ v
  · refine .of_comp_left (planeOrientation.restrictOpens_preserves halfAnnulus _)
      ((planeOrientation.preservesAt_id z).congr_of_eventuallyEq ?_)
      ((isLocalDiffeomorph_subtype_val halfAnnulus _).mdifferentiableAt (n := ∞) (by simp))
      (h4.mdifferentiableAt (by simp))
    exact eventually_of_mem (halfAnnulus.isOpen.mem_nhds hz) fun y hy => (coe_toHalfAnnulus hy).symm

/-- The half-turn keeps the half-annulus. -/
theorem halfTurn_mem (h1 : 1 < ‖z.1‖) (h2 : ‖z.1‖ < 8) : halfTurn z ∈ halfAnnulus := by
  show 1 < ‖(halfTurn z).1‖ ∧ ‖(halfTurn z).1‖ < 8
  have h0 := one_pos.trans h1
  rw [norm_halfTurn, lt_div_iff₀ h0, div_lt_iff₀ h0]
  constructor <;> linarith

variable (X b) in
/-- The ends are local diffeomorphisms. -/
theorem isLocalDiffeomorphAt_ends (e : Fin α.numOpen ⊕ Fin β.numOpen) (h1 : 1 < ‖z.1‖)
    (h2 : ‖z.1‖ < 8) : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (X.ends b e) z := by
  rcases e with i | j
  · exact isLocalDiffeomorphAt_collar (X.isCollar_incoming i) ⟨h1, h2⟩
  · exact IsLocalDiffeomorphAt.comp _ _
      (isLocalDiffeomorphAt_halfTurn (norm_pos_iff.1 (one_pos.trans h1)))
      (isLocalDiffeomorphAt_collar (X.isCollar_outgoing j) (halfTurn_mem h1 h2))

/-- The ends preserve orientation. -/
theorem preservesAt_ends {o : Manifold.Orientation (𝓡∂ 2) X.carrier}
    (ho : IsComplexOrientation o (X.J b)) (e : Fin α.numOpen ⊕ Fin β.numOpen) (h1 : 1 < ‖z.1‖)
    (h2 : ‖z.1‖ < 8) : planeOrientation.PreservesAt o (X.ends b e) z := by
  rcases e with i | j
  · exact preservesAt_collar ho (X.isCollar_incoming i) ⟨h1, h2⟩
  · have h3 := isLocalDiffeomorphAt_halfTurn (norm_pos_iff.1 (one_pos.trans h1))
    have h4 := halfTurn_mem h1 h2
    exact (preservesAt_collar ho (X.isCollar_outgoing j) h4).comp
      (preservesAt_halfTurn (norm_pos_iff.1 (one_pos.trans h1)))
      ((isLocalDiffeomorphAt_collar (X.isCollar_outgoing j) h4).mdifferentiableAt (by simp))
      (h3.mdifferentiableAt (by simp))

variable (X b) in
/-- The rest of the surface is compact. -/
theorem isCompact_compl_ends {r : ℝ} (hr : 1 < r) (hr' : r < 2) :
    IsCompact (⋃ e, X.ends b e '' {z | 1 < ‖z.1‖ ∧ ‖z.1‖ < r})ᶜ := by
  have hn : Continuous fun z : EuclideanHalfSpace 2 => ‖z.1‖ := continuous_subtype_val.norm
  have hK : IsCompact ({z : EuclideanHalfSpace 2 | ‖z.1‖ ≤ 2} ∩ {z | r ≤ ‖z.1‖}) :=
    (CappedSurface.isCompact_halfPlane 2).inter_right (isClosed_le continuous_const hn)
  refine ((X.isCompact_core b).union (isCompact_iUnion fun e => hK.image_of_continuousOn
    (f := X.ends b e) fun z hz => ?_)).of_isClosed_subset ?_ fun x hx => ?_
  · exact (X.isLocalDiffeomorphAt_ends b e (hr.trans_le hz.2)
      (hz.1.trans_lt (by norm_num))).contMDiffAt.continuousAt.continuousWithinAt
  · refine (isOpen_iUnion fun e => isOpen_iff_mem_nhds.2 ?_).isClosed_compl
    rintro _ ⟨z, hz, rfl⟩
    rw [← (X.isLocalDiffeomorphAt_ends b e hz.1 (by linarith [hz.2])).map_nhds_eq']
    exact image_mem_map (((isOpen_lt continuous_const hn).inter
      (isOpen_lt hn continuous_const)).mem_nhds hz)
  · by_cases hc : x ∈ ((⋃ i, X.incoming i b '' {z | radius z < 2}) ∪
      ⋃ j, X.outgoing j b '' {z | 4 < radius z})ᶜ
    · exact .inl hc
    have h1 : ∃ e z, 1 < ‖z.1‖ ∧ ‖z.1‖ < 2 ∧ X.ends b e z = x := by
      rcases not_not.1 hc with h | h
      · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 h
        exact ⟨.inl i, z.1, z.2.1, hz,
          congrArg (X.incoming i b) (Subtype.ext (coe_toHalfAnnulus z.2))⟩
      · obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 h
        have h0 : 0 < ‖z.1.1‖ := one_pos.trans z.2.1
        refine ⟨.inr j, halfTurn z.1, (halfTurn_mem z.2.1 z.2.2).1, ?_,
          congrArg (X.outgoing j b) ?_⟩
        · rw [norm_halfTurn, div_lt_iff₀ h0]
          linarith [show 4 < ‖z.1.1‖ from hz]
        · rw [Function.comp_apply, halfTurn_halfTurn (norm_pos_iff.1 h0)]
          exact Subtype.ext (coe_toHalfAnnulus z.2)
    obtain ⟨e, z, h2, h3, rfl⟩ := h1
    exact .inr (mem_iUnion.2 ⟨e, z, ⟨h3.le, not_lt.1 fun h4 =>
      hx (mem_iUnion.2 ⟨e, z, ⟨h2, h4⟩, rfl⟩)⟩, rfl⟩)

/-- **The ends of the surface.** -/
theorem isEnds {o : Manifold.Orientation (𝓡∂ 2) X.carrier} (ho : IsComplexOrientation o (X.J b)) :
    IsEnds 2 o (X.ends b) where
  isLocalDiffeomorphAt := fun e z h1 h2 =>
    X.isLocalDiffeomorphAt_ends b e h1 (h2.trans (by norm_num))
  preservesAt := fun e z h1 h2 => preservesAt_ends ho e h1 (h2.trans (by norm_num))
  eq_of_eq := by
    have hin : ∀ z w : EuclideanHalfSpace 2, z ∈ halfAnnulus → w ∈ halfAnnulus →
        toHalfAnnulus z = toHalfAnnulus w → z = w := fun z w hz hw h => by
      rw [← coe_toHalfAnnulus hz, h, coe_toHalfAnnulus hw]
    have hr : ∀ i j (z w : EuclideanHalfSpace 2), ‖z.1‖ < 2 → 1 < ‖z.1‖ → 1 < ‖w.1‖ → ‖w.1‖ < 2 →
        X.incoming i b (toHalfAnnulus z) ≠ X.outgoing j b (toHalfAnnulus (halfTurn w)) := by
      intro i j z w hz hz' hw' hw h
      have h1 := X.radius_le_radius i j b _ _ h
      rw [radius, radius, coe_toHalfAnnulus ⟨hz', by linarith⟩,
        coe_toHalfAnnulus (halfTurn_mem hw' (by linarith)), norm_halfTurn,
        div_le_iff₀ (one_pos.trans hw')] at h1
      nlinarith
    rintro (i | j) (i' | j') z w hz hz' hw hw' h
    · obtain rfl : i = i' := by
        by_contra hi
        exact X.incoming_ne i i' hi b _ _ h
      exact ⟨rfl, hin z w ⟨hz, by linarith⟩ ⟨hw, by linarith⟩
        ((X.isCollar_incoming i).isEmbeddingFamily.injective b h)⟩
    · exact absurd h (hr _ _ _ _ hz' hz hw hw')
    · exact absurd h.symm (hr _ _ _ _ hw' hw hz hz')
    · obtain rfl : j = j' := by
        by_contra hj
        exact X.outgoing_ne j j' hj b _ _ h
      refine ⟨rfl, ?_⟩
      have h1 := hin _ _ (halfTurn_mem hz (by linarith)) (halfTurn_mem hw (by linarith))
        ((X.isCollar_outgoing j).isEmbeddingFamily.injective b h)
      rw [← halfTurn_halfTurn (norm_pos_iff.1 (one_pos.trans hz)), h1,
        halfTurn_halfTurn (norm_pos_iff.1 (one_pos.trans hw))]
  tendsto := by
    have h1 : ∀ᶠ z : EuclideanHalfSpace 2 in comap (fun z => ‖z.1‖) (𝓝[>] 1),
        1 < ‖z.1‖ ∧ ‖z.1‖ < 8 := tendsto_comap.eventually (Ioo_mem_nhdsGT (by norm_num))
    rintro (i | j)
    · refine (X.tendsto_incoming i b).comp (tendsto_comap_iff.2 (tendsto_comap.congr' ?_))
      filter_upwards [h1] with z hz
      exact congrArg (fun z : EuclideanHalfSpace 2 => ‖z.1‖) (coe_toHalfAnnulus hz).symm
    · refine (X.tendsto_outgoing j b).comp (tendsto_comap_iff.2 ?_)
      have h2 : Tendsto (fun z : EuclideanHalfSpace 2 => 8 / ‖z.1‖)
          (comap (fun z => ‖z.1‖) (𝓝[>] 1)) (𝓝[<] 8) := by
        refine Tendsto.comp (g := fun r : ℝ => 8 / r) ?_ tendsto_comap
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h3 : ContinuousAt (fun r : ℝ => 8 / r) 1 :=
            continuousAt_const.div continuousAt_id one_ne_zero
          exact ((div_one (8 : ℝ)) ▸ h3.tendsto).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r)
          exact div_lt_self (by norm_num) hr
      refine h2.congr' ?_
      filter_upwards [h1] with z hz
      show _ = ‖(toHalfAnnulus (halfTurn z)).1.1‖
      rw [coe_toHalfAnnulus (halfTurn_mem hz.1 hz.2), norm_halfTurn]
  isCompact := fun r hr hr' => X.isCompact_compl_ends b hr hr'

variable (X) in
/-- **Every surface of a family has a cut system.** -/
theorem exists_isCutSystem : ∃ (d : ℕ) (κ : Fin d → Strip X.carrier), IsCutSystem κ := by
  obtain ⟨o, ho⟩ := X.exists_isComplexOrientation ((ExtendedSimplex.chart n).symm 0)
  exact (isEnds ho).exists_isCutSystem one_lt_two X.nonempty_freeBoundary

end SurfaceFamily

end StatementNotions.OpenModuli
