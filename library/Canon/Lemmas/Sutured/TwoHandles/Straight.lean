/-
The product of a balanced diagram follows a smooth flow near the surface.
-/
import Canon.Lemmas.Checks.Sutured.Handles.Decomposition
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.HeightPoint
import Canon.Lemmas.Sutured.TwoHandles.Fibrewise

/-!
# The product near the surface of a balanced diagram

The manifold of a balanced diagram is a product of its surface and an interval with two-handles.
The vertical lines of the product lie on the trajectories of the field.  Near the surface they can
be given the times of a smooth flow as parameters, without a change at the ends.

## Main results

* `Checks.Handles.IsHandleSum.exists_straight`
-/

open Set Filter Function Manifold Metric Topology
open scoped ContDiff

noncomputable section

namespace Checks.Handles

open Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o} {D : BalancedDiagram γ}
  {Φ : closure (range D.inclusion) × Icc (-1 : ℝ) 1 → M}
  {lo up : Fin D.size → closedBall (0 : Plane) 1 × Icc (-1 : ℝ) 1 → M}

namespace IsHandleSum

variable (h : IsHandleSum D Φ lo up)

include h

/-- The interval coordinate may be changed fibrewise between the ends and the middle. -/
theorem comp_fibrewise (R : closure (range D.inclusion) × Icc (-1 : ℝ) 1 ≃ₜ
      closure (range D.inclusion) × Icc (-1 : ℝ) 1) (h1 : ∀ p, (R p).1 = p.1)
    (h2 : ∀ p, |(p.2 : ℝ)| = 1 → R p = p) (h3 : ∀ p, (p.2 : ℝ) = 0 → R p = p)
    (h4 : ∀ p, 0 ≤ (p.2 : ℝ) → 0 ≤ ((R p).2 : ℝ)) : IsHandleSum D (Φ ∘ R) lo up := by
  have hr : range (Φ ∘ R) = range Φ := R.surjective.range_comp Φ
  have hend : ∀ {σ : Icc (-1 : ℝ) 1}, |(σ : ℝ)| = 1 → ∀ x, (Φ ∘ R) (x, σ) = Φ (x, σ) :=
    fun hσ x => congrArg Φ (h2 (x, _) hσ)
  have key : ∀ {σ : Icc (-1 : ℝ) 1}, |(σ : ℝ)| = 1 → ∀ {A : Fin D.size → Set M} {Q : Set M}
      {f : Fin D.size → closedBall (0 : Plane) 1 × Icc (-1 : ℝ) 1 → M},
      AreTwoHandles Φ σ A Q f → AreTwoHandles (Φ ∘ R) σ A Q f := fun {σ} hσ {A Q f} hf =>
    { isClosedEmbedding := hf.isClosedEmbedding
      disjoint := hf.disjoint
      mem_range_iff := fun j p => by rw [hr, hf.mem_range_iff]
      attached := fun j p hp => by
        obtain ⟨x, hx⟩ := hf.attached j p hp
        exact ⟨x, (hend hσ x).trans hx⟩
      circle := fun j x => by rw [hend hσ, hf.circle]
      result := by simp_rw [hend hσ]; exact hf.result }
  have hab : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  exact
    { isClosedEmbedding := h.isClosedEmbedding.comp R.isClosedEmbedding
      middle := fun x => (congrArg Φ (h3 _ rfl)).trans (h.middle x)
      height_nonneg := fun p hp => h.height_nonneg _ (h4 p hp)
      reaches := fun p => by
        obtain ⟨t, ht⟩ := h.reaches (R p)
        rw [h1] at ht
        exact ⟨t, ht⟩
      areTwoHandles_lower := key hab h.areTwoHandles_lower
      areTwoHandles_upper := key abs_one h.areTwoHandles_upper
      mem_interior_lower := fun i p x he => h.mem_interior_lower i p x ((hend hab x).symm.trans he)
      mem_interior_upper := fun j p x he =>
        h.mem_interior_upper j p x ((hend abs_one x).symm.trans he)
      disjoint := h.disjoint
      union := by rw [hr, h.union]
      image_sutures := by
        rw [image_comp, ← h.image_sutures]
        refine congrArg (Φ '' ·) (Subset.antisymm ?_ fun p hp =>
          ⟨R.symm p, ?_, R.apply_symm_apply p⟩)
        · rintro _ ⟨p, hp, rfl⟩
          rwa [mem_ofPred_eq, h1]
        · rw [mem_ofPred_eq, ← h1, R.apply_symm_apply]
          exact hp }

omit h in
/-- The height on the surface is zero. -/
theorem height_eq_zero (x : closure (range D.inclusion)) : D.height x = 0 :=
  (mem_closure_range_inclusion D).1 x.2

omit h in
/-- The field does not vanish on the surface. -/
theorem field_ne_zero (x : closure (range D.inclusion)) : D.field x ≠ 0 :=
  BalancedDiagram.field_ne_zero_of_height_eq_zero (height_eq_zero x)

/-- The height increases along the vertical lines. -/
theorem strictMono_height (x : closure (range D.inclusion)) :
    StrictMono fun s : Icc (-1 : ℝ) 1 => D.height (Φ (x, s)) := by
  have hI : (-1 : ℝ) ≤ 1 := by norm_num
  let f : ℝ → ℝ := fun s => D.height (Φ (x, projIcc (-1) 1 hI s))
  have hf : ∀ s : Icc (-1 : ℝ) 1, f s = D.height (Φ (x, s)) := fun s => by
    simp only [f, projIcc_val]
  have hc : Continuous f := D.isGradientLike.2.1.continuous.comp
    (h.isClosedEmbedding.continuous.comp (continuous_const.prodMk continuous_projIcc))
  have hinj : InjOn f (Icc (-1) 1) := fun s hs t ht he => by
    rw [hf ⟨s, hs⟩, hf ⟨t, ht⟩] at he
    obtain ⟨t₁, h₁⟩ := h.reaches (x, ⟨s, hs⟩)
    obtain ⟨t₂, h₂⟩ := h.reaches (x, ⟨t, ht⟩)
    have := h.isClosedEmbedding.injective
      (BalancedDiagram.eq_of_reaches_height (field_ne_zero x) h₁ h₂ he).2
    exact congrArg (fun p => (p.2 : ℝ)) this
  rcases hc.continuousOn.strictMonoOn_of_injOn_Icc' hI hinj with hm | hm
  · intro s t hst
    show D.height (Φ (x, s)) < D.height (Φ (x, t))
    rw [← hf, ← hf]
    exact hm s.2 t.2 hst
  · have h1 := hm (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num) (right_mem_Icc.2 hI) one_pos
    rw [hf ⟨1, right_mem_Icc.2 hI⟩, hf ⟨0, by norm_num⟩, h.middle, height_eq_zero] at h1
    exact absurd h1 (h.height_nonneg _ zero_le_one).not_gt

/-- Near the surface the manifold is in the product. -/
theorem eventually_mem_range (x : closure (range D.inclusion)) :
    ∀ᶠ y in 𝓝 (x : M), y ∈ range Φ := by
  have hcl : IsClosed ((⋃ i, range (lo i)) ∪ ⋃ j, range (up j)) :=
    (isClosed_iUnion_of_finite fun i =>
      (h.areTwoHandles_lower.isClosedEmbedding i).isClosed_range).union
    (isClosed_iUnion_of_finite fun j =>
      (h.areTwoHandles_upper.isClosedEmbedding j).isClosed_range)
  have key : ∀ {σ : Icc (-1 : ℝ) 1}, (σ : ℝ) ≠ 0 → ∀ {A : Fin D.size → Set M} {Q : Set M}
      {f : Fin D.size → closedBall (0 : Plane) 1 × Icc (-1 : ℝ) 1 → M},
      AreTwoHandles Φ σ A Q f → (x : M) ∉ ⋃ i, range (f i) := fun {σ} hσ {A Q f} hf hx => by
    obtain ⟨i, p, hp⟩ := mem_iUnion.1 hx
    rw [← h.middle x] at hp
    obtain ⟨y, hy⟩ := hf.attached i p ((hf.mem_range_iff i p).1 ⟨_, hp.symm⟩)
    exact hσ (congrArg (fun p => (p.2 : ℝ)) (h.isClosedEmbedding.injective (hy.trans hp)))
  have hx : (x : M) ∉ (⋃ i, range (lo i)) ∪ ⋃ j, range (up j) := fun hx =>
    hx.elim (key (by norm_num) h.areTwoHandles_lower) (key (by norm_num) h.areTwoHandles_upper)
  filter_upwards [hcl.isOpen_compl.mem_nhds hx] with y hy
  have := h.union.ge (mem_univ y)
  rw [union_assoc] at this
  exact this.resolve_right hy

/-- **The product near the surface.**  The vertical lines may be parametrised by the times of a
smooth flow near the surface. -/
theorem exists_straight : ∃ (Ψ : closure (range D.inclusion) × Icc (-1 : ℝ) 1 → M)
    (v : ∀ q : M, TangentSpace (𝓡∂ 3) q) (Θ : ℝ → M → M) (ε : ℝ), 0 < ε ∧ ε < 1 ∧
      IsHeightFlow v D.height Θ ∧ (∀ q, |D.height q| ≤ 1 / 2 → v q = D.field q) ∧
      IsHandleSum D Ψ lo up ∧ ∀ p, |(p.2 : ℝ)| ≤ ε → Ψ p = Θ p.2 p.1 := by
  obtain ⟨v, Θ, hΘ, hv, -⟩ := D.isGradientLike.exists_heightFlow D.tori_eq_empty
    (s := 1 / 2) (by norm_num) (by norm_num) fun q hq =>
      D.isGradientLike.abs_lt_one_of_zero hq
  have : CompactSpace (closure (range D.inclusion)) :=
    isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  -- a time in which the flow stays in the product and near the level
  have hcont : Continuous fun p : ℝ × closure (range D.inclusion) => Θ p.1 p.2 :=
    hΘ.continuous_flow.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  obtain ⟨δ, hδ, hδ1, hnear⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ (x : closure (range D.inclusion)) (t : ℝ),
      |t| ≤ δ → Θ t x ∈ range Φ ∧ |D.height (Θ t x)| ≤ 1 / 2 := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ (univ : Set (closure (range D.inclusion))),
        Θ t x ∈ range Φ ∧ |D.height (Θ t x)| ≤ 1 / 2 := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
      have h2 : Tendsto (fun p : ℝ × closure (range D.inclusion) => Θ p.1 p.2) (𝓝 (0, x))
          (𝓝 (x : M)) := by
        have := hcont.tendsto (0, x)
        rwa [hΘ.map_zero] at this
      refine (h2.eventually (h.eventually_mem_range x)).and ?_
      have h3 : Tendsto (fun y => |D.height y|) (𝓝 (x : M)) (𝓝 0) := by
        have := (D.isGradientLike.2.1.continuous.abs).tendsto (x : M)
        rwa [height_eq_zero, abs_zero] at this
      filter_upwards [h2.eventually (h3.eventually (gt_mem_nhds
        (show (0 : ℝ) < 1 / 2 by norm_num)))] with p hp using le_of_lt hp
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨min (δ / 2) (1 / 2), by positivity, (min_le_right _ _).trans_lt (by norm_num),
      fun x t ht => hball ?_ x (mem_univ x)⟩
    rw [dist_zero_right, Real.norm_eq_abs]
    exact (ht.trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
  -- the interval coordinate of the flow
  let c : ℝ → ℝ := fun t => max (-δ) (min t δ)
  have hc : ∀ t, |c t| ≤ δ := fun t =>
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hcid : ∀ {t}, |t| ≤ δ → c t = t := fun {t} ht => by
    simp only [c, min_eq_left (abs_le.1 ht).2, max_eq_right (abs_le.1 ht).1]
  let E := h.isClosedEmbedding.isEmbedding.toHomeomorph
  let q : closure (range D.inclusion) × ℝ → closure (range D.inclusion) × Icc (-1 : ℝ) 1 :=
    fun p => E.symm ⟨Θ (c p.2) p.1, (hnear p.1 _ (hc p.2)).1⟩
  have hq : Continuous q := E.symm.continuous.comp
    ((hcont.comp ((by fun_prop : Continuous fun p : closure (range D.inclusion) × ℝ => c p.2).prodMk
      continuous_fst)).subtype_mk _)
  have hΦq : ∀ p, Φ (q p) = Θ (c p.2) p.1 := fun p =>
    congrArg Subtype.val (E.apply_symm_apply ⟨Θ (c p.2) p.1, (hnear p.1 _ (hc p.2)).1⟩)
  have hv0 : ∀ x : closure (range D.inclusion), v x ≠ 0 := fun x => by
    rw [hv _ (by rw [height_eq_zero, abs_zero]; norm_num)]
    exact field_ne_zero x
  have hflow : ∀ (x : closure (range D.inclusion)) {t}, |t| ≤ δ →
      CurveReaches D.field x t (Θ t x) := fun x t ht => by
    refine ⟨fun s => Θ s x, fun s hs => ?_, hΘ.map_zero x, rfl⟩
    have h1 := (hΘ.isMIntegralCurve x s).hasMFDerivWithinAt (s := uIcc 0 t)
    have h2 : |s| ≤ |t| := by simpa using abs_sub_left_of_mem_uIcc hs
    rwa [hv _ (hnear x s (h2.trans ht)).2] at h1
  have hq1 : ∀ p, (q p).1 = p.1 := fun p => by
    obtain ⟨t', ht'⟩ := h.reaches (q p)
    rw [hΦq] at ht'
    have h1 := (hflow p.1 (hc p.2)).trans D.isGradientLike.1 ht'.symm
    have h2 := hflow p.1 (t := 0) (by simp [hδ.le])
    rw [hΘ.map_zero] at h2
    exact (Subtype.ext (BalancedDiagram.eq_of_reaches_height (field_ne_zero p.1) h2 h1
      (by rw [height_eq_zero, height_eq_zero])).2).symm
  have hΦr : ∀ x {t}, |t| ≤ δ → Φ (x, (q (x, t)).2) = Θ t x := fun x t ht => by
    have h1 := hΦq (x, t)
    rwa [hcid ht, show q (x, t) = (x, (q (x, t)).2) from Prod.ext (hq1 _) rfl] at h1
  have hmono : ∀ x, StrictMonoOn (fun t => ((q (x, t)).2 : ℝ)) (Icc (-δ) δ) :=
    fun x t ht t' ht' hlt => by
      have h1 := hΘ.strictMono_height (hv0 x) hlt
      simp only at h1
      rw [← hΦr x (abs_le.2 ht), ← hΦr x (abs_le.2 ht')] at h1
      exact (h.strictMono_height x).lt_iff_lt.1 h1
  have hsub : Icc (-(δ / 2)) (δ / 2) ⊆ Icc (-δ) δ := Icc_subset_Icc (by linarith) (by linarith)
  have hr0 : ∀ x, ((q (x, 0)).2 : ℝ) = 0 := fun x => by
    have h1 := hΦr x (t := 0) (by simp [hδ.le])
    rw [hΘ.map_zero, ← h.middle x] at h1
    exact congrArg (fun p => (p.2 : ℝ)) (h.isClosedEmbedding.injective h1)
  obtain ⟨R, hR1, hR2, hR3, hR4⟩ := exists_fibrewise_homeomorph
    (r := fun p => ((q p).2 : ℝ)) (by fun_prop) (half_pos hδ) (by linarith)
    (fun x => (hmono x).mono hsub) hr0
    (fun x => (hmono x ⟨by linarith, by linarith⟩ (right_mem_Icc.2 (by linarith))
      (half_lt_self hδ)).trans_le (q (x, δ)).2.2.2)
    fun x => (q (x, -δ)).2.2.1.trans_lt (hmono x (left_mem_Icc.2 (by linarith))
      ⟨by linarith, by linarith⟩ (by linarith))
  refine ⟨Φ ∘ R, v, Θ, δ / 2, half_pos hδ, by linarith, hΘ, hv, h.comp_fibrewise R hR1 hR3
    (fun p hp => Prod.ext (hR1 p) (Subtype.ext ?_)) hR4, fun p hp => ?_⟩
  · rw [hR2 p (by rw [hp, abs_zero]; linarith), hp, hr0]
  · rw [← hΦr p.1 (hp.trans (by linarith))]
    exact congrArg Φ (Prod.ext (hR1 p) (Subtype.ext (hR2 p hp)))

end IsHandleSum

end Checks.Handles
