/-
Strips along arcs of a surface.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.Proofs.PolarCharts
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Strips along arcs

A map of `[0, 1] × ℝ` into a surface that is injective on `[0, 1] × {0}` and a local diffeomorphism
at its points, as a map of manifolds with boundary, is near `[0, 1] × {0}` an embedding. So
`[0, 1] × {0}` is carried to the middle arc of a strip, in any given neighbourhood of the arc.

## Main results

* `StatementNotions.OpenModuli.exists_strip_of_core`
-/

open Set Topology Manifold HalfPlanePolar
open scoped ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {F : ℝ × ℝ → S}

theorem isLocalDiffeomorphAt_comp_polarShift
    (h0 : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞
      (fun y : EuclideanHalfSpace 2 => F (y.1 0, y.1 1)) 0)
    (h1 : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞
      (fun y : EuclideanHalfSpace 2 => F (1 - y.1 0, y.1 1)) 0)
    (hF : ∀ u ∈ Ioo (0 : ℝ) 1, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ F (u, 0))
    {x : EuclideanHalfSpace 2} (hx : ‖x.1‖ = 3) :
    IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (F ∘ polarShift) x := by
  have hx0 : x.1 ≠ 0 := norm_pos_iff.1 (by norm_num [hx])
  have ha : (polarShift x).1 ∈ Icc 0 1 := polar_fst_mem x.2
  have h2 : (polarShift x).2 = 0 := sub_eq_zero.2 hx
  have key : ∀ α : ℝ → ℝ, MapsTo α (Icc 0 1) (Icc 0 1) → ContDiff ℝ ∞ α → (∀ a, α (α a) = a) →
      α (polarShift x).1 = 0 → IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞
        (fun y : EuclideanHalfSpace 2 => F (α (y.1 0), y.1 1)) 0 →
      IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (F ∘ polarShift) x := fun α hα hs hi hz h => by
    have hp : polarHalf α x = 0 := by
      refine Subtype.ext ((val_polarHalf hα x).trans ?_)
      rw [hz, h2]
      ext i
      fin_cases i <;> rfl
    have h3 := isLocalDiffeomorphAt_polarHalf hα hs hi hx0 (hz.trans_lt one_pos)
    have h4 := IsLocalDiffeomorphAt.comp (hf := h3) (hg := hp.symm ▸ h)
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq h4 (.of_forall fun z => ?_)
    rw [Function.comp_apply, val_polarHalf hα]
    exact congrArg F (Prod.ext (hi _) rfl)
  rcases ha.1.eq_or_lt with h | h
  · exact key id (mapsTo_id _) contDiff_id (fun _ => rfl) h.symm h0
  rcases ha.2.eq_or_lt with h' | h'
  · exact key (1 - ·) (fun a ha => ⟨sub_nonneg.2 ha.2, sub_le_self _ ha.1⟩)
      (contDiff_const.sub contDiff_id) (sub_sub_self 1) (sub_eq_zero.2 h'.symm) h1
  · have h3 : 0 < x.1 0 := by
      rw [← point_polarShift x]
      exact mul_pos (by norm_num [h2]) (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h)
        (mul_lt_of_lt_one_right Real.pi_pos h'))
    exact IsLocalDiffeomorphAt.comp (hf := isLocalDiffeomorphAt_polarShift h3)
      (hg := (Prod.ext rfl h2 : polarShift x = (_, 0)) ▸ hF _ ⟨h, h'⟩)

/-- The radius `r`, moved to the radius `3` by the factor `ε`. -/
def radial (ε r : ℝ) : ℝ := 3 + ε * (r - 3)

theorem norm_radial_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ε : ℝ} {z : E}
    (hz : z ≠ 0) (h : 0 ≤ radial ε ‖z‖) : ‖(radial ε ‖z‖ / ‖z‖) • z‖ = radial ε ‖z‖ := by
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg h (norm_nonneg _)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hz)]

/-- The half-annulus can be squeezed radially into any neighbourhood of the half-circle of radius
`3`. -/
theorem exists_thin {ε : ℝ} (hε : 0 < ε) : ∃ g : halfAnnulus → EuclideanHalfSpace 2,
    IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ g ∧ Function.Injective g ∧
      (∀ z, |‖(g z).1‖ - 3| < ε) ∧ ∀ z, ‖z.1.1‖ = 3 → g z = z.1 := by
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 5 * δ ≤ ε :=
    ⟨min 1 (ε / 5), by positivity, min_le_left _ _, by linarith [min_le_right 1 (ε / 5)]⟩
  have hpos : ∀ z : halfAnnulus, 0 < radial δ ‖z.1.1‖ := fun z => by
    have := z.2.1
    unfold radial
    nlinarith
  have hz : ∀ z : halfAnnulus, z.1.1 ≠ 0 := fun z => norm_pos_iff.1 (one_pos.trans z.2.1)
  let g : halfAnnulus → EuclideanHalfSpace 2 := fun z => ⟨(radial δ ‖z.1.1‖ / ‖z.1.1‖) • z.1.1,
    mul_nonneg (div_nonneg (hpos z).le (norm_nonneg _)) z.1.2⟩
  have hn : ∀ z, ‖(g z).1‖ = radial δ ‖z.1.1‖ := fun z => norm_radial_smul (hz z) (hpos z).le
  have hinv : ∀ r, radial δ⁻¹ (radial δ r) = r := fun r => by
    unfold radial
    field_simp
    ring
  have hinv' : ∀ r, radial δ (radial δ⁻¹ r) = r := fun r => by
    unfold radial
    field_simp
    ring
  have hcancel : ∀ {a b : ℝ} (y : EuclideanSpace ℝ (Fin 2)), a ≠ 0 → b ≠ 0 →
      (a / b) • (b / a) • y = y := fun y ha hb => by
    rw [smul_smul, div_mul_div_comm, mul_comm, div_self (mul_ne_zero hb ha), one_smul]
  have hsm : ∀ (δ : ℝ) {y : EuclideanSpace ℝ (Fin 2)}, y ≠ 0 →
      ContDiffAt ℝ ∞ (fun y => (radial δ ‖y‖ / ‖y‖) • y) y := fun δ y hy =>
    ((contDiffAt_const.add (contDiffAt_const.mul ((contDiffAt_norm ℝ hy).sub
      contDiffAt_const))).div (contDiffAt_norm ℝ hy) (norm_ne_zero_iff.2 hy)).smul contDiffAt_id
  have hgs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ g := by
    refine (HalfSpace.contMDiff_symm_comp (fun z => ((hsm δ (hz z)).contMDiffAt.comp z
      (((𝓡∂ 2).contMDiff.comp contMDiff_subtype_val) z) :)) fun z => (g z).2).congr fun z => ?_
    exact ((𝓡∂ 2).left_inv (g z)).symm
  have hy0 : ∀ y : EuclideanHalfSpace 2, 1 < radial δ⁻¹ ‖y.1‖ → y.1 ≠ 0 := fun y h h0 => by
    have := (one_le_inv₀ hδ).2 hδε.1
    rw [h0, norm_zero, radial] at h
    linarith
  have hr : range g = {y | 1 < radial δ⁻¹ ‖y.1‖ ∧ radial δ⁻¹ ‖y.1‖ < 8} := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      rw [mem_ofPred_eq, hn, hinv]
      exact z.2
    · intro hy
      have h0 := hy0 y hy.1
      have h1 : 0 ≤ radial δ⁻¹ ‖y.1‖ := zero_le_one.trans hy.1.le
      have h2 := norm_radial_smul h0 h1
      refine ⟨⟨⟨(radial δ⁻¹ ‖y.1‖ / ‖y.1‖) • y.1, mul_nonneg (div_nonneg h1 (norm_nonneg _)) y.2⟩,
        by show 1 < ‖_‖ ∧ ‖_‖ < 8; rwa [h2]⟩, Subtype.ext ?_⟩
      show (radial δ ‖(radial δ⁻¹ ‖y.1‖ / ‖y.1‖) • y.1‖ / ‖(radial δ⁻¹ ‖y.1‖ / ‖y.1‖) • y.1‖) •
        (radial δ⁻¹ ‖y.1‖ / ‖y.1‖) • y.1 = y.1
      rw [h2, hinv']
      exact hcancel _ (norm_ne_zero_iff.2 h0) (one_pos.trans hy.1).ne'
  have hc : Continuous fun y : EuclideanHalfSpace 2 => radial δ⁻¹ ‖y.1‖ := by
    unfold radial
    fun_prop
  obtain ⟨h1, h2⟩ := isLocalDiffeomorph_of_coordinates hgs
    (hr ▸ (isOpen_lt continuous_const hc).and (isOpen_lt hc continuous_const))
    (g := fun y => (radial δ⁻¹ ‖y.1‖ / ‖y.1‖) • y.1)
    (fun y hy => ((hsm δ⁻¹ (hy0 y (hr.le hy).1)).contMDiffAt.comp y
      ((𝓡∂ 2).contMDiff y)).contMDiffWithinAt) fun z => by
        rw [hn, hinv]
        exact hcancel _ (norm_ne_zero_iff.2 (hz z)) (hpos z).ne'
  refine ⟨g, h1, h2, fun z => ?_, fun z hz => Subtype.ext ?_⟩
  · rw [hn, radial, add_sub_cancel_left, abs_mul, abs_of_pos hδ]
    have : |‖z.1.1‖ - 3| < 5 := abs_lt.2 ⟨by linarith [z.2.1], by linarith [z.2.2]⟩
    nlinarith
  · show (radial δ ‖z.1.1‖ / ‖z.1.1‖) • z.1.1 = z.1.1
    rw [hz, radial, sub_self, mul_zero, add_zero, div_self three_ne_zero, one_smul]

theorem isClosedEmbedding_val_halfSpace :
    IsClosedEmbedding (Subtype.val : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2)) :=
  (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)).isClosedEmbedding_subtypeVal

theorem isCompact_halfCircle : IsCompact {x : EuclideanHalfSpace 2 | ‖x.1‖ = 3} := by
  have h := isClosedEmbedding_val_halfSpace.isCompact_preimage
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 2)) 3)
  rwa [show Subtype.val ⁻¹' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 3 =
    {x : EuclideanHalfSpace 2 | ‖x.1‖ = 3} from Set.ext fun _ => mem_sphere_zero_iff_norm] at h

/-- The points of nearly the norm `3` lie in a given neighbourhood of the half-circle. -/
theorem exists_forall_norm_mem {W : Set (EuclideanHalfSpace 2)}
    (hW : W ∈ 𝓝ˢ {x : EuclideanHalfSpace 2 | ‖x.1‖ = 3}) :
    ∃ ε > 0, ∀ x : EuclideanHalfSpace 2, |‖x.1‖ - 3| < ε → x ∈ W := by
  obtain ⟨U, hU, hCU, hUW⟩ := mem_nhdsSet_iff_exists.1 hW
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  obtain ⟨ε, hε, h⟩ := (isCompact_halfCircle.image continuous_subtype_val
    ).exists_thickening_subset_open hV (image_subset_iff.2 hCU)
  refine ⟨min ε 1, lt_min hε one_pos, fun x hx => hUW (h (Metric.mem_thickening_iff.2 ?_))⟩
  have h1 : 0 < ‖x.1‖ := by linarith [(abs_lt.1 (hx.trans_le (min_le_right _ _))).1]
  refine ⟨(3 / ‖x.1‖) • x.1, ⟨⟨_, mul_nonneg (by positivity) x.2⟩, ?_, rfl⟩, ?_⟩
  · show ‖(3 / ‖x.1‖) • x.1‖ = 3
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ h1.ne']
  · have h2 : x.1 - (3 / ‖x.1‖) • x.1 = ((‖x.1‖ - 3) / ‖x.1‖) • x.1 := by
      rw [sub_div, div_self h1.ne', sub_smul, one_smul]
    rw [dist_eq_norm, h2, norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ h1.ne']
    exact hx.trans_le (min_le_left _ _)

/-- **Strips along arcs.** -/
theorem exists_strip_of_core [T2Space S]
    (h0 : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞
      (fun y : EuclideanHalfSpace 2 => F (y.1 0, y.1 1)) 0)
    (h1 : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞
      (fun y : EuclideanHalfSpace 2 => F (1 - y.1 0, y.1 1)) 0)
    (hF : ∀ u ∈ Ioo (0 : ℝ) 1, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ F (u, 0))
    (hinj : InjOn (fun u => F (u, 0)) (Icc 0 1)) {O : Set S} (hO : IsOpen O)
    (hFO : ∀ u ∈ Icc (0 : ℝ) 1, F (u, 0) ∈ O) :
    ∃ c : Strip S, (∀ t : I, c.arc.1 t = F (t, 0)) ∧ range c.toFun ⊆ O := by
  set f : EuclideanHalfSpace 2 → S := F ∘ polarShift
  set C := {x : EuclideanHalfSpace 2 | ‖x.1‖ = 3}
  have hf : ∀ x ∈ C, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ f x := fun x hx =>
    isLocalDiffeomorphAt_comp_polarShift h0 h1 hF hx
  have hfC : ∀ x ∈ C, f x = F ((polarShift x).1, 0) := fun x hx =>
    congrArg F (Prod.ext rfl (sub_eq_zero.2 hx))
  have hfi : InjOn f C := fun x hx y hy h => by
    have h2 := hinj (polar_fst_mem x.2) (polar_fst_mem y.2) ((hfC x hx).symm.trans (h.trans
      (hfC y hy)))
    refine Subtype.ext ((point_polar x.1).symm.trans (.trans (congrArg point ?_) (point_polar y.1)))
    exact Prod.ext h2 (Eq.trans hx (Eq.symm hy))
  have hloc : ∀ x ∈ C, ∃ u ∈ 𝓝 x, InjOn f u ∧ ∀ y ∈ u,
      IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ f y := fun x hx => by
    obtain ⟨Φ, hxΦ, hΦ⟩ := hf x hx
    exact ⟨Φ.source, Φ.open_source.mem_nhds hxΦ, hΦ.injOn_iff.2 Φ.injOn,
      fun y hy => ⟨Φ, hy, hΦ⟩⟩
  obtain ⟨t, ht, hti⟩ := hfi.exists_mem_nhdsSet isCompact_halfCircle
    (fun x hx => (hf x hx).contMDiffAt.continuousAt) fun x hx =>
      (hloc x hx).imp fun u hu => ⟨hu.1, hu.2.1⟩
  have hd : {x | IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ f x} ∈ 𝓝ˢ C :=
    mem_nhdsSet_iff_forall.2 fun x hx => by
      obtain ⟨u, hu, -, h⟩ := hloc x hx
      exact Filter.mem_of_superset hu h
  have hfO : f ⁻¹' O ∈ 𝓝ˢ C := mem_nhdsSet_iff_forall.2 fun x hx =>
    (hf x hx).contMDiffAt.continuousAt (hO.mem_nhds (hfC x hx ▸ hFO _ (polar_fst_mem x.2)))
  obtain ⟨ε, hε, h⟩ := exists_forall_norm_mem (Filter.inter_mem ht (Filter.inter_mem hd hfO))
  obtain ⟨g, hg, hgi, hgε, hg3⟩ := exists_thin hε
  have hm : ∀ t : I, f (g (middlePoint t)) = F (t, 0) := fun t => by
    have h3 : ‖(middlePoint t).1.1‖ = 3 := norm_middlePoint (Real.pi * t)
    rw [hg3 _ h3, hfC _ h3]
    exact congrArg (fun a => F (a, 0)) (Prod.ext_iff.1 (polar_middlePoint t)).1
  exact ⟨⟨f ∘ g, fun z => IsLocalDiffeomorphAt.comp (hf := hg z) (hg := (h _ (hgε z)).2.1),
    fun y z hyz => hgi (hti (h _ (hgε y)).1 (h _ (hgε z)).1 hyz)⟩, hm,
    range_subset_iff.2 fun z => (h _ (hgε z)).2.2⟩

end StatementNotions.OpenModuli
