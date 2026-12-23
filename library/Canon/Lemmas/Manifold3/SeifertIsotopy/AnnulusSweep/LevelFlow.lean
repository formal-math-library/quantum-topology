/-
The sides and levels of a band of regular values.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.PuncturedCollar
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.BandFlow
import Mathlib.Topology.MetricSpace.Thickening

/-!
# A band of regular values

An interval of regular values of a smooth function on a closed manifold lies in a band with a flow
of unit speed. In such a band the lower sides of two levels have one fundamental group, so have
their upper sides, and the levels are homeomorphic.

## Main results

* `Manifold3.SeifertIsotopy.exists_isBandFlow_of_Icc`
* `Manifold3.SeifertIsotopy.bijective_map_lower`, `Manifold3.SeifertIsotopy.bijective_map_upper`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology FundamentalGroup
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- **An interval of regular values lies in a band with a flow of unit speed.** -/
theorem exists_isBandFlow_of_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    [J.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M]
    [T2Space M] [CompactSpace M] {h : M → ℝ} (hh : ContMDiff J 𝓘(ℝ, ℝ) ∞ h) {a b : ℝ} (hab : a ≤ b)
    (hreg : ∀ x, h x ∈ Icc a b → mfderiv J 𝓘(ℝ, ℝ) h x ≠ 0) :
    ∃ (Θ : ℝ → M → M) (t δ : ℝ), Thin.IsBandFlow h Θ t δ ∧ t - δ < a ∧ b < t + δ := by
  set Z : Set ℝ := h '' {x | mfderiv J 𝓘(ℝ, ℝ) h x ≠ 0}ᶜ with hZdef
  have hZ : IsClosed Z := ((Manifold.isOpen_setOf_mfderiv_ne_zero hh).isClosed_compl.isCompact.image
    hh.continuous).isClosed
  obtain ⟨η, hη, hsub⟩ := isCompact_Icc.exists_cthickening_subset_open hZ.isOpen_compl
    (fun r hr ⟨x, hx, e⟩ => hx (hreg x (e.symm ▸ hr)) : Icc a b ⊆ Zᶜ)
  set t := (a + b) / 2 with ht
  set δ₁ := (b - a) / 2 + η with hδ₁
  have hK : ∀ x, |h x - t| ≤ δ₁ → mfderiv J 𝓘(ℝ, ℝ) h x ≠ 0 := fun x hx => by
    by_contra h0
    obtain ⟨h1, h2⟩ := abs_le.1 hx
    refine hsub (?_ : h x ∈ _) ⟨x, fun h' => h' h0, rfl⟩
    rcases le_or_gt (h x) a with hxa | hxa
    · refine Metric.mem_cthickening_of_dist_le _ a η _ (left_mem_Icc.2 hab) ?_
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith
    rcases le_or_gt (h x) b with hxb | hxb
    · exact Metric.self_subset_cthickening _ ⟨hxa.le, hxb⟩
    · refine Metric.mem_cthickening_of_dist_le _ b η _ (right_mem_Icc.2 hab) ?_
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith
  obtain ⟨Y, hY, hY1⟩ := Manifold.exists_field_mfderiv_eq_one (K := {x | |h x - t| ≤ δ₁}) hh
    (isClosed_le ((hh.continuous.sub continuous_const).abs) continuous_const) hK
  obtain ⟨Θ, hΘ, h0, hint, hadd, -, -, -⟩ := Manifold.exists_contMDiff_flow hY isCompact_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) fun x hx => absurd (mem_univ x) hx
  refine ⟨Θ, t, δ₁ - η / 2, ⟨by linarith, hΘ.continuous, h0, hadd, fun s x hx hs => ?_⟩,
    by linarith, by linarith⟩
  have hd : ∀ r, |h (Θ r x) - t| ≤ δ₁ → HasDerivAt (fun r => h (Θ r x)) 1 r := fun r hr => by
    have hc := ((hh.mdifferentiableAt (by simp)).hasMFDerivAt).comp r (hint x r)
    rw [hasMFDerivAt_iff_hasFDerivAt] at hc
    refine hasDerivAt_iff_hasFDerivAt.2 (hc.congr_fderiv (ContinuousLinearMap.ext_ring ?_))
    show mfderiv J 𝓘(ℝ, ℝ) h (Θ r x) ((1 : ℝ) • Y (Θ r x)) = (1 : ℝ) • (1 : ℝ)
    rw [one_smul, one_smul]
    exact hY1 _ hr
  have hc : Continuous fun r => h (Θ r x) :=
    hh.continuous.comp (hΘ.continuous.comp (continuous_id.prodMk continuous_const))
  have := Thin.eq_add_of_slope_one hc hd (s := s) (by simp only [h0]; linarith)
    (by simp only [h0]; linarith)
  simpa [h0] using this

variable {M : Type*} [TopologicalSpace M] {h : M → ℝ} {Θ : ℝ → M → M} {t δ : ℝ}

/-- The flow moves the levels of the band onto one another. -/
theorem Thin.IsBandFlow.height_of_mem (hΘ : Thin.IsBandFlow h Θ t δ) {x : M} {r : ℝ}
    (hx : h x ∈ Icc (t - δ) (t + δ)) (hr : h x + r ∈ Icc (t - δ) (t + δ)) :
    h (Θ r x) = h x + r :=
  hΘ.height r x (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩)

/-- The flow backwards undoes the flow. -/
theorem Thin.IsBandFlow.neg_apply (hΘ : Thin.IsBandFlow h Θ t δ) (r : ℝ) (x : M) :
    Θ (-r) (Θ r x) = x := by
  rw [← hΘ.map_add, neg_add_cancel, hΘ.map_zero]

/-- Pushed down a little the lower side of a level misses the level. -/
theorem Thin.IsBandFlow.height_push_ne (hΘ : Thin.IsBandFlow h Θ t δ) {a ε : ℝ} (hε : 0 < ε)
    (ha : a ∈ Icc (t - δ) (t + δ)) (haε : a + ε ∈ Icc (t - δ) (t + δ)) {x : M} (hx : h x ≤ a) :
    h (Θ (-ε) x) ≠ a := fun e => by
  have h1 := hΘ.height_of_mem (x := Θ (-ε) x) (r := ε) (by rwa [e]) (by rwa [e])
  rw [← hΘ.map_add, add_neg_cancel, hΘ.map_zero, e] at h1
  linarith

/-- The flow carries one level of the band to another. -/
theorem Thin.IsBandFlow.height_shift (hΘ : Thin.IsBandFlow h Θ t δ) {a b : ℝ}
    (ha : a ∈ Icc (t - δ) (t + δ)) (hb : b ∈ Icc (t - δ) (t + δ)) {x : M} (hx : h x = a) :
    h (Θ (b - a) x) = b := by
  rw [hΘ.height_of_mem (hx ▸ ha) (by rwa [hx, add_sub_cancel]), hx, add_sub_cancel]

/-- The levels of the band are homeomorphic. -/
def levelHomeo (hΘ : Thin.IsBandFlow h Θ t δ) {a b : ℝ} (ha : a ∈ Icc (t - δ) (t + δ))
    (hb : b ∈ Icc (t - δ) (t + δ)) : {x | h x = a} ≃ₜ {x | h x = b} where
  toFun x := ⟨Θ (b - a) x, hΘ.height_shift ha hb x.2⟩
  invFun x := ⟨Θ (a - b) x, hΘ.height_shift hb ha x.2⟩
  left_inv x := Subtype.ext <|
    (congrArg (Θ · (Θ (b - a) x)) (neg_sub b a).symm).trans (hΘ.neg_apply (b - a) x)
  right_inv x := Subtype.ext <|
    (congrArg (Θ · (Θ (a - b) x)) (neg_sub a b).symm).trans (hΘ.neg_apply (a - b) x)
  continuous_toFun :=
    (hΘ.continuous.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    (hΘ.continuous.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _

/-- A deformation onto a smaller set gives one fundamental group. -/
theorem bijective_map_inclusion_of_push {A B : Set M} (hAB : A ⊆ B) {g : M → ℝ}
    (hg : Continuous g) (hΘc : Continuous fun p : ℝ × M => Θ p.1 p.2)
    (hΘ0 : ∀ x, Θ 0 x = x) (hA : ∀ x ∈ A, g x = 0)
    (hB : ∀ x ∈ B, ∀ s : I, Θ ((s : ℝ) * g x) x ∈ B) (hBA : ∀ x ∈ B, Θ (g x) x ∈ A) (x : A) :
    Bijective (FundamentalGroup.map (ContinuousMap.inclusion hAB) x) := by
  let R : C(B, A) := ⟨fun y => ⟨Θ (g y) y, hBA y y.2⟩, (hΘc.comp
    ((hg.comp continuous_subtype_val).prodMk continuous_subtype_val)).subtype_mk _⟩
  have h1 : R.comp (ContinuousMap.inclusion hAB) = ContinuousMap.id A :=
    ContinuousMap.ext fun y => Subtype.ext (by show Θ (g y) y = y; rw [hA _ y.2, hΘ0])
  refine bijective_map_of_homotopy_inverse (g := R) (by rw [h1]) ?_ x
  exact ContinuousMap.Homotopic.symm ⟨{
    toFun := fun p => ⟨Θ ((p.1 : ℝ) * g p.2) p.2, hB p.2 p.2.2 p.1⟩
    continuous_toFun := (hΘc.comp (((continuous_subtype_val.comp continuous_fst).mul
      (hg.comp (continuous_subtype_val.comp continuous_snd))).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left := fun y => Subtype.ext (by simp [hΘ0])
    map_one_left := fun y => Subtype.ext (by simp [R]; rfl) }⟩

/-- **The lower sides of two levels of the band have one group.** -/
theorem bijective_map_lower (hh : Continuous h) (hΘ : Thin.IsBandFlow h Θ t δ) {a b : ℝ}
    (ha : a ∈ Icc (t - δ) (t + δ)) (hb : b ∈ Icc (t - δ) (t + δ)) (hab : a ≤ b)
    (x : {y | h y ≤ a}) :
    Bijective (FundamentalGroup.map (ContinuousMap.inclusion
      (fun y (hy : h y ≤ a) => hy.trans hab : {y | h y ≤ a} ⊆ {y | h y ≤ b})) x) := by
  refine bijective_map_inclusion_of_push _ (g := fun y => min 0 (a - h y)) (by fun_prop)
    hΘ.continuous hΘ.map_zero (fun y hy => min_eq_left (sub_nonneg.2 hy)) (fun y hy s => ?_)
    (fun y hy => ?_) x
  · rcases le_or_gt (h y) a with h1 | h1
    · rw [min_eq_left (sub_nonneg.2 h1), mul_zero, hΘ.map_zero]
      exact hy
    · rw [min_eq_right (by linarith)]
      have h2 : h y + (s : ℝ) * (a - h y) ∈ Icc a (h y) :=
        ⟨by nlinarith [s.2.2], by nlinarith [s.2.1]⟩
      show h (Θ _ y) ≤ b
      rw [hΘ.height_of_mem ⟨ha.1.trans h1.le, (le_trans hy.out hb.2)⟩
        ⟨ha.1.trans h2.1, h2.2.trans ((le_trans hy.out hb.2))⟩]
      exact h2.2.trans hy
  · rcases le_or_gt (h y) a with h1 | h1
    · rw [min_eq_left (sub_nonneg.2 h1), hΘ.map_zero]
      exact h1
    · show h (Θ _ y) ≤ a
      rw [min_eq_right (by linarith), hΘ.height_of_mem ⟨ha.1.trans h1.le, (le_trans hy.out hb.2)⟩
        (by rwa [add_sub_cancel]), add_sub_cancel]

/-- **The upper sides of two levels of the band have one group.** -/
theorem bijective_map_upper (hh : Continuous h) (hΘ : Thin.IsBandFlow h Θ t δ) {a b : ℝ}
    (ha : a ∈ Icc (t - δ) (t + δ)) (hb : b ∈ Icc (t - δ) (t + δ)) (hab : a ≤ b)
    (x : {y | b ≤ h y}) :
    Bijective (FundamentalGroup.map (ContinuousMap.inclusion
      (fun y (hy : b ≤ h y) => hab.trans hy : {y | b ≤ h y} ⊆ {y | a ≤ h y})) x) := by
  refine bijective_map_inclusion_of_push _ (g := fun y => max 0 (b - h y)) (by fun_prop)
    hΘ.continuous hΘ.map_zero (fun y hy => max_eq_left (sub_nonpos.2 hy)) (fun y hy s => ?_)
    (fun y hy => ?_) x
  · rcases le_or_gt b (h y) with h1 | h1
    · rw [max_eq_left (sub_nonpos.2 h1), mul_zero, hΘ.map_zero]
      exact hy
    · rw [max_eq_right (by linarith)]
      have h2 : h y + (s : ℝ) * (b - h y) ∈ Icc (h y) b :=
        ⟨by nlinarith [s.2.1], by nlinarith [s.2.2]⟩
      show a ≤ h (Θ _ y)
      rw [hΘ.height_of_mem ⟨(le_trans ha.1 hy.out), h1.le.trans hb.2⟩
        ⟨ha.1.trans ((le_trans hy.out h2.1)), h2.2.trans hb.2⟩]
      exact (le_trans hy.out h2.1)
  · rcases le_or_gt b (h y) with h1 | h1
    · rw [max_eq_left (sub_nonpos.2 h1), hΘ.map_zero]
      exact h1
    · show b ≤ h (Θ _ y)
      rw [max_eq_right (by linarith), hΘ.height_of_mem ⟨(le_trans ha.1 hy.out), h1.le.trans hb.2⟩
        (by rwa [add_sub_cancel]), add_sub_cancel]

end Manifold3.SeifertIsotopy

end
