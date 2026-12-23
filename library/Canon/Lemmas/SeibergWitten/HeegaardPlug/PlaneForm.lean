import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# One-forms near a plane

A one-form on a vector space that is closed on a hyperplane is the differential of a function there,
and this function may be chosen such that the difference is small near the hyperplane.

## Main results

* `SeibergWitten.HeegaardPlug.exists_norm_le_mul_sq`: functions that vanish to the second order.
* `SeibergWitten.HeegaardPlug.exists_planePrimitive`: the function on the hyperplane.
* `SeibergWitten.HeegaardPlug.fderiv_planePrimitive`: the function near the hyperplane.
-/

open Metric Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {l : E →L[ℝ] ℝ} {e : E}

/-- Functions near a hyperplane grow at most with their derivative across it. -/
theorem norm_sub_le_of_deriv_le {f : E → F} (hf : ContDiff ℝ 1 f) {p : E} {M : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ f (p - (1 - t) • l p • e) e‖ ≤ M) :
    ‖f p - f (p - l p • e)‖ ≤ M * |l p| := by
  have h1 (t : ℝ) : HasDerivAt (fun t : ℝ => p - (1 - t) • l p • e) (l p • e) t := by
    have h2 := (((hasDerivAt_id t).const_sub 1).smul_const (l p • e)).const_sub p
    simpa using h2
  have h2 (t : ℝ) : HasDerivAt (fun t : ℝ => f (p - (1 - t) • l p • e))
      (fderiv ℝ f (p - (1 - t) • l p • e) (l p • e)) t :=
    (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (h1 t)
  have h3 := norm_image_sub_le_of_norm_deriv_le_segment_01' (C := M * |l p|)
    (fun t _ => (h2 t).hasDerivWithinAt) fun t ht => by
      rw [map_smul, norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (h t (Ico_subset_Icc_self ht)) (norm_nonneg _)
  simpa using h3

variable {f : E → F} {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K) (he : l e = 1)
  (hP : ∀ p ∈ K, p - l p • e ∈ K)

include hK hc he hP

/-- Functions that vanish on a hyperplane are small near it. -/
theorem exists_norm_le_mul (hf : ContDiff ℝ 1 f) (h0 : ∀ p ∈ K, l p = 0 → f p = 0) :
    ∃ C, ∀ p ∈ K, ‖f p‖ ≤ C * |l p| := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := fun p => fderiv ℝ f p e)
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
  refine ⟨C, fun p hp => ?_⟩
  have h1 := norm_sub_le_of_deriv_le (l := l) (e := e) hf (p := p) (M := C) fun t ht => hC _ <| by
    have h2 := hc (hP p hp) hp (sub_nonneg.2 ht.2) ht.1 (by ring)
    convert h2 using 1
    module
  rwa [h0 _ (hP p hp) (by simp [he]), sub_zero] at h1

/-- Functions that vanish on a hyperplane to the second order are small near it. -/
theorem exists_norm_le_mul_sq (hf : ContDiff ℝ 2 f) (h0 : ∀ p ∈ K, l p = 0 → f p = 0)
    (h1 : ∀ p ∈ K, l p = 0 → fderiv ℝ f p e = 0) : ∃ C, ∀ p ∈ K, ‖f p‖ ≤ C * l p ^ 2 := by
  obtain ⟨C, hC⟩ := exists_norm_le_mul hK hc he hP (f := fun p => fderiv ℝ f p e)
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const) h1
  refine ⟨max C 0, fun p hp => ?_⟩
  have h2 := norm_sub_le_of_deriv_le (l := l) (e := e) (hf.of_le (by norm_num)) (p := p)
    (M := max C 0 * |l p|) fun t ht => by
      have h3 : p - (1 - t) • l p • e ∈ K := by
        have h4 := hc (hP p hp) hp (sub_nonneg.2 ht.2) ht.1 (by ring)
        convert h4 using 1
        module
      refine (hC _ h3).trans (mul_le_mul (le_max_left _ _) ?_ (abs_nonneg _) (le_max_right _ _))
      have h4 : l (p - (1 - t) • l p • e) = t * l p := by
        simp [he]
        ring
      rw [h4, abs_mul, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (abs_nonneg _) ht.2
  rwa [h0 _ (hP p hp) (by simp [he]), sub_zero, mul_assoc, abs_mul_abs_self, ← pow_two] at h2

omit hK hc hP

/-- A one-form that is closed on a hyperplane has a primitive there. -/
theorem exists_planePrimitive {B : E → E →L[ℝ] ℝ} (hB : ContDiff ℝ ∞ B)
    (h : ∀ p, l p = 0 → ∀ u v, l u = 0 → l v = 0 → fderiv ℝ B p u v = fderiv ℝ B p v u) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧
      ∀ p, HasFDerivAt f ((B (p - l p • e)).comp (.id ℝ E - l.smulRight e)) p := by
  let P : E →L[ℝ] E := .id ℝ E - l.smulRight e
  have hlP (p) : l (P p) = 0 := by simp [P, he]
  let α (p : E) : E →L[ℝ] ℝ := (B (P p)).comp P
  have hα : ContDiff ℝ ∞ α := (hB.comp P.contDiff).clm_comp contDiff_const
  have h1 (p u v) : fderiv ℝ α p u v = fderiv ℝ B (P p) (P u) (P v) := by
    have h2 := (((hB.differentiable (by simp) (P p)).hasFDerivAt.comp p P.hasFDerivAt).clm_comp
      (hasFDerivAt_const P p))
    refine (congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ => L u v) h2.fderiv).trans ?_
    simp
  obtain ⟨f, hf⟩ := (convex_univ (𝕜 := ℝ) (E := E)).exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_univ (hα.differentiable (by simp)).differentiableOn fun p _ u v => by
      rw [h1, h1, h _ (hlP p) _ _ (hlP u) (hlP v)]
  have h2 : fderiv ℝ f = α := funext fun p => (hf p trivial).fderiv
  exact ⟨f, contDiff_infty_iff_fderiv.2 ⟨fun p => (hf p trivial).differentiableAt, h2 ▸ hα⟩,
    fun p => hf p trivial⟩

/-- **A primitive near a hyperplane**, to the second order: `f` is a primitive on the hyperplane. -/
theorem fderiv_planePrimitive {B : E → E →L[ℝ] ℝ} (hB : ContDiff ℝ ∞ B) {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f)
    (h : ∀ p, HasFDerivAt f ((B (p - l p • e)).comp (.id ℝ E - l.smulRight e)) p) {p : E}
    (hp : l p = 0) :
    let g (p : E) := f p + l p * B (p - l p • e) e + l p ^ 2 / 2 * fderiv ℝ B (p - l p • e) e e
    fderiv ℝ g p = B p ∧ ∀ v, fderiv ℝ (fderiv ℝ g) p e v = fderiv ℝ B p v e := by
  let P : E →L[ℝ] E := .id ℝ E - l.smulRight e
  let b₀ (p : E) : ℝ := B (P p) e
  let b₁ (p : E) : ℝ := fderiv ℝ B (P p) e e
  have hb₀ : ContDiff ℝ ∞ b₀ := (hB.comp P.contDiff).clm_apply contDiff_const
  have hb₁ : ContDiff ℝ ∞ b₁ := (((hB.fderiv_right (m := ∞) (by simp)).comp P.contDiff).clm_apply
    contDiff_const).clm_apply contDiff_const
  have h1 (q : E) : fderiv ℝ (fun p => f p + l p * b₀ p + l p ^ 2 / 2 * b₁ p) q =
      (B (P q)).comp P + b₀ q • l + l q • fderiv ℝ b₀ q + (l q * b₁ q) • l +
        (l q ^ 2 / 2) • fderiv ℝ b₁ q := by
    have h2 := ((h q).add (l.hasFDerivAt.mul (hb₀.differentiable (by simp) q).hasFDerivAt)).add
      (((l.hasFDerivAt (x := q)).pow 2).mul_const (2⁻¹ : ℝ) |>.mul
        (hb₁.differentiable (by simp) q).hasFDerivAt)
    refine h2.fderiv.trans (ContinuousLinearMap.ext fun v => ?_)
    simp [P]
    ring
  have hP (t : ℝ) (q : E) : P (q + t • e) = P q := by
    simp [P, he]
    module
  have hline (t : ℝ) : fderiv ℝ (fun p => f p + l p * b₀ p + l p ^ 2 / 2 * b₁ p) (p + t • e) =
      (B p).comp P + b₀ p • l + t • fderiv ℝ b₀ p + (t * b₁ p) • l +
        (t ^ 2 / 2) • fderiv ℝ b₁ p := by
    have h2 (b : E → ℝ) (hb : ∀ q, b (q + t • e) = b q) : fderiv ℝ b (p + t • e) = fderiv ℝ b p :=
      (fderiv_comp_add_right (t • e)).symm.trans (congrArg (fderiv ℝ · p) (funext hb))
    have h3 : l (p + t • e) = t := by simp [hp, he]
    have h4 : P p = p := by simp [P, hp]
    rw [h1, h2 b₀ fun q => by simp only [b₀, hP], h2 b₁ fun q => by simp only [b₁, hP], h3, hP, h4]
    simp only [b₀, b₁, hP]
  have hp' : P p = p := by simp [P, hp]
  refine ⟨?_, fun v => ?_⟩
  · have h2 := hline 0
    rw [zero_smul, add_zero] at h2
    refine h2.trans (ContinuousLinearMap.ext fun v => ?_)
    simp [b₀, P, hp, mul_comm]
  · have hg : ContDiff ℝ ∞ fun p => f p + l p * b₀ p + l p ^ 2 / 2 * b₁ p :=
      (hf.add (l.contDiff.mul hb₀)).add (((l.contDiff.pow 2).div_const 2).mul hb₁)
    have h2 : HasDerivAt (fun t : ℝ => p + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add p
    have h3 := (((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p).hasFDerivAt
      |>.clm_apply (hasFDerivAt_const v p)).comp_hasDerivAt_of_eq 0 h2 (by simp)
    have h4 : HasDerivAt (fun t : ℝ => B p (P v) + b₀ p * l v + t * fderiv ℝ b₀ p v +
        t * b₁ p * l v + t ^ 2 / 2 * fderiv ℝ b₁ p v) (fderiv ℝ b₀ p v + b₁ p * l v) 0 := by
      have h5 := hasDerivAt_id (0 : ℝ)
      have h6 := (((h5.mul_const (fderiv ℝ b₀ p v)).const_add (B p (P v) + b₀ p * l v)).add
        ((h5.mul_const (b₁ p)).mul_const (l v))).add
          (((h5.pow 2).div_const 2).mul_const (fderiv ℝ b₁ p v))
      exact h6.congr_deriv (by simp)
    have h5 := h3.unique (h4.congr_of_eventuallyEq (.of_forall fun t => congrArg (· v) (hline t)))
    have h6 := (((hB.differentiable (by simp) (P p)).hasFDerivAt.comp p P.hasFDerivAt).clm_apply
      (hasFDerivAt_const e p)).fderiv
    refine Eq.trans (by simp [b₀, b₁, P]) (h5.trans ((congrArg (· v + b₁ p * l v) h6).trans ?_))
    simp [b₁, P, hp, mul_comm]

end SeibergWitten.HeegaardPlug
