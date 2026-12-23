/-
Functions that vanish to second order where two coordinates vanish, and fields that carry one to
another.
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Canon.InstantonFloer.Webs.Bifold

/-!
# Positive quadratic forms across a plane

Two functions that are positive quadratic forms across the place where two coordinates vanish are
joined by their means.  A smooth field of directions, zero on that place, carries the functions of
this path to each other.

## Main definition

* `WebFoams.IsQuadraticAt`: positive quadratic forms in the first two coordinates.

## Main results

* `WebFoams.fderiv_mean`: the derivative of the means in time.
* `WebFoams.IsQuadraticAt.exists_field`: the field.
-/

open scoped ContDiff Topology
open Set Filter InstantonWeb

noncomputable section

namespace WebFoams

variable {n : ℕ}

/-- Near the origin the function `q` is a positive quadratic form in the first two coordinates, with
smooth coefficients. -/
def IsQuadraticAt (q : Coord (n + 2) → ℝ) : Prop :=
  ∃ a b c : Coord (n + 2) → ℝ, (∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ a v ∧ ContDiffAt ℝ ∞ b v ∧
    ContDiffAt ℝ ∞ c v) ∧ 0 < a 0 ∧ b 0 ^ 2 < 4 * a 0 * c 0 ∧
      ∀ᶠ v in 𝓝 0, q v = a v * v 0 ^ 2 + b v * (v 0 * v 1) + c v * v 1 ^ 2

/-- A binary form with positive discriminant is positive. -/
private theorem form_pos {a b c : ℝ} (ha : 0 < a) (h : b ^ 2 < 4 * a * c) (u : ℝ) {w : ℝ}
    (hw : w ≠ 0) : 0 < a * u ^ 2 + b * (u * w) + c * w ^ 2 := by
  have h1 : 0 < 4 * a * (a * u ^ 2 + b * (u * w) + c * w ^ 2) := by
    have h2 : 0 < w ^ 2 := by positivity
    nlinarith [sq_nonneg (2 * a * u + b * w)]
  exact pos_of_mul_pos_right h1 (by positivity)

/-- Means of positive binary forms are positive. -/
private theorem mean_pos {a b c a' b' c' t : ℝ} (ha : 0 < a) (h : b ^ 2 < 4 * a * c)
    (ha' : 0 < a') (h' : b' ^ 2 < 4 * a' * c') (ht : t ∈ Icc (0 : ℝ) 1) :
    ((1 - t) * b + t * b') ^ 2 < 4 * ((1 - t) * a + t * a') * ((1 - t) * c + t * c') := by
  obtain ⟨h0, h1⟩ := ht
  set A := (1 - t) * a + t * a'
  set B := (1 - t) * b + t * b'
  set C := (1 - t) * c + t * c'
  have hA : 0 < A := by
    rcases h0.eq_or_lt with rfl | h0
    · simpa [A] using ha
    · have := mul_nonneg (sub_nonneg.2 h1) ha.le
      have := mul_pos h0 ha'
      simp only [A]
      linarith
  have k := form_pos ha h (-B) (w := 2 * A) (by positivity)
  have k' := form_pos ha' h' (-B) (w := 2 * A) (by positivity)
  have e : A * (4 * A * C - B ^ 2) =
      (1 - t) * (a * (-B) ^ 2 + b * (-B * (2 * A)) + c * (2 * A) ^ 2) +
        t * (a' * (-B) ^ 2 + b' * (-B * (2 * A)) + c' * (2 * A) ^ 2) := by
    simp only [A, B, C]
    ring
  have hp : 0 < A * (4 * A * C - B ^ 2) := by
    rw [e]
    rcases h0.eq_or_lt with h0 | h0
    · rw [← h0]
      linarith
    · have := mul_nonneg (sub_nonneg.2 h1) k.le
      have := mul_pos h0 k'
      linarith
  linarith [pos_of_mul_pos_right hp hA.le]

/-- The time derivative of a mean. -/
theorem fderiv_mean {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f f' : X → ℝ}
    {z : ℝ × X} (h : DifferentiableAt ℝ (fun z : ℝ × X => (1 - z.1) * f z.2 + z.1 * f' z.2) z) :
    fderiv ℝ (fun z : ℝ × X => (1 - z.1) * f z.2 + z.1 * f' z.2) z (1, 0) = f' z.2 - f z.2 := by
  have h₁ : HasDerivAt (fun s : ℝ => ((z.1 + s, z.2) : ℝ × X)) (1, 0) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add z.1).prodMk (hasDerivAt_const 0 z.2)
  have h₂ := (show HasFDerivAt _ _ ((z.1 + (0 : ℝ), z.2) : ℝ × X) by
    simpa using h.hasFDerivAt).comp_hasDerivAt (0 : ℝ) h₁
  refine h₂.unique ?_
  have h₃ : HasDerivAt (fun s : ℝ => f z.2 - z.1 * (f z.2 - f' z.2) + s * (f' z.2 - f z.2))
      (1 * (f' z.2 - f z.2)) 0 := ((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _
  rw [one_mul] at h₃
  refine h₃.congr_of_eventuallyEq (.of_forall fun s => ?_)
  simp only [Function.comp_apply]
  ring

/-- **A field that keeps the means** of two quadratic forms across a plane.  It vanishes where both
coordinates do, and where the second one does and the forms agree. -/
theorem IsQuadraticAt.exists_field {q q' : Coord (n + 2) → ℝ} (h : IsQuadraticAt q)
    (h' : IsQuadraticAt q') {t₀ : ℝ} (ht : t₀ ∈ Icc (0 : ℝ) 1) :
    ∃ V : ℝ × Coord (n + 2) → Coord (n + 2), (∀ᶠ z in 𝓝 (t₀, 0), ContDiffAt ℝ ∞ V z) ∧
      (∀ᶠ z in 𝓝 (t₀, 0), ∃ L : ℝ × Coord (n + 2) →L[ℝ] ℝ,
        HasFDerivAt (fun z : ℝ × Coord (n + 2) => (1 - z.1) * q z.2 + z.1 * q' z.2) L z ∧
          L (1, V z) = 0) ∧
      ∀ᶠ z in 𝓝 (t₀, 0), z.2 1 = 0 → z.2 0 = 0 ∨ q z.2 = q' z.2 → V z = 0 := by
  obtain ⟨a, b, c, hs, ha, hb, hq⟩ := h
  obtain ⟨a', b', c', hs', ha', hb', hq'⟩ := h'
  -- the coefficients at each time
  let A : ℝ × Coord (n + 2) → ℝ := fun z => (1 - z.1) * a z.2 + z.1 * a' z.2
  let B : ℝ × Coord (n + 2) → ℝ := fun z => (1 - z.1) * b z.2 + z.1 * b' z.2
  let C : ℝ × Coord (n + 2) → ℝ := fun z => (1 - z.1) * c z.2 + z.1 * c' z.2
  let e : Fin 2 → Coord (n + 2) := ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
  let D : (ℝ × Coord (n + 2) → ℝ) → Fin 2 → ℝ × Coord (n + 2) → ℝ :=
    fun f i z => fderiv ℝ f z (0, e i)
  have hsnd : Tendsto (fun z : ℝ × Coord (n + 2) => z.2) (𝓝 (t₀, 0)) (𝓝 0) :=
    continuous_snd.tendsto' _ _ rfl
  have hy (i : Fin (n + 2)) : ContDiff ℝ ∞ fun z : ℝ × Coord (n + 2) => z.2 i :=
    (contDiff_piLp_apply (i := i) 2).comp contDiff_snd
  have hA : ∀ᶠ z in 𝓝 (t₀, 0), (ContDiffAt ℝ ∞ A z ∧ ContDiffAt ℝ ∞ B z ∧ ContDiffAt ℝ ∞ C z) ∧
      ContDiffAt ℝ ∞ (fun z : ℝ × Coord (n + 2) => a z.2 - a' z.2) z ∧
      ContDiffAt ℝ ∞ (fun z : ℝ × Coord (n + 2) => b z.2 - b' z.2) z ∧
      ContDiffAt ℝ ∞ (fun z : ℝ × Coord (n + 2) => c z.2 - c' z.2) z := by
    filter_upwards [hsnd.eventually hs, hsnd.eventually hs'] with z h h'
    have k {f f' : Coord (n + 2) → ℝ} (h : ContDiffAt ℝ ∞ f z.2) (h' : ContDiffAt ℝ ∞ f' z.2) :
        ContDiffAt ℝ ∞ (fun z : ℝ × Coord (n + 2) => (1 - z.1) * f z.2 + z.1 * f' z.2) z :=
      ((contDiffAt_const.sub contDiffAt_fst).mul (h.comp z contDiffAt_snd)).add
        (contDiffAt_fst.mul (h'.comp z contDiffAt_snd))
    have k' {f f' : Coord (n + 2) → ℝ} (h : ContDiffAt ℝ ∞ f z.2) (h' : ContDiffAt ℝ ∞ f' z.2) :
        ContDiffAt ℝ ∞ (fun z : ℝ × Coord (n + 2) => f z.2 - f' z.2) z :=
      (h.comp z contDiffAt_snd).sub (h'.comp z contDiffAt_snd)
    exact ⟨⟨k h.1 h'.1, k h.2.1 h'.2.1, k h.2.2 h'.2.2⟩, k' h.1 h'.1, k' h.2.1 h'.2.1,
      k' h.2.2 h'.2.2⟩
  have hD {f : ℝ × Coord (n + 2) → ℝ} {z} (i : Fin 2) (hf : ContDiffAt ℝ ∞ f z) :
      ContDiffAt ℝ ∞ (D f i) z :=
    (hf.fderiv_right (by simp)).clm_apply contDiffAt_const
  -- the derivatives of the mean across, and the difference of the functions
  let m₀₀ : ℝ × Coord (n + 2) → ℝ := fun z => 2 * A z + D A 0 z * z.2 0 + D B 0 z * z.2 1
  let m₀₁ : ℝ × Coord (n + 2) → ℝ := fun z => B z + D C 0 z * z.2 1
  let m₁₀ : ℝ × Coord (n + 2) → ℝ := fun z => B z + D A 1 z * z.2 0
  let m₁₁ : ℝ × Coord (n + 2) → ℝ := fun z => 2 * C z + D B 1 z * z.2 0 + D C 1 z * z.2 1
  let b₀ : ℝ × Coord (n + 2) → ℝ := fun z =>
    (a z.2 - a' z.2) * z.2 0 + (b z.2 - b' z.2) * z.2 1
  let b₁ : ℝ × Coord (n + 2) → ℝ := fun z => (c z.2 - c' z.2) * z.2 1
  let δ : ℝ × Coord (n + 2) → ℝ := fun z => m₀₀ z * m₁₁ z - m₀₁ z * m₁₀ z
  let V₀ : ℝ × Coord (n + 2) → ℝ := fun z => (m₁₁ z * b₀ z - m₁₀ z * b₁ z) / δ z
  let V₁ : ℝ × Coord (n + 2) → ℝ := fun z => (m₀₀ z * b₁ z - m₀₁ z * b₀ z) / δ z
  have hm : ∀ᶠ z in 𝓝 (t₀, 0), ContDiffAt ℝ ∞ m₀₀ z ∧ ContDiffAt ℝ ∞ m₀₁ z ∧
      ContDiffAt ℝ ∞ m₁₀ z ∧ ContDiffAt ℝ ∞ m₁₁ z ∧ ContDiffAt ℝ ∞ b₀ z ∧ ContDiffAt ℝ ∞ b₁ z := by
    filter_upwards [hA] with z ⟨⟨hA, hB, hC⟩, h1, h2, h3⟩
    have y (i) := (hy i).contDiffAt (x := z)
    exact ⟨((contDiffAt_const.mul hA).add ((hD 0 hA).mul (y 0))).add ((hD 0 hB).mul (y 1)),
      hB.add ((hD 0 hC).mul (y 1)), hB.add ((hD 1 hA).mul (y 0)),
      ((contDiffAt_const.mul hC).add ((hD 1 hB).mul (y 0))).add ((hD 1 hC).mul (y 1)),
      (h1.mul (y 0)).add (h2.mul (y 1)), h3.mul (y 1)⟩
  have hδ : ∀ᶠ z in 𝓝 (t₀, 0), δ z ≠ 0 := by
    have hm := hm.self_of_nhds
    have hc : ContinuousAt δ (t₀, 0) :=
      ((hm.1.mul hm.2.2.2.1).sub (hm.2.1.mul hm.2.2.1)).continuousAt
    refine hc.eventually_ne ?_
    have := mean_pos ha hb ha' hb' ht
    simp only [δ, m₀₀, m₀₁, m₁₀, m₁₁, A, B, C]
    simp
    nlinarith
  refine ⟨fun z => V₀ z • e 0 + V₁ z • e 1, ?_, ?_, ?_⟩
  · filter_upwards [hm, hδ] with z ⟨h1, h2, h3, h4, h5, h6⟩ hδ
    exact ((((h4.mul h5).sub (h3.mul h6)).div ((h1.mul h4).sub (h2.mul h3)) hδ).smul
      contDiffAt_const).add ((((h1.mul h6).sub (h2.mul h5)).div ((h1.mul h4).sub (h2.mul h3))
        hδ).smul contDiffAt_const)
  · filter_upwards [hA, hδ, hsnd.eventually hq.eventually_nhds,
      hsnd.eventually hq'.eventually_nhds] with z ⟨⟨hA, hB, hC⟩, _⟩ hδ h h'
    have y (i : Fin (n + 2)) := ((hy i).contDiffAt (x := z)).differentiableAt (by simp)
    have dA := (hA.differentiableAt (by simp)).hasFDerivAt
    have dB := (hB.differentiableAt (by simp)).hasFDerivAt
    have dC := (hC.differentiableAt (by simp)).hasFDerivAt
    have hy' (i : Fin (n + 2)) : HasFDerivAt (fun z : ℝ × Coord (n + 2) => z.2 i)
        ((EuclideanSpace.proj i : Coord (n + 2) →L[ℝ] ℝ).comp (.snd ℝ ℝ _)) z :=
      ((EuclideanSpace.proj i : Coord (n + 2) →L[ℝ] ℝ).comp (.snd ℝ ℝ _)).hasFDerivAt
    refine ⟨_, ((((dA.mul ((hy' 0).pow 2)).add (dB.mul ((hy' 0).mul (hy' 1)))).add
      (dC.mul ((hy' 1).pow 2))).congr_of_eventuallyEq ?_), ?_⟩
    · filter_upwards [continuous_snd.continuousAt.eventually h,
        continuous_snd.continuousAt.eventually h'] with w h h'
      simp only [h, h', A, B, C, Pi.add_apply, Pi.mul_apply]
      ring
    · have k {f : ℝ × Coord (n + 2) → ℝ} : fderiv ℝ f z (1, V₀ z • e 0 + V₁ z • e 1) =
          fderiv ℝ f z (1, 0) + V₀ z * D f 0 z + V₁ z * D f 1 z := by
        have : ((1 : ℝ), V₀ z • e 0 + V₁ z • e 1) =
            ((1 : ℝ), (0 : Coord (n + 2))) + V₀ z • (0, e 0) + V₁ z • (0, e 1) := by simp
        rw [this, map_add, map_add, map_smul, map_smul]
        rfl
      have r₀ : m₀₀ z * V₀ z + m₁₀ z * V₁ z = b₀ z := by
        simp only [V₀, V₁]
        field_simp
        simp only [δ]
        ring
      have r₁ : m₀₁ z * V₀ z + m₁₁ z * V₁ z = b₁ z := by
        simp only [V₀, V₁]
        field_simp
        simp only [δ]
        ring
      have e₀ : (e 0).ofLp 0 = 1 ∧ (e 0).ofLp 1 = 0 ∧ (e 1).ofLp 0 = 0 ∧ (e 1).ofLp 1 = 1 := by
        simp [e]
      have tA : fderiv ℝ A z (1, 0) = a' z.2 - a z.2 :=
        fderiv_mean (hA.differentiableAt (by simp))
      have tB : fderiv ℝ B z (1, 0) = b' z.2 - b z.2 :=
        fderiv_mean (hB.differentiableAt (by simp))
      have tC : fderiv ℝ C z (1, 0) = c' z.2 - c z.2 :=
        fderiv_mean (hC.differentiableAt (by simp))
      simp only [m₀₀, m₀₁, m₁₀, m₁₁, b₀, b₁] at r₀ r₁
      simp [k, e₀, tA, tB, tC]
      linear_combination z.2 0 * r₀ + z.2 1 * r₁
  · filter_upwards [hsnd.eventually hq, hsnd.eventually hq'] with z h h' h1 h0
    have k : b₀ z = 0 ∧ b₁ z = 0 := by
      simp only [b₀, b₁, h1, mul_zero, add_zero, and_true, mul_eq_zero]
      refine h0.elim .inr fun h0 => ?_
      rw [h, h', h1] at h0
      by_cases h2 : z.2 0 = 0
      · exact .inr h2
      · refine .inl (sub_eq_zero.2 (mul_right_cancel₀ (pow_ne_zero 2 h2) ?_))
        simpa using h0
    simp [V₀, V₁, k.1, k.2]

end WebFoams
