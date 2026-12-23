/-
Two equations of a submanifold which point to the same side as a third one.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Canon.Lemmas.Manifold.CurveSlope
import Canon.Lemmas.Manifold.EquationFactor

/-!
# Equations which point to the same side

Let two complex functions with simple zeros point to the same side as a third one, with the same
zeros.  Then both give the same orientation across the zeros: no derivative of one of them is a
multiple of the conjugate of that of the other one.

## Main results

* `Manifold.norm_ne_norm`: the factors of an equation and its conjugate in another equation.
* `Manifold.exists_mvfderiv_ne_mul_conj`: the orientations agree.
-/

open scoped Manifold ContDiff Topology ComplexConjugate RealInnerProductSpace
open Set Function Filter

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {f g k : M → ℂ}
  {x : M}

/-- The derivative of a combination of `f` and its conjugate at a zero of `f`. -/
theorem eq_mul_add_mul_conj {α β : M → ℂ} (hα : MDifferentiableAt I 𝓘(ℝ, ℂ) α x)
    (hβ : MDifferentiableAt I 𝓘(ℝ, ℂ) β x) (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x) (h0 : f x = 0)
    (hg : ∀ᶠ y in 𝓝 x, g y = α y * f y + β y * conj (f y)) (u : TangentSpace I x) {c d : ℂ}
    (hc : mfderiv I 𝓘(ℝ, ℂ) f x u = c) (hd : mfderiv I 𝓘(ℝ, ℂ) g x u = d) :
    d = α x * c + β x * conj c := by
  have h1 : HasMFDerivAt I 𝓘(ℝ, ℂ) (fun y => conj (f y)) x _ :=
    Complex.conjCLE.hasFDerivAt.hasMFDerivAt.comp x hf.hasMFDerivAt
  have h2 := ((hα.hasMFDerivAt.mul hf.hasMFDerivAt).add
    (hβ.hasMFDerivAt.mul h1)).congr_of_eventuallyEq hg
  obtain ⟨a, ha⟩ : ∃ a : ℂ, mfderiv I 𝓘(ℝ, ℂ) α x u = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℂ, mfderiv I 𝓘(ℝ, ℂ) β x u = b := ⟨_, rfl⟩
  have h3 : mfderiv I 𝓘(ℝ, ℂ) g x u =
      α x * c + f x * a + (β x * conj c + conj (f x) * b) := by
    rw [h2.mfderiv, ← ha, ← hb, ← hc]
    rfl
  rw [← hd, h3, h0]
  simp

/-- The factors of `f` and its conjugate have different sizes at a zero if the derivative of the sum
is surjective. -/
theorem norm_ne_norm {α β : M → ℂ} (hα : MDifferentiableAt I 𝓘(ℝ, ℂ) α x)
    (hβ : MDifferentiableAt I 𝓘(ℝ, ℂ) β x) (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x) (h0 : f x = 0)
    (hg : ∀ᶠ y in 𝓝 x, g y = α y * f y + β y * conj (f y))
    (hs : Surjective (mfderiv I 𝓘(ℝ, ℂ) g x)) : ‖α x‖ ≠ ‖β x‖ := by
  have h3 := @eq_mul_add_mul_conj _ _ _ _ _ I _ _ _ f g x α β hα hβ hf h0 hg
  obtain ⟨u, hu⟩ := hs (1 : ℂ)
  obtain ⟨v, hv⟩ := hs Complex.I
  obtain ⟨c, hc⟩ : ∃ c : ℂ, mfderiv I 𝓘(ℝ, ℂ) f x u = c := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℂ, mfderiv I 𝓘(ℝ, ℂ) f x v = d := ⟨_, rfl⟩
  have h4 := h3 u hc hu
  have h5 := h3 v hd hv
  have h6 : ((α x * c + β x * conj c) * conj (α x * d + β x * conj d)).im =
      (‖α x‖ ^ 2 - ‖β x‖ ^ 2) * (c * conj d).im := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
    ring
  intro h7
  rw [← h4, ← h5, h7, sub_self, zero_mul] at h6
  simp at h6

/-- If the real linear map with the factors `a` and `b` turns no number to the other side, then `a`
is at least as large as `b`. -/
private theorem norm_le_norm {a b : ℂ} (h : ∀ z : ℂ, 0 ≤ ⟪z, a * z + b * conj z⟫) : ‖b‖ ≤ ‖a‖ := by
  obtain rfl | hb := eq_or_ne b 0
  · simp
  have hb' : (‖b‖ : ℂ) ≠ 0 := by simpa
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z ^ 2 = -b / ‖b‖ := ⟨_, Complex.cpow_nat_inv_pow _ two_ne_zero⟩
  have h1 : ‖z‖ ^ 2 = 1 := by
    rw [← norm_pow, hz]
    simp [hb]
  have h2 : b * conj z ^ 2 = -‖b‖ := by
    rw [← map_pow, hz]
    rw [map_div₀, map_neg, Complex.conj_ofReal, mul_div_assoc', mul_neg, Complex.mul_conj']
    field_simp
  have h3 : (a * z + b * conj z) * conj z = a * (‖z‖ ^ 2 : ℝ) + b * conj z ^ 2 := by
    rw [Complex.ofReal_pow, ← Complex.conj_mul']
    ring
  have h4 := h z
  rw [Complex.inner, h3, h1, h2] at h4
  simp at h4
  exact h4.trans (Complex.re_le_norm a)

variable [I.Boundaryless]

/-- Two functions which point to the same side have derivatives at a common zero which do. -/
private theorem inner_mvfderiv_nonneg (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x) (hf0 : f x = 0)
    (hk : MDifferentiableAt I 𝓘(ℝ, ℂ) k x) (hk0 : k x = 0) (h : ∀ᶠ y in 𝓝 x, 0 ≤ ⟪f y, k y⟫)
    (v : TangentSpace I x) : 0 ≤ ⟪mvfderiv I f x v, mvfderiv I k x v⟫ := by
  obtain ⟨l, hl, h1⟩ := exists_tendsto_slope (F := ℂ) x v
  refine ge_of_tendsto ((h1 f hf).inner (h1 k hk)) ?_
  filter_upwards [hl.eventually h] with t ht
  rw [hf0, hk0, sub_zero, sub_zero, inner_smul_left, inner_smul_right, ← mul_assoc]
  exact mul_nonneg (mul_self_nonneg _) ht

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- **Equations which point to the same side** as a third one give the same orientation. -/
theorem exists_mvfderiv_ne_mul_conj (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f y)
    (hf0 : f x = 0) (hfs : Surjective (mfderiv I 𝓘(ℝ, ℂ) f x))
    (hg : MDifferentiableAt I 𝓘(ℝ, ℂ) g x) (hg0 : g x = 0)
    (hgs : Surjective (mfderiv I 𝓘(ℝ, ℂ) g x))
    (hk : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ k y)
    (hks : Surjective (mfderiv I 𝓘(ℝ, ℂ) k x)) (h0 : ∀ᶠ y in 𝓝 x, f y = 0 → k y = 0)
    (hfk : ∀ᶠ y in 𝓝 x, 0 ≤ ⟪f y, k y⟫) (hgk : ∀ᶠ y in 𝓝 x, 0 ≤ ⟪g y, k y⟫) (c : ℂ) :
    ∃ v, mvfderiv I g x v ≠ c * conj (mvfderiv I f x v) := by
  by_contra! h
  have hfd := hf.self_of_nhds.mdifferentiableAt (n := ∞) (by simp)
  have hkd := hk.self_of_nhds.mdifferentiableAt (n := ∞) (by simp)
  have hk0 := h0.self_of_nhds hf0
  obtain ⟨α, β, h1, h2⟩ := exists_eq_mul_add_mul_conj hk hf hfs h0
  obtain ⟨hα, hβ⟩ := h1.self_of_nhds
  have hα := hα.mdifferentiableAt (n := ∞) (by simp)
  have hβ := hβ.mdifferentiableAt (n := ∞) (by simp)
  have h3 (v : TangentSpace I x) : mvfderiv I k x v =
      α x * mvfderiv I f x v + β x * conj (mvfderiv I f x v) :=
    eq_mul_add_mul_conj hα hβ hfd hf0 h2 v rfl rfl
  have hc : c ≠ 0 := fun hc => by
    obtain ⟨v, hv⟩ : ∃ v, mvfderiv I g x v = 1 := hgs (1 : ℂ)
    simp [h, hc] at hv
  refine norm_ne_norm hα hβ hfd hf0 h2 hks (le_antisymm ?_ (norm_le_norm fun z => ?_))
  · have h4 : ‖conj c * α x‖ ≤ ‖conj c * β x‖ := norm_le_norm fun z => by
      obtain ⟨v, h5⟩ : ∃ v, mvfderiv I f x v = conj z := hfs _
      have h6 := inner_mvfderiv_nonneg hg hg0 hkd hk0 hgk v
      rw [h3, h, h5, Complex.inner] at h6
      rw [Complex.inner]
      convert h6 using 2
      simp
      ring
    rw [norm_mul, norm_mul] at h4
    exact le_of_mul_le_mul_left h4 (by simpa)
  · obtain ⟨v, h4⟩ : ∃ v, mvfderiv I f x v = z := hfs z
    have h5 := inner_mvfderiv_nonneg hfd hf0 hkd hk0 hfk v
    rwa [h3, h4] at h5

end Manifold
