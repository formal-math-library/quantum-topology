/-
Two constant almost complex structures on `ℂ³` beside multiplication by `i`.
-/
import Canon.Lemmas.SkeinCount.FlatModel

/-!
# Constant almost complex structures on `ℂ³`

The standard form of `ℂ³` tames other structures than multiplication by `i`, and it does not tame
all that agree with multiplication by `i` on the field `∂/∂x₃`.

## Main definitions

* `SkeinsOnBranes.Flat.skewStructure`: a tame structure which takes `∂/∂x₃` to `∂/∂y₂ + ∂/∂y₃`.
* `SkeinsOnBranes.Flat.mixedStructure`: multiplication by `i` on the last coordinate and by `-i` on
  the others, which is not tame.
-/

noncomputable section

open scoped Manifold ContDiff

namespace SkeinsOnBranes.Flat

/-- A field of endomorphisms which is constant and squares to `-1`. -/
theorem isAlmostComplexStructure_const {A : (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ)}
    (hA : ∀ v, A (A v) = -v) : IsAlmostComplexStructure fun _ : Fin 3 → ℂ => A where
  comp_self _ := ContinuousLinearMap.ext hA
  contMDiff x₀ := (contMDiffAt_endSection_model_iff _ x₀).2 contDiffAt_const

/-- The complex structure that turns the real vector `x` into `i G x` for the matrix `G` with the
rows `(1, 0, 0)`, `(0, 2, 1)` and `(0, 1, 1)`. -/
def skew : (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => ![⟨-(z 0).im, (z 0).re⟩,
        ⟨(z 2).im - (z 1).im, 2 * (z 1).re + (z 2).re⟩,
        ⟨(z 1).im - 2 * (z 2).im, (z 1).re + (z 2).re⟩]
      map_add' := fun v w => by
        funext k
        fin_cases k <;> apply Complex.ext <;> simp <;> ring
      map_smul' := fun r v => by
        funext k
        fin_cases k <;> apply Complex.ext <;> simp <;> ring }

/-- The values of `skew`. -/
theorem skew_apply (z : Fin 3 → ℂ) : skew z = ![⟨-(z 0).im, (z 0).re⟩,
    ⟨(z 2).im - (z 1).im, 2 * (z 1).re + (z 2).re⟩,
    ⟨(z 1).im - 2 * (z 2).im, (z 1).re + (z 2).re⟩] :=
  rfl

/-- The square of `skew` is `-1`. -/
theorem skew_skew (z : Fin 3 → ℂ) : skew (skew z) = -z := by
  rw [skew_apply (skew z), skew_apply z]
  funext k
  fin_cases k <;> apply Complex.ext <;> simp <;> ring

/-- The constant structure `skew`. -/
def skewStructure : ∀ x : Fin 3 → ℂ,
    TangentSpace 𝓘(ℝ, Fin 3 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 3 → ℂ) x :=
  fun _ => skew

/-- The standard form tames `skewStructure`. -/
theorem isTamed_skewStructure : symplectic.IsTamed skewStructure := by
  refine ⟨isAlmostComplexStructure_const skew_skew, fun x v hv => ?_⟩
  obtain ⟨u, rfl⟩ : ∃ u : Fin 3 → ℂ, u = v := ⟨v, rfl⟩
  show 0 < form ![u, skew u]
  have h : form ![u, skew u] = (u 0).re ^ 2 + (u 0).im ^ 2 + (u 1).re ^ 2 +
      ((u 1).re + (u 2).re) ^ 2 + (u 2).im ^ 2 + ((u 1).im - (u 2).im) ^ 2 := by
    rw [form_apply, Fin.sum_univ_three]
    simp [skew_apply]
    ring
  rw [h]
  refine lt_of_le_of_ne (by positivity) fun h0 => hv ?_
  have h1 : (u 0).re = 0 ∧ (u 0).im = 0 ∧ (u 1).re = 0 ∧ (u 1).re + (u 2).re = 0 ∧ (u 2).im = 0 ∧
      (u 1).im - (u 2).im = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine pow_eq_zero_iff two_ne_zero |>.1 ?_ <;>
      nlinarith [sq_nonneg (u 0).re, sq_nonneg (u 0).im, sq_nonneg (u 1).re,
        sq_nonneg ((u 1).re + (u 2).re), sq_nonneg (u 2).im, sq_nonneg ((u 1).im - (u 2).im)]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h1
  rw [h3, zero_add] at h4
  rw [h5, sub_zero] at h6
  funext k
  fin_cases k
  exacts [Complex.ext h1 h2, Complex.ext h3 h6, Complex.ext h4 h5]

/-- Multiplication by `i` on the last coordinate and by `-i` on the others. -/
def mixed : (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ) :=
  ContinuousLinearMap.pi fun k => (if k = 2 then Complex.I else -Complex.I) •
    ContinuousLinearMap.proj k

/-- The values of `mixed`. -/
theorem mixed_apply (z : Fin 3 → ℂ) (k : Fin 3) :
    mixed z k = (if k = 2 then Complex.I else -Complex.I) * z k :=
  rfl

/-- The square of `mixed` is `-1`. -/
theorem mixed_mixed (z : Fin 3 → ℂ) : mixed (mixed z) = -z := by
  funext k
  rw [mixed_apply, mixed_apply, ← mul_assoc]
  split_ifs <;> simp

/-- The constant structure `mixed`. -/
def mixedStructure : ∀ x : Fin 3 → ℂ,
    TangentSpace 𝓘(ℝ, Fin 3 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 3 → ℂ) x :=
  fun _ => mixed

/-- This is an almost complex structure. -/
theorem isAlmostComplexStructure_mixedStructure : IsAlmostComplexStructure mixedStructure :=
  isAlmostComplexStructure_const mixed_mixed

/-- The standard form does not tame it. -/
theorem not_isTamed_mixedStructure : ¬ symplectic.IsTamed mixedStructure := by
  intro h
  have h0 : (Pi.single 0 1 : Fin 3 → ℂ) ≠ 0 := by simp
  have h1 : 0 < form ![Pi.single 0 1, mixed (Pi.single 0 1)] := h (0 : Fin 3 → ℂ) _ h0
  rw [form_apply, Fin.sum_univ_three] at h1
  simp [mixed_apply] at h1
  linarith

/-- On the field `∂/∂x₃` it is multiplication by `i`. -/
theorem mixed_field : mixed (real field) = mulI (real field) := by
  funext k
  rw [mixed_apply, mulI_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases k <;> simp [real_apply, field]

end SkeinsOnBranes.Flat
