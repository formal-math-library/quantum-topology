/-
The size of the static equations without derivatives near a line of zeros.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.SectionBounds
import Canon.Lemmas.SeibergWitten.ZeroLine.StaticSymbol

/-!
# The size of the static equations without derivatives

The part of the linearised static equations without derivatives consists of products with the
solutions on the planes, so it is bounded by the size of the perturbation.

## Main result

* `SeibergWitten.ZeroLine.exists_norm_staticMass_le`: the bound.
-/

open Complex SeibergWitten.PlaneVortex SeibergWitten.VortexLine StableMappingClass.Moduli
open scoped ComplexConjugate

noncomputable section

namespace SeibergWitten.ZeroLine

variable {κ : ℝ}

private theorem norm_apply_le (a : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)))
    (i : Fin 2) : ‖a.fst i‖ ≤ ‖a‖ ∧ ‖a.snd i‖ ≤ ‖a‖ :=
  ⟨(PiLp.norm_apply_le a.fst i).trans (WithLp.norm_fst_le _ a),
    (PiLp.norm_apply_le a.snd i).trans (WithLp.norm_snd_le _ a)⟩

private theorem norm_le_of_apply {C : ℝ}
    {a : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))} (hC : 0 ≤ C)
    (h : ∀ i, ‖a.fst i‖ ≤ C ∧ ‖a.snd i‖ ≤ C) : ‖a‖ ≤ 2 * C := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  have h1 (i : Fin 2) := pow_le_pow_left₀ (norm_nonneg _) (h i).1 2
  have h2 (i : Fin 2) := pow_le_pow_left₀ (norm_nonneg _) (h i).2 2
  linarith [h1 0, h1 1, h2 0, h2 1]

private theorem norm_staticMass_apply_le {m : ℂ} {g : ℂ → ℝ} {z : ℂ} {M : ℝ}
    (hα : ‖profileSection g z‖ ≤ M) (hβ : ‖betaSection m g z‖ ≤ M)
    (hq : ‖realConnection g z‖ ≤ 2 * M)
    (a : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))) (i : Fin 2) :
    ‖(staticMass κ m g z a).fst i‖ ≤ (2 * √(2 * κ) + 2) * M * ‖a‖ ∧
      ‖(staticMass κ m g z a).snd i‖ ≤ (2 * √(2 * κ) + 2) * M * ‖a‖ := by
  have hM := (norm_nonneg _).trans hα
  set s := √(2 * κ) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have h1 (w y : ℂ) (hw : ‖w‖ ≤ M) (hy : ‖y‖ ≤ ‖a‖) : ‖I * s * w * y‖ ≤ s * M * ‖a‖ := by
    rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg hs0]
    gcongr
  have h2 (q y : ℂ) (hq : ‖q‖ ≤ 2 * M) (hy : ‖y‖ ≤ ‖a‖) : ‖I * q * y‖ ≤ 2 * M * ‖a‖ := by
    rw [norm_mul, norm_mul, norm_I, one_mul]
    gcongr
  have hα' : ‖conj (profileSection g z)‖ ≤ M := by rwa [norm_conj]
  have hq' : ‖conj (realConnection g z)‖ ≤ 2 * M := by rwa [norm_conj]
  have ha (i : Fin 2) := norm_apply_le a i
  have ha' (i : Fin 2) : ‖conj (a.fst i)‖ ≤ ‖a‖ ∧ ‖conj (a.snd i)‖ ≤ ‖a‖ := by
    rw [norm_conj, norm_conj]
    exact ha i
  have hM' : 0 ≤ 2 * M * ‖a‖ := by positivity
  fin_cases i
  · constructor
    · have h3 : (staticMass κ m g z a).fst 0 = I * s * conj (profileSection g z) * a.snd 1 +
          I * s * betaSection m g z * conj (a.fst 1) := by
        simp [staticMass, hessian, hessianFirst, adjointLinearised, bracketFirst, wirtingerBar, hs]
        ring
      refine (congrArg norm h3).trans_le ((norm_add_le_of_le (h1 _ _ hα' (ha 1).2)
        (h1 _ _ hβ (ha' 1).1)).trans ?_)
      linarith
    · have h3 : (staticMass κ m g z a).snd 0 = I * s * conj (profileSection g z) * a.fst 1 -
          I * s * betaSection m g z * conj (a.snd 1) := by
        simp [staticMass, hessian, hessianSecond, linearised, wirtinger, hs]
        ring
      refine (congrArg norm h3).trans_le ((norm_sub_le_of_le (h1 _ _ hα' (ha 1).1)
        (h1 _ _ hβ (ha' 1).2)).trans ?_)
      linarith
  · constructor
    · have h3 : (staticMass κ m g z a).fst 1 = I * conj (realConnection g z) * a.snd 1 -
          I * s * profileSection g z * a.snd 0 + I * s * betaSection m g z * conj (a.fst 0) := by
        simp [staticMass, hessian, hessianFirst, adjointLinearised, bracketFirst, del, wirtinger,
          hs]
        ring
      refine (congrArg norm h3).trans_le ((norm_add_le_of_le (norm_sub_le_of_le
        (h2 _ _ hq' (ha 1).2) (h1 _ _ hα (ha 0).2)) (h1 _ _ hβ (ha' 0).1)).trans ?_)
      linarith
    · have h3 : (staticMass κ m g z a).snd 1 = -(I * realConnection g z * a.fst 1) -
          I * s * profileSection g z * a.fst 0 - I * s * betaSection m g z * conj (a.snd 0) := by
        simp [staticMass, hessian, hessianSecond, linearised, dbar, wirtingerBar, hs]
        ring
      refine (congrArg norm h3).trans_le ((norm_sub_le_of_le (norm_sub_le_of_le
        ((norm_neg _).trans_le (h2 _ _ hq (ha 1).1)) (h1 _ _ hα (ha 0).1))
          (h1 _ _ hβ (ha' 0).2)).trans ?_)
      linarith

/-- The part of the linearised equations without derivatives is bounded by the size of the
perturbation. -/
theorem exists_norm_staticMass_le (hκ : 0 < κ) : ∃ C : ℝ, 0 < C ∧ ∀ {c : ℝ} {m : ℂ} {g : ℂ → ℝ},
    m ≠ 0 → IsPotential κ c m g →
      ∀ z a, ‖staticMass κ m g z a‖ ≤ C * √(fieldSize c m z) * ‖a‖ := by
  obtain ⟨C, hC, h⟩ := exists_norm_sections_sq_le hκ
  refine ⟨2 * ((2 * √(2 * κ) + 2) * √C), by positivity, fun {c m g} hm hg z a => ?_⟩
  have h1 {x : ℝ} (hx : x ^ 2 ≤ C * fieldSize c m z) : x ≤ √C * √(fieldSize c m z) := by
    rw [← Real.sqrt_mul hC.le]
    exact Real.le_sqrt_of_sq_le hx
  obtain ⟨hα, hβ, hd⟩ := h hm hg z
  replace hα := h1 hα
  replace hβ := h1 hβ
  have hq : ‖realConnection g z‖ ≤ 2 * (√C * √(fieldSize c m z)) := by
    have h2 : HasFDerivAt (fun w => (g w : ℂ)) (ofRealCLM.comp (fderiv ℝ g z)) z :=
      ofRealCLM.hasFDerivAt.comp z (hg.contDiff.differentiable (by simp) z).hasFDerivAt
    have h3 (v : ℂ) (hv : ‖v‖ = 1) : ‖fderiv ℝ (fun w => (g w : ℂ)) z v‖ ≤
        √C * √(fieldSize c m z) := by
      rw [h2.fderiv]
      refine le_trans ?_ (h1 hd)
      simpa [hv] using (fderiv ℝ g z).le_opNorm v
    have h4 : realConnection g z = -(I * (fderiv ℝ (fun w => (g w : ℂ)) z 1 +
        I * fderiv ℝ (fun w => (g w : ℂ)) z I)) := by
      rw [realConnection, wirtingerBar]
      ring
    rw [h4, norm_neg, norm_mul, norm_I, one_mul]
    refine (norm_add_le_of_le (h3 1 norm_one) ?_).trans_eq (two_mul _).symm
    rw [norm_mul, norm_I, one_mul]
    exact h3 I norm_I
  set M := √C * √(fieldSize c m z) with hM
  have hM0 : 0 ≤ M := by positivity
  refine (norm_le_of_apply (by positivity) (norm_staticMass_apply_le hα hβ hq a)).trans_eq ?_
  rw [hM]
  ring

end SeibergWitten.ZeroLine
