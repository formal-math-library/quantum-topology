/-
The cohomological field theory of constant maps to the projective line.
-/
import Canon.Lemmas.GromovWitten.ELSV.Geometry
import Canon.Lemmas.GromovWitten.Hodge.Family
import Canon.Lemmas.GromovWitten.Main
import Canon.Lemmas.Supplements.UnitalCohFT.HodgeTwist
import Mathlib.Algebra.DualNumber

/-!
# Constant maps to the projective line

The Gromov–Witten classes of degree zero of the projective line are a cohomological field theory on
its cohomology, the dual numbers.  It is homogeneous exactly for half the degree and the weight `1`,
the dimension of the line, and it has classes of positive degree: on the curves of genus one the
class of a point gives `-λ_1`.

## Main definitions

* `Supplements.lineConstantMaps`: the theory.

## Main results

* `Supplements.isHomogeneous_lineConstantMaps_iff`: its weights.
* `Supplements.exists_isHomogeneous_integral_one_one`: the example, with the value of an integral.
-/

open AlgebraicTopology ModuliIntersectionData GromovWitten Finset
open FurtherTheory.DeligneMumford (data isDeligneMumford_data)

noncomputable section

namespace Supplements

/-- The integral over the projective line: the coefficient of the class `ε` of a point. -/
def pointCoefficient : DualNumber ℂ →ₗ[ℂ] ℂ where
  toFun a := TrivSqZeroExt.snd a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The formula for the integral over the projective line. -/
@[simp]
theorem pointCoefficient_apply (a : DualNumber ℂ) : pointCoefficient a = TrivSqZeroExt.snd a := rfl

instance : FiniteDimensional ℂ (DualNumber ℂ) :=
  inferInstanceAs (FiniteDimensional ℂ (ℂ × ℂ))

/-- Poincaré duality on the projective line. -/
theorem nondegenerate_pointCoefficient : (algebraPairing pointCoefficient).Nondegenerate := by
  have h (a : DualNumber ℂ) (h₁ : pointCoefficient a = 0)
      (h₂ : pointCoefficient (a * DualNumber.eps) = 0) : a = 0 :=
    TrivSqZeroExt.ext (by simpa using h₂) (by simpa using h₁)
  refine ⟨fun a ha => h a ?_ (ha DualNumber.eps), fun a ha => h a ?_ ?_⟩
  · simpa using ha 1
  · simpa using ha 1
  · simpa [mul_comm] using ha DualNumber.eps

/-- The Euler class of the projective line is twice the class of a point. -/
theorem pointCoefficient_eulerClass (x : DualNumber ℂ) :
    pointCoefficient (((2 : ℂ) • DualNumber.eps) * x) =
      LinearMap.trace ℂ (DualNumber ℂ) (LinearMap.mulLeft ℂ x) := by
  have h1 : LinearMap.mulLeft ℂ x = TrivSqZeroExt.fst x • LinearMap.id +
      TrivSqZeroExt.snd x • LinearMap.mulLeft ℂ DualNumber.eps := by
    refine LinearMap.ext fun y => TrivSqZeroExt.ext ?_ ?_ <;> simp
  have h2 : Module.finrank ℂ (DualNumber ℂ) = 2 :=
    (Module.finrank_prod (R := ℂ) (M := ℂ) (M' := ℂ)).trans (by simp)
  have h3 : LinearMap.trace ℂ (DualNumber ℂ) (LinearMap.mulLeft ℂ DualNumber.eps) = 0 :=
    (LinearMap.isNilpotent_trace_of_isNilpotent
      ⟨2, by rw [LinearMap.pow_mulLeft, sq, DualNumber.eps_mul_eps,
        LinearMap.mulLeft_zero_eq_zero]⟩).eq_zero
  rw [h1, map_add, map_smul, map_smul, LinearMap.trace_id, h2, h3]
  simp [mul_comm]

/-- Half the degree on the cohomology of the projective line, a derivation. -/
def lineDegree : Derivation ℂ (DualNumber ℂ) (DualNumber ℂ) :=
  Derivation.mk' (pointCoefficient.smulRight DualNumber.eps) fun a b => by
    ext <;> simp [mul_comm]

/-- Half the degree kills the unit and fixes the class of a point. -/
theorem lineDegree_apply (x : DualNumber ℂ) :
    lineDegree x = TrivSqZeroExt.snd x • (DualNumber.eps : DualNumber ℂ) := rfl

variable {M : ModuliIntersectionData.{1}} {lam : ∀ g n, ℕ → evenRing (M.space g n)}
  (hM : M.IsDeligneMumford) (H : IsHodgeFamily M lam)

/-- **The theory of constant maps to the projective line**: the Gromov–Witten classes of degree
zero, `Ω_{g,n}(v) = ∑_j (-1)^j (∫ χ^{g-j} v₁ ⋯ v_n) λ_j` with the Euler class `χ`. -/
def lineConstantMaps : UnitalCohFT M (DualNumber ℂ) :=
  hodgeTwist hM H nondegenerate_pointCoefficient pointCoefficient_eulerClass (-1)

/-- The class of genus one with the class of a point is `-λ_1`. -/
theorem omega_lineConstantMaps_one_one :
    (lineConstantMaps hM H).omega 1 1 ![DualNumber.eps] =
      -(lam 1 1 1 : ComplexCohomology (M.space 1 1)) := by
  rw [lineConstantMaps, omega_hodgeTwist _ _ _ _ _ (by norm_num)]
  simp [Finset.Nat.sum_antidiagonal_succ]

/-- **The theory of constant maps to the projective line is homogeneous** exactly for half the
degree and the weight `1`, the dimension, with every vector `r`. -/
theorem isHomogeneous_lineConstantMaps_iff (hlam : M.integral 1 1 (lam 1 1 1) ≠ 0)
    (μ : Module.End ℂ (DualNumber ℂ)) (δ : ℂ) (r : DualNumber ℂ) :
    (lineConstantMaps hM H).IsHomogeneous μ δ r ↔ μ = lineDegree ∧ δ = 1 := by
  refine (isHomogeneous_hodgeTwist_iff hM H _ _ _ hlam μ δ r).trans ⟨fun ⟨hl, ht, hc⟩ => ?_, ?_⟩
  · have h1 : μ 1 = 0 := by
      have h := hl 1 1
      simp only [mul_one, one_mul] at h
      exact left_eq_add.1 h
    have hδ : δ = 1 := by
      have h := congrArg TrivSqZeroExt.fst hc
      simp [h1] at h
      linear_combination h
    subst hδ
    have h2 : μ DualNumber.eps = DualNumber.eps := by
      refine TrivSqZeroExt.ext ?_ (by simpa using ht DualNumber.eps)
      have h := congrArg TrivSqZeroExt.snd (hl DualNumber.eps DualNumber.eps)
      rw [DualNumber.eps_mul_eps, map_zero] at h
      simp at h
      rw [DualNumber.fst_eps]
      linear_combination -(1 / 2 : ℂ) * h
    refine ⟨LinearMap.ext fun x => ?_, rfl⟩
    have hx : x = TrivSqZeroExt.fst x • 1 + TrivSqZeroExt.snd x • DualNumber.eps :=
      TrivSqZeroExt.ext (by simp) (by simp)
    conv_lhs => rw [hx]
    rw [map_add, map_smul, map_smul, h1, h2, smul_zero, zero_add]
    rfl
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun x y => ?_, fun x => ?_, ?_⟩
    · show lineDegree (x * y) = lineDegree x * y + x * lineDegree y
      rw [lineDegree.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm y]
    · simp [lineDegree_apply]
    · simp

/-- The Chern classes of the Hodge bundle exist, with the integral `1/24` of `λ_1` over the curves
of genus one. -/
theorem exists_isHodgeFamily : ∃ (M : ModuliIntersectionData.{1})
    (lam : ∀ g n, ℕ → evenRing (M.space g n)), M.IsDeligneMumford ∧ IsHodgeFamily M lam ∧
      M.integral 1 1 (lam 1 1 1) = 1 / 24 :=
  ⟨data, hodgeClass, isDeligneMumford_data, isHodgeFamily_hodgeClass,
    integral_lambda_one_one isDeligneMumford_data isHodgeFamily_hodgeClass satisfiesElsv_hodgeClass⟩

/-- **A homogeneous theory with a class of positive degree.**  The theory of constant maps to the
projective line is homogeneous exactly for half the degree `μ` and the weight `1`.  The class `x` of
a point has weight `1`, so `Ω_{1,1}(x)` has half-degree `1`, and its integral is `-1/24`. -/
theorem exists_isHomogeneous_integral_one_one :
    ∃ (M : ModuliIntersectionData.{1}) (F : UnitalCohFT M (DualNumber ℂ))
      (μ : Module.End ℂ (DualNumber ℂ)) (x : DualNumber ℂ),
      (∀ μ' δ r, F.IsHomogeneous μ' δ r ↔ μ' = μ ∧ δ = 1) ∧ μ x = x ∧
        M.integral 1 1 (F.omega 1 1 ![x]) = -(1 / 24) := by
  obtain ⟨M, lam, hM, H, h⟩ := exists_isHodgeFamily
  refine ⟨M, lineConstantMaps hM H, lineDegree, DualNumber.eps,
    isHomogeneous_lineConstantMaps_iff hM H (by rw [h]; norm_num), by simp [lineDegree_apply], ?_⟩
  rw [omega_lineConstantMaps_one_one, map_neg, h]

end Supplements
