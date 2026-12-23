/-
Smooth unitary frames of families of positive Hermitian matrices.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Smooth unitary frames

Orthonormalising the standard basis against a smooth family of positive definite Hermitian
matrices, one vector after the other, gives a smooth family of bases.

## Main results

* `HodgeRiemann.exists_contDiff_unitary_frame`: `Aᴴ * M * A = 1` with `A` smooth.
-/

open Matrix Finset
open scoped ContDiff ComplexOrder

noncomputable section

namespace HodgeRiemann

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ} {n : WithTop ℕ∞}

/-- A sesquilinear form with smooth coefficients has smooth values on smooth vectors. -/
theorem contDiff_star_dotProduct_mulVec {M : E → Matrix (Fin d) (Fin d) ℂ}
    (hM : ∀ i j, ContDiff ℝ n fun z => M z i j) {u v : E → Fin d → ℂ}
    (hu : ∀ i, ContDiff ℝ n fun z => u z i) (hv : ∀ i, ContDiff ℝ n fun z => v z i) :
    ContDiff ℝ n fun z => star (u z) ⬝ᵥ M z *ᵥ v z := by
  simp only [dotProduct, mulVec, Pi.star_apply]
  refine ContDiff.sum fun i _ => (Complex.conjCLE.contDiff.comp (hu i)).mul ?_
  exact ContDiff.sum fun j _ => (hM i j).mul (hv j)

/-- Orthonormal vectors for the first `m` coordinates. -/
theorem exists_contDiff_orthonormal {M : E → Matrix (Fin d) (Fin d) ℂ}
    (hM : ∀ i j, ContDiff ℝ n fun z => M z i j) (hpos : ∀ z, (M z).PosDef) :
    ∀ m ≤ d, ∃ q : Fin m → E → Fin d → ℂ, (∀ j i, ContDiff ℝ n fun z => q j z i) ∧
      (∀ j z (i : Fin d), m ≤ (i : ℕ) → q j z i = 0) ∧
      ∀ z j k, star (q j z) ⬝ᵥ M z *ᵥ q k z = if j = k then 1 else 0 := by
  intro m
  induction m with
  | zero => exact fun _ => ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun _ j => j.elim0⟩
  | succ m ih =>
    intro hm
    obtain ⟨q, hq, hq0, hqo⟩ := ih (by omega)
    set e : Fin d → ℂ := Pi.single ⟨m, hm⟩ 1 with he
    set c : Fin m → E → ℂ := fun j z => star (q j z) ⬝ᵥ M z *ᵥ e with hc
    set v : E → Fin d → ℂ := fun z => e - ∑ j, c j z • q j z with hv
    have hcs : ∀ j, ContDiff ℝ n (c j) := fun j =>
      contDiff_star_dotProduct_mulVec hM (hq j) fun _ => contDiff_const
    have hvs : ∀ i, ContDiff ℝ n fun z => v z i := fun i => by
      simp only [hv, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact contDiff_const.sub (ContDiff.sum fun j _ => (hcs j).mul (hq j i))
    have hv1 : ∀ z, v z ⟨m, hm⟩ = 1 := fun z => by
      simp [hv, he, hq0 _ z ⟨m, hm⟩ le_rfl]
    have hne : ∀ z, v z ≠ 0 := fun z h => by simpa [h] using hv1 z
    have hort : ∀ z k, star (q k z) ⬝ᵥ M z *ᵥ v z = 0 := fun z k => by
      simp [hv, hc, mulVec_sub, mulVec_sum, mulVec_smul, dotProduct_sub, dotProduct_sum, hqo]
    have hort' : ∀ z k, star (v z) ⬝ᵥ M z *ᵥ q k z = 0 := fun z k => by
      have h := congrArg star (hort z k)
      rwa [star_dotProduct, star_star, star_mulVec, (hpos z).isHermitian.eq, ← dotProduct_mulVec,
        star_zero] at h
    set r : E → ℝ := fun z => (star (v z) ⬝ᵥ M z *ᵥ v z).re with hr
    have hr0 : ∀ z, 0 < r z := fun z =>
      (Complex.lt_def.1 ((hpos z).dotProduct_mulVec_pos (hne z))).1
    have hrr : ∀ z, star (v z) ⬝ᵥ M z *ᵥ v z = (r z : ℂ) := fun z => by
      have h := (Complex.lt_def.1 ((hpos z).dotProduct_mulVec_pos (hne z))).2
      exact Complex.ext rfl (by simpa using h.symm)
    set s : E → ℂ := fun z => (((Real.sqrt (r z))⁻¹ : ℝ) : ℂ) with hs
    have hss : ContDiff ℝ n s := by
      have hrs : ContDiff ℝ n r :=
        Complex.reCLM.contDiff.comp (contDiff_star_dotProduct_mulVec hM hvs hvs)
      exact Complex.ofRealCLM.contDiff.comp
        ((hrs.sqrt fun z => (hr0 z).ne').inv fun z => (Real.sqrt_pos.2 (hr0 z)).ne')
    have hunit : ∀ z, star (s z) * s z * (r z : ℂ) = 1 := fun z => by
      simp only [hs, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      rw [Complex.ofReal_eq_one, ← mul_inv, Real.mul_self_sqrt (hr0 z).le,
        inv_mul_cancel₀ (hr0 z).ne']
    refine ⟨Fin.snoc q fun z => s z • v z, fun j i => ?_, fun j z i hi => ?_, fun z j k => ?_⟩
    · induction j using Fin.lastCases with
      | last => simpa using hss.mul (hvs i)
      | cast j => simpa using hq j i
    · induction j using Fin.lastCases with
      | last =>
        have hne' : i ≠ ⟨m, hm⟩ := fun h => by subst h; simp at hi
        simp [hv, he, Pi.single_eq_of_ne hne', fun j => hq0 j z i (by omega)]
      | cast j => simpa using hq0 j z i (by omega)
    · induction j using Fin.lastCases with
      | last =>
        induction k using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last, star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct,
            hrr, smul_eq_mul, if_pos]
          rw [← hunit z]
          ring
        | cast k =>
          simp [smul_dotProduct, hort', (Fin.castSucc_lt_last k).ne']
      | cast j =>
        induction k using Fin.lastCases with
        | last => simp [mulVec_smul, hort, (Fin.castSucc_lt_last j).ne]
        | cast k => simp [hqo, Fin.castSucc_inj]

/-- A smooth family of positive definite Hermitian matrices has a smooth unitary frame. -/
theorem exists_contDiff_unitary_frame {M : E → Matrix (Fin d) (Fin d) ℂ}
    (hM : ∀ i j, ContDiff ℝ n fun z => M z i j) (hpos : ∀ z, (M z).PosDef) :
    ∃ A : E → Matrix (Fin d) (Fin d) ℂ, (∀ i j, ContDiff ℝ n fun z => A z i j) ∧
      ∀ z, (A z)ᴴ * M z * A z = 1 := by
  obtain ⟨q, hq, -, hqo⟩ := exists_contDiff_orthonormal hM hpos d le_rfl
  refine ⟨fun z => Matrix.of fun i j => q j z i, fun i j => hq j i, fun z => ?_⟩
  ext j k
  rw [one_apply, ← hqo z j k]
  simp only [mul_apply, dotProduct, mulVec, conjTranspose_apply, of_apply, Pi.star_apply,
    mul_sum, sum_mul, mul_assoc]
  exact sum_comm

end HodgeRiemann
