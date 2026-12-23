/-
Modules of the Yangian of type A₁ × A₁ on which one of the two factors acts.
-/
import Canon.Lemmas.Analysis.RationalSeriesGeometric
import Canon.Lemmas.QuantumGroup.UhComp.PairMatrices
import Canon.Lemmas.QuantumGroup.Yangian.EvalSlTwo
import Canon.Lemmas.QuantumGroup.Yangian.TrivialModule

/-!
# The Yangian of type `A₁ × A₁`

Two commuting actions of the Yangian of `𝔰𝔩₂` make one of the Yangian of type `A₁ × A₁`. On the
modules `Factor i` the node `i` acts as on the evaluation module at `0`, the other node by zero.
-/

noncomputable section

namespace QuantumGroup.Yangian

variable {h : ℂ} {A : Type*} [Ring A] [Algebra ℂ A]
  (f : Fin 2 → Yangian CartanDatum.slTwo h →ₐ[ℂ] A)

/-- The generators of the node `i` act by the `i`th of two actions of the Yangian of `𝔰𝔩₂`. -/
def pairVal : Gen (Fin 2) → A
  | .x s i r => f i (x CartanDatum.slTwo h s 0 r)
  | .xi i r => f i (xi CartanDatum.slTwo h 0 r)

variable {f}

/-- If the two actions commute, this respects the relations of type `A₁ × A₁`. -/
theorem pairVal_rel (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b))
    ⦃p q : FreeAlgebra ℂ (Gen (Fin 2))⦄ (hpq : Rel CartanDatum.typeA1A1 h p q) :
    FreeAlgebra.lift ℂ (pairVal f) p = FreeAlgebra.lift ℂ (pairVal f) q := by
  have hself : ∀ i, CartanDatum.typeA1A1.pairing i i = CartanDatum.slTwo.pairing 0 0 := by decide
  have hne : ∀ i j, i ≠ j → CartanDatum.typeA1A1.pairing i j = 0 := by decide
  have key : ∀ (i : Fin 2) {a b : FreeAlgebra ℂ (Gen (Fin 1))}, Rel CartanDatum.slTwo h a b →
      f i (RingQuot.mkAlgHom ℂ _ a) = f i (RingQuot.mkAlgHom ℂ _ b) :=
    fun i a b hab => congrArg (f i) (RingQuot.mkAlgHom_rel ℂ hab)
  cases hpq with
  | serre e i j hij rs s =>
    generalize hn : CartanDatum.typeA1A1.serreExp i j = n at rs
    obtain rfl : n = 1 := hn.symm.trans (CartanDatum.typeA1A1_serreExp_of_ne hij)
    simpa [free, Ring.lie_def, pairVal, sub_eq_zero] using (hf i j hij _ _).eq
  | xPlus_xMinus_of_ne i j hij r s =>
    simpa [free, Ring.lie_def, pairVal, sub_eq_zero] using (hf i j hij _ _).eq
  | xi_xi i j r s =>
    rcases eq_or_ne i j with rfl | hij
    · simpa [free, Ring.lie_def, pairVal, x, xi] using key i (.xi_xi 0 0 r s)
    · simpa [free, Ring.lie_def, pairVal, sub_eq_zero] using (hf i j hij _ _).eq
  | xPlus_xMinus i r s =>
    simpa [free, Ring.lie_def, pairVal, x, xi] using key i (.xPlus_xMinus 0 r s)
  | xi_zero_x e i j s =>
    rcases eq_or_ne i j with rfl | hij
    · simpa [free, Ring.lie_def, pairVal, x, xi, hself] using key i (.xi_zero_x e 0 0 s)
    · simpa [free, Ring.lie_def, pairVal, sub_eq_zero, hne i j hij] using (hf i j hij _ _).eq
  | xi_x e i j r s =>
    rcases eq_or_ne i j with rfl | hij
    · simpa [free, Ring.lie_def, pairVal, x, xi, hself] using key i (.xi_x e 0 0 r s)
    · simp [free, Ring.lie_def, pairVal, hne i j hij, (hf i j hij _ _).eq]
  | x_x e i j r s =>
    rcases eq_or_ne i j with rfl | hij
    · simpa [free, Ring.lie_def, pairVal, x, xi, hself] using key i (.x_x e 0 0 r s)
    · simp [free, Ring.lie_def, pairVal, hne i j hij, (hf i j hij _ _).eq]

/-- The action of the Yangian of type `A₁ × A₁` by two commuting actions of that of `𝔰𝔩₂`. -/
def pairHom (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b)) :
    Yangian CartanDatum.typeA1A1 h →ₐ[ℂ] A :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ (pairVal f), pairVal_rel hf⟩

theorem pairHom_x (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b)) (s : Bool) (i : Fin 2)
    (r : ℕ) : pairHom hf (x CartanDatum.typeA1A1 h s i r) = f i (x CartanDatum.slTwo h s 0 r) := by
  simp [pairHom, x, pairVal]

theorem pairHom_xi (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b)) (i : Fin 2) (r : ℕ) :
    pairHom hf (xi CartanDatum.typeA1A1 h i r) = f i (xi CartanDatum.slTwo h 0 r) := by
  simp [pairHom, xi, pairVal]

open YangianEvalSlTwo YangianTrivial

/-- The evaluation module at `0` of the `i`th factor, on which the other factor acts by zero. -/
def factorHom (i : Fin 2) :
    Yangian CartanDatum.typeA1A1 Complex.I →ₐ[ℂ] Module.End ℂ (Eval Complex.I 0) :=
  pairHom (f := fun j => if j = i then evalHom Complex.I 0 else zeroAction _) fun j k hjk a b => by
    have hz : ∀ a c, Commute (zeroAction (Eval Complex.I 0) a) c := fun a c =>
      Algebra.commute_algebraMap_left (R := ℂ) _ c
    by_cases hj : j = i
    · rw [if_neg (fun hk : k = i => hjk (hj.trans hk.symm))]
      exact (hz _ _).symm
    · rw [if_neg hj]
      exact hz _ _

/-- The module of `factorHom`. -/
abbrev Factor (i : Fin 2) : Type :=
  RepModule (factorHom i)

/-- The currents `x^±` of the node `i` alone are those of the evaluation module. -/
theorem factorHom_x (i j : Fin 2) (s : Bool) (r : ℕ) :
    factorHom i (x CartanDatum.typeA1A1 Complex.I s j r) =
      (0 : ℂ) ^ r • if j = i then unitOp Complex.I 0 s else 0 := by
  rw [factorHom, pairHom_x]
  by_cases h : j = i
  · rw [if_pos h, if_pos h]
    exact LinearMap.ext fun v => LinearMap.congr_fun (xOp_eval (h := Complex.I) (a := 0) s r) v
  · rw [if_neg h, if_neg h, (zeroAction_gen _ _ _).2, smul_zero]

/-- The currents `ξ` of the node `i` alone are those of the evaluation module. -/
theorem factorHom_xi (i j : Fin 2) (r : ℕ) :
    factorHom i (xi CartanDatum.typeA1A1 Complex.I j r) =
      (0 : ℂ) ^ r • if j = i then evalEnd Complex.I 0 !![1, 0; 0, -1] else 0 := by
  rw [factorHom, pairHom_xi]
  by_cases h : j = i
  · rw [if_pos h, if_pos h]
    exact LinearMap.ext fun v => LinearMap.congr_fun (xiOp_eval (h := Complex.I) (a := 0) r) v
  · rw [if_neg h, if_neg h, (zeroAction_gen _ _ _).1, smul_zero]

/-- The operator of the currents `x^±` of the node `i`. -/
def unitFactor (i : Fin 2) (s : Bool) : Module.End ℂ (Factor i) :=
  unitOp Complex.I 0 s

/-- The currents `x^±` of the node `i` have the coefficients of a series with the pole `0`. -/
theorem xOp_factor_self (i : Fin 2) (s : Bool) :
    xOp CartanDatum.typeA1A1 Complex.I (Factor i) s i = fun r => (0 : ℂ) ^ r • unitFactor i s :=
  funext fun r => (factorHom_x i i s r).trans (by rw [if_pos rfl]; rfl)

theorem poles_xOp_factor_self (i : Fin 2) (s : Bool) :
    RationalSeries.poles (xOp CartanDatum.typeA1A1 Complex.I (Factor i) s i) = {0} := by
  rw [xOp_factor_self]
  refine RationalSeries.poles_pow_smul 0 ?_
  cases s
  exacts [evalEnd_ne_zero 1 0 (by simp), evalEnd_ne_zero 0 1 (by simp)]

end QuantumGroup.Yangian

end
