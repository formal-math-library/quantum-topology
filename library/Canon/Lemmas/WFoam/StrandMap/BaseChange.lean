import Canon.Lemmas.WFoam.StrandMap.Lift
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Arrow diagrams with rational coefficients

Over every field of characteristic zero the algebra of arrow diagrams receives the rational one
by a ring homomorphism that fixes the diagrams, and this homomorphism is injective.

## Main results

* `WFoamB.ArrowAlgebra.exists_ringHom_of_rat`: the homomorphism.
* `WFoamB.ArrowAlgebra.injective_of_map_of`: it is injective.
-/

namespace WFoamB

namespace ArrowAlgebra

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- Change of coefficients: the ring homomorphism from the rational arrow diagrams that sends
the class of a diagram to its class and rational multiples to rational multiples. -/
theorem exists_ringHom_of_rat :
    ∃ χ : ArrowAlgebra ℚ n →+* ArrowAlgebra K n, (∀ D, χ (of ℚ D) = of K D) ∧
      ∀ (q : ℚ) x, χ (q • x) = (q : K) • χ x := by
  let _ : Module ℚ (ArrowAlgebra K n) := Module.compHom _ (Rat.castHom K)
  have hs : ∀ ts : List (ℤ × StrandDiagram n),
      sumTerms (K := ℚ) (of K) ts = sumTerms (K := K) (of K) ts := fun ts => by
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    change ((t.1 : ℚ) : K) • of K t.2 = _
    rw [Rat.cast_intCast]
  have hf : Respects ℚ (of K : StrandDiagram n → ArrowAlgebra K n) :=
    { rename := respects_of.rename
      tc := fun D a b ha hb h => (hs _).trans (respects_of.tc D a b ha hb h)
      fourT := fun D a b ha hb h => (hs _).trans (respects_of.fourT D a b ha hb h)
      ri := fun D a ha => (hs _).trans (respects_of.ri D a ha) }
  have hsmul : ∀ (q : ℚ) x, lift (of K) hf (q • x) = (q : K) • lift (of K) hf x :=
    fun q x => map_smul (lift (of K) hf) q x
  refine ⟨{ toFun := lift (of K) hf
            map_zero' := map_zero _
            map_add' := map_add _
            map_one' := ?_
            map_mul' := fun x y => ?_ }, lift_of _ hf, hsmul⟩
  · change lift (of K) hf (of ℚ 1) = of K 1
    rw [lift_of]
  · induction x using induction_of with
    | h0 => simp only [zero_mul, map_zero]
    | hadd a b ha hb => simp only [add_mul, map_add, ha, hb]
    | hof c D =>
      induction y using induction_of with
      | h0 => simp only [mul_zero, map_zero]
      | hadd a b ha hb => simp only [mul_add, map_add, ha, hb]
      | hof d E =>
        rw [smul_mul_smul_comm, ← of_mul, hsmul, hsmul, hsmul, lift_of, lift_of, lift_of,
          Rat.cast_mul, of_mul, smul_mul_smul_comm]

/-- A change of coefficients that fixes the diagrams is injective. -/
theorem injective_of_map_of {χ : ArrowAlgebra ℚ n →+* ArrowAlgebra K n}
    (hχ : ∀ D, χ (of ℚ D) = of K D) (hs : ∀ (q : ℚ) x, χ (q • x) = (q : K) • χ x) :
    Function.Injective χ := by
  refine (injective_iff_map_eq_zero χ).2 fun x hx => ?_
  refine (Module.forall_dual_apply_eq_zero_iff ℚ x).1 fun g => ?_
  have hsum : ∀ ts : List (ℤ × StrandDiagram n),
      sumTerms (K := K) (fun D => (g (of ℚ D) : K)) ts =
        (g (sumTerms (K := ℚ) (of ℚ) ts) : K) := fun ts => by
    induction ts with
    | nil => simp [sumTerms]
    | cons t ts ih =>
      simp only [sumTerms, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, map_add, map_smul, Rat.cast_add, smul_eq_mul, smul_eq_mul, Rat.cast_mul,
        Rat.cast_intCast]
  have hf : Respects K (fun D : StrandDiagram n => (g (of ℚ D) : K)) :=
    { rename := fun D D' σ h => by rw [respects_of.rename D D' σ h]
      tc := fun D a b ha hb h => by
        rw [hsum, respects_of.tc D a b ha hb h, map_zero, Rat.cast_zero]
      fourT := fun D a b ha hb h => by
        rw [hsum, respects_of.fourT D a b ha hb h, map_zero, Rat.cast_zero]
      ri := fun D a ha => by rw [hsum, respects_of.ri D a ha, map_zero, Rat.cast_zero] }
  have h : ∀ y, lift _ hf (χ y) = (g y : K) := fun y => by
    induction y using induction_of with
    | h0 => simp
    | hadd a b ha hb => simp [ha, hb]
    | hof c D => rw [hs, map_smul, hχ, lift_of, map_smul, smul_eq_mul, smul_eq_mul, Rat.cast_mul]
  have h0 : (g x : K) = 0 := by rw [← h, hx, map_zero]
  exact_mod_cast h0

end ArrowAlgebra

end WFoamB
