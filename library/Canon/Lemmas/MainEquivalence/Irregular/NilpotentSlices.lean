/-
Locally nilpotent derivations with a slice.
-/
import Canon.Lemmas.MainEquivalence.Coefficients.LineOperators

/-!
# Slices of locally nilpotent derivations

Let a locally nilpotent derivation of an algebra take an element, a slice, to one. Then the algebra
is the ring of polynomials in the slice over the constants of the derivation.

## Main definitions

* `Derivation.constants`: the constants.
* `Derivation.overConstants`: the derivation, over its constants.

## Main results

* `Derivation.exists_isMonomialBasis_constants`: powers of a slice are a basis.
* `Derivation.smooth_constants`: the constants are smooth if the algebra is.
-/

noncomputable section

universe u

open DerivedGeometry

namespace Derivation

variable {k B : Type u} [Field k] [CommRing B] [Algebra k B] (D : Derivation k B B)

/-- The constants of a derivation. -/
def constants : Subalgebra k B where
  carrier := {x | D x = 0}
  mul_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq, D.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  add_mem' {x y} hx hy := by rw [Set.mem_ofPred_eq, map_add, hx, hy, add_zero]
  algebraMap_mem' c := D.map_algebraMap c

/-- A derivation is linear over its constants. -/
def overConstants : Derivation D.constants B B :=
  Derivation.mk'
    { toFun := D
      map_add' := map_add D
      map_smul' := fun c x => by
        have hc : D (c : B) = 0 := c.2
        rw [Algebra.smul_def, D.leibniz]
        refine (congrArg (_ + x • ·) hc).trans ?_
        rw [smul_zero, add_zero]
        rfl } D.leibniz

variable [CharZero k] {D} (hD : ∀ x, ∃ n, D^[n] x = 0) {s : B} (hs : D s = 1)

include hD hs

/-- **Slices**: if a locally nilpotent derivation takes an element to one, the functions are the
polynomials in this element over the constants. -/
theorem bijective_aeval : Function.Bijective (Polynomial.aeval (R := D.constants) s) := by
  have h1 (p : Polynomial D.constants) : D (Polynomial.aeval s p) =
      Polynomial.aeval s (Polynomial.derivative p) := by
    refine (D.overConstants.map_aeval p s).trans ?_
    change _ • D s = _
    rw [hs, smul_eq_mul, mul_one]
  have : IsAddTorsionFree D.constants :=
    let _ : Module ℚ D.constants := Module.compHom _ (algebraMap ℚ k)
    .of_module_rat _
  refine ⟨(injective_iff_map_eq_zero _).2 fun p hp => ?_, fun x => ?_⟩
  · induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
    | _ n ih =>
      by_cases h0 : p.natDegree = 0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.aeval_C] at hp
        have h2 : p.coeff 0 = 0 := Subtype.ext hp
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, h2, Polynomial.C_0]
      · have h2 := ih _ (hn ▸ Polynomial.natDegree_derivative_lt h0) (Polynomial.derivative p)
          (by rw [← h1, hp, map_zero]) rfl
        exact absurd (Polynomial.derivative_eq_zero.1 h2) h0
  · obtain ⟨n, hn⟩ := hD x
    induction n generalizing x with
    | zero => exact ⟨0, by rw [map_zero]; exact hn.symm⟩
    | succ n ih =>
      obtain ⟨q, hq⟩ := ih (D x) hn
      obtain ⟨p, rfl⟩ := (isMonomialBasis_polynomial D.constants).surjective_derivation (k := k)
        (D := Polynomial.derivative') (by simp) q
      have h2 : D (x - Polynomial.aeval s p) = 0 := by
        rw [map_sub, h1, ← hq, sub_eq_zero]
        rfl
      refine ⟨p + Polynomial.C ⟨x - Polynomial.aeval s p, h2⟩, ?_⟩
      rw [map_add, Polynomial.aeval_C]
      exact add_sub_cancel _ _

/-- **Powers of a slice** are a basis over the constants. -/
theorem exists_isMonomialBasis_constants :
    ∃ b : Module.Basis ℕ D.constants B, IsMonomialBasis b ∧ b 1 = s := by
  let e := AlgEquiv.ofBijective (Polynomial.aeval (R := D.constants) s) (bijective_aeval hD hs)
  have h (n : ℕ) : (Polynomial.basisMonomials D.constants).map e.toLinearEquiv n = s ^ n := by
    rw [Module.Basis.map_apply, Polynomial.coe_basisMonomials]
    exact (Polynomial.aeval_monomial _).trans (by rw [map_one, one_mul])
  exact ⟨_, ⟨(h 0).trans (pow_zero s), fun m n => by rw [h, h, h, pow_add]⟩,
    (h 1).trans (pow_one s)⟩

/-- The constants of a locally nilpotent derivation with a slice on a smooth algebra are smooth. -/
theorem smooth_constants [Algebra.Smooth k B] : Algebra.Smooth k D.constants := by
  let e := AlgEquiv.ofBijective (Polynomial.aeval (R := D.constants) s) (bijective_aeval hD hs)
  let f : B →ₐ[k] D.constants :=
    ((Polynomial.aeval (0 : D.constants)).comp e.symm.toAlgHom).restrictScalars k
  have hf (x : D.constants) : f x = x := by
    have h : e.symm (algebraMap D.constants B x) = Polynomial.C x := e.symm.commutes x
    exact (congrArg (Polynomial.aeval (0 : D.constants)) h).trans (Polynomial.aeval_C _ _)
  have : Algebra.FiniteType k D.constants := .of_surjective f fun x => ⟨x, hf x⟩
  exact
    { formallySmooth := .of_split f ((Ideal.Quotient.mkₐ k _).comp D.constants.val)
        (AlgHom.ext hf)
      finitePresentation := Algebra.FinitePresentation.of_finiteType.1 this }

end Derivation
