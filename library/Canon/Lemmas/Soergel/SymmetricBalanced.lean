import Canon.Lemmas.Soergel.Bridge
import Canon.Lemmas.Soergel.PolynomialAction
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Symmetric polynomials act alike on both sides of a Rouquier complex

Every term of a Rouquier complex is a module over `R ⊗_{R^S} R`: a symmetric polynomial acts on
it in the same way from the left and from the right. The property holds for `R` and for
`B_i = R ⊗_{R^s} R` and passes to grading shifts, cones and tensor products over `R`.

## Main results

* `Soergel.lact_eq_ract_rouquierHM`: a symmetric polynomial acts on the Rouquier complex of a
  braid word in the same way from both sides.
-/

open TensorProduct

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- On a tensor product over the polynomial ring a polynomial acts from the left through the
first factor. -/
theorem lact_tensor_tmul (M N : BimoduleComplex k n) (f : MvPolynomial (Fin n) k) (m : M.carrier)
    (x : N.carrier) : lact (M.tensor N) f (tmul M N m x) = tmul M N (lact M f m) x := by
  induction f using MvPolynomial.induction_on generalizing m with
  | C a => rw [lact_C, lact_C, smul_tmul]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, add_tmul]
  | mul_X p j hp => rw [lact_mul_X, tensor_xl_tmul, hp, lact_mul_X]

/-- On a tensor product over the polynomial ring a polynomial acts from the right through the
second factor. -/
theorem ract_tensor_tmul (M N : BimoduleComplex k n) (f : MvPolynomial (Fin n) k) (m : M.carrier)
    (x : N.carrier) : ract (M.tensor N) f (tmul M N m x) = tmul M N m (ract N f x) := by
  induction f using MvPolynomial.induction_on generalizing x with
  | C a => rw [ract_C, ract_C, tmul_smul]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, tmul_add]
  | mul_X p j hp => rw [ract_mul_X, tensor_xr_tmul, hp, ract_mul_X]

/-- A polynomial that acts alike on both sides of two factors acts alike on both sides of their
tensor product. -/
theorem lact_eq_ract_tensor (M N : BimoduleComplex k n) (f : MvPolynomial (Fin n) k)
    (hM : lact M f = ract M f) (hN : lact N f = ract N f) :
    lact (M.tensor N) f = ract (M.tensor N) f :=
  tensor_ext M N fun m x => by
    rw [lact_tensor_tmul, ract_tensor_tmul, hM, ract_tmul, hN]

/-- A polynomial that acts alike on both sides of the two terms of a cone acts alike on both
sides of the cone. -/
theorem lact_eq_ract_cone (A B : BimoduleComplex k n) (g : A.carrier →ₗ[k] B.carrier)
    (hg : A.IsHom B 1 g) (hd : B.d ∘ₗ g + g ∘ₗ A.d = 0) (f : MvPolynomial (Fin n) k)
    (hA : lact A f = ract A f) (hB : lact B f = ract B f) :
    lact (cone A B g hg hd) f = ract (cone A B g hg hd) f := by
  refine LinearMap.ext fun m => cone_ext A B g hg hd ?_ ?_
  · rw [comp_lact (cone A B g hg hd) A (coneFst A B g hg hd)
      (isBimodHom_coneFst A B g hg hd).xl, hA,
      comp_ract (cone A B g hg hd) A (coneFst A B g hg hd) (isBimodHom_coneFst A B g hg hd).xr]
  · rw [comp_lact (cone A B g hg hd) B (coneSnd A B g hg hd)
      (isBimodHom_coneSnd A B g hg hd).xl, hB,
      comp_ract (cone A B g hg hd) B (coneSnd A B g hg hd) (isBimodHom_coneSnd A B g hg hd).xr]

end BimoduleComplex

open BimoduleComplex

variable (k : Type) [CommRing k] (n : ℕ)

/-- The left action of a polynomial on `B_i` is the multiplication by `g ⊗ 1`. -/
theorem lact_soergel (i : Fin (n - 1)) (g : MvPolynomial (Fin n) k)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    lact (soergel k n i) g (ofTensor i t) = ofTensor i ((g ⊗ₜ[invariants k n i] 1) * t) := by
  induction g using MvPolynomial.induction_on generalizing t with
  | C a =>
    rw [lact_C, ← mul_one (MvPolynomial.C a), ← MvPolynomial.smul_eq_C_mul,
      ← TensorProduct.smul_tmul', smul_mul_assoc, ← Algebra.TensorProduct.one_def, one_mul,
      map_smul]
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, hp, hq, TensorProduct.add_tmul, add_mul, map_add]
  | mul_X p j hp =>
    rw [lact_mul_X, soergel_xl_ofTensor, hp, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one]

/-- A symmetric polynomial lies in the invariants of every simple transposition. -/
theorem mem_invariants_of_isSymmetric (i : Fin (n - 1)) {f : MvPolynomial (Fin n) k}
    (hf : f.IsSymmetric) : f ∈ invariants k n i := by
  rw [mem_invariants, swapVar]
  exact hf _

/-- A symmetric polynomial acts on `B_i` in the same way from both sides. -/
theorem lact_eq_ract_soergel (i : Fin (n - 1)) {f : MvPolynomial (Fin n) k}
    (hf : f.IsSymmetric) : lact (soergel k n i) f = ract (soergel k n i) f := by
  refine LinearMap.ext fun t => ?_
  obtain ⟨t, rfl⟩ := (ofTensor i).surjective t
  rw [lact_soergel, ract_soergel,
    tmul_one_eq_one_tmul k n i f (mem_invariants_of_isSymmetric k n i hf)]

/-- A polynomial acts on the polynomial ring in the same way from both sides. -/
theorem lact_eq_ract_regular (f : MvPolynomial (Fin n) k) :
    lact (regular k n) f = ract (regular k n) f :=
  LinearMap.ext fun m => by
    induction f using MvPolynomial.induction_on generalizing m with
    | C a => rw [lact_C, ract_C]
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
    | mul_X p j hp =>
      have hj : (regular k n).xl j m = (regular k n).xr j m := rfl
      rw [lact_mul_X, ract_mul_X, hp, hj]

/-- A grading shift does not change the actions of the polynomials. -/
theorem lact_eq_ract_shift (M : BimoduleComplex k n) (a b : ℤ) (f : MvPolynomial (Fin n) k)
    (h : lact M f = ract M f) : lact (M.shift a b) f = ract (M.shift a b) f :=
  h

/-- A symmetric polynomial acts on the complex of a positive crossing in the same way from both
sides. -/
theorem lact_eq_ract_positiveHM (i : Fin (n - 1)) {f : MvPolynomial (Fin n) k}
    (hf : f.IsSymmetric) : lact (positiveHM k n i) f = ract (positiveHM k n i) f := by
  unfold positiveHM
  exact lact_eq_ract_cone _ _ _ _ _ f
    (lact_eq_ract_shift k n _ 1 (-1) f (lact_eq_ract_soergel k n i hf))
    (lact_eq_ract_regular k n f)

/-- A symmetric polynomial acts on the complex of a negative crossing in the same way from both
sides. -/
theorem lact_eq_ract_negativeHM (i : Fin (n - 1)) {f : MvPolynomial (Fin n) k}
    (hf : f.IsSymmetric) : lact (negativeHM k n i) f = ract (negativeHM k n i) f := by
  unfold negativeHM
  exact lact_eq_ract_cone _ _ _ _ _ f (lact_eq_ract_regular k n f)
    (lact_eq_ract_shift k n _ (-1) 1 f (lact_eq_ract_soergel k n i hf))

/-- A symmetric polynomial acts on the Rouquier complex of a braid word in the same way from
both sides: every term of the complex is a module over `R ⊗_{R^S} R`. -/
theorem lact_eq_ract_rouquierHM (w : List (Fin (n - 1) × Bool)) {f : MvPolynomial (Fin n) k}
    (hf : f.IsSymmetric) : lact (rouquierHM k n w) f = ract (rouquierHM k n w) f := by
  induction w with
  | nil =>
    have h : rouquierHM k n [] = regular k n := rfl
    rw [h]
    exact lact_eq_ract_regular k n f
  | cons x w ih =>
    obtain ⟨i, e⟩ := x
    cases e
    · have h : rouquierHM k n ((i, false) :: w) =
          (negativeHM k n i).tensor (rouquierHM k n w) := rfl
      rw [h]
      exact lact_eq_ract_tensor _ _ f (lact_eq_ract_negativeHM k n i hf) ih
    · have h : rouquierHM k n ((i, true) :: w) =
          (positiveHM k n i).tensor (rouquierHM k n w) := rfl
      rw [h]
      exact lact_eq_ract_tensor _ _ f (lact_eq_ract_positiveHM k n i hf) ih

end Soergel
