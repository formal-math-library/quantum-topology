import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Canon.Lemmas.RepresentationTheory.CellAction.Weights
import Canon.Lemmas.Soergel.Cartan.Reflection
import Canon.Lemmas.Soergel.Monoidal

/-!
# Complexes of bimodules over the fundamental weights

When the Cartan matrix is invertible the simple roots and the fundamental weights generate the
same polynomial ring, so the left action of the roots on a complex of bimodules makes its carrier
a module over the polynomials in the weights.

* `Soergel.cartanWeights`: the pairings of coroots and roots, as weights for the cell functors.
* `Soergel.Weighted`: the carrier as a module over the polynomials in the fundamental weights.
* `Soergel.Weighted.map`: a bimodule map as a linear map of these modules.
-/

open MvPolynomial CellAction

noncomputable section

namespace Soergel

open BimoduleComplex

variable {k : Type} [Field k] [CharZero k] {n : ℕ} (C : QuantumGroup.CartanDatum (Fin n))

variable (k) in
/-- The pairings of the coroots with the roots. -/
def cartanWeights : Weights k (Fin n) where
  entry a t := (C.cartan a t : k)
  entry_self t := by rw [C.cartan_diag t]; norm_num

variable (k) in
/-- The Cartan matrix over the field. -/
def rootMatrix : Matrix (Fin n) (Fin n) k := Matrix.of fun a t => (C.cartan a t : k)

variable (X Y : BimoduleComplex k n)

/-- The action of the fundamental weight at `a`. -/
def weightOp (a : Fin n) : X.carrier →ₗ[k] X.carrier :=
  ∑ l, (rootMatrix k C)⁻¹ l a • X.xl l

omit [CharZero k] in
theorem weightOp_apply (a : Fin n) (x : X.carrier) :
    weightOp C X a x = ∑ l, (rootMatrix k C)⁻¹ l a • X.xl l x := by
  simp [weightOp]

omit [CharZero k] in
theorem weightOp_comm (a b : Fin n) :
    weightOp C X a ∘ₗ weightOp C X b = weightOp C X b ∘ₗ weightOp C X a := by
  ext x
  simp only [LinearMap.comp_apply, weightOp_apply, map_sum, map_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => by
    rw [X.xl_comm_apply, smul_comm]

/-- The action of the polynomials in the fundamental weights. -/
def weightAct : MvPolynomial (Fin n) k →ₐ[k] Module.End k X.carrier :=
  polyAct (weightOp C X) (weightOp_comm C X)

/-- The carrier of a complex of bimodules as a module over the fundamental weights. -/
@[nolint unusedArguments]
def Weighted (_C : QuantumGroup.CartanDatum (Fin n)) (X : BimoduleComplex k n) : Type :=
  X.carrier

namespace Weighted

instance : AddCommGroup (Weighted C X) := inferInstanceAs (AddCommGroup X.carrier)

instance : Module k (Weighted C X) := inferInstanceAs (Module k X.carrier)

instance : Module (MvPolynomial (Fin n) k) (Weighted C X) :=
  Module.compHom X.carrier (weightAct C X).toRingHom

/-- An element of the carrier in the module over the weights. -/
def of : X.carrier ≃ₗ[k] Weighted C X := LinearEquiv.refl k X.carrier

variable {C X Y}

omit [CharZero k] in
theorem smul_of (r : MvPolynomial (Fin n) k) (x : X.carrier) :
    r • of C X x = of C X (weightAct C X r x) := rfl

omit [CharZero k] in
theorem C_smul (c : k) (m : Weighted C X) : (MvPolynomial.C c : MvPolynomial (Fin n) k) • m =
    c • m := by
  obtain ⟨x, rfl⟩ := (of C X).surjective m
  rw [smul_of, ← algebraMap_eq, AlgHom.commutes, Module.algebraMap_end_apply, map_smul]

omit [CharZero k] in
/-- A map commuting with the roots commutes with the weights. -/
theorem map_weightAct (f : X.carrier →ₗ[k] Y.carrier)
    (hf : ∀ p x, f (X.xl p x) = Y.xl p (f x)) (r : MvPolynomial (Fin n) k) (x : X.carrier) :
    f (weightAct C X r x) = weightAct C Y r (f x) := by
  induction r using MvPolynomial.induction_on generalizing x with
  | C c => simp [← algebraMap_eq, Module.algebraMap_end_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p a hp =>
    rw [weightAct, weightAct, polyAct_mul_X, polyAct_mul_X]
    refine (hp _).trans (congrArg _ ?_)
    simp only [weightOp_apply, map_sum, map_smul, hf]

/-- A map commuting with the roots, as a linear map over the weights. -/
def map (f : X.carrier →ₗ[k] Y.carrier) (hf : ∀ p x, f (X.xl p x) = Y.xl p (f x)) :
    Weighted C X →ₗ[MvPolynomial (Fin n) k] Weighted C Y where
  toFun m := of C Y (f ((of C X).symm m))
  map_add' m m' := by simp
  map_smul' r m := by
    obtain ⟨x, rfl⟩ := (of C X).surjective m
    simp only [RingHom.id_apply, LinearEquiv.symm_apply_apply, smul_of, map_weightAct f hf]

omit [CharZero k] in
theorem map_of (f : X.carrier →ₗ[k] Y.carrier) (hf : ∀ p x, f (X.xl p x) = Y.xl p (f x))
    (x : X.carrier) : map f hf (of C X x) = of C Y (f x) := rfl

/-- The root at `i` acts by the left multiplication with `α_i`. -/
theorem root_smul (hdet : (rootMatrix k C).det ≠ 0) (i : Fin n) (x : X.carrier) :
    (cartanWeights k C).root i • of C X x = of C X (X.xl i x) := by
  rw [smul_of]
  congr 1
  have h : ∀ l, ∑ a, (rootMatrix k C)⁻¹ l a * rootMatrix k C a i = if l = i then 1 else 0 :=
    fun l => by
      rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet),
        Matrix.one_apply]
  simp only [Weights.root, map_sum, map_mul, ← algebraMap_eq, AlgHom.commutes, weightAct,
    polyAct_X, LinearMap.sum_apply, Module.End.mul_apply, Module.algebraMap_end_apply,
    weightOp_apply, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  rw [Finset.sum_eq_single i]
  · have e := h i
    rw [if_pos rfl] at e
    have e' : ∑ a, (cartanWeights k C).entry a i * (rootMatrix k C)⁻¹ i a = 1 :=
      (Finset.sum_congr rfl fun a _ => mul_comm _ _).trans e
    rw [e', one_smul]
  · intro l _ hl
    have e := h l
    rw [if_neg hl] at e
    have e' : ∑ a, (cartanWeights k C).entry a i * (rootMatrix k C)⁻¹ l a = 0 :=
      (Finset.sum_congr rfl fun a _ => mul_comm _ _).trans e
    rw [e', zero_smul]
  · simp

omit [CharZero k] in
/-- A homogeneous polynomial in the weights raises the internal degree by twice its degree. -/
theorem weightAct_mem {r : MvPolynomial (Fin n) k} {d : ℕ} (hr : r.IsHomogeneous d) {a b : ℤ}
    {x : X.carrier} (hx : x ∈ X.piece a b) : weightAct C X r x ∈ X.piece (a + 2 * d) b := by
  have key : ∀ (e : Fin n →₀ ℕ) (c : k) (a : ℤ) (x : X.carrier), x ∈ X.piece a b →
      weightAct C X (monomial e c) x ∈ X.piece (a + 2 * e.degree) b := by
    intro e
    induction e using Finsupp.induction_linear with
    | zero =>
      intro c a x hx
      rw [map_zero, monomial_zero', ← algebraMap_eq, AlgHom.commutes,
        Module.algebraMap_end_apply]
      simpa using Submodule.smul_mem _ c hx
    | add e e' he he' =>
      intro c a x hx
      rw [show monomial (e + e') c = monomial e c * monomial e' (1 : k) by simp, map_mul]
      have := he c _ _ (he' 1 a x hx)
      rw [map_add, Nat.cast_add]
      rwa [show a + 2 * ((e.degree : ℤ) + e'.degree) = a + 2 * e'.degree + 2 * e.degree by ring]
    | single l j =>
      intro c a x hx
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, ← algebraMap_eq, AlgHom.commutes,
        Module.End.mul_apply, Module.algebraMap_end_apply, Finsupp.degree_single]
      refine Submodule.smul_mem _ c ?_
      induction j with
      | zero => simpa using hx
      | succ j ih =>
        rw [pow_succ', Module.End.mul_apply, Nat.cast_succ,
          show a + 2 * ((j : ℤ) + 1) = a + 2 * j + 2 by ring,
          show weightAct C X (MvPolynomial.X l) = weightOp C X l from polyAct_X _ _ l]
        rw [weightOp_apply]
        refine Submodule.sum_mem _ fun l' _ => Submodule.smul_mem _ _ (X.xl_mem _ _ _ _ ?_)
        rwa [show weightAct C X (MvPolynomial.X l) = weightOp C X l from polyAct_X _ _ l] at ih
  rw [r.as_sum, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun e he => ?_
  have hd : e.degree = d := by
    rw [← hr (mem_support_iff.1 he), Finsupp.degree_eq_weight_one]; rfl
  exact hd ▸ key e _ a x hx

end Weighted

end Soergel
