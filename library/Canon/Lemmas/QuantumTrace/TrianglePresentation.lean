/-
Lê's presented algebra of the ideal triangle and the triangle trace on it.
-/
import Canon.Lemmas.QuantumTrace.TriangleValues
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot

/-!
# The triangle trace on the presented algebra of the ideal triangle

Lê presents the stated skein algebra of the ideal triangle by twelve generators, the corner arcs
`α_k(ε, ε')` going from the side `k + 1`, with state `ε`, to the side `k`, with state `ε'`, and
five families of quadratic relations (*Triangular decomposition of skein algebras*,
Theorem 4.6, relations (41)–(45) and their images under the rotations).  This file has the
presented algebra itself, for `r` in the role of `q^(1/2)`, and the algebra map from its opposite
to the balanced Chekhov–Fock algebra of a triangle with three different sides that sends every
generator to its corner value (Lê, Proposition 5.1).  The map is defined on the opposite
algebra because the quantum trace reverses the order of stacking.

## Main definitions

* `Skein.TriangleGen`, `Skein.TriangleAlgebra.Rel R r`, `Skein.TriangleAlgebra R r`,
  `Skein.TriangleAlgebra.gen R r g`: the generators, the relations, the presented algebra and
  its generators.
* `Skein.TriangleAlgebra.wordProd R r u`: the product of the generators along a word.
* `Skein.TriangleAlgebra.cornerHom w side f hf`: the triangle trace on the presented algebra.

## Main results

* `Skein.TriangleAlgebra.cornerHom_op_gen`: the triangle trace sends a generator to its corner
  value.
* `Skein.TriangleAlgebra.existsUnique_algHom_cornerValue`: it is the only algebra map that
  does.
* `Skein.TriangleAlgebra.algHom_ext`: algebra maps on the presented algebra are determined by
  their values on the generators.
* `Skein.TriangleAlgebra.span_wordProd`: the monomials span the presented algebra.
-/

open MulOpposite

noncomputable section

namespace Skein

/-- The twelve generators of Lê's presentation of the stated skein algebra of the ideal
triangle: `(k, ε, ε')` stands for the corner arc `α_k(ε, ε')` from the side `k + 1`, with state
`ε`, to the side `k`, with state `ε'`. -/
abbrev TriangleGen : Type :=
  Fin 3 × ℤˣ × ℤˣ

namespace TriangleAlgebra

variable (R : Type*) [CommRing R]

/-- Lê's constants `C^ε_ε'` in terms of `r = q^(1/2)`: `0` if `ε = ε'`, `r⁻¹` if
`(ε, ε') = (+, -)` and `-r⁻⁵` if `(ε, ε') = (-, +)`. -/
def cup (r : Rˣ) (ε ε' : ℤˣ) : R :=
  if ε = ε' then 0 else if ε = 1 then ((r⁻¹ : Rˣ) : R) else -((r⁻¹ ^ 5 : Rˣ) : R)

/-- The defining relations of Lê's presentation of the stated skein algebra of the ideal
triangle, relations (41)–(45) of Theorem 4.6 of *Triangular decomposition of skein algebras*
with their images under the rotations, for `r = q^(1/2)`.  The products are those of the source:
the first factor is the upper one.  In (41) the constant carries the two states on the side
that the two arcs share. -/
inductive Rel (r : Rˣ) : FreeAlgebra R TriangleGen → FreeAlgebra R TriangleGen → Prop
  | exchange (k : Fin 3) (μ ε μ' ε' : ℤˣ) :
      Rel r (FreeAlgebra.ι R (k + 1, μ, ε) * FreeAlgebra.ι R (k, μ', ε'))
        (((r ^ 2 : Rˣ) : R) • (FreeAlgebra.ι R (k, ε, ε') * FreeAlgebra.ι R (k + 1, μ, μ')) -
          (((r ^ 4 : Rˣ) : R) * cup R r ε μ') • FreeAlgebra.ι R (k + 2, ε', μ))
  | first (k : Fin 3) (ε ε' : ℤˣ) :
      Rel r (FreeAlgebra.ι R (k, -1, ε) * FreeAlgebra.ι R (k, 1, ε'))
        (((r ^ 4 : Rˣ) : R) • (FreeAlgebra.ι R (k, 1, ε) * FreeAlgebra.ι R (k, -1, ε')) -
          algebraMap R _ (((r ^ 5 : Rˣ) : R) * cup R r ε ε'))
  | second (k : Fin 3) (ε ε' : ℤˣ) :
      Rel r (FreeAlgebra.ι R (k, ε, -1) * FreeAlgebra.ι R (k, ε', 1))
        (((r ^ 4 : Rˣ) : R) • (FreeAlgebra.ι R (k, ε, 1) * FreeAlgebra.ι R (k, ε', -1)) -
          algebraMap R _ (((r ^ 5 : Rˣ) : R) * cup R r ε ε'))
  | third (k : Fin 3) (ε ε' : ℤˣ) :
      Rel r (FreeAlgebra.ι R (k, -1, ε) * FreeAlgebra.ι R (k + 1, ε', 1))
        (((r ^ 4 : Rˣ) : R) • (FreeAlgebra.ι R (k, 1, ε) * FreeAlgebra.ι R (k + 1, ε', -1)) -
          ((r ^ 5 : Rˣ) : R) • FreeAlgebra.ι R (k + 2, ε, ε'))
  | fourth (k : Fin 3) (ε ε' : ℤˣ) :
      Rel r (FreeAlgebra.ι R (k, ε, -1) * FreeAlgebra.ι R (k + 2, 1, ε'))
        (((r ^ 4 : Rˣ) : R) • (FreeAlgebra.ι R (k, ε, 1) * FreeAlgebra.ι R (k + 2, -1, ε')) +
          ((r⁻¹ : Rˣ) : R) • FreeAlgebra.ι R (k + 1, ε', ε))

end TriangleAlgebra

/-- The algebra presented by Lê's twelve generators and relations (41)–(45): by his
Theorem 4.6 it is the stated skein algebra of the ideal triangle, for `r` in the role of
`q^(1/2)`. -/
abbrev TriangleAlgebra (R : Type*) [CommRing R] (r : Rˣ) : Type _ :=
  RingQuot (TriangleAlgebra.Rel R r)

namespace TriangleAlgebra

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- The generator `α_k(ε, ε')` of the presented algebra. -/
def gen (g : TriangleGen) : TriangleAlgebra R r :=
  RingQuot.mkAlgHom R (Rel R r) (FreeAlgebra.ι R g)

/-- The product of the generators along a word, the first letter being the upper factor. -/
def wordProd (u : List TriangleGen) : TriangleAlgebra R r :=
  (u.map (gen R r)).prod

@[simp]
theorem wordProd_nil : wordProd R r [] = 1 := rfl

@[simp]
theorem wordProd_cons (x : TriangleGen) (u : List TriangleGen) :
    wordProd R r (x :: u) = gen R r x * wordProd R r u := by
  simp [wordProd]

@[simp]
theorem wordProd_append (u v : List TriangleGen) :
    wordProd R r (u ++ v) = wordProd R r u * wordProd R r v := by
  simp [wordProd]

/-- The monomials span the presented algebra. -/
theorem span_wordProd : Submodule.span R (Set.range (wordProd R r)) = ⊤ := by
  refine eq_top_iff.2 ?_
  rintro a -
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective R (Rel R r) a
  induction x using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], rfl⟩)
  | grade1 g =>
    refine Submodule.subset_span ⟨[g], ?_⟩
    simp [gen]
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | mul x y hx hy =>
    rw [map_mul]
    have h := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
    exact ⟨u ++ v, wordProd_append R r u v⟩

variable {R r}

/-- Two algebra maps on the presented algebra that agree on the generators are equal. -/
theorem algHom_ext {B : Type*} [Semiring B] [Algebra R B] {φ ψ : TriangleAlgebra R r →ₐ[R] B}
    (h : ∀ g, φ (gen R r g) = ψ (gen R r g)) : φ = ψ := by
  refine RingQuot.ringQuot_ext' (S := R) φ ψ (FreeAlgebra.hom_ext ?_)
  funext g
  exact h g

variable (r) in
theorem cup_inv (w : Rˣ) (ε ε' : ℤˣ) : cup R w⁻¹ ε ε' = IsQuantumTrace.cupValue w ε ε' := by
  rw [cup, IsQuantumTrace.cupValue, inv_inv]

section CornerHom

variable {F E : Type*} [Fintype F] [Subsingleton F] (w : Rˣ) (side : F → Fin 3 → E) (f : F)
  (hf : Function.Injective (side f))

/-- The corner value of a generator, in the opposite of the balanced Chekhov–Fock algebra. -/
def cornerOp (g : TriangleGen) : (ChekhovFock.balanced (R := R) w side)ᵐᵒᵖ :=
  op ⟨IsQuantumTrace.cornerValue w side f g.1 g.2.1 g.2.2,
    IsQuantumTrace.cornerValue_mem_balanced w side f hf g.1 g.2.1 g.2.2⟩

/-- The corner values satisfy the relations of Lê's presentation at `r = w⁻¹`, in the opposite
algebra. -/
theorem lift_cornerOp_rel ⦃x y : FreeAlgebra R TriangleGen⦄ (h : Rel R w⁻¹ x y) :
    FreeAlgebra.lift R (cornerOp w side f hf) x = FreeAlgebra.lift R (cornerOp w side f hf) y := by
  induction h with
  | exchange k μ ε μ' ε' =>
    simp only [map_mul, map_sub, map_smul, FreeAlgebra.lift_ι_apply, cornerOp, ← op_mul,
      ← op_smul, ← op_sub]
    refine congrArg op (Subtype.ext ?_)
    simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_smul, cup_inv]
    exact IsQuantumTrace.cornerValue_mul_cornerValue_succ w side f hf k μ ε μ' ε'
  | first k ε ε' =>
    simp only [map_mul, map_sub, map_smul, FreeAlgebra.lift_ι_apply, cornerOp, ← op_mul,
      ← op_smul, AlgHom.commutes, MulOpposite.algebraMap_apply, ← op_sub]
    refine congrArg op (Subtype.ext ?_)
    simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_smul,
      Subalgebra.coe_algebraMap, cup_inv]
    rw [← map_mul, mul_comm (IsQuantumTrace.cupValue w ε ε')]
    exact IsQuantumTrace.cornerValue_one_mul_cornerValue_neg_one w side f hf k ε ε'
  | second k ε ε' =>
    simp only [map_mul, map_sub, map_smul, FreeAlgebra.lift_ι_apply, cornerOp, ← op_mul,
      ← op_smul, AlgHom.commutes, MulOpposite.algebraMap_apply, ← op_sub]
    refine congrArg op (Subtype.ext ?_)
    simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_smul,
      Subalgebra.coe_algebraMap, cup_inv]
    rw [← map_mul, mul_comm (IsQuantumTrace.cupValue w ε ε')]
    exact IsQuantumTrace.cornerValue_mul_one_mul_cornerValue_neg_one w side f hf k ε ε'
  | third k ε ε' =>
    simp only [map_mul, map_sub, map_smul, FreeAlgebra.lift_ι_apply, cornerOp, ← op_mul,
      ← op_smul, ← op_sub]
    refine congrArg op (Subtype.ext ?_)
    simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_smul]
    exact IsQuantumTrace.cornerValue_succ_mul_cornerValue w side f hf k ε ε'
  | fourth k ε ε' =>
    simp only [map_mul, map_add, map_smul, FreeAlgebra.lift_ι_apply, cornerOp, ← op_mul,
      ← op_smul, ← op_add]
    refine congrArg op (Subtype.ext ?_)
    simp only [Subalgebra.coe_mul, Subalgebra.coe_add, Subalgebra.coe_smul, inv_inv]
    exact IsQuantumTrace.cornerValue_add_two_mul_cornerValue w side f hf k ε ε'

/-- **The triangle trace on the presented algebra** (Lê, Proposition 5.1).  For a triangle with
three different sides, the algebra map from the opposite of Lê's presented algebra at
`r = w⁻¹` to the balanced Chekhov–Fock algebra of the triangle that sends every generator
`α_k(ε, ε')` to its corner value: `0` if `(ε, ε') = (-, +)`, otherwise the Weyl ordered
monomial with the exponent `ε` at the side `k + 1` and `ε'` at the side `k`. -/
def cornerHom : (TriangleAlgebra R w⁻¹)ᵐᵒᵖ →ₐ[R] ChekhovFock.balanced (R := R) w side :=
  AlgHom.opComm (RingQuot.liftAlgHom R
    ⟨FreeAlgebra.lift R (cornerOp w side f hf), lift_cornerOp_rel w side f hf⟩)

/-- The triangle trace sends the generator `α_k(ε, ε')` to its corner value. -/
theorem cornerHom_op_gen (k : Fin 3) (ε ε' : ℤˣ) :
    (cornerHom w side f hf (op (gen R w⁻¹ (k, ε, ε'))) : ChekhovFock R w side) =
      IsQuantumTrace.cornerValue w side f k ε ε' := by
  rw [cornerHom, gen]
  simp [cornerOp]

include hf in
/-- **The triangle trace is the only algebra map on the opposite of the presented algebra with
the corner values on the generators.** -/
theorem existsUnique_algHom_cornerValue :
    ∃! φ : (TriangleAlgebra R w⁻¹)ᵐᵒᵖ →ₐ[R] ChekhovFock.balanced (R := R) w side,
      ∀ (k : Fin 3) (ε ε' : ℤˣ), (φ (op (gen R w⁻¹ (k, ε, ε'))) : ChekhovFock R w side) =
        IsQuantumTrace.cornerValue w side f k ε ε' := by
  refine ⟨cornerHom w side f hf, cornerHom_op_gen w side f hf, fun φ hφ => ?_⟩
  apply AlgHom.opComm.symm.injective
  refine algHom_ext fun g => ?_
  obtain ⟨k, ε, ε'⟩ := g
  apply unop_injective
  apply Subtype.ext
  have h1 := hφ k ε ε'
  have h2 := cornerHom_op_gen w side f hf k ε ε'
  simpa using h1.trans h2.symm

end CornerHom

end TriangleAlgebra

end Skein
