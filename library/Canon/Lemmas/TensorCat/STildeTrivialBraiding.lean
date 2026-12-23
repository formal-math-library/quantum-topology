/-
The matrix `S̃` when the double braidings are trivial.
-/
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.STilde
import Canon.Lemmas.TensorCat.SimpleClass
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The numbers `s̃_{X,Y}` of objects with trivial double braiding

The number `s̃_{X,Y}` is the quotient of `(Tr₋ ⊗ Tr₊)(c_{Y,X} ∘ c_{X,Y})` by `d₋(X) d₊(Y)`.  With
the identity of `X ⊗ Y` in the place of the double braiding, the numerator is `d₋(X) d₊(Y)`
itself.  Hence, in a braided fusion category all of whose double braidings are trivial, every
entry of the matrix `S̃` is a product of a number that depends on the row and a number that
depends on the column, and such a matrix is not invertible when it has two rows.

* `TensorCat.partialQuantumTrace_id`: the partial trace of an identity morphism.
* `TensorCat.endScalar_rightQuantumTrace_partialQuantumTrace_id_div`: the quotient that defines
  `s̃_{X,Y}`, with the identity in the place of the double braiding.
* `TensorCat.sTildeOf_eq_of_doubleBraiding_eq_id`: the number `s̃_{X,Y}` of two objects with
  trivial double braiding.
* `TensorCat.not_isUnit_of_forall_eq_mul`: a square matrix over a field with entries
  `u a * v b` is not invertible when its index type has two elements.
* `TensorCat.not_isUnit_sTildeMatrix_of_doubleBraiding_eq_id`: the matrix `S̃` of a braided
  fusion category with trivial double braidings and two classes of simple objects is not
  invertible.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace TensorCat

section Trace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The partial trace over the second factor of the identity of `X ⊗ Y`, taken with
`a : Y ⟶ Y^**`, is the quantum trace of `a` acting on `X`. -/
theorem partialQuantumTrace_id (X : C) {Y : C} (a : Y ⟶ ((Yᘁ : C)ᘁ : C)) :
    partialQuantumTrace a (𝟙 (X ⊗ Y)) = (ρ_ X).inv ≫ X ◁ quantumTraceB a ≫ (ρ_ X).hom := by
  dsimp only [partialQuantumTrace, quantumTraceB]
  monoidal

end Trace

section Value

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]

/-- When the endomorphisms of the unit object are the scalars, the right quantum trace of
`a ≫ (id ⊗ Tr)(𝟙)`, the partial trace being taken with `b`, is the product of the right
quantum trace of `a` and the quantum trace of `b`. -/
theorem endScalar_rightQuantumTrace_partialQuantumTrace_id
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) {X Y : C}
    (a : ((Xᘁ : C)ᘁ : C) ⟶ X) (b : Y ⟶ ((Yᘁ : C)ᘁ : C)) :
    endScalar k (rightQuantumTrace (a ≫ partialQuantumTrace b (𝟙 (X ⊗ Y)))) =
      endScalar k (rightQuantumTrace a) * endScalar k (quantumTraceB b) := by
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := id_ne_zero_of_bijective_algebraMap hunit
  obtain ⟨d, hd⟩ := exists_smul_id_eq hunit (quantumTraceB b)
  have hp : a ≫ partialQuantumTrace b (𝟙 (X ⊗ Y)) = d • a := by
    rw [partialQuantumTrace_id, ← hd]
    simp
  have hr : rightQuantumTrace (d • a) = d • rightQuantumTrace a := by
    simp [rightQuantumTrace]
  rw [hp, hr, ← hd, endScalar_smul_id k h1, endScalar_smul hunit, mul_comm]

/-- The quotient that defines `s̃_{X,Y}`, with the identity of `X ⊗ Y` in the place of the
double braiding: it is `(t / t) * (d / d)` for the right quantum trace `t` of `a` and the
quantum trace `d` of `b`, that is, `1` when neither of them is zero. -/
theorem endScalar_rightQuantumTrace_partialQuantumTrace_id_div
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) {X Y : C}
    (a : ((Xᘁ : C)ᘁ : C) ⟶ X) (b : Y ⟶ ((Yᘁ : C)ᘁ : C)) :
    endScalar k (rightQuantumTrace (a ≫ partialQuantumTrace b (𝟙 (X ⊗ Y)))) /
        (endScalar k (rightQuantumTrace a) * endScalar k (quantumTraceB b)) =
      endScalar k (rightQuantumTrace a) / endScalar k (rightQuantumTrace a) *
        (endScalar k (quantumTraceB b) / endScalar k (quantumTraceB b)) := by
  rw [endScalar_rightQuantumTrace_partialQuantumTrace_id k hunit, mul_div_mul_comm]

variable [BraidedCategory C]

/-- The number `s̃_{X,Y}` of two objects whose double braiding `c_{Y,X} ∘ c_{X,Y}` is the
identity: it is `(t / t) * (d / d)` for `t = d₋(X)` and `d = d₊(Y)`, that is, `1` when neither
of the two dimensions is zero. -/
theorem sTildeOf_eq_of_doubleBraiding_eq_id
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) {X Y : C}
    (ψX : X ≅ ((Xᘁ : C)ᘁ : C)) (ψY : Y ≅ ((Yᘁ : C)ᘁ : C))
    (h : (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)) :
    sTildeOf k ψX ψY =
      endScalar k (rightQuantumTrace ψX.inv) / endScalar k (rightQuantumTrace ψX.inv) *
        (endScalar k (quantumTraceB ψY.hom) / endScalar k (quantumTraceB ψY.hom)) := by
  unfold sTildeOf
  rw [h, endScalar_rightQuantumTrace_partialQuantumTrace_id_div k hunit]

end Value

section Matrix

/-- A square matrix over a field whose entries are the products `u a * v b` is not invertible
when its index type has two different elements. -/
theorem not_isUnit_of_forall_eq_mul {n : Type*} [Fintype n] [DecidableEq n] {K : Type*}
    [Field K] {M : Matrix n n K} (u v : n → K) (hM : ∀ a b, M a b = u a * v b)
    (hn : ∃ a b : n, a ≠ b) : ¬ IsUnit M := by
  obtain ⟨a, b, hab⟩ := hn
  intro hU
  have hinj := Matrix.mulVec_injective_iff_isUnit.2 hU
  by_cases hva : v a = 0
  · have h0 : M.mulVec (Pi.single a 1) = M.mulVec 0 := by
      ext i
      simp [Matrix.mulVec_single, hM, hva]
    have h1 := congrFun (hinj h0) a
    simp at h1
  · have h0 : M.mulVec (Pi.single a (v b) - Pi.single b (v a)) = M.mulVec 0 := by
      ext i
      simp [Matrix.mulVec_sub, Matrix.mulVec_single, hM]
      ring
    have h1 := congrFun (hinj h0) b
    simp [Pi.single_eq_of_ne hab.symm] at h1
    exact hva h1

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]

/-- In a braided fusion category over an algebraically closed field in which the double
braiding of any two simple objects is the identity, the matrix `S̃` is not invertible as soon
as there are two classes of simple objects. -/
theorem not_isUnit_sTildeMatrix_of_doubleBraiding_eq_id [Fintype (SimpleClass C)]
    [DecidableEq (SimpleClass C)]
    (hsymm : ∀ (X Y : C) [Simple X] [Simple Y], (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y))
    (hn : ∃ a b : SimpleClass C, a ≠ b) : ¬ IsUnit (sTildeMatrix k C) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hne : ∀ a : SimpleClass C, Nonempty (a.out ≅ ((a.outᘁ : C)ᘁ : C)) :=
    fun a => ⟨asIso (drinfeldMorphism a.out)⟩
  refine not_isUnit_of_forall_eq_mul
    (fun a => endScalar k (rightQuantumTrace (hne a).some.inv) /
      endScalar k (rightQuantumTrace (hne a).some.inv))
    (fun b => endScalar k (quantumTraceB (hne b).some.hom) /
      endScalar k (quantumTraceB (hne b).some.hom)) (fun a b => ?_) hn
  unfold sTildeMatrix
  rw [dif_pos ⟨hne a, hne b⟩]
  exact sTildeOf_eq_of_doubleBraiding_eq_id k IsFusion.unit_end _ _ (hsymm a.out b.out)

end Matrix

end TensorCat
