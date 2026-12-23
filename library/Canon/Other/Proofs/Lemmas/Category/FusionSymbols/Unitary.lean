import Canon.Other.Proofs.Category.FusionSymbols.Rigid
import Canon.Other.Proofs.Lemmas.Category.FusionSymbols.Braiding
import Canon.Other.Proofs.Lemmas.Category.Pointed.Unitary

/-!
# Unitary 6j-symbols

Complex 6j-symbols whose matrices are unitary make the conjugate transpose a unitary structure
on their category, which is braided unitary for braiding scalars of modulus one.
-/

open CategoryTheory MonoidalCategory ComplexConjugate

namespace Canon.FusionSymbols

open GradedVect
open PointedBraided (adjoint matrix_adjoint_apply)

universe u

variable {L : Type u} (S : FusionSymbols ℂ L)

open scoped Classical in
/-- If the rows of the matrices of 6j-symbols are orthonormal, their inverses are the conjugate
transposes. -/
theorem Finv_eq_conj_of_orthonormal
    (h : ∀ x y z w p p', p ∈ S.fusion x y → w ∈ S.fusion p z → p' ∈ S.fusion x y →
      w ∈ S.fusion p' z →
        ∑ q ∈ S.fusion y z, S.F x y z w p q * conj (S.F x y z w p' q) = if p = p' then 1 else 0)
    {x y z w p q : L} (hp : p ∈ S.fusion x y) (hwp : w ∈ S.fusion p z) (hq : q ∈ S.fusion y z)
    (hwq : w ∈ S.fusion x q) : S.Finv x y z w q p = conj (S.F x y z w p q) :=
  S.Finv_eq_of_sum (fun q p => conj (S.F x y z w p q))
    (fun p p' hp hw hp' hw' => h x y z w p p' hp hw hp' hw') hq hwq hp hwp

variable (hS : ∀ x y z w p q, p ∈ S.fusion x y → w ∈ S.fusion p z → q ∈ S.fusion y z →
  w ∈ S.fusion x q → S.Finv x y z w q p = conj (S.F x y z w p q))

/-- The conjugate transpose respects the tensor product. -/
theorem adjoint_tensorMap {X X' Y Y' : GradedVect ℂ L} (f : X ⟶ X') (g : Y ⟶ Y') :
    adjoint (S.tensorMap f g) = S.tensorMap (adjoint f) (adjoint g) := by
  classical
  ext b a
  simp only [tensorMap, matrix_adjoint_apply, matrix_homMk]
  by_cases h : a.2.1 = b.2.1
  · rw [if_pos h, if_pos h.symm, map_mul]
  · rw [if_neg h, if_neg (Ne.symm h), map_zero]

include hS in
/-- The conjugate transpose of an associativity morphism is its inverse. -/
theorem adjoint_associatorHom (X Y Z : GradedVect ℂ L) :
    adjoint (S.associatorHom X Y Z) = S.associatorInv X Y Z := by
  classical
  ext b a
  simp only [associatorHom, associatorInv, matrix_adjoint_apply, matrix_homMk]
  by_cases h : a.1.1.1.1 = b.1.1 ∧ a.1.1.1.2 = b.1.2.1.1 ∧ a.1.2 = b.1.2.1.2 ∧ a.2.1 = b.2.1
  · rw [if_pos h, if_pos h]
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h
    refine (hS _ _ _ _ _ _ a.1.1.2.2 a.2.2 ?_ ?_).symm
    · rw [h₂, h₃]; exact b.1.2.2.2
    · rw [h₁, h₄]; exact b.2.2
  · rw [if_neg h, if_neg h, map_zero]

/-- The conjugate transpose of a left unit morphism is its inverse. -/
theorem adjoint_leftUnitorHom (X : GradedVect ℂ L) :
    adjoint (S.leftUnitorHom X) = S.leftUnitorInv X := by
  classical
  ext s a
  simp [leftUnitorHom, leftUnitorInv, matrix_adjoint_apply, apply_ite conj]

/-- The conjugate transpose of a right unit morphism is its inverse. -/
theorem adjoint_rightUnitorHom (X : GradedVect ℂ L) :
    adjoint (S.rightUnitorHom X) = S.rightUnitorInv X := by
  classical
  ext s a
  simp [rightUnitorHom, rightUnitorInv, matrix_adjoint_apply, apply_ite conj]

/-- The conjugate transpose, as a unitary structure on the category of unitary 6j-symbols. -/
noncomputable def unitaryStructure : MonoidalUnitaryStructure S.Cat where
  dagger {X Y} f := adjoint (X := X) (Y := Y) f
  dagger_comp f g := PointedBraided.adjoint_comp f g
  dagger_dagger f := PointedBraided.adjoint_adjoint f
  dagger_add f g := PointedBraided.adjoint_add f g
  dagger_smul z f := PointedBraided.adjoint_smul z f
  eq_zero_of_dagger_comp_self f h := PointedBraided.eq_zero_of_adjoint_comp_self f h
  dagger_tensorHom f g := S.adjoint_tensorMap f g
  dagger_associator X Y Z := S.adjoint_associatorHom hS X Y Z
  dagger_leftUnitor X := S.adjoint_leftUnitorHom X
  dagger_rightUnitor X := S.adjoint_rightUnitorHom X

variable {S} (hcomm : ∀ x y, S.fusion x y = S.fusion y x) (R : L → L → L → ℂˣ)

/-- A braiding by scalars of modulus one is carried to its inverse by the conjugate transpose. -/
theorem adjoint_braidIso (hR : ∀ x y z, conj (R x y z : ℂ) = ((R x y z)⁻¹ : ℂˣ))
    (X Y : GradedVect ℂ L) :
    adjoint (braidIso hcomm R X Y).hom = (braidIso hcomm R X Y).inv :=
  PointedBraided.adjoint_monomialIso fun _ => hR _ _ _

/-- The conjugate transpose, as a unitary structure on the braided category of unitary 6j-symbols
and braiding scalars of modulus one. -/
noncomputable def braidedUnitaryStructure (h₁ : S.Hexagon R)
    (h₂ : S.Hexagon fun x y z => (R y x z)⁻¹)
    (hR : ∀ x y z, conj (R x y z : ℂ) = ((R x y z)⁻¹ : ℂˣ)) :
    letI := braidedCategory hcomm R h₁ h₂
    UnitaryStructure S.Cat :=
  letI := braidedCategory hcomm R h₁ h₂
  { S.unitaryStructure hS with dagger_braiding := fun X Y => adjoint_braidIso hcomm R hR X Y }

end Canon.FusionSymbols
