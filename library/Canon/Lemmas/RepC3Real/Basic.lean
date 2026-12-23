import Canon.Lemmas.TensorCat.FDRep
import Mathlib.RepresentationTheory.Character
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Real representations of the cyclic group of order three

The category `FDRep ℝ (Multiplicative (ZMod 3))` has two simple objects up to isomorphism: the
trivial representation on the line and the plane on which the generator acts as a rotation by
a third of a turn. The plane is simple because the rotation has no real eigenvector, and its
endomorphisms form a space of dimension two (they are the complex numbers), so the real
numbers are not a splitting field of the group.

Everything is computed from the integer character table `(1, 1, 1)`, `(2, -1, -1)`.
-/

namespace CategoryTheory

/-- The finite-dimensional real representations of the cyclic group of order three. -/
abbrev RepC3Real : Type 1 := FDRep ℝ (Multiplicative (ZMod 3))

namespace RepC3Real

open MonoidalCategory Module

/-- The cyclic group of order three, written multiplicatively. -/
abbrev C3 : Type := Multiplicative (ZMod 3)

/-- The generator of the group. -/
def gen : C3 := Multiplicative.ofAdd 1

/-- The elements of the group are `1`, the generator and its square. -/
theorem univ_eq : (Finset.univ : Finset C3) = {1, gen, gen * gen} := by decide

/-- The representation of the group on `ℝⁿ` given by a homomorphism to integer matrices. -/
noncomputable def ofIntMats {n : Type} [Fintype n] [DecidableEq n] (M : C3 →* Matrix n n ℤ) :
    RepC3Real :=
  FDRep.of (Matrix.toLinAlgEquiv'.toMonoidHom.comp
    ((Int.castRingHom ℝ).mapMatrix.toMonoidHom.comp M))

/-- The rotation by a third of a turn and its powers, in a basis of the hexagonal lattice. -/
def rotMatFun (g : C3) : Matrix (Fin 2) (Fin 2) ℤ :=
  ![1, !![0, -1; 1, -1], !![-1, 1; -1, 0]] (Multiplicative.toAdd g)

/-- The unit element acts as the identity matrix. -/
theorem rotMatFun_one : rotMatFun 1 = 1 := by decide

/-- The matrices of the rotation are multiplicative. -/
theorem rotMatFun_mul : ∀ g h : C3, rotMatFun (g * h) = rotMatFun g * rotMatFun h := by decide

/-- The rotation by a third of a turn as a homomorphism to `2 × 2` integer matrices. -/
def rotMat : C3 →* Matrix (Fin 2) (Fin 2) ℤ := ⟨⟨rotMatFun, rotMatFun_one⟩, rotMatFun_mul⟩

/-- The plane on which the generator acts as a rotation by a third of a turn. -/
noncomputable def rot : RepC3Real := ofIntMats rotMat

/-- The two simple objects: the trivial representation and the plane of the rotation. -/
noncomputable def simples : Fin 2 → RepC3Real := ![𝟙_ RepC3Real, rot]

/-- The integer character table: `(1, 1, 1)` and `(2, -1, -1)`. -/
def charTable : Fin 2 → C3 → ℤ := ![fun _ => 1, fun g => ![2, -1, -1] (Multiplicative.toAdd g)]

/-- The dimensions of the spaces of morphisms between the two simple objects: the plane has a
plane of endomorphisms. -/
def homDim : Fin 2 → Fin 2 → ℕ := ![![1, 0], ![0, 2]]

/-- The dimensions of the spaces of morphisms from the `l`-th simple object to the product of
the `i`-th and the `j`-th: the square of the plane is two lines and one plane. -/
def fusionHom : Fin 2 → Fin 2 → Fin 2 → ℕ := ![![![1, 0], ![0, 2]], ![![0, 2], ![2, 2]]]

/-- The characters take the same value on an element and on its inverse. -/
theorem charTable_inv : ∀ (i : Fin 2) (g : C3), charTable i g⁻¹ = charTable i g := by decide

/-- The inner products of the characters. -/
theorem homDim_eq_char : ∀ i j : Fin 2,
    3 * (homDim i j : ℤ) = ∑ g : C3, charTable j g * charTable i g := by decide

/-- The inner products of the characters of the products with the characters. -/
theorem fusionHom_eq_char : ∀ i j l : Fin 2,
    3 * (fusionHom i j l : ℤ) = ∑ g : C3, charTable i g * charTable j g * charTable l g := by
  decide

/-- The sum of the two characters is the character of the regular representation. -/
theorem charTable_add : ∀ g : C3, charTable 0 g + charTable 1 g = if g = 1 then 3 else 0 := by
  decide

/-- The underlying dimension of `ofIntMats M` is `n`. -/
theorem finrank_ofIntMats {n : Type} [Fintype n] [DecidableEq n] (M : C3 →* Matrix n n ℤ) :
    finrank ℝ (ofIntMats M) = Fintype.card n :=
  Module.finrank_fintype_fun_eq_card ℝ

/-- The plane has dimension two. -/
theorem finrank_rot : finrank ℝ rot = 2 := finrank_ofIntMats rotMat

/-- The character of `ofIntMats M` is the trace of the integer matrix. -/
theorem character_ofIntMats {n : Type} [Fintype n] [DecidableEq n] (M : C3 →* Matrix n n ℤ)
    (g : C3) : (ofIntMats M).character g = ((M g).trace : ℝ) := by
  change LinearMap.trace ℝ _ (Matrix.toLin' ((M g).map (Int.castRingHom ℝ))) = _
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ n), LinearMap.toMatrix_eq_toMatrix',
    LinearMap.toMatrix'_toLin', Matrix.trace, Matrix.trace]
  simp

/-- The traces of the rotation matrices are the second row of the character table. -/
theorem rotMat_trace : ∀ g : C3, (rotMat g).trace = charTable 1 g := by decide

/-- The characters of the two simple objects are the rows of `charTable`. -/
theorem character_simples (i : Fin 2) (g : C3) :
    (simples i).character g = (charTable i g : ℝ) := by
  fin_cases i
  · change LinearMap.trace ℝ ℝ LinearMap.id = _
    simp [charTable]
  · exact (character_ofIntMats rotMat g).trans (by rw [rotMat_trace]; rfl)

/-- The order of the group is invertible in `ℝ`. -/
@[instance_reducible]
noncomputable def invertibleNatCard : Invertible (Nat.card C3 : ℝ) :=
  invertibleOfNonzero (by
    rw [Nat.card_eq_fintype_card, show Fintype.card C3 = 3 from rfl]; norm_num)

attribute [local instance] invertibleNatCard

/-- The group has three elements. -/
theorem natCard_C3 : (Nat.card C3 : ℝ) = 3 := by
  rw [Nat.card_eq_fintype_card]
  norm_num [show Fintype.card C3 = 3 from rfl]

/-- `dim Hom(Xᵢ, W) = (1/3) Σ_g χ_W(g) χᵢ(g)`. -/
theorem finrank_hom_eq (W : RepC3Real) (i : Fin 2) :
    (finrank ℝ (simples i ⟶ W) : ℝ) = 3⁻¹ * ∑ g : C3, W.character g * (charTable i g : ℝ) := by
  rw [← FDRep.scalar_product_char_eq_finrank_equivariant, natCard_C3]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [character_simples, charTable_inv]

/-- The dimensions of the spaces of morphisms between the simple objects. -/
theorem finrank_hom_simples (i j : Fin 2) :
    finrank ℝ (simples i ⟶ simples j) = homDim i j := by
  have h := finrank_hom_eq (simples j) i
  simp_rw [character_simples] at h
  have h' : (∑ g : C3, (charTable j g : ℝ) * (charTable i g : ℝ)) =
      ((3 * (homDim i j : ℤ) : ℤ) : ℝ) := by
    rw [homDim_eq_char]; push_cast; rfl
  rw [h'] at h
  apply Nat.cast_injective (R := ℝ)
  rw [h]
  push_cast
  ring

/-- The dimensions of the spaces of morphisms from the simple objects to their products. -/
theorem finrank_hom_tensor (i j l : Fin 2) :
    finrank ℝ (simples l ⟶ simples i ⊗ simples j) = fusionHom i j l := by
  have h := finrank_hom_eq (simples i ⊗ simples j) l
  simp_rw [FDRep.char_tensor, Pi.mul_apply, character_simples] at h
  have h' : (∑ g : C3, (charTable i g : ℝ) * (charTable j g : ℝ) * (charTable l g : ℝ)) =
      ((3 * (fusionHom i j l : ℤ) : ℤ) : ℝ) := by
    rw [fusionHom_eq_char]; push_cast; rfl
  rw [h'] at h
  apply Nat.cast_injective (R := ℝ)
  rw [h]
  push_cast
  ring

end RepC3Real

end CategoryTheory
