/-
The unitors transpose to their inverses.
-/
import Canon.Lemmas.SLnSkein.FlipPairing

/-!
# Unitors transpose

Words with the same letters differ by associators and unitors; this file adds to the flippable
morphisms the two unitors.

## Main results

* `SLnSkein.IsTranspose.leftUnitor`, `SLnSkein.IsTranspose.rightUnitor`.
* `SLnSkein.VectorCat.IsFlippable.leftUnitor`, `SLnSkein.VectorCat.IsFlippable.rightUnitor`.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe u w

namespace SLnSkein

namespace IsTranspose

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] {X X' : C}

/-- The left unitor transposes to the inverse left unitor. -/
theorem leftUnitor (e : X' ⊗ X ⟶ 𝟙_ C) :
    IsTranspose (pairTensor (λ_ (𝟙_ C)).hom e) e (λ_ X).hom (λ_ X').inv := by
  unfold IsTranspose pairTensor
  simp only [tensorμ, braiding_tensorUnit_right, tensorHom_def']
  monoidal

/-- The right unitor transposes to the inverse right unitor. -/
theorem rightUnitor (e : X' ⊗ X ⟶ 𝟙_ C) :
    IsTranspose (pairTensor e (λ_ (𝟙_ C)).hom) e (ρ_ X).hom (ρ_ X').inv := by
  unfold IsTranspose pairTensor
  simp only [tensorμ, braiding_tensorUnit_left, tensorHom_def']
  monoidal

end IsTranspose

variable {R : Type u} [CommRing R] {n : ℕ} {v : Rˣ}

namespace VectorCat

namespace IsFlippable

/-- The left unitor is flippable. -/
theorem leftUnitor (x : Word Bool) :
    IsFlippable (u := .tensor .unit x) (w := x) (λ_ (⟨x⟩ : VectorCat R n v)).hom := by
  refine ⟨(λ_ (⟨x.flip⟩ : VectorCat R n v)).inv, IsTranspose.leftUnitor _, ?_, ?_⟩
  · exact IsTranspose.inv (f := λ_ (⟨x.flip⟩ : VectorCat R n v))
      (f' := (λ_ (⟨x⟩ : VectorCat R n v)).symm) (IsTranspose.leftUnitor (pairRight v x))
  · refine RMat.hom_ext fun p q => ?_
    obtain ⟨⟨⟩, q⟩ := q
    show (if (PUnit.unit, p) = (PUnit.unit, q) then (1 : R) else 0) =
      if flipState v x q = flipState v x p then 1 else 0
    exact if_congr (by simp [eq_comm]) rfl rfl

/-- The right unitor is flippable. -/
theorem rightUnitor (x : Word Bool) :
    IsFlippable (u := .tensor x .unit) (w := x) (ρ_ (⟨x⟩ : VectorCat R n v)).hom := by
  refine ⟨(ρ_ (⟨x.flip⟩ : VectorCat R n v)).inv, IsTranspose.rightUnitor _, ?_, ?_⟩
  · exact IsTranspose.inv (f := ρ_ (⟨x.flip⟩ : VectorCat R n v))
      (f' := (ρ_ (⟨x⟩ : VectorCat R n v)).symm) (IsTranspose.rightUnitor (pairRight v x))
  · refine RMat.hom_ext fun p q => ?_
    obtain ⟨q, ⟨⟩⟩ := q
    show (if (p, PUnit.unit) = (q, PUnit.unit) then (1 : R) else 0) =
      if flipState v x q = flipState v x p then 1 else 0
    exact if_congr (by simp [eq_comm]) rfl rfl

end IsFlippable

end VectorCat

end SLnSkein
