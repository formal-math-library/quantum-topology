import Canon.Lemmas.Port.Notions.Braid.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic.Group

/-!
# Artin's action of the braid group on a free group

The generator `σ i` sends the letter `x` in position `i` to `x * y * x⁻¹`, the letter `y` in
position `i + 1` to `x`, and fixes the other letters; the left factor of a product acts last.
-/

namespace Port.BraidGroup

open FreeGroup

variable {n : ℕ}

/-- The image of a letter under the automorphism attached to a generator. -/
def artinImage (i : Fin (n - 1)) (c : Fin n) : FreeGroup (Fin n) :=
  if c = left i then of (left i) * of (right i) * (of (left i))⁻¹
  else if c = right i then of (left i) else of c

/-- The image of a letter under the inverse automorphism. -/
def artinImageInv (i : Fin (n - 1)) (c : Fin n) : FreeGroup (Fin n) :=
  if c = left i then of (right i)
  else if c = right i then (of (right i))⁻¹ * of (left i) * of (right i) else of c

theorem left_ne_right (i : Fin (n - 1)) : left i ≠ right i := by
  simp [left, right, Fin.ext_iff]

/-- The automorphism attached to a generator. -/
def artinAut (i : Fin (n - 1)) : MulAut (FreeGroup (Fin n)) :=
  MonoidHom.toMulEquiv (FreeGroup.lift (artinImage i)) (FreeGroup.lift (artinImageInv i))
    (by
      ext c
      have := left_ne_right i
      by_cases h₁ : c = left i
      · subst h₁
        simp [artinImage, artinImageInv, this.symm]
        group
      · by_cases h₂ : c = right i
        · subst h₂; simp [artinImage, artinImageInv, h₁]
        · simp [artinImage, artinImageInv, h₁, h₂])
    (by
      ext c
      have := left_ne_right i
      by_cases h₁ : c = left i
      · subst h₁; simp [artinImage, artinImageInv, this.symm]
      · by_cases h₂ : c = right i
        · subst h₂
          simp [artinImage, artinImageInv, h₁]
          group
        · simp [artinImage, artinImageInv, h₁, h₂])

@[simp]
theorem artinAut_of (i : Fin (n - 1)) (c : Fin n) : artinAut i (of c) = artinImage i c :=
  FreeGroup.lift_apply_of

theorem mulAut_ext {f g : MulAut (FreeGroup (Fin n))} (h : ∀ c, f (of c) = g (of c)) : f = g :=
  MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ h)

/-- Artin's action of the braid group on the free group. -/
def artinAction : BraidGroup n →* MulAut (FreeGroup (Fin n)) :=
  lift artinAut
    (fun i j h => mulAut_ext fun c => by
      simp only [MulAut.mul_apply, artinAut_of, artinImage]
      split_ifs <;> simp [artinAut_of, artinImage, left, right, Fin.ext_iff] at * <;>
        grind)
    (fun i j h => mulAut_ext fun c => by
      have hj : left j = right i := by ext; simp [left, right, h]
      have e₁ := left_ne_right i
      have e₂ : left i ≠ right j := by simp [left, right, Fin.ext_iff]; omega
      have e₃ : right i ≠ right j := by simp [right, Fin.ext_iff]; omega
      by_cases h₁ : c = left i <;> by_cases h₂ : c = right i <;> by_cases h₃ : c = right j <;>
        simp_all [artinImage, e₁.symm, e₂.symm, e₃.symm] <;> group)

@[simp]
theorem artinAction_σ (i : Fin (n - 1)) : artinAction (σ i) = artinAut i := lift_σ _ _ _ i

end Port.BraidGroup
