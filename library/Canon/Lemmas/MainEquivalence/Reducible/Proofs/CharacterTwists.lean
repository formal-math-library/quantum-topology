import Canon.Lemmas.MainEquivalence.HighestParts.TwistedLabels
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordLines

/-!
# Products with characters

Products with a character of an affine group scheme are an equivalence.  So are products with the
objects of a sequence that products with a character take to each other.

## Main results

* `MainEquivalence.isEquivalence_tensorLeft_of_steps`: sequences of invertible objects.
* `MainEquivalence.isUnit_toSkeleton_characterObj`,
  `MainEquivalence.isEquivalence_tensorLeft_characterObj`: characters.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory HopfAlgebra FDComod

namespace MainEquivalence

/-- Objects that products with an invertible object take to each other, down to the unit. -/
theorem isEquivalence_tensorLeft_of_steps {C : Type*} [Category* C] [MonoidalCategory C] {l : C}
    [(tensorLeft l).IsEquivalence] {K : ℕ → C} (κ : ∀ n, K (n + 1) ⊗ l ≅ K n) (k₀ : K 0 ≅ 𝟙_ C) :
    ∀ n, (tensorLeft (K n)).IsEquivalence
  | 0 => Functor.isEquivalence_of_iso
      ((leftUnitorNatIso C).symm ≪≫ (tensoringLeft C).mapIso k₀.symm)
  | n + 1 => by
    have := isEquivalence_tensorLeft_of_steps κ k₀ n
    exact isEquivalence_tensorLeft_of_step (κ n)

section Characters

variable {k B : Type u} [Field k] [CommRing B] [HopfAlgebra k B] {g : B} (hg : IsGroupLikeElem k g)

include hg

/-- Characters are invertible. -/
theorem isUnit_toSkeleton_characterObj : IsUnit (toSkeleton (characterObj g hg)) := by
  let x : GroupLike k B := ⟨g, hg⟩
  exact (isUnit_toSkeleton_iff _).2 ⟨_,
    ⟨characterObjMul hg (x⁻¹).2 ≪≫ characterObjOne _ (congrArg GroupLike.val (mul_inv_cancel x))⟩,
    ⟨characterObjMul (x⁻¹).2 hg ≪≫ characterObjOne _ (congrArg GroupLike.val (inv_mul_cancel x))⟩⟩

/-- Products with a character are an equivalence. -/
theorem isEquivalence_tensorLeft_characterObj : (tensorLeft (characterObj g hg)).IsEquivalence := by
  obtain ⟨_, ⟨i⟩, ⟨j⟩⟩ := (isUnit_toSkeleton_iff _).1 (isUnit_toSkeleton_characterObj hg)
  exact isEquivalence_tensorLeft_of_tensorIso i j

end Characters

end MainEquivalence

end
