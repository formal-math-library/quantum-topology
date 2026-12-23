import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.PastingConjugate

/-!
# Pastings of a class closed under inverses

When every generator of a class is inverted by a pasting of the class, so is every pasting.

## Main results

* `SymmetricMonoidalPresentation.Free.IsPastingOf.exists_iso`.
-/

namespace Canon.SymmetricMonoidalPresentation.Free

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad

universe u

variable {P : SymmetricMonoidalPresentation.{u}} {p : GeneratorClass P}

/-- When the generators of the class are inverted by pastings, a pasting is a pasted isomorphism. -/
theorem IsPastingOf.exists_iso
    (hp : ∀ {a b : Free P} {f g : a ⟶ b} {η : P.Hom₂ f g}, p η →
      ∃ i : f ≅ g, i.hom = ofHom₂ η ∧ IsPastingIso p i)
    {a b : Free P} {f g : a ⟶ b} {η : f ⟶ g} (h : IsPastingOf p η) :
    ∃ i : f ≅ g, i.hom = η ∧ IsPastingIso p i := by
  induction h with
  | of h => exact hp h
  | coh c => exact ⟨cohIso c, rfl, isPastingIso_cohIso c⟩
  | cohInv c => exact ⟨(cohIso c).symm, rfl, (isPastingIso_cohIso c).symm⟩
  | id f => exact ⟨Iso.refl f, rfl, .refl f⟩
  | comp _ _ ihη ihθ =>
    obtain ⟨i, rfl, hi⟩ := ihη
    obtain ⟨j, rfl, hj⟩ := ihθ
    exact ⟨i ≪≫ j, rfl, hi.trans hj⟩
  | whiskerLeft k _ ih =>
    obtain ⟨i, rfl, hi⟩ := ih
    exact ⟨whiskerLeftIso k i, rfl, hi.whiskerLeft k⟩
  | whiskerRight _ k ih =>
    obtain ⟨i, rfl, hi⟩ := ih
    exact ⟨whiskerRightIso i k, rfl, hi.whiskerRight k⟩
  | tensor _ _ ihη ihθ =>
    obtain ⟨i, rfl, hi⟩ := ihη
    obtain ⟨j, rfl, hj⟩ := ihθ
    exact ⟨tensorIso i j, rfl, hi.tensor hj⟩

end Canon.SymmetricMonoidalPresentation.Free
