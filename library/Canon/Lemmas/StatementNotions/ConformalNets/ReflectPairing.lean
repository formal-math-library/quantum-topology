/-
Exact pairings reflected by fully faithful monoidal functors, with their two maps.
-/
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-!
# Exact pairings reflected by a monoidal functor

A fully faithful monoidal functor reflects exact pairings, and the image of the coevaluation and
that of the evaluation are the given ones up to isomorphisms of their ends.

## Main results

* `StatementNotions.exists_exactPairing_of_map`, `StatementNotions.exists_exactPairing_of_mapArrow`
-/

universe v v' u u'

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace StatementNotions

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {B : Type u'} [Category.{v'} B]
  [MonoidalCategory B] (F : A ⥤ B) [F.Monoidal] [F.Full] [F.Faithful]

/-- **A fully faithful monoidal functor reflects exact pairings.** -/
theorem exists_exactPairing_of_map {X Y : A} {X' Y' : B} (p : ExactPairing X' Y')
    (i : F.obj X ≅ X') (j : F.obj Y ≅ Y') :
    ∃ q : ExactPairing X Y,
      Nonempty (Arrow.mk (F.map q.coevaluation') ≅ Arrow.mk p.coevaluation') ∧
        Nonempty (Arrow.mk (F.map q.evaluation') ≅ Arrow.mk p.evaluation') := by
  let p' : ExactPairing (F.obj X) (F.obj Y) := exactPairingCongr i j
  have hc : p'.coevaluation' ≫ (i.hom ⊗ₘ j.hom) = p.coevaluation' := by
    show (((p.coevaluation' ≫ X' ◁ j.inv) ≫ i.inv ▷ F.obj Y) ≫ (i.hom ⊗ₘ j.hom)) = _
    simp [tensorHom_def]
  have he : (j.hom ⊗ₘ i.hom) ≫ p.evaluation' = p'.evaluation' := by
    show _ = F.obj Y ◁ i.hom ≫ j.hom ▷ X' ≫ p.evaluation'
    simp [tensorHom_def']
  refine ⟨.ofFullyFaithful F X Y, ⟨Arrow.isoMk (Functor.Monoidal.εIso F).symm
    ((Functor.Monoidal.μIso F X Y).symm ≪≫ (i ⊗ᵢ j)) ?_⟩,
    ⟨Arrow.isoMk ((Functor.Monoidal.μIso F Y X).symm ≪≫ (j ⊗ᵢ i))
      (Functor.Monoidal.εIso F).symm ?_⟩⟩
  · show η F ≫ p.coevaluation' = F.map (F.preimage (η F ≫ p'.coevaluation' ≫ μ F X Y)) ≫
      δ F X Y ≫ (i.hom ⊗ₘ j.hom)
    simp [hc]
  · show (δ F Y X ≫ (j.hom ⊗ₘ i.hom)) ≫ p.evaluation' =
      F.map (F.preimage (δ F Y X ≫ p'.evaluation' ≫ ε F)) ≫ η F
    simp [he]

/-- **A monoidal equivalence reflects exact pairings with given maps.** Morphisms whose images are
isomorphic to the coevaluation and the evaluation of a pairing are isomorphic to those of one. -/
theorem exists_exactPairing_of_mapArrow [F.EssSurj] {X Y : A} {X' Y' : B} (p : ExactPairing X' Y')
    (i : F.obj X ≅ X') (j : F.obj Y ≅ Y') {f g : Arrow A}
    (hf : F.mapArrow.obj f ≅ Arrow.mk p.coevaluation')
    (hg : F.mapArrow.obj g ≅ Arrow.mk p.evaluation') :
    ∃ q : ExactPairing X Y,
      Nonempty (Arrow.mk q.coevaluation' ≅ f) ∧ Nonempty (Arrow.mk q.evaluation' ≅ g) := by
  have : F.IsEquivalence := {}
  obtain ⟨q, ⟨hq⟩, ⟨hq'⟩⟩ := exists_exactPairing_of_map F p i j
  exact ⟨q, ⟨F.mapArrow.preimageIso (hq ≪≫ hf.symm)⟩, ⟨F.mapArrow.preimageIso (hq' ≪≫ hg.symm)⟩⟩

end StatementNotions
