import Canon.Lemmas.DerivedGeometry.Postnikov.BaseLocality
import Canon.Lemmas.DerivedGeometry.Postnikov.TranslatedComparison
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingStack.Multiplication
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.MappingPrestack.Proofs.FirstClauses
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.RigidifiedOperation

/-!
# Local systems of a commutative group from models of the rigidified ones

Over a field of characteristic zero let `R` be the local systems with values in the classifying
stack `Z` of a commutative affine group rigidified at a rational point, a map `J ⟶ R` a weak
equivalence over discrete algebras and a map `O ⟶ R` give the deformations in positive degrees.
Then the local systems are the product of `J`, `O` and `Z`, evaluation at the point being the
projection to `Z`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Simplicial Opposite DerivedGeometry InfinityCat
open DGQuotient SquareZeroIdeals MonoidalCategory CartesianMonoidalCategory
open SSet (overFibreMap leftFibrations)

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat

variable {S : SSet.{u}} [SSet.Quasicategory S] {X Y W : Over S}

/-- An equivalence over the base times a left fibration is an equivalence over the base. -/
theorem IsEquivalenceOver.prodRight (hX : leftFibrations X.hom) (hY : leftFibrations Y.hom)
    (hW : leftFibrations W.hom) {f : X ⟶ Y} (hf : IsEquivalenceOver X.hom Y.hom f.left) :
    IsEquivalenceOver (baseProd X W).hom (baseProd Y W).hom
      (baseProd.lift (baseProd.fst X W ≫ f) (baseProd.snd X W)).left := by
  obtain ⟨-, g, hg, hg₁, hg₂⟩ := hf
  let G : Y ⟶ X := Over.homMk g hg
  have key : ∀ {A B : Over S}, leftFibrations A.hom → ∀ (F : A ⟶ B) (F' : B ⟶ A),
      AreNaturallyEquivalentOver A.hom (F ≫ F').left (𝟙 A.left) →
      AreNaturallyEquivalentOver (baseProd A W).hom
        (baseProd.lift (baseProd.fst A W ≫ F) (baseProd.snd A W) ≫
          baseProd.lift (baseProd.fst B W ≫ F') (baseProd.snd B W)).left
        (𝟙 (baseProd A W).left) := by
    intro A B hA F F' h
    rw [baseProd.comp_lift, ← Category.assoc, baseProd.lift_fst, baseProd.lift_snd,
      Category.assoc]
    have := hA.innerFibration
    have := hW.innerFibration
    refine areNaturallyEquivalentOver_pairs hA hW ?_ ?_
    · rw [Category.id_comp,
        show (baseProd.lift (baseProd.fst A W ≫ F ≫ F') (baseProd.snd A W)).left ≫
          pullback.fst A.hom W.hom = pullback.fst A.hom W.hom ≫ (F ≫ F').left from
          pullback.lift_fst _ _ _]
      have h' := CatTransfer.areNaturallyEquivalentOver_comp_left (pullback.fst A.hom W.hom) h
      rw [Category.comp_id] at h'
      exact h'
    · rw [Category.id_comp,
        show (baseProd.lift (baseProd.fst A W ≫ F ≫ F') (baseProd.snd A W)).left ≫
          pullback.snd A.hom W.hom = pullback.snd A.hom W.hom from pullback.lift_snd _ _ _]
      exact CatTransfer.areNaturallyEquivalentOver_rfl _
  exact ⟨Over.w _, (baseProd.lift (baseProd.fst Y W ≫ G) (baseProd.snd Y W)).left, Over.w _,
    CatTransfer.areNaturallyEquivalentOver_symm
      (SSet.leftFibrations.isCoCartesianFibration (baseProd.leftFibrations_hom hX hW))
      (key hX f G (CatTransfer.areNaturallyEquivalentOver_symm
        (SSet.leftFibrations.isCoCartesianFibration hX) hg₁)),
    key hY G f hg₂⟩

end SatakeTheory.RankOne.InfinityCat

end
