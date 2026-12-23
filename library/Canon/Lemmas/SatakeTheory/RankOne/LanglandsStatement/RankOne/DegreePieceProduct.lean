import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClopenCoverProduct
import Canon.Lemmas.InfinityCat.PiEquivalenceObjects
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.PicardCoproduct

/-!
# Sheaves on products with the Picard stack, degree by degree

For every prestack `S` the sheaves on `S × Pic_dR` are the families over the degrees `d` of
sheaves on `S × (Pic^d)_dR`.  So a kernel for a transform to crystals on the Picard stack may be
given one degree at a time.

## Main definitions and results

* `LanglandsStatement.RankOne.pieceRestriction S X d`;
* `LanglandsStatement.RankOne.exists_iso_pieceRestriction`,
  `LanglandsStatement.RankOne.nonempty_iso_of_pieceRestriction`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry ClassicalLanglands
  InfinityCat Limits

noncomputable section

namespace SatakeTheory.RankOne.LanglandsStatement.RankOne

variable {k : Type u} [Field k] [CharZero k] (S : Prestack k)
  (X : Over (Spec (CommRingCat.of k)))

/-- Restriction of sheaves on `S × Pic_dR` to the part of degree `d`. -/
abbrev pieceRestriction (d : ℤ) :
    (Prestack.QCoh (Prestack.prod S (picardPrestack X).deRham) : SSet.{u + 1}) ⟶
      (Prestack.QCoh (Prestack.prod S (degreePiece X d).deRham) : SSet.{u + 1}) :=
  Prestack.underlyingPullback
    (Prestack.prod.map (𝟙 S) (ClassicalPrestack.deRhamMap (degreePieceι X d)))

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]

/-- **Sheaves on `S × Pic_dR` are the families of sheaves on the parts of fixed degree.** -/
theorem isEquivalence_piLift_pieceRestriction :
    InfinityCat.IsEquivalence
      (Pi.lift fun d : ULift.{u + 1} ℤ => pieceRestriction S X d.down) := by
  refine ClassicalPrestack.isEquivalence_piLift_underlyingPullback_prod S _
    (fun d z z' _ _ => bijective_degreePieceι_map d.down z z')
    (fun d d' z z' _ hn ⟨φ⟩ => ULift.ext _ _ ?_) fun a _ => ?_
  · have : Nontrivial ((degreePieceι X d'.down).obj z').base := hn
    exact eq_of_hasFibreDegree (hasFibreDegree_of_hom φ z.fiber.property) z'.fiber.property
  · obtain ⟨n, e, he, hd⟩ := exists_degree_cover a
    refine ⟨n, e, he, fun l b φ _ h => ?_⟩
    obtain ⟨d, hb⟩ := hd l b φ h
    exact ⟨⟨d⟩, hb⟩

/-- Every family of sheaves on the parts of fixed degree comes from a sheaf. -/
theorem exists_iso_pieceRestriction
    (Q : ∀ d : ℤ, (Prestack.QCoh (Prestack.prod S (degreePiece X d).deRham) : SSet.{u + 1}) _⦋0⦌) :
    ∃ P : (Prestack.QCoh (Prestack.prod S (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌,
      ∀ d, Nonempty (hoObj ((pieceRestriction S X d).app (op ⦋0⦌) P) ≅ hoObj (Q d)) := by
  obtain ⟨P, hP⟩ := InfinityCat.exists_iso_components_of_isEquivalence
    (isEquivalence_piLift_pieceRestriction S X) fun d => Q d.down
  exact ⟨P, fun d => hP ⟨d⟩⟩

/-- Sheaves with isomorphic restrictions to the parts of fixed degree are isomorphic. -/
theorem nonempty_iso_of_pieceRestriction
    {P P' : (Prestack.QCoh (Prestack.prod S (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌}
    (h : ∀ d, Nonempty (hoObj ((pieceRestriction S X d).app (op ⦋0⦌) P) ≅
      hoObj ((pieceRestriction S X d).app (op ⦋0⦌) P'))) :
    Nonempty (hoObj P ≅ hoObj P') := by
  have := fun d : ULift.{u + 1} ℤ =>
    Prestack.quasicategory_qcoh (Prestack.prod S (degreePiece X d.down).deRham)
  exact InfinityCat.nonempty_iso_of_components_of_isEquivalence
    (isEquivalence_piLift_pieceRestriction S X) fun d => h d.down

end SatakeTheory.RankOne.LanglandsStatement.RankOne

end
