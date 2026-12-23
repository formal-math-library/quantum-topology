import Canon.Lemmas.MainEquivalence.Commutators.Proofs.HeckeModules
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.SheafFunctor
import Canon.Lemmas.MainEquivalence.Families.Proofs.AutomorphicRead
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ActingWords
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.PointModules
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.EmbeddedCrystals
import Canon.Lemmas.MainEquivalence.Reducible.DualFunctors
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.SplitSpaces

/-!
# Words that act on half-twisted crystals

A Satake map lets sheaves on a classifying stack act on half-twisted crystals on bundles with points
of the curve.  So a word with labels that are such sheaves, whose first label is at the point `x`,
acts on the half-twisted crystals on bundles.  Its values are half-twisted crystals on bundles with
points.

## Main definitions and results

* `SatakeTheory.MainEquivalence.PointWords`: words that act on half-twisted crystals.
* `SatakeTheory.MainEquivalence.nonempty_pointWords`: they act if the further label does.
* `SatakeTheory.MainEquivalence.CrystalWords`: their values as half-twisted crystals.
* `SatakeTheory.MainEquivalence.PointWords.exists_crystalWords`: these exist.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits DerivedGeometry InfinityCat MonoidalCategory
  CartesianMonoidalCategory LanglandsStatement SSet ClassicalLanglands LanglandsTheory
  LanglandsSpectral LanglandsSpectral.RankOne DerivedGeometry.Prestack SatakeTheory.CoarseFunctor
  Opposite _root_.MainEquivalence
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.RanTuples (Labels wholeObj)
open MainEquivalence.LabelWord (ActingWords atWord)

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_dgAlgebra

section Colours

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (BG : Prestack k)

/-- **Sheaves as colours** of representations. -/
def representationColours : SheafColours (indexFunctor (representationFamily.proj X BG))
    (colourPullbacks (isCoCartesianFamily_moduleFamilyProj k)) (labelledSpreads X BG)
      (firstLabels X BG) (secondLabels X BG) :=
  (representationReading X BG (isCoCartesianFamily_moduleFamilyProj k)).sheafColours rfl

variable {X BG}

/-- The colours of isomorphic sheaves with one label are isomorphic. -/
theorem exists_labelColour (O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌)
    {D : sheafColours (spreadPrestack X BG (Labels.{u} 0))}
    (i : (toSheafColours _).obj (hoObj O) ≅ D) :
    ∃ e : (mapHo (fromSpreadSheaves X BG 0 ≫ (fibre _ _).ι)).obj (hoObj O) ≅
        ((representationColours X BG).colour ⟨0, Fin.elim0⟩).obj D,
      (indexFunctor (representationFamily.proj X BG)).IsHomLift (𝟙 (wholeObj 0)) e.hom := by
  have e₀ : ((representationColours X BG).colour ⟨0, Fin.elim0⟩).obj
      ((toSheafColours _).obj (hoObj O)) =
        (mapHo (fromSpreadSheaves X BG 0 ≫ (fibre _ _).ι)).obj (hoObj O) :=
    Functor.congr_obj (toColours_comp_sheafColour X BG (isCoCartesianFamily_moduleFamilyProj k) 0)
      (hoObj O)
  rw [← e₀]
  have h := (representationColours X BG).isHomLift_map (Q := ⟨0, Fin.elim0⟩) i.hom
  have h' : NewLabels.colour.obj ⟨0, Fin.elim0⟩ = wholeObj.{u} 0 := rfl
  exact ⟨((representationColours X BG).colour ⟨0, Fin.elim0⟩).mapIso i,
    (congrArg (fun s => (indexFunctor (representationFamily.proj X BG)).IsHomLift (𝟙 s)
      (((representationColours X BG).colour ⟨0, Fin.elim0⟩).map i.hom)) h').mp h⟩

end Colours

section Words

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) (x : point k ⟶ schemeDeRham X)
  {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] (V : 𝒱ᵒᵖ ⥤ sheafColours BG) [V.Monoidal] (U : 𝒱)
  (W : HoHalfTwisted L ⥤ HoHalfTwisted L)

/-- **Words act on half-twisted crystals.**  Their first label is at the point `x`, where the
further label `U` acts by the functor `W`. -/
structure PointWords where
  /-- The point, as a tuple. -/
  tuple : point k ⟶ tuplesDeRham X (Labels.{u} 0)
  tuple_comp : ∀ j, tuple ≫ Tori.entryPoint X j = x
  /-- Crystals on bundles as crystals at this point. -/
  embedding : PointEmbedding L tuple
  /-- The actions on these crystals. -/
  words : ActingWords (indexFunctor (plainProj (satakeFamily.proj hχ S)))
    (mapHo (pullback.fst _ _ ≫ pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S))
    (representationColours X BG) x V U (embedding.functor ⋙ labelledModules hS hG 1) W

variable (χ hχ S) in
/-- The objects without scalars, among all. -/
abbrev fromPlain : ((truncation 2).obj (plainPart (satakeFamily.proj hχ S))).HomotopyCategory ⥤
    ((truncation 2).obj (satakeFamily hχ S : SSet.{u + 1})).HomotopyCategory :=
  mapHo (pullback.fst _ _)

variable {ℰ : ℕ → Type*} [∀ n, Category* (ℰ n)] {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}}
  {I : ∀ n, HoHalfTwistedProd L (pointsStack X (ULift.{u} (Fin n))) ⥤
    sheafColours ((prodSpaces X (squareRootGerbe L)).space n)}
  (T : BundleRead (prodSpaces X (squareRootGerbe L)) (indexFunctor (satakeFamily.proj hχ S)) Z I)

/-- **The values of words as half-twisted crystals** on bundles with points. -/
structure CrystalWords extends PointWords hS hG x V U W where
  /-- The crystals. -/
  modules : T.WordModules x U W
  /-- They are the values of the words. -/
  iso (a : LabelWord x 𝒱) : modules.obj a ⋙ T.module (a.length + 1) ≅
    atWord _ a ⋙ words.value ⋙ fromPlain χ hχ S
  isHomLift_iso (a : LabelWord x 𝒱) (A : HoHalfTwisted L) :
    (indexFunctor (satakeFamily.proj hχ S)).IsHomLift
      (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (a.length + 1))) ((iso a).hom.app A)
  map_iso {a b : LabelWord x 𝒱} (f : a.Hom b) : modules.map f ≫ (iso a).hom =
    (iso b).hom ≫ Functor.whiskerRight (BundleRead.atWordMap _ f) (words.value ⋙ fromPlain χ hχ S)
  step_iso (a : LabelWord x 𝒱) (A : HoHalfTwisted L) :
    (T.module (a.length + 1)).map ((modules.step a).app A) ≫ (iso a).hom.app (W.obj A) =
      (iso ((LabelWord.mul U).obj a)).hom.app A ≫
        (fromPlain χ hχ S).map ((words.step a).inv.app A)

end Words

section Existence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {BG : Prestack k}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {x : point k ⟶ schemeDeRham X}
  {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] (V : 𝒱ᵒᵖ ⥤ sheafColours BG) [V.Monoidal] {U : 𝒱}

include hH

/-- **Words act on half-twisted crystals** if `W` is the action of the further label at `x`. -/
theorem nonempty_pointWords {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
    {η : classifyingPoints k Hd ⟶ BG.obj} {hS : IsSatakeMap P Pd η S}
    {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
    (hb : IsColourValue hS.1 hG b) {p : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)}
    {z : point k ⟶ tuplesDeRham X (Labels.{u} 0)} (hx : ∀ j, z ≫ Tori.entryPoint X j = x)
    (hz : deRhamMap (withConstant p (squareRootGerbe L)) ≫ Tori.tuplePart (squareRootGerbe L) _ =
      toPoint _ ≫ z) {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (i : (toSheafColours _).obj (hoObj O) ≅ LabelWord.pointValue V U) :
    Nonempty (PointWords hS.1 hG x V U (hoActionAtPoint b p O)) := by
  obtain ⟨hL, -⟩ := leftFibrations_chains (X := X) hH
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  obtain ⟨E⟩ := nonempty_pointEmbedding L z
  obtain ⟨a, ha⟩ := exists_isSheafAction hS.1 hG hL hA O
  obtain ⟨i₀⟩ := E.nonempty_action_iso (hS := hS) hH hb hz ha
  obtain ⟨e, he⟩ := exists_labelColour O i
  obtain ⟨v⟩ := exists_pointValues hH ha i₀ e he
  obtain ⟨w⟩ := LabelWord.exists_actingWords (x := x) V (splitsColours_representationFamily X BG)
    (isColouring_satakeFamily hχ hS.1 hG hL hA) (M := E.functor ⋙ labelledModules hS.1 hG 1)
      (fun f => isHomLift_labelledModules hS.1 hG (E.functor.map f)) v
  exact ⟨⟨z, hx, E, w⟩⟩

variable {V} {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S} {W : HoHalfTwisted L ⥤ HoHalfTwisted L}
  {ℰ : ℕ → Type*} [∀ n, Category* (ℰ n)] {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}}
  {I : ∀ n, HoHalfTwistedProd L (pointsStack X (ULift.{u} (Fin n))) ⥤
    sheafColours ((prodSpaces X (squareRootGerbe L)).space n)}
  (T : BundleRead (prodSpaces X (squareRootGerbe L)) (indexFunctor (satakeFamily.proj hχ S)) Z I)

/-- **The values of words are half-twisted crystals** on bundles with points. -/
theorem PointWords.exists_crystalWords (A : PointWords hS hG x V U W) :
    ∃ D : CrystalWords hS hG x V U W T, D.toPointWords = A := by
  obtain ⟨hL, -⟩ := leftFibrations_chains (X := X) hH
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hG hL
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ)
  have sQ := IsPullback.of_hasPullback (satakeFamily.proj hχ S) (nerveMap PlainOperator.toHecke)
  have hq : IsCoCartesianFibration (plainProj (satakeFamily.proj hχ S)) := .of_isPullback sQ hQ
  have := hQ.1
  have := hq.1
  have := quasicategory_of_innerFibration (satakeFamily.proj hχ S)
  have := quasicategory_of_innerFibration (plainProj (satakeFamily.proj hχ S))
  have hF : KeepsLifts (indexFunctor (plainProj (satakeFamily.proj hχ S)))
      (indexFunctor (satakeFamily.proj hχ S)) PlainOperator.toHecke (fromPlain χ hχ S) :=
    keepsLifts_mapHo hq pullback.condition fun he => hQ.isCoCartesianEdge_app_of_isPullback sQ he
  obtain ⟨D, e, he, hm, hs⟩ := T.exists_wordModules (V := U) (W' := W)
    (N := A.words.value ⋙ fromPlain χ hχ S)
    (fun f => hF.isHomLift (A.words.colourValues.isHomLift_value f))
    (fun a => Functor.isoWhiskerRight (A.words.step a) (fromPlain χ hχ S))
    fun a T => hF.isHomLift ((A.words.isWordStep a).isHomLift T)
  refine ⟨⟨A, D, e, he, hm, fun a B => ?_⟩, rfl⟩
  refine (congrArg (· ≫ (e a).hom.app (W.obj B)) (hs a B)).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ?_))
  exact (congrArg (_ ≫ ·) ((e a).inv_hom_id_app (W.obj B))).trans (Category.comp_id _)

end Existence

end SatakeTheory.MainEquivalence

end
