import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.ZeroProducts
import Canon.Lemmas.LanglandsTheory.Kashiwara.OfScheme
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.FiniteFibrePoints
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.MonoidalComparison
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.PulledSupport
import Canon.Lemmas.SatakeTheory.Existence.SquareMaps
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.LocusCrystals

/-!
# Crystals on an open and closed part of a scheme

By Kashiwara's theorem a crystal that vanishes off a cut-out locus has the maps of its restriction
to the locus. The points of two complementary open subschemes are such loci, so this holds for a
crystal on a scheme that restricts to zero on one of them.

## Main results

* `SatakeTheory.OneLabel.bijective_crystalPullback_of_cutOut`: maps of crystals on prestacks.
* `SatakeTheory.cutOut_of_isCompl`: complementary open subschemes.
* `SatakeTheory.bijective_colourPullback_of_isCompl`: maps of crystals on schemes.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry
open DerivedGeometry.ClassicalPrestack (ofFunctorMap)
open DerivedGeometry.ClosedSupport (pointRange)
open DerivedGeometry.Prestack (qcohHo schemeDeRham sheafPullback)
open InfinityCat.Operators (isEquivalence_underlyingToColours underlyingToColoursIso)
open LanglandsTheory.CrystalPoint (schemePrestack)
open LanglandsTheory.Kashiwara (CutOut)
open LanglandsSpectral (colourPullback sheafColours toSheafColours sheafTensor
  isSymmetricMonoidalFunctor_pullback)
open SatakeTheory.OneLabel (Crystals crystalPullback ZeroOver)

namespace SatakeTheory

variable {k : Type u} [Field k]

section

variable {E E' P : ClassicalPrestack k} {Φ : E.toBasedCategory ⥤ᵇ P.toBasedCategory}
  {Ψ : E'.toBasedCategory ⥤ᵇ P.toBasedCategory}

variable (Φ) in
/-- The points of a prestack cover their images. -/
theorem coversLocus_range : CoversLocus Φ (Set.range Φ.obj) where
  mem b _ := ⟨b, rfl⟩
  exists_smooth a ha _ p := by
    obtain ⟨b, rfl⟩ := ha
    refine ⟨b, 𝟙 _, ?_⟩
    rw [CategoryTheory.Functor.map_id]
    exact ⟨RingHom.Smooth.id _, p, rfl⟩

variable [CharZero k]

/-- A crystal with pullback zero vanishes at the images of the points. -/
theorem OneLabel.zeroOver_of_isZero_crystalPullback {N : Crystals P}
    (hN : IsZero ((crystalPullback Φ).obj N)) : ZeroOver (Set.range Φ.obj) N := fun y hy n => by
  obtain ⟨b, hb⟩ := hy
  obtain ⟨z, rfl, -⟩ := LanglandsTheory.exists_dgPoint_lift _ y hb
  exact (homologyVanishes_crystalPullback_iff Φ N z n).1
    ((LanglandsTheory.isZero_iff_forall_homologyVanishes _).1 hN z n)

/-- **Maps of crystals out of a crystal that vanishes off a cut-out locus** are maps on the points
of the locus. -/
theorem OneLabel.bijective_crystalPullback_of_cutOut
    (h : CutOut P (Set.range Φ.obj) (Set.range Ψ.obj))
    (hff : ∀ a b, Function.Bijective (Φ.map : (a ⟶ b) → _)) {M N : Crystals P}
    (hM : IsZero ((crystalPullback Ψ).obj M)) :
    Function.Bijective ((crystalPullback Φ).map : (M ⟶ N) → _) :=
  (coversLocus_range Φ).bijective_hoPullback_map (fun a b _ => hff a b) h
    (mem_zeroCrystals_iff.2 (zeroOver_of_isZero_crystalPullback hM))

/-- If pullback is bijective on maps out of the sheaves that pull back to zero along another map,
then so it is on the monoidal homotopy categories. -/
theorem bijective_colourPullback_of_forall_isZero {X Y Z : Prestack k} {φ : X ⟶ Y} {ψ : Z ⟶ Y}
    (h : ∀ M N : qcohHo.obj (.op Y), IsZero ((sheafPullback ψ).obj M) →
      Function.Bijective ((sheafPullback φ).map : (M ⟶ N) → _))
    {F : sheafColours Y} (hF : IsZero ((colourPullback ψ).obj F)) (G : sheafColours Y) :
    Function.Bijective ((colourPullback φ).map : (F ⟶ G) → _) := by
  have (W : Prestack k) : (toSheafColours W).IsEquivalence :=
    isEquivalence_underlyingToColours (sheafTensor W)
  let e := (toSheafColours Y).objObjPreimageIso F
  have hN : IsZero ((sheafPullback ψ).obj ((toSheafColours Y).objPreimage F)) :=
    IsZero.of_full_of_faithful_of_isZero (toSheafColours Z) _
      (hF.of_iso (((underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback ψ)).app _).symm ≪≫
        (colourPullback ψ).mapIso e))
  exact bijective_map_of_square (F := toSheafColours Y) (F' := toSheafColours X)
    (T := sheafPullback φ) (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback φ))
    (h _ _ hN) e.symm ((toSheafColours Y).objObjPreimageIso G).symm

end

section

variable {A T T' : Over (Spec (.of k))} (i : T ⟶ A) (j : T' ⟶ A) [IsOpenImmersion i.left]
  [IsOpenImmersion j.left]

/-- The points of an open subscheme are the points of the scheme with image in it. -/
theorem range_ofFunctorMap_obj :
    Set.range (ofFunctorMap ((Scheme.schemePoints (.of k)).map i)).obj =
      {a | pointRange a ⊆ Set.range i.left} := by
  refine Set.Subset.antisymm ?_ fun a ha => ?_
  · rintro _ ⟨b, rfl⟩ _ ⟨x, rfl⟩
    exact ⟨(b.2 : _ ⟶ T).left x, rfl⟩
  · let x : _ ⟶ A := a.2
    have h := IsOpenImmersion.lift_fac i.left x.left ha
    exact ⟨⟨a.1, Over.homMk (IsOpenImmersion.lift i.left x.left ha) ((congrArg (_ ≫ ·)
      (Over.w i)).symm.trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ A.hom) h).trans
        (Over.w x))))⟩, congrArg (Sigma.mk a.1) (Over.OverMorphism.ext h)⟩

/-- **The points of complementary open subschemes** are cut out. -/
theorem cutOut_of_isCompl [IsSeparated A.hom] [LocallyOfFiniteType A.hom] [QuasiCompact A.hom]
    (h : IsCompl (Set.range i.left) (Set.range j.left)) :
    CutOut (schemePrestack A)
      (Set.range (ofFunctorMap ((Scheme.schemePoints (.of k)).map i)).obj)
      (Set.range (ofFunctorMap ((Scheme.schemePoints (.of k)).map j)).obj) := by
  rw [range_ofFunctorMap_obj, range_ofFunctorMap_obj, ← h.symm.compl_eq]
  exact LanglandsTheory.Kashiwara.cutOut_pointRange A.hom j.left.isOpenEmbedding.isOpen_range

end

/-- **Maps of crystals on an open and closed part**: a crystal that restricts to zero on the
complement has the maps of its restriction to the part. -/
theorem bijective_colourPullback_of_isCompl [CharZero k]
    {A T T' : (smoothSeparatedFiniteType k).FullSubcategory} (i : T ⟶ A) (j : T' ⟶ A)
    [IsOpenImmersion i.hom.left] [IsOpenImmersion j.hom.left]
    (h : IsCompl (Set.range i.hom.left) (Set.range j.hom.left))
    {F : sheafColours ((schemeDeRham k).obj A.obj)}
    (hF : IsZero ((colourPullback ((schemeDeRham k).map j.hom)).obj F))
    (G : sheafColours ((schemeDeRham k).obj A.obj)) :
    Function.Bijective fun f : F ⟶ G => (colourPullback ((schemeDeRham k).map i.hom)).map f := by
  obtain ⟨_, _, _⟩ := A.property
  have : Mono i.hom := Over.mono_of_mono_left _
  exact bijective_colourPullback_of_forall_isZero (fun _ _ =>
    OneLabel.bijective_crystalPullback_of_cutOut (cutOut_of_isCompl i.hom j.hom h)
      (LanglandsTheory.bijective_map_ofFunctorMap _ fun _ _ _ => (cancel_mono i.hom).1)) hF G

end SatakeTheory

end
