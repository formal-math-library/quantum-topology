import Canon.Lemmas.SatakeTheory.Existence.DirectImage.UniversalArrow
import Canon.Lemmas.SatakeTheory.Existence.InverseImage.EmbeddingUnit
import Canon.Lemmas.SatakeTheory.Existence.InverseImage.SupportedShriek

/-!
# Quasi-coherent extraordinary inverse images with support

Let the sections with support in a closed subset of the extraordinary inverse images of D-modules
along a smooth map be quasi-coherent D-modules in one degree.  They map to the inverse images, and
quasi-coherent modules with this support have the same maps to both.

## Main results

* `SatakeTheory.exists_natTrans_singleFunctor`: transformations between modules in one degree, from
  those of their images under an exact functor.
* `SatakeTheory.exists_natTrans_transferDModule`
-/

noncomputable section

universe w w' t u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace ClassicalLanglands DerivedCategory
  LanglandsSatake DerivedGeometry

namespace SatakeTheory

section

variable {C D D' : Type*} [Category* C] [Category* D] [Category* D'] (J : D ⥤ D')

/-- A transformation between the images of two functors comes from one between them, if the functor
that takes the images is bijective on the maps involved. -/
theorem exists_natTrans_of_bijective_map {F G : C ⥤ D}
    (hJ : ∀ X Y, Function.Bijective (J.map : (F.obj X ⟶ G.obj Y) → _)) (γ : F ⋙ J ⟶ G ⋙ J) :
    ∃ c : F ⟶ G, ∀ X, J.map (c.app X) = γ.app X := by
  choose c hc using fun X => (hJ X X).2 (γ.app X)
  refine ⟨{ app := c, naturality X Y f := (hJ X Y).1 ?_ }, hc⟩
  rw [J.map_comp, J.map_comp, hc, hc]
  exact γ.naturality f

/-- Composition with a map is bijective if it is so with its image. -/
theorem bijective_comp_of_bijective_map {A X Y : D} {A' X' Y' : D'} (a : J.obj A ≅ A')
    (x : J.obj X ≅ X') (y : J.obj Y ≅ Y') (hX : Function.Bijective (J.map : (A ⟶ X) → _))
    (hY : Function.Bijective (J.map : (A ⟶ Y) → _)) {c : X ⟶ Y} {γ : X' ⟶ Y'}
    (h : J.map c = x.hom ≫ γ ≫ y.inv) (hγ : Function.Bijective fun f : A' ⟶ X' => f ≫ γ) :
    Function.Bijective fun f : A ⟶ X => f ≫ c := by
  let α := (Equiv.ofBijective _ hX).trans (a.homCongr x)
  let β := (Equiv.ofBijective _ hY).trans (a.homCongr y)
  refine (Function.Bijective.of_comp_iff' β.bijective _).1 ?_
  refine Eq.mpr (congrArg Function.Bijective (funext fun f => ?_)) (hγ.comp α.bijective)
  simp [α, β, h]

end

/-- The image of modules in one degree, shifted. -/
def mapSingleShiftFunctorIso {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] (j : A ⥤ B) [j.Additive]
    [PreservesFiniteLimits j] [PreservesFiniteColimits j] {m n d : ℤ} (h : d + n = m) :
    singleFunctor A m ⋙ j.mapDerivedCategory ⋙ shiftFunctor _ d ≅ j ⋙ singleFunctor B n :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (j.mapDerivedCategorySingleFunctor m) (shiftFunctor _ d) ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft j ((singleFunctors B).shiftIso d n m h)

/-- **Lifts of transformations between modules in one degree**, along an exact functor that is
bijective on the maps of bounded complexes: they are bijective on the same maps. -/
theorem exists_natTrans_singleFunctor {A B B' C C' D : Type*} [Category* A] [Category* B]
    [Category* B'] [Category* C] [Category* C'] [Category* D] [Abelian B] [Abelian B']
    [HasDerivedCategory B] [HasDerivedCategory B'] (i : B ⥤ B') [i.Additive]
    [PreservesFiniteLimits i] [PreservesFiniteColimits i]
    (hi : ∀ {M N : DerivedCategory B}, TStructure.t.bounded M → TStructure.t.bounded N →
      Function.Bijective (i.mapDerivedCategory.map : (M ⟶ N) → _))
    {L : A ⥤ B} {M : A ⥤ C} {T : C ⥤ B} {j : C ⥤ C'} {S : C' ⥤ D} {P P' : D ⥤ DerivedCategory B'}
    {s r : ℤ} (e : (L ⋙ i) ⋙ singleFunctor B' s ≅ (M ⋙ j) ⋙ S ⋙ P)
    (e' : j ⋙ S ⋙ P' ≅ (T ⋙ i) ⋙ singleFunctor B' r) (σ : P ⟶ P') {d m n : ℤ} (hm : d + s = m)
    (hn : d + r = n) :
    ∃ c : L ⋙ singleFunctor B m ⟶ (M ⋙ T) ⋙ singleFunctor B n, ∀ K V,
      (∀ q, Function.Bijective fun f : (singleFunctor B' q).obj (i.obj K) ⟶
        P.obj (S.obj (j.obj (M.obj V))) => f ≫ σ.app _) → ∀ q,
      Function.Bijective fun f : (singleFunctor B q).obj K ⟶ (L ⋙ singleFunctor B m).obj V =>
        f ≫ c.app V := by
  let J := i.mapDerivedCategory ⋙ shiftFunctor (DerivedCategory B') d
  have hJ (X Y : B) (p q : ℤ) : Function.Bijective
      (J.map : ((singleFunctor _ p).obj X ⟶ (singleFunctor _ q).obj Y) → _) :=
    ((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor _ _)).map_bijective _ _).comp
      (hi (bounded_singleFunctor_obj p X) (bounded_singleFunctor_obj q Y))
  let x : (L ⋙ singleFunctor B m) ⋙ J ≅ (M ⋙ j) ⋙ S ⋙ P :=
    Functor.isoWhiskerLeft L (mapSingleShiftFunctorIso i hm) ≪≫ e
  let y : ((M ⋙ T) ⋙ singleFunctor B n) ⋙ J ≅ (M ⋙ j) ⋙ S ⋙ P' :=
    Functor.isoWhiskerLeft (M ⋙ T) (mapSingleShiftFunctorIso i hn) ≪≫
      Functor.isoWhiskerLeft M e'.symm
  obtain ⟨c, hc⟩ := exists_natTrans_of_bijective_map J (F := L ⋙ singleFunctor B m)
    (G := (M ⋙ T) ⋙ singleFunctor B n) (fun V W => hJ _ _ _ _)
    (x.hom ≫ Functor.whiskerLeft ((M ⋙ j) ⋙ S) σ ≫ y.inv)
  exact ⟨c, fun K V h q => bijective_comp_of_bijective_map J
    ((mapSingleShiftFunctorIso i (add_sub_cancel d q)).app K) (x.app V) (y.app V) (hJ _ _ _ _)
    (hJ _ _ _ _) (hc V) (h _)⟩

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [Smooth Y.hom] (q : X ⟶ Y) [Smooth q.left]

/-- The inverse image of quasi-coherent modules along a smooth map, in one degree. -/
theorem nonempty_derivedInverseImage_single_iso (r : ℤ) :
    Nonempty ((isQuasicoherentDModule Y).ι ⋙ singleFunctor _ 0 ⋙ derivedInverseImage q ⋙
      shiftFunctor _ r ≅
        (transferDModule q ⋙ (isQuasicoherentDModule X).ι) ⋙ singleFunctor _ (-r)) := by
  have hflat := isStalkFlat_transferBimodule q
  have := hflat.preservesFiniteLimits_sheafTensorOnSheaves
  have := hflat.preservesFiniteColimits_sheafTensorOnSheaves
  exact ⟨Functor.isoWhiskerLeft (isQuasicoherentDModule Y).ι (Functor.isoWhiskerLeft _
    (Functor.isoWhiskerRight (RelativeBimodule.derivedTensorIsoOfExact (constantsHom Y)
      (transferBimodule q)) _) ≪≫ mapSingleShiftFunctorIso _ (add_neg_cancel r)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((isQuasicoherentDModule X).liftCompιIso _ _).symm
      (singleFunctor _ (-r))⟩

variable [Smooth X.hom] [IsSeparated X.hom] [QuasiCompact X.hom]
  [HasDerivedCategory.{t} (DModule X)] (E : Closeds X.left) {r : ℤ}
  (hr : (E : Set X.left) ⊆ relativeDimensionPart q r)

include hr

/-- **Modules that are the extraordinary inverse images with support**, in one degree, map to the
inverse images, if the map has one relative dimension on the support. -/
theorem exists_natTrans_transferDModule {C : Type*} [Category* C] (M : C ⥤ DModule Y)
    (L : C ⥤ DModule X) {s : ℤ}
    (e : (L ⋙ (isQuasicoherentDModule X).ι) ⋙ singleFunctor _ s ≅
      (M ⋙ (isQuasicoherentDModule Y).ι) ⋙ singleFunctor _ 0 ⋙ shriekPullback q ⋙
        derivedSupportedSections E (differentialOperatorSheaf X))
    {d m n : ℤ} (hm : d + s = m) (hn : d + -r = n) :
    ∃ c : L ⋙ singleFunctor (DModule X) m ⟶ (M ⋙ transferDModule q) ⋙ singleFunctor (DModule X) n,
      ∀ A : DModule X, (∀ x ∉ E, IsZero ((SheafOfModules.stalkAb _ x).obj A.obj)) → ∀ i V,
        Function.Bijective fun f : (singleFunctor (DModule X) i).obj A ⟶
          (L ⋙ singleFunctor (DModule X) m).obj V => f ≫ c.app V := by
  obtain ⟨σ, hσ⟩ := exists_supportedShriek_toInverseImage q E hr
  obtain ⟨e'⟩ := nonempty_derivedInverseImage_single_iso q r
  obtain ⟨c, hc⟩ := exists_natTrans_singleFunctor (B := DModule X) (isQuasicoherentDModule X).ι
    bijective_map_dModule e e' σ hm hn
  exact ⟨c, fun A hA i V => hc A V (fun n => hσ A.obj hA n _) i⟩

end SatakeTheory

end
