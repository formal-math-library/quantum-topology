import Canon.Lemmas.SatakeTheory.Existence.InverseImage.SupportedInverse
import Canon.Lemmas.SatakeTheory.Existence.Proofs.SingleCrystals
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.SupportedCrystals

/-!
# Crystals of extraordinary inverse images with support

Let `q` be a smooth map of smooth schemes that has one relative dimension on a closed subset `S` of
the source.  If the sections with support in `S` of the extraordinary inverse images of D-modules
live in one degree, the crystals of these D-modules agree at the points over `S` with the pullbacks
of the crystals along `q`.

## Main results

* `SatakeTheory.IsCrystalComparison.nonempty_restricted_iso`
-/

noncomputable section

universe w w' t u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedCategory
  DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack
  LanglandsTheory LanglandsTheory.CrystalPoint
open ClassicalLanglands (shriekPullback)
open DerivedGeometry.ClosedSupport (pointRange pointRange_subset)
open DerivedGeometry.SmoothCrystals (qcQuasiIso fromKFlat)
open LanglandsSatake (derivedSupportedSections relativeDimensionPart)

namespace SatakeTheory

/-- An object in one degree is bounded below by smaller numbers. -/
theorem isGE_singleFunctor_obj {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] (M : A)
    {m n : ℤ} (h : m ≤ n) : ((singleFunctor A n).obj M).IsGE m :=
  TStructure.t.isGE_of_ge _ m n h

/-- Functors to a derived category with a transformation between them that is bijective on the maps
from some objects agree after a functor that inverts such maps. -/
theorem nonempty_iso_comp_of_single {A A' B C D D' K : Type*} [Category* A] [Abelian A]
    [HasDerivedCategory A] [Category* A'] [Category* B] [Category* C] [Category* D] [Category* D']
    [Category* K] {I : C ⥤ B} {L : B ⥤ A} {M : B ⥤ A'} {T : A' ⥤ A} {R : A' ⥤ D'}
    {E : DerivedCategory A ⥤ D} {P : D' ⥤ D} {m n : ℤ} {G : B ⥤ D} {G' : B ⥤ D'}
    (hG : G = L ⋙ singleFunctor A m ⋙ E) (hG' : G' = M ⋙ R)
    (j : R ⋙ P ≅ T ⋙ singleFunctor A n ⋙ E) {Q : D ⥤ K} {Q' : D' ⥤ K} (hQ : Q' = P ⋙ Q)
    {W : A → Prop}
    (hW : ∀ {X Y : DerivedCategory A} (f : X ⟶ Y) (d : ℤ) [X.IsGE d] [Y.IsGE d],
      (∀ N, W N → ∀ i : ℤ, Function.Bijective fun g : (singleFunctor A i).obj N ⟶ X => g ≫ f) →
        IsIso (Q.map (E.map f)))
    {c : (I ⋙ L) ⋙ singleFunctor A m ⟶ ((I ⋙ M) ⋙ T) ⋙ singleFunctor A n}
    (hc : ∀ N, W N → ∀ (i : ℤ) V, Function.Bijective fun g : (singleFunctor A i).obj N ⟶
      ((I ⋙ L) ⋙ singleFunctor A m).obj V => g ≫ c.app V) :
    Nonempty (I ⋙ G ⋙ Q ≅ I ⋙ G' ⋙ Q') := by
  subst hG hG' hQ
  have (V : C) : IsIso ((E ⋙ Q).map (c.app V)) :=
    have h₁ : (((I ⋙ L) ⋙ singleFunctor A m).obj V).IsGE (min m n) :=
      isGE_singleFunctor_obj _ (min_le_left m n)
    have h₂ : ((((I ⋙ M) ⋙ T) ⋙ singleFunctor A n).obj V).IsGE (min m n) :=
      isGE_singleFunctor_obj _ (min_le_right m n)
    hW (c.app V) (min m n) fun N hN i => hc N hN i V
  have : IsIso (Functor.whiskerRight c (E ⋙ Q)) := (NatTrans.isIso_iff_isIso_app _).2 this
  exact ⟨asIso (Functor.whiskerRight c (E ⋙ Q)) ≪≫
    Functor.isoWhiskerLeft (I ⋙ M) (Functor.isoWhiskerRight j.symm Q)⟩

variable {k : Type u} [Field k] [CharZero k] {X Y : (smoothSeparatedFiniteType k).FullSubcategory}
  [HasDerivedCategory.{t} (DModule X.obj)]
  {E : DerivedCategory (DModule X.obj) ⥤ HoCrystals (schemePrestack X.obj)}
  (hE : IsCrystalComparison X E) (S : Closeds X.obj.left)

include hE

/-- A map of complexes that is bijective on the maps from D-modules supported in a closed subset is
invertible on the crystals at the points over it. -/
theorem IsCrystalComparison.isIso_restrictPoints_of_single {R K : DerivedCategory (DModule X.obj)}
    (c : R ⟶ K) (m : ℤ) [R.IsGE m] [K.IsGE m] (h : ∀ M, dModulesOff X S.compl M → ∀ n : ℤ,
      Function.Bijective fun f : (singleFunctor (DModule X.obj) n).obj M ⟶ R => f ≫ c) :
    IsIso ((hoPullback (restrictPointsι (schemePrestack X.obj) (fun a => pointRange a ⊆ S)
      fun f h => (pointRange_subset f).trans h)).map (E.map c)) :=
  isIso_hoPullback_map_of_single hE
    (fun _ _ _ => ⟨fun _ _ e => ObjectProperty.hom_ext _ e, fun f => ⟨ObjectProperty.homMk f, rfl⟩⟩)
    (Eq.mpr (congrArg (CoversLocus _) (congrArg (fun T => {a | pointRange a ⊆ T})
      (compl_compl (S : Set X.obj.left)))) (coversLocus_restrictPointsι _)) c m h

variable [HasDerivedCategory.{t} (DModule Y.obj)]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y.obj))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X.obj))]
  {E' : DerivedCategory (DModule Y.obj) ⥤ HoCrystals (schemePrestack Y.obj)}

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

/-- **Crystals of extraordinary inverse images with support** are pullbacks of crystals at the
points over the support. -/
theorem IsCrystalComparison.nonempty_restricted_iso (q : X ⟶ Y) [Smooth q.hom.left] {r : ℤ}
    (hr : (S : Set X.obj.left) ⊆ relativeDimensionPart q.hom r)
    (hloc : (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
    (i : transferKFlat q.hom ⋙ (fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E ≅
      ((fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E') ⋙
        (SSet.hoFunctor.map (underlyingPullback ((schemeDeRham k).map q.hom))).toFunctor)
    [QuasiCompact X.obj.hom] {C B : Type*} [Category* C] [Category* B] (I : C ⥤ B)
    {K : B ⥤ DModule X.obj} {K' : B ⥤ DModule Y.obj} {s : ℤ}
    (e : ((I ⋙ K) ⋙ (isQuasicoherentDModule X.obj).ι) ⋙ singleFunctor _ s ≅
      ((I ⋙ K') ⋙ (isQuasicoherentDModule Y.obj).ι) ⋙ singleFunctor _ 0 ⋙
        shriekPullback q.hom ⋙ derivedSupportedSections S (differentialOperatorSheaf X.obj))
    {d m n : ℤ} (hm : d + s = m) (hn : d + -r = n) {G : B ⥤ HoCrystals (schemePrestack X.obj)}
    (hG : G = K ⋙ singleFunctor (DModule X.obj) m ⋙ E)
    {G' : B ⥤ HoCrystals (schemePrestack Y.obj)}
    (hG' : G' = K' ⋙ singleFunctor (DModule Y.obj) n ⋙ E') :
    Nonempty (I ⋙ G ⋙ hoPullback (restrictPointsι (schemePrestack X.obj)
        (fun a => pointRange a ⊆ S) fun f h => (pointRange_subset f).trans h) ≅
      I ⋙ G' ⋙ hoPullback ((restrictPointsι (schemePrestack X.obj) (fun a => pointRange a ⊆ S)
        fun f h => (pointRange_subset f).trans h).comp
          (ofFunctorMap ((Scheme.schemePoints (.of k)).map q.hom)))) := by
  obtain ⟨c, hc⟩ := exists_natTrans_transferDModule q.hom S hr (I ⋙ K') (I ⋙ K) e hm hn
  obtain ⟨j⟩ := nonempty_singleCrystal_pullback_iso q hloc i n
  exact nonempty_iso_comp_of_single hG hG' j (hoPullback_comp _ _).symm
    (hE.isIso_restrictPoints_of_single S) fun A hA => hc A fun x hx =>
      Semipurity.isZero_stalkAb_of_isZeroOn (dModulesOff_iff_isZeroOn.1 hA) hx

end SatakeTheory

end
