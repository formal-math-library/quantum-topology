import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.OpenPushforward
import Canon.Lemmas.LanglandsTheory.Kashiwara.Proofs.Devissage
import Canon.Lemmas.MainEquivalence.Reducible.FunctionLoci
import Canon.Lemmas.SatakeTheory.DisjointAction.SubprestackTransport

/-!
# Parts of the de Rham prestack of an affine scheme

A subfunctor of the points of an affine scheme that is seen on reduced algebras is a part of the de
Rham prestack. So the de Rham prestack of the quotient by a function is the part over its zeros, and
that of the localisation is the part where it is invertible. The second part is affine, also over
every prestack.

## Main results

* `SatakeTheory.MainEquivalence.exists_iso_functorDeRham`,
  `SatakeTheory.MainEquivalence.exists_iso_specDeRham`: subfunctors as parts.
* `SatakeTheory.MainEquivalence.exists_iso_of_isPullback`: base change.
* `SatakeTheory.MainEquivalence.isAffineMorphism_dgPointsMap_units`: affineness.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet AlgebraicGeometry
  DerivedGeometry InfinityCat

noncomputable section

namespace SatakeTheory.MainEquivalence

open DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara
open LanglandsTheory.CrystalPoint

/-- The image of a discrete left fibration is spanned by the images of vertices. -/
theorem range_eq_fullSubcomplex {X Y : SSet.{u}} {f : X ⟶ Y} (hf : IsDiscreteLeftFibration f)
    {S : Set (Y _⦋0⦌)} (h : Set.range (f.app (op ⦋0⦌)) = S) :
    Subcomplex.range f = InfinityCat.fullSubcomplex Y S := by
  refine le_antisymm (range_le_fullSubcomplex f fun z => h ▸ ⟨z, rfl⟩) ?_
  rintro ⟨⟨n⟩⟩ x hx
  obtain ⟨z, hz⟩ := h.superset (hx (SimplexCategory.const ⦋0⦌ _ 0))
  obtain ⟨y, ⟨hy, -⟩, -⟩ := hf n x z hz
  exact ⟨y, hy⟩

section Parts

variable {k : Type u} [CommRing k]

/-- **A subfunctor seen on reduced algebras** gives a part of the de Rham prestack. -/
theorem exists_iso_functorDeRham {F F' : CommAlgCat.{u} k ⥤ Type u} (α : F' ⟶ F) [Mono α]
    {S : Set (ofFunctor F).obj}
    (hS : ∀ a b, SSet.Edge a b → a ∈ deRhamSet (ofFunctor F) S → b ∈ deRhamSet (ofFunctor F) S)
    (h : ∀ z : (ofFunctor F).obj, _root_.IsReduced z.1 → (z ∈ S ↔ z.2 ∈ Set.range (α.app z.1))) :
    ∃ e : (functorDeRham k).obj F' ≅ subprestack ((functorDeRham k).obj F) hS,
      e.hom ≫ subprestackMap _ hS = (functorDeRham k).map α := by
  let β := Hom.points ((functorDeRham k).map α)
  have := mono_points_functorDeRham α
  have hβ : IsDiscreteLeftFibration β :=
    IsDiscreteLeftFibration.of_comp (isDiscreteLeftFibration_functorDeRham F)
      ((Hom.points_proj ((functorDeRham k).map α)).symm ▸ isDiscreteLeftFibration_functorDeRham F')
  have sq := isPullback_deRhamPoints (ofFunctorMap α)
  have hR : Set.range (β.app (op ⦋0⦌)) = deRhamSet (ofFunctor F) S := by
    refine Set.ext fun x => Iff.trans ?_ (h _ (isReduced_obj_deRhamPoints x)).symm
    constructor
    · rintro ⟨z, rfl⟩
      have hz := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋0⦌)) z
      exact (congrArg (fun w => (nerveEquiv w).2 ∈ Set.range (α.app (nerveEquiv w).1)) hz).mp
        ⟨(nerveEquiv ((ofFunctor F').deRhamPoints.app _ z)).2, rfl⟩
    · rintro ⟨y, hy⟩
      obtain ⟨z, -, hz⟩ := Types.exists_of_isPullback
        (sq.map ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌)))
        ((nerveEquiv (C := (ofFunctor F').obj)).symm ⟨_, y⟩) x
        (nerveEquiv.injective (congrArg (Sigma.mk _) hy :))
      exact ⟨z, hz⟩
  let j := (InfinityCat.fullSubcomplex ((functorDeRham k).obj F).points
    (deRhamSet (ofFunctor F) S)).ι
  obtain ⟨e, he⟩ := DisjointAction.exists_iso_of_range_eq β j
    ((range_eq_fullSubcomplex hβ hR).trans (Subfunctor.range_ι _).symm)
  refine ⟨ObjectProperty.isoMk _ (Over.isoMk e ?_), ObjectProperty.hom_ext _
    (Over.OverMorphism.ext he)⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ((functorDeRham k).obj F).proj)
    he).trans (Hom.points_proj ((functorDeRham k).map α)))

/-- The de Rham prestack of a second algebra as a part of that of the given one. -/
theorem exists_iso_specDeRham {A A' : CommAlgCat.{u} k} (l : A ⟶ A') [Epi l]
    {S : Set (spectrumPoints A).obj}
    (hS : ∀ a b, SSet.Edge a b → a ∈ deRhamSet (spectrumPoints A) S →
      b ∈ deRhamSet (spectrumPoints A) S) (h : ∀ z, z ∈ S ↔ ∃ g, l ≫ g = pointHom z) :
    ∃ e : (functorDeRham k).obj _ ≅ subprestack (spectrumPoints A).deRham hS,
      e.hom ≫ subprestackMap _ hS = (functorDeRham k).map (specPointsMap l) :=
  exists_iso_functorDeRham _ hS fun z _ => (h z).trans (mem_range_specPointsMap_iff l z).symm

/-- **Base change of the inclusion of a part.** -/
theorem exists_iso_of_isPullback {Y Z U V : Prestack k} {P : Set (Z.points _⦋0⦌)}
    (hP : ∀ a b, SSet.Edge a b → a ∈ P → b ∈ P) {a : Y ⟶ Z} (e : Y ≅ subprestack Z hP)
    (he : e.hom ≫ subprestackMap Z hP = a) {f : V ⟶ Y} {b : V ⟶ U} {p : U ⟶ Z}
    (sq : IsPullback (Hom.points b) (Hom.points f) (Hom.points p) (Hom.points a)) :
    ∃ j : V ≅ subprestack U (subprestack.preimage_closed hP p), j.hom ≫ subprestackMap U _ = b := by
  have hb' := (subprestack.isPullback_map hP p).flip
  have : IsIso e.hom.hom.left :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map e.hom))
  have sq' : IsPullback b.hom.left (f ≫ e.hom).hom.left p.hom.left
      (subprestackMap Z hP).hom.left :=
    IsPullback.of_iso sq (Iso.refl _) (Iso.refl _) (asIso e.hom.hom.left) (Iso.refl _) (by simp)
      (by simp) (by simp) (by subst he; simp; rfl)
  have hi := sq'.isoIsPullback_hom_fst _ _ hb'
  exact ⟨ObjectProperty.isoMk _ (Over.isoMk (sq'.isoIsPullback _ _ hb')
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ U.proj) hi).trans (Hom.points_proj b)))),
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext hi)⟩

end Parts

variable {k : Type u} [Field k] [CharZero k]

/-- **The preimages of an affine part** are affine. -/
theorem isAffineMorphism_dgPointsMap_preimage {Q Y Z : Prestack k} {P : Set (Z.points _⦋0⦌)}
    {hP : ∀ a b, SSet.Edge a b → a ∈ P → b ∈ P} {a : Y ⟶ Z} (e : Y ≅ subprestack Z hP)
    (he : e.hom ≫ subprestackMap Z hP = a) (haff : IsAffineMorphism (dgPointsMap a)) (t : Q ⟶ Z)
    (ht : SSet.leftFibrations (Hom.points t)) :
    IsAffineMorphism (dgPointsMap (subprestackMap Q (subprestack.preimage_closed hP t))) := by
  have := quasicategory_dgPoints Q
  have := quasicategory_dgPoints Z
  let b := subprestack.map hP t (subprestack.preimage_closed hP t) (fun _ hx => hx)
  have : IsIso e.hom.hom.left :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map e.hom))
  have hw : (b ≫ e.inv) ≫ a = subprestackMap Q (subprestack.preimage_closed hP t) ≫ t := by
    rw [← he, Category.assoc, Iso.inv_hom_id_assoc]
    exact subprestack.map_ι hP t _ _
  have h₁ : e.inv.hom.left ≫ a.hom.left = (subprestackMap Z hP).hom.left := by
    subst he
    exact congrArg (fun f => f.hom.left) (e.inv_hom_id_assoc _)
  have sq : IsPullback (Hom.points (b ≫ e.inv))
      (Hom.points (subprestackMap Q (subprestack.preimage_closed hP t)))
      (Hom.points a) (Hom.points t) :=
    IsPullback.of_iso (subprestack.isPullback_map hP t) (Iso.refl _)
      ((ObjectProperty.ι _ ⋙ Over.forget _).mapIso e.symm) (Iso.refl _) (Iso.refl _)
      (Category.id_comp _).symm ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans h₁.symm) ((Category.comp_id _).trans (Category.id_comp _).symm)
  exact haff.of_isPullback (isPullback_dgPointsMap_of_points sq hw)
    (leftFibrations_dgPointsMap t ht)

/-- **The part where a function is invertible is affine**, over every prestack. -/
theorem isAffineMorphism_dgPointsMap_units {A : CommAlgCat.{u} k} (f : A) {Q : Prestack k}
    (t : Q ⟶ (spectrumPoints A).deRham) :
    IsAffineMorphism (dgPointsMap (subprestackMap Q
      (subprestack.preimage_closed (cutOut_zeros f).deRhamSet_open_closed t))) := by
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  let X := (algSpec (CommRingCat.of k)).obj (op A)
  have : IsSeparated X.hom := inferInstanceAs (IsSeparated (AlgebraicGeometry.Spec.map _))
  let W : X.left.Opens := PrimeSpectrum.basicOpen (f : (A : Type u))
  have hW : IsAffineOpen W := IsAffineOpen.Spec_basicOpen (R := CommRingCat.of A) f
  have := mono_schemePoints_openι W
  obtain ⟨e, he⟩ := exists_iso_functorDeRham
    ((Scheme.schemePoints (CommRingCat.of k)).map (openι W)) (cutOut_zeros f).deRhamSet_open_closed
    fun z _ => (mem_units_iff f z).trans (mem_pointsIn_iff_exists W z.2)
  exact isAffineMorphism_dgPointsMap_preimage e he
    (LanglandsTheory.isAffineMorphism_dgPointsMap_functorDeRham _ (isEquivalence_toAnimated k)
      (exists_isInitial_elementsFibre_openι W hW)) t
    ((isDiscreteLeftFibration_functorDeRham _).leftFibrations_of_comp (Hom.points_proj t)
      Q.property)

end SatakeTheory.MainEquivalence

end
