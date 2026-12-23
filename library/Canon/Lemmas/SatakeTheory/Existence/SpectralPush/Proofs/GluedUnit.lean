import Canon.Lemmas.InfinityCat.StableSections.SectionsOverZero
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.CompactUnit
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.GluedObject
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.SectionsOffSieve

/-!
# Compact unit sheaves glue

Let `w : W ⟶ S` be parameters for a family of modules, with finitely many affine parts and a
simplicial subset `Z`, such that a sheaf that is zero on the affine parts is zero at the ends of
all simplices outside `Z`.  Such a sheaf is the extension by zero of its restriction to `Z`, so
the unit sheaf on `W` is compact as soon as those on the affine parts and on `Z` are.

## Main results

* `SatakeTheory.isZero_hoObj_sheaves_iff`: a sheaf is zero exactly when its values are.
* `SatakeTheory.HasCompactUnit.of_kernel`: the unit sheaf is compact.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.MarkedPair InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.FamilySheaves
open DerivedGeometry
open scoped Cardinal

noncomputable section

namespace SatakeTheory

/-- Right adjoints between categories with a zero object keep zero objects. -/
theorem isZero_obj_of_rightAdjoint {A B : Type*} [Category A] [Category B]
    [Limits.HasZeroObject A] {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R) {Y : B} (hY : Limits.IsZero Y) :
    Limits.IsZero (R.obj Y) := by
  have hT : Limits.IsTerminal (R.obj Y) := Limits.IsTerminal.ofUniqueHom
    (fun X => adj.homEquiv X Y (hY.from_ _))
    fun X m => (adj.homEquiv X Y).symm.injective (hY.eq_of_tgt _ _)
  exact (Limits.isZero_zero A).of_iso (hT.uniqueUpToIso Limits.HasZeroObject.zeroIsTerminal)

/-- Left adjoints between categories with a zero object keep zero objects. -/
theorem isZero_obj_of_leftAdjoint {A B : Type*} [Category A] [Category B]
    [Limits.HasZeroObject B] {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R) {X : A} (hX : Limits.IsZero X) :
    Limits.IsZero (L.obj X) := by
  have hI : Limits.IsInitial (L.obj X) := Limits.IsInitial.ofUniqueHom
    (fun Y => (adj.homEquiv X Y).symm (hX.to_ _))
    fun Y m => (adj.homEquiv X Y).injective (hX.eq_of_src _ _)
  exact (Limits.isZero_zero B).of_iso (hI.uniqueUpToIso Limits.HasZeroObject.zeroIsInitial)

/-- Naturally equivalent functors have isomorphic values. -/
theorem nonempty_iso_hoObj {A B : SSet.{u}} [Quasicategory A] [Quasicategory B] {f g : A ⟶ B}
    (h : AreNaturallyEquivalent f g) (x : A _⦋0⦌) :
    Nonempty (hoObj (f.app _ x) ≅ hoObj (g.app _ x)) :=
  ⟨h.nonempty_iso_hoFunctor.some.app (hoObj x)⟩

/-- Whether two morphisms have one image depends on the composite map only. -/
theorem map_map_eq_of_comp_eq {A B B' C : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C} {f' : A ⟶ B'}
    {g' : B' ⟶ C} (h : f ≫ g = f' ≫ g') {x y : A _⦋0⦌} {a b : hoObj x ⟶ hoObj y}
    (hab : (hoFunctor.map f').toFunctor.map a = (hoFunctor.map f').toFunctor.map b) :
    (hoFunctor.map g).toFunctor.map ((hoFunctor.map f).toFunctor.map a) =
      (hoFunctor.map g).toFunctor.map ((hoFunctor.map f).toFunctor.map b) := by
  have e := congrArg Cat.Hom.toFunctor ((hoFunctor.map_comp f g).symm.trans
    ((congrArg hoFunctor.map h).trans (hoFunctor.map_comp f' g')))
  refine (Functor.congr_hom e a).trans (Eq.trans ?_ (Functor.congr_hom e b).symm)
  exact congrArg (fun c => eqToHom _ ≫ (hoFunctor.map g').toFunctor.map c ≫ eqToHom _) hab

variable {M S W : SSet.{u + 1}} {p : M ⟶ S ⊗ NFin.{u + 1}} [Quasicategory S]
  {hp : IsModuleFamily p}

include hp in
/-- The sheaves whose values are zero are the zero objects. -/
theorem isZero_hoObj_sheaves_iff (w : W ⟶ S) (N : (underlyingQCat (sheaves hp.family w)).obj _⦋0⦌) :
    Limits.IsZero (hoObj N) ↔ ∀ y : W _⦋0⦌, IsFibreZero (oneProj p)
      ((sectionsFamily p w).app _ (y, (sectionsIso hp.family w).inv.app _ N)) := by
  have : Quasicategory (underlyingQCat (sheaves hp.family w)).obj :=
    (underlyingQCat (sheaves hp.family w)).property
  have hq := hp.isCoCartesianFibration_one
  rw [← isZeroVertex_sectionsOver_iff hq (fun s => (hp.isStableCategory_fibre s).exists_zero)
    (isFibreZero_of_isCoCartesianEdge hq fun f => by
      obtain ⟨F, hF, -, hz⟩ := hp.exists_transport f
      exact ⟨F, hF, hz⟩)]
  obtain ⟨z, hz⟩ := (hp.isStableCategory_sheaves w).exists_zero
  refine ⟨fun h => isZeroVertex_app_iso (sectionsIso hp.family w).symm
    (isZeroVertex_of_iso ((isZero_hoObj hz).iso h) hz), fun h => ?_⟩
  have h' := isZero_hoObj (isZeroVertex_app_iso (sectionsIso hp.family w) h)
  exact cast (congrArg (fun x => Limits.IsZero (hoObj x))
    ((sectionsIso hp.family w).inv_hom_id_app_apply (op ⦋0⦌) N)) h'

/-- **Compact unit sheaves glue.** -/
theorem HasCompactUnit.of_kernel {w : W ⟶ S} (hw : leftFibrations w) {ι : Type} [Finite ι]
    {V : ι → SSet.{u + 1}} {j : ∀ a, V a ⟶ W} [∀ a, Mono (j a)] (hj : ∀ a, leftFibrations (j a))
    (haff : ∀ a, IsAffineMorphism (j a)) (hV : ∀ a, HasCompactUnit hp (j a ≫ w))
    {Z : SSet.{u + 1}} (i : Z ⟶ W) [Mono i] (hZ : HasCompactUnit hp (i ≫ w))
    (hzero : ∀ N : (sectionsOver (oneProj p) w : SSet.{u + 1}) _⦋0⦌,
      (∀ a (y : (V a) _⦋0⦌), IsFibreZero (oneProj p)
        ((sectionsFamily p w).app _ ((j a).app _ y, N))) →
      ∀ (m : ℕ) (κ : W _⦋m⦌), κ ∉ (Subcomplex.range i).obj (op ⦋m⦌) →
        IsFibreZero (oneProj p) ((sectionsFamily p w).app _
          (W.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op κ, N))) :
    HasCompactUnit hp w := by
  have := hw.innerFibration
  have : Quasicategory W := quasicategory_of_innerFibration w
  have hQ : ∀ {L : SSet.{u + 1}} (z : L ⟶ S),
      Quasicategory (underlyingQCat (sheaves hp.family z)).obj := fun z =>
    (underlyingQCat (sheaves hp.family z)).property
  have h₀ : ∀ {L : SSet.{u + 1}} (z : L ⟶ S), Limits.HasZeroObject
      ((truncation 2).obj (underlyingQCat (sheaves hp.family z)).obj).HomotopyCategory := fun z =>
    have := hQ z
    hasZeroObject_hoFunctor (C := (underlyingQCat (sheaves hp.family z)).obj)
      (hp.isStableCategory_sheaves z).exists_zero
  choose G adj hmono hext hG hval using fun a => hp.exists_affinePushforward hw (hj a) (haff a)
  intro e he
  have hunit : ∀ {L : SSet.{u + 1}} (z : L ⟶ W) (h : HasCompactUnit hp (z ≫ w)),
      SSet.IsCardinalCompact.{u} ℵ₀ ((pullbackFunctor hp.family z (rfl : z ≫ w = _)).hom.app _ e) ∧
        ∀ d : (underlyingQCat (sheaves hp.family (z ≫ w))).obj _⦋0⦌, Small.{u}
          (hoObj ((pullbackFunctor hp.family z (rfl : z ≫ w = _)).hom.app _ e) ⟶ hoObj d) := by
    intro L z h
    obtain ⟨e', he'⟩ := Operators.exists_unitObject (sheaves hp.family (z ≫ w))
    obtain ⟨i⟩ := Operators.nonempty_iso_app_of_isUnitObject
      (isSymmetricMonoidalFunctor_pullback hp.family z (rfl : z ≫ w = _)) he he'
    have : Quasicategory (underlyingQCat (sheaves hp.family (z ≫ w))).obj :=
      (underlyingQCat (sheaves hp.family (z ≫ w))).property
    refine ⟨isCardinalCompact_of_retract ⟨i.hom, i.inv, i.hom_inv_id⟩ (h e' he').1, fun d => ?_⟩
    have := (h e' he').2 d
    exact small_map (Iso.homCongr i (Iso.refl (hoObj d)))
  refine isCardinalCompact_of_kernel (hp.isStableCategory_sheaves _)
    (fun a => hp.isStableCategory_sheaves _) (hp.isStableCategory_sheaves _)
    (hp.isCocomplete_sheaves _) (fun a => hp.isCocomplete_sheaves _) (hp.isCocomplete_sheaves _)
    adj hG (fun a => (adj a).isInvertibleTransformation_counit_iff_fullyFaithful.1
      (hmono a inferInstance)) (fun a b N hN => ?_)
    (m := pullbackFunctor hp.family i (rfl : i ≫ w = _))
    (hp.preservesSmallColimits_pullbackFunctor i rfl) (fun a => hunit (j a) (hV a)) (hunit i hZ)
    fun N hN a b hab => ?_
  · have hsq : IsPullback (Limits.pullback.fst (j a) (j b)) (Limits.pullback.snd (j a) (j b)) (j a)
      (j b) := IsPullback.of_hasPullback _ _
    have := (hj b).innerFibration
    have : Quasicategory (V b) := quasicategory_of_innerFibration (j b)
    obtain ⟨G', adj', -⟩ := hp.exists_adjunction_affine
      (SSet.leftHornInclusions.{u + 1}.rlp.comp_mem _ _ (hj b) hw)
      (rfl : Limits.pullback.snd (j a) (j b) ≫ j b ≫ w = _)
      (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) hsq (hj a))
      ((haff a).of_isPullback hsq (hj b))
    have := h₀ (j b ≫ w)
    have := h₀ (Limits.pullback.snd (j a) (j b) ≫ j b ≫ w)
    have := hQ (j a ≫ w)
    have := hQ (j b ≫ w)
    have h₁ := isZero_obj_of_rightAdjoint adj'.homotopyCategoryAdjunction
      (isZero_obj_of_leftAdjoint adj'.homotopyCategoryAdjunction hN)
    obtain ⟨i⟩ := nonempty_iso_hoObj (areNaturallyEquivalent_pushforward_restrict hp.family (hext a)
      (adj a) (hj b) hsq adj') ((pullbackFunctor hp.family (j a) (rfl : j a ≫ w = _)).hom.app _ N)
    have e : (pullbackFunctor hp.family (Limits.pullback.snd (j a) (j b)) rfl).hom.app (op ⦋0⦌)
        ((pullbackFunctor hp.family (j b) (rfl : j b ≫ w = _)).hom.app _ N) =
          (pullbackFunctor hp.family (Limits.pullback.fst (j a) (j b))
            (square_comp hsq.w w)).hom.app _
            ((pullbackFunctor hp.family (j a) (rfl : j a ≫ w = _)).hom.app _ N) :=
      (congrArg (fun φ => φ.app (op ⦋0⦌) N) (pullbackFunctor_square hp.family hsq.w (v := w))).symm
    have h₂ : Limits.IsZero (hoObj (G'.hom.app _ ((pullbackFunctor hp.family
        (Limits.pullback.snd (j a) (j b)) rfl).hom.app (op ⦋0⦌)
          ((pullbackFunctor hp.family (j b) (rfl : j b ≫ w = _)).hom.app _ N)))) := h₁
    rw [e] at h₂
    exact h₂.of_iso i
  · have hq := hp.isCoCartesianFibration_one
    have hz := isFinalOver_restriction i fun m κ hκ =>
      (hzero ((sectionsIso hp.family w).inv.app _ N) (fun c y => ?_) m κ hκ).isFinalOver hq
    · have : Quasicategory (sectionsOver (oneProj p) w) := quasicategory_sectionsOver hq.1 w
      have : Quasicategory (sectionsOver (oneProj p) (i ≫ w)) := quasicategory_sectionsOver hq.1 _
      let Ψ := sectionsIso hp.family w
      have hΨ : (hoFunctor.map Ψ.inv).toFunctor.map a = (hoFunctor.map Ψ.inv).toFunctor.map b := by
        exact hom_ext_of_isFinalOver hz
          (map_map_eq_of_comp_eq (sectionsIso_inv_comp_restriction hp.family i rfl) hab)
      exact (Cat.equivOfIso (hoFunctor.mapIso Ψ.symm)).fullyFaithfulFunctor.map_injective hΨ
    · have h := (isZero_hoObj_sheaves_iff (hp := hp) (j c ≫ w) _).1 (hN c) y
      have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app
        (sectionsIso_inv_comp_restriction hp.family (j c) (rfl : j c ≫ w = _)) (op ⦋0⦌)) N
      have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app
        (restriction_family (q := oneProj p) (j c) (rfl : j c ≫ w = _)) (op ⦋0⦌))
          ((y, (sectionsIso hp.family w).inv.app _ N) : (V c ⊗ sectionsOver (oneProj p) w) _⦋0⦌)
      exact (congrArg (IsFibreZero (oneProj p)) ((congrArg (fun x =>
        (sectionsFamily p (j c ≫ w)).app (op ⦋0⦌) (y, x)) e₁).symm.trans e₂)).mp h

end SatakeTheory
