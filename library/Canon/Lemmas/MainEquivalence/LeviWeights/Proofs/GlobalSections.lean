import Canon.Lemmas.MainEquivalence.FieldPoints.Hearts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.FramedBounds
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.SectionValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.SheafPullback
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.AffineSections
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.FieldSections

/-!
# Prestacks with few global sections

A sheaf on a prestack has global sections in degree zero alone if it becomes trivial on a torsor of
a connected reductive group that is an affine scheme. If it has no sections there either, it has no
global sections. The structure sheaf has the ground field as complex of global sections if the
prestack has a point and all functions come from the point.

## Main results

* `SatakeTheory.MainEquivalence.subsingleton_unit_shift_hom_of_torsor`: the degrees.
* `SatakeTheory.MainEquivalence.isZero_sections`: no sections.
* `SatakeTheory.MainEquivalence.isIso_unit_of_functions`: the structure sheaf.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory Functor.LaxMonoidal
  Functor.OplaxMonoidal DerivedGeometry DerivedGeometry.Prestack InfinityCat InfinityCat.Operators
  InfinityCat.SymmetricMonoidalInfinityCategory InfinityFoundations LanglandsSpectral.RankOne

namespace SatakeTheory.MainEquivalence

open CoarseFunctor DerivedGeometry.PerfectStacks

/-- Full faithfulness on the maps between two objects is that on maps between isomorphic ones. -/
theorem surjective_map_of_iso {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {A A' B B' : C}
    (i : A ≅ A') (j : B ≅ B') (h : Function.Surjective (F.map : (A ⟶ B) → _)) :
    Function.Surjective (F.map : (A' ⟶ B') → _) := fun g => by
  obtain ⟨f, hf⟩ := h (F.map i.hom ≫ g ≫ F.map j.inv)
  exact ⟨i.inv ≫ f ≫ j.hom, by simp [hf, ← F.map_comp_assoc, ← F.map_comp]⟩

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} [Quasicategory (DGAlgebra k)]
  {hq : IsCoCartesianFamily (moduleFamilyProj k)}

section

attribute [local instance] quasicategory_underlyingSSet_qcohMonoidal preadditive_hoQCoh
  hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh pretriangulated_hoQCoh hasShiftColours
  commShiftPullback

/-- A sheaf that becomes trivial on an affine torsor has global sections in degree zero. -/
theorem subsingleton_unit_shift_hom_of_torsor [IsAlgClosed k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {B : Prestack k}
    {η : classifyingPoints k H ⟶ B.obj} (hH : HopfAlgebra.IsReductive k H)
    (hη : IsClassifyingStack k H η) (f : Y ⟶ B) {z : (torsor η f).points _⦋0⦌}
    (hz : IsStronglyInitial z) {A : CommAlgCat.{u} k} (hA : (torsor η f).proj.app _ z =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ A))
    {F : ColoursQCoh hq Y} (hF : pullbackClass (torsor.proj η f) (toSkeleton F) = 1) {n : ℤ}
    (hn : n ≠ 0) : Subsingleton ((𝟙_ (ColoursQCoh hq Y))⟦n⟧ ⟶ F) := by
  obtain ⟨Γ, adj, -⟩ := exists_torsor_adjunction f hη
  obtain ⟨r⟩ := nonempty_retract_torsor f hη hH adj
  let P := pullbackColourMap hq (torsor.proj η f)
  have : P.Faithful := faithful_of_retract r
  have h₁ := subsingleton_unit_shift_hom_unit (hq := hq) hz hA hn
  have h₂ := (LanglandsSpectral.RK1.toSkeleton_pullbackColourMap hq (torsor.proj η f) F).trans hF
  obtain ⟨i⟩ : Nonempty (P.obj F ≅ 𝟙_ _) :=
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 h₂
  have : Subsingleton (P.obj ((𝟙_ _)⟦n⟧) ⟶ P.obj F) := (((P.commShiftIso n).app _ ≪≫
    (shiftFunctor _ n).mapIso (Functor.Monoidal.εIso P).symm).homCongr i).subsingleton_congr.2 h₁
  exact P.map_injective.subsingleton

attribute [local instance] preadditiveColours

/-- A sheaf without sections in any degree has no global sections. -/
theorem isZero_sections {R : ColoursQCoh hq Y ⥤ ColoursQCoh hq (point k)}
    (adj : pullbackColourMap hq (toPoint Y) ⊣ R) {F : ColoursQCoh hq Y}
    (hF : ∀ n : ℤ, n ≠ 0 → Subsingleton ((𝟙_ (ColoursQCoh hq Y))⟦n⟧ ⟶ F))
    [Subsingleton (𝟙_ (ColoursQCoh hq Y) ⟶ F)] : IsZero (R.obj F) := by
  obtain ⟨B, v, ⟨h⟩⟩ := exists_isColimit_sections adj hF
  have : Subsingleton ((pullbackColourMap hq (toPoint Y)).obj (𝟙_ _) ⟶ F) :=
    (Functor.Monoidal.εIso (pullbackColourMap hq (toPoint Y))).homFromEquiv.symm.subsingleton
  have : Subsingleton (𝟙_ (ColoursQCoh hq (point k)) ⟶ R.obj F) :=
    (adj.homEquiv _ _).symm.subsingleton
  exact (IsZero.iff_id_eq_zero _).2 (h.hom_ext fun b => this.elim _ _)

/-- The unit generates the sheaves on the point. -/
theorem isZero_of_unit_shift (X : ColoursQCoh hq (point k))
    (hX : ∀ (n : ℤ) (f : (𝟙_ (ColoursQCoh hq (point k)))⟦n⟧ ⟶ X), f = 0) : IsZero X := by
  obtain ⟨O, hO, -, -, -, hgen, -⟩ := exists_scalars_structureSheaf_point hq
  let E := hoToColours hq (point k)
  have : E.IsEquivalence := isEquivalence_underlyingToColours (qcohMonoidal hq (point k))
  let : E.CommShift ℤ := (chosenColours hq (point k)).commShift
  obtain ⟨e⟩ : Nonempty (E.obj O ≅ 𝟙_ _) := hO ▸ nonempty_objColour_iso_unit
    (C := qcohMonoidal hq (point k)) ((isUnitVertex_structureSheaf (point k)).isUnitObject
      (isSymmetricMonoidal_qcohProj hq (point k)))
  refine ((E.map_isZero (hgen (E.objPreimage X) fun n f => E.map_injective ?_))).of_iso
    (E.objObjPreimageIso X).symm
  let i := (shiftFunctor _ n).mapIso e.symm ≪≫ ((E.commShiftIso n).app O).symm
  have h := hX n (i.hom ≫ E.map f ≫ (E.objObjPreimageIso X).hom)
  rw [← Category.assoc, Preadditive.IsIso.comp_right_eq_zero,
    Preadditive.IsIso.comp_left_eq_zero] at h
  rw [h, E.map_zero]

end

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours commShiftPullback
  isTriangulated_pullbackColourMap

/-- Functions that come from the point do so in the monoidal homotopy category. -/
theorem surjective_map_unit (hf : ∀ f : End (unitObject Y), ∃ a : End (unitObject (point k)),
      pullFunction (toPoint Y) a = f) :
    Function.Surjective ((pullbackColourMap hq (toPoint Y)).map :
      (𝟙_ (ColoursQCoh hq (point k)) ⟶ 𝟙_ _) → _) := by
  obtain ⟨e⟩ := nonempty_toColours_unitObject_iso hq (point k)
  refine surjective_map_of_iso e e fun g => ?_
  let t := toColoursPull hq (toPoint Y)
  obtain ⟨f, hf'⟩ := (toColours hq Y).map_surjective (t.hom.app (unitObject (point k)) ≫ g ≫
    t.inv.app (unitObject (point k)))
  obtain ⟨a, ha⟩ := hf (eqToHom (hoPull_obj_unitObject (toPoint Y)).symm ≫ f ≫
    eqToHom (hoPull_obj_unitObject (toPoint Y)))
  have h₁ : (hoPull (toPoint Y)).map a = f := by
    rw [pullFunction, pullSection, Category.assoc] at ha
    exact (cancel_mono _).1 ((cancel_epi _).1 ha)
  refine ⟨(toColours hq (point k)).map a, (cancel_epi (t.hom.app (unitObject (point k)))).1 ?_⟩
  refine (t.hom.naturality a).symm.trans ?_
  refine (congrArg (fun φ => (toColours hq Y).map φ ≫ t.hom.app _) h₁).trans ?_
  rw [hf', Category.assoc, Category.assoc, Iso.inv_hom_id_app]
  exact congrArg (_ ≫ ·) (Category.comp_id g)

/-- **The functions of a prestack are the ground field** if it has a point, its structure sheaf has
sections in degree zero alone, and these come from the point. -/
theorem isIso_unit_of_functions {R : ColoursQCoh hq Y ⥤ ColoursQCoh hq (point k)}
    (adj : pullbackColourMap hq (toPoint Y) ⊣ R) (σ : point k ⟶ Y)
    (hF : ∀ n : ℤ, n ≠ 0 → Subsingleton
      ((𝟙_ (ColoursQCoh hq Y))⟦n⟧ ⟶ 𝟙_ (ColoursQCoh hq Y)))
    (hf : ∀ f : End (unitObject Y), ∃ a : End (unitObject (point k)),
      pullFunction (toPoint Y) a = f) : IsIso (adj.unit.app (𝟙_ _)) := by
  let P := pullbackColourMap hq (toPoint Y)
  have : P.Faithful := by
    have := isEquivalence_pullbackColourMap_id hq (point k)
    have i := pullbackColourMapOfEq hq (h := 𝟙 _) (comp_toPoint σ)
    exact Functor.Faithful.of_comp_iso i.symm
  refine isIso_of_bijective_shift isZero_of_unit_shift _ fun n => ?_
  have h₁ : Function.Surjective (P.map : ((𝟙_ (ColoursQCoh hq (point k)))⟦n⟧ ⟶ 𝟙_ _) → _) := by
    by_cases hn : n = 0
    · subst hn
      exact surjective_map_of_iso ((shiftFunctorZero _ ℤ).symm.app _) (Iso.refl _)
        (surjective_map_unit hf)
    · have := hF n hn
      have : Subsingleton (P.obj ((𝟙_ _)⟦n⟧) ⟶ P.obj (𝟙_ _)) := (((P.commShiftIso n).app _ ≪≫
        (shiftFunctor _ n).mapIso (Functor.Monoidal.εIso P).symm).homCongr
          (Functor.Monoidal.εIso P).symm).subsingleton_congr.2 this
      exact fun g => ⟨0, this.elim _ _⟩
  have h₂ : (fun a : (𝟙_ (ColoursQCoh hq (point k)))⟦n⟧ ⟶ 𝟙_ _ => a ≫ adj.unit.app (𝟙_ _)) =
      adj.homEquiv _ _ ∘ P.map := funext fun a => by
    rw [Function.comp_apply, adj.homEquiv_unit, ← adj.unit_naturality]
  refine (congrArg Function.Bijective h₂).mpr ?_
  exact (adj.homEquiv _ _).bijective.comp ⟨P.map_injective, h₁⟩

end SatakeTheory.MainEquivalence

end
