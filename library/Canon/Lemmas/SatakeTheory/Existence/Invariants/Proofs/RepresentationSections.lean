import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.PointPushforward
import Canon.Lemmas.SatakeTheory.Existence.Haar.InjectiveComodules
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.GenerationClassifying
import Canon.Lemmas.SatakeTheory.Unique.Proofs.RepresentationSheaf
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.ClassifyingPerfect
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Global sections of sheaves of representations

Over a field of characteristic zero the representations of an affine group form a full subcategory
of the sheaves on its classifying stack.  Injective representations are direct summands of sums of
copies of the regular one, whose sheaf has the ground field as complex of global sections.  So an
injective representation without invariants has no global sections, and those of the structure
sheaf are the field if the trivial representation is injective.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, proof of
Proposition 3.21.

## Main results

* `SatakeTheory.fullyFaithful_representationSheaf`: representations as sheaves.
* `SatakeTheory.isZero_sections_representationSheaf`: representations without invariants.
* `SatakeTheory.isIso_unit_sections`: the structure sheaf.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory Opposite SSet InfinityCat
  InfinityCat.Operators InfinityFoundations DerivedGeometry DerivedGeometry.Prestack
  DerivedGeometry.PerfectStacks DerivedGeometry.TrivialTorsors DerivedGeometry.ComoduleTuple
  LanglandsSpectral
open LanglandsSpectral.RankOne
open InfinityCat.SymmetricMonoidalInfinityCategory CartesianMonoidalCategory

noncomputable section

namespace SatakeTheory

section General

/-- A retract of a coproduct of copies of an object with only one map from it is zero. -/
theorem isZero_of_retract_coproduct {C : Type*} [Category* C] [HasZeroMorphisms C] {S Z : C}
    {J : Type*} {c : Cofan fun _ : J => S} (hc : IsColimit c) (r : Retract Z c.pt)
    [Subsingleton (S ⟶ Z)] : IsZero Z := by
  refine (IsZero.iff_id_eq_zero Z).2 ?_
  have : r.r = 0 := hc.hom_ext fun _ => Subsingleton.elim (α := S ⟶ Z) _ _
  rw [← r.retract, this, comp_zero]

/-- If a composite of adjunctions is an equivalence and the unit of the second has a retraction at
an object in the image of the first, then the unit of the first is invertible there. -/
theorem isIso_unit_app_of_comp {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {L : A ⥤ B} {R : B ⥤ A} {L' : B ⥤ C} {R' : C ⥤ B} (adj : L ⊣ R) (adj' : L' ⊣ R')
    [(L ⋙ L').IsEquivalence] (X : A) (r : R'.obj (L'.obj (L.obj X)) ⟶ L.obj X)
    (hr : adj'.unit.app (L.obj X) ≫ r = 𝟙 _) : IsIso (adj.unit.app X) := by
  have h : IsIso ((adj.comp adj').unit.app X) := inferInstance
  rw [Adjunction.comp_unit_app] at h
  have : IsSplitMono (R.map (adj'.unit.app (L.obj X))) :=
    ⟨⟨⟨R.map r, by rw [← R.map_comp, hr, R.map_id]⟩⟩⟩
  have : IsSplitEpi (R.map (adj'.unit.app (L.obj X))) :=
    ⟨⟨⟨inv (adj.unit.app X ≫ R.map (adj'.unit.app (L.obj X))) ≫ adj.unit.app X, by
      rw [Category.assoc, IsIso.inv_hom_id]⟩⟩⟩
  have : IsIso (R.map (adj'.unit.app (L.obj X))) := isIso_of_epi_of_isSplitMono _
  exact IsIso.of_isIso_comp_right (adj.unit.app X) (R.map (adj'.unit.app (L.obj X)))

/-- A functor out of the target of an equivalence, along the inverse. -/
def whiskerInvIso {A B P E F : Type*} [Category* A] [Category* B] [Category* P] [Category* E]
    [Category* F] (K : A ⥤ B) (T : P ⥤ B) [T.IsEquivalence] {R : B ⥤ E} {S : P ⥤ E}
    (i : T ⋙ R ≅ S) (G : E ⥤ F) : (K ⋙ R) ⋙ G ≅ (K ⋙ T.inv) ⋙ S ⋙ G :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft K ((Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight T.asEquivalence.counitIso.symm _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i G)) ≪≫
        (Functor.associator _ _ _).symm

end General

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

/-- **Representations form a full subcategory** of the homotopy category of sheaves. -/
theorem fullyFaithful_representationClass {C : SSet.{u + 1}}
    {g : (underlying (sectionsProj k H) : SSet.{u + 1}) ⟶ C} (hg : InfinityCat.IsEquivalence g) :
    (representationClass k H g).Full ∧ (representationClass k H g).Faithful := by
  let := HasDerivedCategory.standard (Comod.{u, u, u} k H)
  let := HasDerivedCategory.standard (ModuleCat.{u} k)
  obtain ⟨Φ, hΦ, ⟨i⟩⟩ := exists_derived_sections_equivalence k H
  have := isEquivalence_hoFunctor_map hg
  let K := HomologicalComplex.single (Comod.{u, u, u} k H) (ComplexShape.up ℤ) 0
  let G := (hoFunctor.map g).toFunctor
  let e : (DerivedCategory.singleFunctor (Comod.{u, u, u} k H) 0 ⋙ Φ) ⋙ G ≅
      representationClass k H g :=
    Functor.isoWhiskerRight (Functor.isoWhiskerRight
      (DerivedCategory.singleFunctorIsoCompQ _ 0) Φ) G ≪≫ whiskerInvIso K (toCochainFunctor k H) i G
  exact ⟨.of_iso e, .of_iso e⟩

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours

omit [Algebra.FiniteType k H] in
/-- The pullback to the trivial torsor of sheaves from the point is an equivalence. -/
theorem isEquivalence_pullback_trivialTorsor (η : classifyingPoints k H ⟶ Z.obj) :
    (pullbackColourMap hm (toPoint Z) ⋙ pullbackColourMap hm
      (pointSlice.toBase Z (η.left.app _ (trivialTorsor k H)))).IsEquivalence := by
  have hz : IsStronglyInitial (Z.proj.app _ (η.left.app _ (trivialTorsor k H))) := by
    refine (congrArg IsStronglyInitial ?_).mpr (isStronglyInitial_ofAlgebraFunctor_ground k)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  have := isEquivalence_pullbackColourMap hm (pointSlice.toBase Z _ ≫ toPoint Z)
    (isEquivalence_points_pointSlice Z _ hz)
  exact Functor.isEquivalence_of_iso (pullbackColourMapComp hm (pointSlice.toBase Z
    (η.left.app _ (trivialTorsor k H))) (toPoint Z)).symm

section Sections

variable {π : Prestack.point k ⟶ Z} (hπ : IsTrivialTorsorPoint k H η π)
  {s : nerve (TrivialTorsors k H) ⟶ (dgPoints Z : SSet.{u + 1})}
  (hs : s ≫ dgPoints.algebra Z = TrivialTorsors.resolutionsMap k H)
  (hsη : AreNaturallyEquivalent (η.left : nerve (TrivialTorsors k H) ⟶ Z.points)
    (s ≫ (dgPoints Z).ι ≫ fst _ _))
  {G : (sections k H : SSet.{u + 1}) ⟶ (qcohMonoidal hm Z).total}
  (hG : IsSymMonFunctor (sectionsProj k H) (qcohProj Z) G) (hGe : InfinityCat.IsEquivalence G)
  (hGR : AreNaturallyEquivalentOver (sectionsProj k H)
    (G ≫ coCartesianSectionsRestrictTo (moduleFamilyProj k) s
      ((comp_whiskerRight _ _ _).symm.trans (congrArg (· ▷ NFin.{u + 1}) hs))) (𝟙 _))
  {R₀ : ColoursQCoh hm Z ⥤ ColoursQCoh hm (point k)}
  (adj₀ : pullbackColourMap hm (toPoint Z) ⊣ R₀)

/-- The sheaf of a representation in the monoidal homotopy category. -/
abbrev representationSheaf (hG : IsSymMonFunctor (sectionsProj k H) (qcohProj Z) G) :
    Comod.{u, u, u} k H ⥤ ColoursQCoh hm Z :=
  representationClass k H (InfinityCat.underlyingMap G hG.1) ⋙
    underlyingToColours (qcohMonoidal hm Z)

include hGe

/-- **Representations form a full subcategory** of the sheaves on the classifying stack. -/
theorem fullyFaithful_representationSheaf :
    (representationSheaf hG).Full ∧ (representationSheaf hG).Faithful := by
  have hS := (isSymmetricMonoidal_sectionsProj k H).isCoCartesianFibration
  have hQ := (qcohMonoidal hm Z).isSymmetricMonoidal.isCoCartesianFibration
  have := hS.1
  have := hQ.1
  obtain ⟨hf, hf'⟩ := fullyFaithful_representationClass
    (hGe.isEquivalenceOver hS hQ hG.1).isEquivalence_underlyingMap
  let L : hoFunctor.obj (underlyingSSet (qcohMonoidal hm Z)) ⥤ ColoursQCoh hm Z :=
    underlyingToColours (qcohMonoidal hm Z)
  have : L.IsEquivalence := isEquivalence_underlyingToColours (qcohMonoidal hm Z)
  exact ⟨@Functor.Full.comp _ _ _ _ _ _ _ L hf inferInstance,
    @Functor.Faithful.comp _ _ _ _ _ _ _ L hf' inferInstance⟩

include hπ hs hsη hGR adj₀

/-- The global sections of the regular representation are the ground field. -/
theorem nonempty_iso_sections_regular (hη : IsClassifyingStack k H η) :
    Nonempty (R₀.obj ((representationSheaf hG).obj
      ((Comod.cofree k H).obj (ModuleCat.of k k))) ≅ 𝟙_ _) := by
  let p := pointSlice.toBase Z (η.left.app _ (trivialTorsor k H))
  have ha : IsAffineMorphism (Hom.points p) :=
    isAffineMorphism_forget_points (isEquivalence_toAnimated k)
      (hasAffineDiagonal_of_isClassifyingStack hη) _
  obtain ⟨Γ, adjΓ, -⟩ := exists_affineProjection hm p (pointSlice.leftFibrations_points Z _) ha
  obtain ⟨i⟩ := exists_iso_pushforward_regular hm hπ hs hsη hG hGe hGR adjΓ
  have : (pullbackColourMap hm (toPoint Z) ⋙ pullbackColourMap hm p).IsEquivalence :=
    isEquivalence_pullback_trivialTorsor η
  let j : 𝟙_ (ColoursQCoh hm (pointSlice Z (η.left.app _ (trivialTorsor k H)))) ≅
      (pullbackColourMap hm (toPoint Z) ⋙ pullbackColourMap hm p).obj (𝟙_ _) :=
    Functor.Monoidal.εIso (pullbackColourMap hm p) ≪≫
      (pullbackColourMap hm p).mapIso (Functor.Monoidal.εIso (pullbackColourMap hm (toPoint Z)))
  exact ⟨R₀.mapIso i ≪≫ (Γ ⋙ R₀).mapIso j ≪≫
    (@asIso _ _ _ _ ((adj₀.comp adjΓ).unit.app (𝟙_ _)) inferInstance).symm⟩

/-- **Representations without invariants have no global sections.** -/
theorem isZero_sections_representationSheaf (hZ : IsPerfectArtinStack Z)
    (hη : IsClassifyingStack k H η) (V : Comod.{u, u, u} k H) [Injective V]
    [hV : Subsingleton (𝟙_ (ColoursQCoh hm Z) ⟶ (representationSheaf hG).obj V)] :
    IsZero (R₀.obj ((representationSheaf hG).obj V)) := by
  let := HasDerivedCategory.standard (Comod.{u, u, u} k H)
  let := HasDerivedCategory.standard (ModuleCat.{u} k)
  let Ψ : Comod.{u, u, u} k H ⥤ ColoursQCoh hm Z := representationSheaf hG
  obtain ⟨i⟩ := nonempty_iso_sections_regular hπ hs hsη hG hGe hGR adj₀ hη
  obtain ⟨S, a, hS⟩ := exists_pushforward_toPoint hm Z hZ.2.1 hZ.2.2
  have hR : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) R₀ :=
    preservesCoproducts_colourRightAdjoint (C := qcohMonoidal hm (point k))
      (D := qcohMonoidal hm Z) (isSymMonFunctor_pullback hm (toPoint Z)) (isCocomplete_qcoh Z) a hS
      adj₀
  obtain ⟨Φ, hΦ, ⟨φ⟩⟩ := exists_derived_sections_equivalence k H
  have hS := (isSymmetricMonoidal_sectionsProj k H).isCoCartesianFibration
  have hQ := (qcohMonoidal hm Z).isSymmetricMonoidal.isCoCartesianFibration
  have := hS.1
  have := hQ.1
  have hg : InfinityCat.IsEquivalence (InfinityCat.underlyingMap G hG.1) :=
    (hGe.isEquivalenceOver hS hQ hG.1).isEquivalence_underlyingMap
  let W := (Comod.forget k H).obj V
  let ι := Module.Free.ChooseBasisIndex k W
  have := preservesColimitsOfShape_representationClass φ hg ι
  let L : hoFunctor.obj (underlyingSSet (qcohMonoidal hm Z)) ⥤ ColoursQCoh hm Z :=
    underlyingToColours (qcohMonoidal hm Z)
  have : L.IsEquivalence := isEquivalence_underlyingToColours (qcohMonoidal hm Z)
  have hL : PreservesColimitsOfShape (Discrete ι) L := inferInstance
  have := hR ι
  let F : ModuleCat.{u} k ⥤ ColoursQCoh hm (point k) := Comod.cofree k H ⋙ Ψ ⋙ R₀
  have hΨ : PreservesColimitsOfShape (Discrete ι) Ψ :=
    @comp_preservesColimitsOfShape _ _ _ _ _ _ _ _ _ L _ hL
  have hc : PreservesColimitsOfShape (Discrete ι) (Comod.cofree k H) := inferInstance
  have hF : PreservesColimitsOfShape (Discrete ι) F := comp_preservesColimitsOfShape _ _
  classical
  let e : W ≅ ∐ fun _ : ι => ModuleCat.of k k :=
    ((Module.Free.chooseBasis k W).repr ≪≫ₗ finsuppLequivDFinsupp k).toModuleIso ≪≫
      (ModuleCat.coprodIsoDirectSum fun _ : ι => ModuleCat.of k k).symm
  let r : Retract V ((Comod.cofree k H).obj W) :=
    { i := Comod.coactHom k _ V
      r := Injective.factorThru (𝟙 V) (Comod.coactHom k _ V)
      retract := Injective.comp_factorThru _ _ }
  have : Subsingleton (F.obj (ModuleCat.of k k) ⟶ R₀.obj (Ψ.obj V)) :=
    ((i.homFromEquiv.trans (adj₀.homEquiv _ _).symm).trans
      (Functor.Monoidal.εIso (pullbackColourMap hm (toPoint Z))).symm.homFromEquiv).subsingleton
  exact isZero_of_retract_coproduct
    (isColimitOfHasCoproductOfPreservesColimit F fun _ : ι => ModuleCat.of k k)
    ((r.map (Ψ ⋙ R₀)).trans (Retract.ofIso (F.mapIso e)))

end Sections

/-- **The structure sheaf of a classifying stack has the global sections of the point** if all
representations are injective. -/
theorem isIso_unit_sections (hη : IsClassifyingStack k H η)
    (hI : ∀ V : Comod.{u, u, u} k H, Injective V) {R₀ : ColoursQCoh hm Z ⥤ ColoursQCoh hm (point k)}
    (adj₀ : pullbackColourMap hm (toPoint Z) ⊣ R₀) : IsIso (adj₀.unit.app (𝟙_ _)) := by
  obtain ⟨s, hs, G, hsη, hG, hGe, hGR⟩ := exists_sectionsEquivalence hm hη
  obtain ⟨π, hπ⟩ := exists_isTrivialTorsorPoint k H (isEquivalence_toAnimated (k := k)) η
  let Ψ : Comod.{u, u, u} k H ⥤ ColoursQCoh hm Z := representationSheaf hG
  let p := pointSlice.toBase Z (η.left.app _ (trivialTorsor k H))
  have ha : IsAffineMorphism (Hom.points p) :=
    isAffineMorphism_forget_points (isEquivalence_toAnimated k)
      (hasAffineDiagonal_of_isClassifyingStack hη) _
  obtain ⟨Γ, adjΓ, -⟩ := exists_affineProjection hm p (pointSlice.leftFibrations_points Z _) ha
  obtain ⟨i⟩ := exists_iso_pushforward_regular hm hπ hs hsη hG hGe hGR adjΓ
  have hE : (pullbackColourMap hm (toPoint Z) ⋙ pullbackColourMap hm p).IsEquivalence :=
    isEquivalence_pullback_trivialTorsor η
  obtain ⟨V, ⟨e₀⟩, ⟨e₁⟩⟩ :=
    exists_iso_unit_representationColours (isSymMonFunctor_toSections_comp hG)
  obtain ⟨hΨ, hΨ'⟩ : Ψ.Full ∧ Ψ.Faithful := fullyFaithful_representationSheaf hG hGe
  have := adjΓ.isLeftAdjoint
  have := adj₀.isLeftAdjoint
  let X := (pullbackColourMap hm (toPoint Z)).obj (𝟙_ _)
  let x : X ≅ Ψ.obj V := (Functor.Monoidal.εIso (pullbackColourMap hm (toPoint Z))).symm ≪≫
    ((representationColoursIso hG).app V ≪≫ e₁).symm
  let y : Γ.obj ((pullbackColourMap hm p).obj X) ≅
      Ψ.obj ((Comod.cofree k H).obj (ModuleCat.of k k)) :=
    Γ.mapIso ((pullbackColourMap hm p).mapIso
      (Functor.Monoidal.εIso (pullbackColourMap hm (toPoint Z))).symm ≪≫
        (Functor.Monoidal.εIso (pullbackColourMap hm p)).symm) ≪≫ i.symm
  obtain ⟨t, ht⟩ := Ψ.map_surjective (x.inv ≫ adjΓ.unit.app X ≫ y.hom)
  have hu : adjΓ.unit.app X = x.hom ≫ Ψ.map t ≫ y.inv := by simp [ht]
  by_cases h : t = 0
  · have h₀ : 𝟙 ((pullbackColourMap hm p).obj X) = 0 := by
      rw [← adjΓ.left_triangle_components, hu, h]
      simp
    let E := pullbackColourMap hm (toPoint Z) ⋙ pullbackColourMap hm p
    have h₁ : 𝟙 (𝟙_ (ColoursQCoh hm (point k))) = 0 :=
      E.map_injective ((E.map_id _).trans (h₀.trans (E.map_zero _ _).symm))
    refine isIso_unit_app_of_comp adj₀ adjΓ _ 0 (comp_zero.trans ?_)
    let P := pullbackColourMap hm (toPoint Z)
    exact ((P.map_id _).symm.trans ((congrArg P.map h₁).trans (P.map_zero _ _))).symm
  · have : Simple ((Comod.forget k H).obj V) := simple_of_finrank_eq_one (k := k)
      (e₀.toLinearEquiv.finrank_eq.trans (Module.finrank_self k))
    have : Mono ((Comod.forget k H).map t) := mono_of_nonzero_from_simple fun h' =>
      h ((Comod.forget k H).map_injective (h'.trans (Functor.map_zero _ _ _).symm))
    have : Mono t := (Comod.forget k H).mono_of_mono_map this
    have := hI V
    refine isIso_unit_app_of_comp adj₀ adjΓ _
      (y.hom ≫ Ψ.map (Injective.factorThru (𝟙 V) t) ≫ x.inv) ?_
    rw [hu, Category.assoc, Category.assoc, y.inv_hom_id_assoc, ← Ψ.map_comp_assoc,
      Injective.comp_factorThru, Ψ.map_id, Category.id_comp, x.hom_inv_id]
    rfl

end SatakeTheory
