import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SliceUniversal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ValuesAtPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.CocontinuousPush
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.Graph
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.PowerCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.HalfTwistedIntegral
import Mathlib.CategoryTheory.Localization.Adjunction

/-!
# Half-twisted crystals at a constant tuple of points

The points of a prestack with a constant tuple of points of a proper curve are closed among those
with any tuple.  So restriction of half-twisted crystals to them has a fully faithful left adjoint.
Hence a functor on half-twisted crystals with a tuple of points depends only on the restriction to
the constant tuple, as soon as it inverts the maps that become invertible there.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_iso_comp_of_isIso_unit`: functors that factor through one
  with a fully faithful left adjoint and a section.
* `SatakeTheory.MainEquivalence.exists_adjunction_atConstant`: the left adjoint.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite ClassicalLanglands SSet InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke DerivedGeometry
  DerivedGeometry.Prestack SatakeTheory.Tori SatakeTheory.CoarseFunctor
open AlgebraicGeometry.BeilinsonDrinfeld (power)
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberProductFst)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- Let `I` have a fully faithful left adjoint and a section `P`.  Then a functor that inverts the
maps which `I` inverts factors through `I`, by its values on `P`. -/
theorem nonempty_iso_comp_of_isIso_unit {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {J : C ⥤ D} {I : D ⥤ C} (adj : J ⊣ I) [IsIso adj.unit] {P : C ⥤ D} (e : P ⋙ I ≅ 𝟭 C)
    {B : D ⥤ E} (hB : ∀ {X Y : D} (f : X ⟶ Y), IsIso (I.map f) → IsIso (B.map f)) :
    Nonempty (I ⋙ P ⋙ B ≅ B) := by
  have := adj.fullyFaithfulLOfIsIsoUnit.full
  have := adj.fullyFaithfulLOfIsIsoUnit.faithful
  have := adj.isLocalization'
  have h : ((MorphismProperty.isomorphisms C).inverseImage I).IsInvertedBy B := fun _ _ f => hB f
  let i : I ⋙ Localization.lift B h I ≅ B := Localization.fac B h I
  exact ⟨Functor.isoWhiskerLeft (I ⋙ P) i.symm ≪≫
    Functor.isoWhiskerLeft I (Functor.isoWhiskerRight e _) ≪≫ i⟩

/-- A left adjoint with invertible unit restricts to full subcategories that it carries into each
other. -/
theorem exists_restrictedAdjunction {C D : SSet.{u}} {P : Set (C _⦋0⦌)} {Q : Set (D _⦋0⦌)}
    {G : D ⟶ C}
    (h : LeftAdjointRestricts G (InfinityCat.fullSubcomplex C P) (InfinityCat.fullSubcomplex D Q))
    {g : (InfinityCat.fullSubcomplex D Q : SSet.{u}) ⟶ InfinityCat.fullSubcomplex C P}
    (hg : g ≫ (InfinityCat.fullSubcomplex C P).ι = (InfinityCat.fullSubcomplex D Q).ι ≫ G)
    (hP : IsStableCategory (InfinityCat.fullSubcomplex C P : SSet.{u}))
    (hQ : IsStableCategory (InfinityCat.fullSubcomplex D Q : SSet.{u}))
    (hu : ∀ {M N} {η : M ⟶ (hoFunctor.map G).toFunctor.obj N},
      (hoFunctor.map G).toFunctor.IsUniversalArrowTo η → IsIso η) :
    ∃ (J : StableHomotopy hP ⥤ StableHomotopy hQ) (adj : J ⊣ StableHomotopy.map hQ hP g),
      IsIso adj.unit := by
  obtain ⟨_, _, ⟨l, ⟨adj⟩⟩, h⟩ := h
  let m := Subcomplex.lift ((InfinityCat.fullSubcomplex C P).ι ≫ l.hom) (h l adj)
  have hm : m ≫ (InfinityCat.fullSubcomplex D Q).ι = (InfinityCat.fullSubcomplex C P).ι ≫ l.hom :=
    Subcomplex.lift_ι _ _
  obtain ⟨_, _⟩ := OneLabel.full_faithful_fullSubcomplex_ι P
  obtain ⟨_, _⟩ := OneLabel.full_faithful_fullSubcomplex_ι Q
  let iP := (hoFunctor.map (InfinityCat.fullSubcomplex C P).ι).toFunctor
  let iQ := (hoFunctor.map (InfinityCat.fullSubcomplex D Q).ι).toFunctor
  let a : (hoFunctor.map l.hom).toFunctor ⊣ (hoFunctor.map G).toFunctor :=
    adj.homotopyCategoryAdjunction
  let c : iP ⋙ (hoFunctor.map l.hom).toFunctor ≅ StableHomotopy.map hP hQ m ⋙ iQ :=
    eqToIso (congrArg Cat.Hom.toFunctor ((hoFunctor.map_comp _ _).symm.trans
      ((congrArg hoFunctor.map hm.symm).trans (hoFunctor.map_comp _ _))))
  let d : iQ ⋙ (hoFunctor.map G).toFunctor ≅ StableHomotopy.map hQ hP g ⋙ iP :=
    eqToIso (congrArg Cat.Hom.toFunctor ((hoFunctor.map_comp _ _).symm.trans
      ((congrArg hoFunctor.map hg.symm).trans (hoFunctor.map_comp _ _))))
  refine ⟨_, a.restrictFullyFaithful (.ofFullyFaithful iP) (.ofFullyFaithful iQ) c d,
    (NatTrans.isIso_iff_isIso_app _).2 fun X => ?_⟩
  have h := a.map_restrictFullyFaithful_unit_app (.ofFullyFaithful iP) (.ofFullyFaithful iQ) c d X
  have : IsIso (iP.map ((a.restrictFullyFaithful (.ofFullyFaithful iP) (.ofFullyFaithful iQ)
      c d).unit.app X)) :=
    h ▸ IsIso.comp_isIso' (hu (a.isUniversalArrowTo_unit (iP.obj X))) (IsIso.comp_isIso'
      (((hoFunctor.map G).toFunctor.mapIso (c.app X)).isIso_hom) (d.app _).isIso_hom)
  exact (Functor.FullyFaithful.ofFullyFaithful iP).isIso_of_isIso_map _

section Sections

variable {k : Type u} [Field k] {A Z T T' : Prestack k} {a : Z ⟶ A} {t : Z ⟶ T}

/-- A prestack that is a product is one with an isomorphic second factor. -/
theorem isIso_lift_comp (h : IsIso (prod.lift a t)) (e : T ≅ T') :
    IsIso (prod.lift a (t ≫ e.hom)) := by
  have h₁ : IsIso (prod.map (𝟙 A) e.hom) := by
    refine ⟨prod.map (𝟙 A) e.inv, prod.hom_ext ?_ ?_, prod.hom_ext ?_ ?_⟩ <;>
      simp [prod.map_fst, prod.map_snd, reassoc_of% prod.map_snd]
  have h₂ : prod.lift a (t ≫ e.hom) = prod.lift a t ≫ prod.map (𝟙 A) e.hom := by
    rw [prod.lift_map, Category.comp_id]
  exact h₂ ▸ inferInstance

/-- **Sections of a projection** are graphs. -/
theorem isUniversallyLeftAdjointable_of_section [CharZero k] (h : IsIso (prod.lift a t))
    {s : A ⟶ Z} (hs : s ≫ a = 𝟙 A) (hT : IsDiscreteLeftFibration T.proj)
    (hd : IsUniversallyLeftAdjointable (prod.lift (𝟙 T) (𝟙 T))) :
    IsUniversallyLeftAdjointable s ∧ leftFibrations (Hom.points s) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have h₀ {Y : Prestack k} (q : Y ⟶ T) : leftFibrations (Hom.points (prod.lift (𝟙 Y) q)) :=
    (hT.pullback_fst Y.proj).leftFibrations_of_comp
      (congrArg (fun m : Y ⟶ Y => Hom.points m) (prod.lift_fst _ _))
      (MorphismProperty.rlp_of_isIso _ (𝟙 Y.points))
  have hl : IsIso (Hom.points (prod.lift a t)) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map (prod.lift a t)))
  have e : prod.lift (𝟙 A) (s ≫ t) = s ≫ prod.lift a t := prod.hom_ext
    (by rw [Category.assoc, prod.lift_fst, prod.lift_fst, hs])
    (by rw [Category.assoc, prod.lift_snd, prod.lift_snd])
  refine ⟨(hd.of_isPullback (a := s ≫ t) (g := prod.map (s ≫ t) (𝟙 T)) (h₀ _)
    (isPullback_points_graph _)).of_square (isPointwiseEquivalence_id _)
      (isPointwiseEquivalence_of_rlp (MorphismProperty.rlp_of_isIso _ _))
        ((Category.id_comp _).trans e), ?_⟩
  have e' : Hom.points s = Hom.points (prod.lift (𝟙 A) (s ≫ t)) ≫
      inv (Hom.points (prod.lift a t)) :=
    (IsIso.eq_comp_inv _).2 (congrArg (fun m => Hom.points m) e.symm)
  exact e' ▸ MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _ (h₀ _)
    (MorphismProperty.rlp_of_isIso _ _)

end Sections

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {ι : Type u}
  (x : ι → (testScheme (CommAlgCat.of k k) ⟶ X)) (B : ClassicalPrestack k)

/-- Points with a constant tuple are points. -/
theorem withConstant_comp_bundlePart :
    deRhamMap (withConstant x B) ≫ bundlePart X B ι = 𝟙 B.deRham :=
  LanglandsTheory.deRhamMap_comp_eq (withConstant x B) (fiberProductFst _ _)

variable [CharZero k] [IsProper X.hom] [Finite ι]

/-- Crystals on the points with a constant tuple push forward to those with any tuple. -/
theorem isUniversallyLeftAdjointable_withConstant :
    IsUniversallyLeftAdjointable (deRhamMap (withConstant x B)) ∧
      leftFibrations (Hom.points (deRhamMap (withConstant x B))) :=
  isUniversallyLeftAdjointable_of_section
    (isIso_lift_comp (isIso_lift_bundlePart X B ι) (tuplesPowerIso X ι))
    (withConstant_comp_bundlePart x B) (isDiscreteLeftFibration_functorDeRham _)
    (isUniversallyLeftAdjointable_diagonal_schemeDeRham (isSeparatedFiniteType_power X ι))

/-- Universal arrows to restrictions to a constant tuple are invertible. -/
theorem isIso_of_isUniversalArrowTo_withConstant {M : qcohHo.obj (op B.deRham)}
    {N : qcohHo.obj (op (B.prod (pointsStack X ι)).deRham)}
    {η : M ⟶ (sheafPullback (deRhamMap (withConstant x B))).obj N}
    (hη : (sheafPullback (deRhamMap (withConstant x B))).IsUniversalArrowTo η) : IsIso η := by
  obtain ⟨h₁, h₂⟩ := isUniversallyLeftAdjointable_withConstant x B
  have : Mono (Hom.points (deRhamMap (withConstant x B))) :=
    mono_of_mono_fac (congrArg (fun m : B.deRham ⟶ B.deRham => Hom.points m)
      (withConstant_comp_bundlePart x B) :
        Hom.points (deRhamMap (withConstant x B)) ≫ Hom.points (bundlePart X B ι) = 𝟙 _)
  have h := isKeptUniversal_of_isPullback_right h₁ h₂ (a := 𝟙 B.deRham) (b := 𝟙 B.deRham)
    (IsKernelPair.id_of_mono (Hom.points _)) rfl hη
  have : (sheafPullback (𝟙 B.deRham)).IsEquivalence :=
    (sheafPullback_id B.deRham : sheafPullback (𝟙 B.deRham) = 𝟭 _) ▸ inferInstance
  have := (isIso_comp_right_iff _ _).1 h.isIso_of_isEquivalence
  exact isIso_of_reflects_iso η (sheafPullback (𝟙 B.deRham))

variable {B} (L : StackLine B)

/-- **Restriction to a constant tuple has a fully faithful left adjoint** on half-twisted
crystals. -/
theorem exists_adjunction_atConstant :
    ∃ (J : HoHalfTwisted L ⥤ HoHalfTwistedProd L (pointsStack X ι))
      (adj : J ⊣ StableHomotopy.map (isStableCategory_halfTwistedProd L _)
        (isStableCategory_halfTwisted L) (atConstant L x)), IsIso adj.unit := by
  have h := leftAdjointRestricts_of_negated (F := withConstant x (squareRootGerbe L))
    (gerbeCentre L) (prodNegCentre (k := .of k) L (pointsStack X ι)) (gerbeCentre_mul_self L)
    (prodNegCentre_mul_self (k := .of k) L (pointsStack X ι)) (fun P =>
      ClassicalPrestack.FiberProductPoint.Hom.ext rfl (CategoryOfElements.ext _ _ _
        ((gerbeCentre L).2 P))) (isUniversallyLeftAdjointable_withConstant x _).1 _ subset_rfl
  exact exists_restrictedAdjunction h (g := atConstant L x) (negatedPullback_ι _ _) _ _
    fun hη => isIso_of_isUniversalArrowTo_withConstant x _ hη

end SatakeTheory.MainEquivalence

end
