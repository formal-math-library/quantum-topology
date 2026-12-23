import Canon.Lemmas.SatakeTheory.Existence.Invariants.Proofs.RepresentationSections
import Canon.Lemmas.SatakeTheory.Existence.Representations.DegreeZero
import Canon.Lemmas.SatakeTheory.Unique.Proofs.ClassifyingSheaves
import Canon.Lemmas.SatakeTheory.Unique.Proofs.DegreeZeroTensor

/-!
# Representations without invariants have no global sections

A finite-dimensional representation in degree zero has a class of sheaves on the classifying stack.
The trivial one gives the structure sheaf.  So the maps from the structure sheaf to the sheaf of a
representation are its invariants, and an injective representation without invariants has no global
sections.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, proof of
Proposition 3.21.

## Main results

* `SatakeTheory.sheafClass_unit_eq_one`: the trivial representation.
* `SatakeTheory.isZero_sections_of_isRepresentationClass`: representations without invariants.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory Opposite SSet InfinityCat
  InfinityCat.Operators InfinityFoundations DerivedGeometry DerivedGeometry.Prestack
  DerivedGeometry.PerfectStacks DerivedGeometry.TrivialTorsors DerivedGeometry.ComoduleTuple
  LanglandsSpectral DerivedGeometry.ComoduleComplex
open LanglandsSpectral.RankOne
open InfinityCat.SymmetricMonoidalInfinityCategory CartesianMonoidalCategory
open scoped TensorProduct

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- A representation in degree zero, in the two forms of complexes. -/
theorem nonempty_iso_representationPoint (V : FDComod.{u, u} k H) :
    Nonempty ((representationPoint k H).obj V.toComod ≅ ComoduleTuple.point (degreeZero V)) := by
  let X : CochainComplex (Comod.{u, u, u} k H) ℤ := (degreeZero V).toCochain
  have hz : ∀ i ≠ (0 : ℤ), IsZero (X.X i) := fun i hi =>
    (IsZero.iff_id_eq_zero _).2 (Comod.hom_ext (LinearMap.ext fun x =>
      Subtype.ext (eq_zero_of_mem_zeroGrading (neg_ne_zero.2 hi) x.2)))
  have : X.IsStrictlyGE 0 := (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi => hz i (by omega)
  have : X.IsStrictlyLE 0 := (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi => hz i (by omega)
  obtain ⟨V₁, ⟨e⟩⟩ := X.exists_iso_single 0
  let K := HomologicalComplex.single (Comod.{u, u, u} k H) (ComplexShape.up ℤ) 0
  let e₁ : V₁ ≅ X.X 0 := (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 V₁).symm ≪≫
    ⟨e.inv.f 0, e.hom.f 0, by rw [← HomologicalComplex.comp_f, Iso.inv_hom_id]; rfl,
      by rw [← HomologicalComplex.comp_f, Iso.hom_inv_id]; rfl⟩
  let φ : V.carrier ≃ₗ[k] (degreeZero V).deg (-0) :=
    (LinearEquiv.ofTop _ (by simp [zeroGrading])).symm
  let e₂ : V.toComod ≅ X.X 0 := Comod.isoOfLinearEquiv (M := V.toComod)
    (N := (degreeZero V).piece (-0)) φ (LinearMap.ext fun v =>
      (degreeZero V).injective_rTensor_subtype _ (((degreeZero V).rTensor_subtype_piece_coact _
        (φ v)).trans (by
          rw [LinearMap.comp_apply, ← LinearMap.rTensor_comp_apply,
            show ((degreeZero V).deg (-0)).subtype ∘ₗ φ.toLinearMap = LinearMap.id from rfl,
            LinearMap.rTensor_id]
          rfl)))
  exact ⟨(toCochainFunctor k H).preimageIso ((toCochainFunctor k H).asEquivalence.counitIso.app _ ≪≫
    K.mapIso (e₂ ≪≫ e₁.symm) ≪≫ e.symm)⟩

variable [CharZero k] [Algebra.FiniteType k H] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Z : Prestack k}
  {η : classifyingPoints k H ⟶ Z.obj}

attribute [local instance] DivisionRing.toRatAlgebra

/-- The sheaf of a complex of representations. -/
def complexSheaf {G : (sections k H : SSet.{u + 1}) ⟶ (QCohTensor Z : SSet.{u + 1})}
    (hG : G ≫ qcohProj Z = sectionsProj k H) (M : ComoduleComplex k H) :
    (QCoh Z : SSet.{u + 1}) _⦋0⦌ :=
  (fibreMap G hG (NFin.pt.{u + 1} 1)).app _
    ((fibreMap (toSections k H) (toSections_proj k H) (NFin.pt.{u + 1} 1)).app _ (objectVertex M))

omit [Algebra.FiniteType k H] [Quasicategory (DGAlgebra k)] in
/-- Complexes of representations as sections, in the two forms. -/
theorem toSectionsUnderlying_app_point (M : ComoduleComplex k H) :
    (toSectionsUnderlying k H).app (op ⦋0⦌) (nerveEquiv.symm (ComoduleTuple.point M)) =
      (fibreMap (toSections k H) (toSections_proj k H) (NFin.pt.{u + 1} 1)).app _
        (objectVertex M) := by
  refine congrArg ((fibreMap (toSections k H) (toSections_proj k H) (NFin.pt.{u + 1} 1)).app _) ?_
  exact Subtype.ext (ComposableArrows.ext₀ rfl)

omit [Algebra.FiniteType k H] in
/-- The sheaf of a representation is that of the complex in degree zero. -/
theorem nonempty_iso_representationSheaf
    {G : (sections k H : SSet.{u + 1}) ⟶ (qcohMonoidal hm Z).total}
    (hG : IsSymMonFunctor (sectionsProj k H) (qcohProj Z) G) (V : FDComod.{u, u} k H) :
    Nonempty ((representationSheaf hG).obj V.toComod ≅
      objColour (C := qcohMonoidal hm Z) (complexSheaf hG.1 (degreeZero V))) := by
  obtain ⟨e⟩ := nonempty_iso_representationPoint V
  let L := underlyingToColours (qcohMonoidal hm Z)
  let F := toSectionsHo k H ⋙ (hoFunctor.map (InfinityCat.underlyingMap G hG.1)).toFunctor ⋙ L
  exact ⟨F.mapIso e ≪≫ eqToIso (congrArg (fun x => L.obj (Truncated.HomotopyCategory.mk
    ((InfinityCat.underlyingMap G hG.1).app _ x)))
      (toSectionsUnderlying_app_point (degreeZero V)))⟩

omit [Algebra.FiniteType k H] [Quasicategory (DGAlgebra k)] in
/-- The sheaf of a complex of representations has its class. -/
theorem isRepresentationClass_complexSheaf
    {s : nerve (TrivialTorsors k H) ⟶ (dgPoints Z : SSet.{u + 1})}
    (hs : IsResolvedLift (nerveMap (toBase k H)) η.left s)
    {G : (sections k H : SSet.{u + 1}) ⟶ (QCohTensor Z : SSet.{u + 1})}
    (hG : G ≫ qcohProj Z = sectionsProj k H)
    (hGR : AreNaturallyEquivalentOver (sectionsProj k H)
      (G ≫ coCartesianSectionsRestrictTo (moduleFamilyProj k) s hs.restrict_eq) (𝟙 _))
    (M : ComoduleComplex k H) :
    IsRepresentationClass η M (sheafClass (complexSheaf hG M)) := by
  refine ⟨s, _, hs, rfl, ?_⟩
  rw [← vertexModules_toSections]
  exact areNaturallyEquivalentOver_sectionMap_inverse hs hG hGR _

omit [CharZero k] [Algebra.FiniteType k H] [Quasicategory (DGAlgebra k)] in
/-- The tensor product with the trivial representation, in degree zero. -/
theorem nonempty_tensorPoint_iso_unit (W : FDComod.{u, u} k H) :
    Nonempty (tensorPoint ![degreeZero (𝟙_ (FDComod k H)), degreeZero W] ≅
      ComoduleTuple.point (degreeZero W)) := by
  have h : ∀ V : FDComod.{u, u} k H, (degreeZero V).deg 0 = ⊤ := fun V => by simp [zeroGrading]
  refine nonempty_tensorPoint_iso (h _) (h _) (h _) (TensorProduct.lid k W.carrier) fun x y => ?_
  refine (LinearMap.congr_fun (FDComod.lid_comm W) (x ⊗ₜ y)).trans ?_
  rw [← LinearMap.rTensor_comp_lTensor]
  rfl

omit [Algebra.FiniteType k H] in
/-- **The trivial representation gives the structure sheaf.** -/
theorem sheafClass_unit_eq_one (hη : IsClassifyingStack k H η) {x : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (hx : IsRepresentationClass η (degreeZero (𝟙_ (FDComod k H))) (sheafClass x)) :
    sheafClass x = 1 := by
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨s, hs⟩ : ∃ s : nerve (TrivialTorsors k H) ⟶ (dgPoints Z : SSet.{u + 1}),
      IsResolvedLift (nerveMap (toBase k H)) η.left s := exists_isResolvedLift (Over.w η)
  obtain ⟨G, hG, hGe, hGR⟩ := exists_sectionsInverse hη hs
  obtain ⟨c, hc, -, hmul⟩ := exists_isRepresentationClass hη
  obtain ⟨V, ⟨e₀⟩, ⟨e₁⟩⟩ := exists_iso_unit_representationColours (D := qcohMonoidal hm Z)
    (isSymMonFunctor_toSections_comp hG)
  let W : FDComod.{u, u} k H :=
    { toComod := V, isFinite := Module.Finite.equiv e₀.toLinearEquiv.symm }
  have hW : c (degreeZero W) = 1 := by
    rw [(hc _).unique hη (isRepresentationClass_complexSheaf hs hG.1 hGR _)]
    obtain ⟨i⟩ := nonempty_iso_representationSheaf (hm := hm) hG W
    exact CategoryTheory.toSkeleton_eq_toSkeleton_iff.2
      ⟨i.symm ≪≫ (representationColoursIso (D := qcohMonoidal hm Z) hG).app V ≪≫ e₁⟩
  rw [hx.unique hη (hc _), ← mul_one (c _), ← hW, ← hmul _ _ _ (nonempty_tensorPoint_iso_unit W)]

attribute [local instance] quasicategory_underlyingSSet_qcohMonoidal preadditive_hoQCoh
  hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh pretriangulated_hoQCoh
  preadditiveColours

/-- **Representations without invariants have no global sections** on the classifying stack. -/
theorem isZero_sections_of_isRepresentationClass (hZ : IsPerfectArtinStack Z)
    (hη : IsClassifyingStack k H η) {U : FDComod.{u, u} k H} [Injective U.toComod]
    (hU : ∀ f : 𝟙_ (FDComod k H) ⟶ U, f = 0) {x : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (hx : IsRepresentationClass η (degreeZero U) (sheafClass x))
    {R₀ : ColoursQCoh hm Z ⥤ ColoursQCoh hm (point k)}
    (adj₀ : pullbackColourMap hm (toPoint Z) ⊣ R₀) :
    IsZero (R₀.obj (objColour (C := qcohMonoidal hm Z) x)) := by
  obtain ⟨s, hs⟩ : ∃ s : nerve (TrivialTorsors k H) ⟶ (dgPoints Z : SSet.{u + 1}),
      IsResolvedLift (nerveMap (toBase k H)) η.left s := exists_isResolvedLift (Over.w η)
  obtain ⟨G, hG, hGe, hGR⟩ := exists_sectionsInverse hη hs
  obtain ⟨π, hπ⟩ := exists_isTrivialTorsorPoint k H (isEquivalence_toAnimated (k := k)) η
  have hc := isRepresentationClass_complexSheaf hs hG.1 hGR
  obtain ⟨i⟩ := nonempty_iso_representationSheaf (hm := hm) hG U
  obtain ⟨i₁⟩ := nonempty_iso_representationSheaf (hm := hm) hG (𝟙_ (FDComod k H))
  obtain ⟨j₁⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (sheafClass_unit_eq_one hη (hc _))
  obtain ⟨j⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (hx.unique hη (hc _))
  obtain ⟨hf, hf'⟩ := fullyFaithful_representationSheaf (hm := hm) hG hGe
  let Ψ : Comod.{u, u, u} k H ⥤ ColoursQCoh hm Z := representationSheaf hG
  have : Subsingleton ((𝟙_ (FDComod k H)).toComod ⟶ U.toComod) := ⟨fun f g => by
    have key : ∀ f : (𝟙_ (FDComod k H)).toComod ⟶ U.toComod, f = 0 := fun f =>
      Comod.hom_ext (congrArg FDComod.Hom.toLinearMap (hU (FDComod.ofHom f.1 f.2)))
    rw [key f, key g]⟩
  have : Subsingleton (𝟙_ (ColoursQCoh hm Z) ⟶ Ψ.obj U.toComod) :=
    ((show Ψ.obj (𝟙_ (FDComod k H)).toComod ≅ 𝟙_ (ColoursQCoh hm Z) from
      i₁ ≪≫ j₁).homFromEquiv (Z := Ψ.obj U.toComod)).symm.trans
        (Functor.FullyFaithful.ofFullyFaithful Ψ).homEquiv.symm |>.subsingleton
  exact (isZero_sections_representationSheaf hπ hs.1 hs.areNaturallyEquivalent hG hGe hGR adj₀ hZ
    hη U.toComod).of_iso
      (R₀.mapIso (show objColour (C := qcohMonoidal hm Z) x ≅ _ from j ≪≫ i.symm))

end SatakeTheory
