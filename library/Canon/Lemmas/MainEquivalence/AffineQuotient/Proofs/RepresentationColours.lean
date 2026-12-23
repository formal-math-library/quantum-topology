import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.CompactColours
import Canon.Lemmas.SatakeTheory.Existence.Invariants.Proofs.InvariantSections
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy
import Canon.MainEquivalence.AffineQuotient

/-!
# Representations of any dimension as sheaves on the classifying stack

Over a field of characteristic zero the representations of an affine group are a full subcategory of
the monoidal homotopy category of sheaves on its classifying stack.  Short exact sequences become
triangles, and coproducts are kept.

## Main results

* `MainEquivalence.exists_representationColours`: the monoidal homotopy category.
* `MainEquivalence.exists_representationSheaves`: the triangulated homotopy category.
-/

noncomputable section

universe u

open CategoryTheory Limits Pretriangulated Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack DerivedGeometry.PerfectStacks DerivedGeometry.TrivialTorsors
  DerivedGeometry.ComoduleTuple DerivedGeometry.ComoduleComplex InfinityCat.Operators
  LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory
open InfinityCat.SymmetricMonoidalInfinityCategory

namespace MainEquivalence

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- A representation in degree zero, in the two forms of complexes. -/
theorem nonempty_representationPoint_iso (V : Comod.{u, u, u} k H) :
    Nonempty ((representationPoint k H).obj V ≅ ComoduleTuple.point (inDegreeZero V)) := by
  let X : CochainComplex (Comod.{u, u, u} k H) ℤ := (inDegreeZero V).toCochain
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
  let φ : V.carrier ≃ₗ[k] (inDegreeZero V).deg (-0) :=
    (LinearEquiv.ofTop _ (if_pos rfl)).symm
  let e₂ : V ≅ X.X 0 := Comod.isoOfLinearEquiv (M := V)
    (N := (inDegreeZero V).piece (-0)) φ (LinearMap.ext fun v =>
      (inDegreeZero V).injective_rTensor_subtype _ (((inDegreeZero V).rTensor_subtype_piece_coact _
        (φ v)).trans (by
          rw [LinearMap.comp_apply, ← LinearMap.rTensor_comp_apply]
          exact (LinearMap.congr_fun (LinearMap.rTensor_id H V.carrier) (V.coact v)).symm)))
  exact ⟨(toCochainFunctor k H).preimageIso ((toCochainFunctor k H).asEquivalence.counitIso.app _ ≪≫
    K.mapIso (e₂ ≪≫ e₁.symm) ≪≫ e.symm)⟩

variable [CharZero k] [Algebra.FiniteType k H] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Z : Prestack k}
  {η : classifyingPoints k H ⟶ Z.obj}

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours

/-- **Representations are sheaves on the classifying stack**, exactly and fully faithfully. -/
theorem exists_representationColours (hη : IsClassifyingStack k H η) :
    ∃ Ψ : Comod.{u, u, u} k H ⥤ ColoursQCoh hm Z, Ψ.Full ∧ Ψ.Faithful ∧
      (∀ S : ShortComplex (Comod.{u, u, u} k H), S.ShortExact →
        ∃ δ : Ψ.obj S.X₃ ⟶ (Ψ.obj S.X₁)⟦(1 : ℤ)⟧,
          Triangle.mk (Ψ.map S.f) (Ψ.map S.g) δ ∈ distTriang _) ∧
      (∀ J : Type u, PreservesColimitsOfShape (Discrete J) Ψ) ∧
      ∀ V (E : ColoursQCoh hm Z), IsRepresentationClass η (inDegreeZero V) (toSkeleton E) →
        Nonempty (Ψ.obj V ≅ E) := by
  let := HasDerivedCategory.standard (Comod.{u, u, u} k H)
  let := HasDerivedCategory.standard (ModuleCat.{u} k)
  obtain ⟨s, hs⟩ : ∃ s : nerve (TrivialTorsors k H) ⟶ (dgPoints Z : SSet.{u + 1}),
      IsResolvedLift (nerveMap (toBase k H)) η.left s := exists_isResolvedLift (Over.w η)
  obtain ⟨G, hG, hGe, hGR⟩ := exists_sectionsInverse hη hs
  obtain ⟨Φ, hΦ, ⟨φ⟩⟩ := exists_derived_sections_equivalence k H
  have hS := (isSymmetricMonoidal_sectionsProj k H).isCoCartesianFibration
  have hQ := (qcohMonoidal hm Z).isSymmetricMonoidal.isCoCartesianFibration
  have := hS.1
  have := hQ.1
  have hg : InfinityCat.IsEquivalence (InfinityCat.underlyingMap G hG.1) :=
    (hGe.isEquivalenceOver hS hQ hG.1).isEquivalence_underlyingMap
  obtain ⟨hf, hf'⟩ := fullyFaithful_representationSheaf (hm := hm) hG hGe
  let L : hoFunctor.obj (underlyingSSet (qcohMonoidal hm Z)) ⥤ ColoursQCoh hm Z :=
    underlyingToColours (qcohMonoidal hm Z)
  have : L.IsEquivalence := isEquivalence_underlyingToColours (qcohMonoidal hm Z)
  refine ⟨representationSheaf hG, hf, hf', fun S hS => ?_, fun J => ?_, fun V E hE => ?_⟩
  · let : L.CommShift ℤ := (chosenColours hm Z).commShift
    have : L.IsTriangulated := (chosenColours hm Z).isTriangulated
    obtain ⟨δ, hδ⟩ := exists_distinguished_representationClass exists_isPresentable_moduleCategory
      (suspensionHoQCoh hm Z) (fun _ => Iff.rfl) (isStableCategory_underlyingSSet_qcohMonoidal hm Z)
      hg hS
    exact ⟨_, L.map_distinguished _ hδ⟩
  · have := preservesColimitsOfShape_representationClass φ hg J
    exact comp_preservesColimitsOfShape
      (representationClass k H (InfinityCat.underlyingMap G hG.1)) L
  · obtain ⟨e⟩ := nonempty_representationPoint_iso V
    let F := toSectionsHo k H ⋙ (hoFunctor.map (InfinityCat.underlyingMap G hG.1)).toFunctor ⋙ L
    obtain ⟨j⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1
      ((isRepresentationClass_complexSheaf hs hG.1 hGR _).unique hη hE)
    exact ⟨F.mapIso e ≪≫ eqToIso (congrArg (fun x => L.obj (Truncated.HomotopyCategory.mk
      ((InfinityCat.underlyingMap G hG.1).app _ x))) (toSectionsUnderlying_app_point _)) ≪≫ j⟩

omit [Quasicategory (DGAlgebra k)] in
/-- **Representations are sheaves on the classifying stack**, exactly and fully faithfully: the same
in the triangulated homotopy category. -/
theorem exists_representationSheaves (hη : IsClassifyingStack k H η) :
    ∃ Ψ : Comod.{u, u, u} k H ⥤ StableHomotopy (isStableCategory_qcoh Z), Ψ.Full ∧ Ψ.Faithful ∧
      (∀ S : ShortComplex (Comod.{u, u, u} k H), S.ShortExact →
        ∃ δ : Ψ.obj S.X₃ ⟶ (Ψ.obj S.X₁)⟦(1 : ℤ)⟧,
          Triangle.mk (Ψ.map S.f) (Ψ.map S.g) δ ∈ distTriang _) ∧
      (∀ J : Type u, PreservesColimitsOfShape (Discrete J) Ψ) ∧
      ∀ V (x : (QCoh Z : SSet.{u + 1}) _⦋0⦌),
        IsRepresentationClass η (inDegreeZero V) (sheafClass x) → Nonempty (Ψ.obj V ≅ hoObj x) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨Ψ, _, _, hexact, _, hΨ⟩ := exists_representationColours (hm := hm) hη
  let K : StableHomotopy (isStableCategory_qcoh Z) ⥤ ColoursQCoh hm Z := hoToColours hm Z
  let : K.CommShift ℤ := (chosenColours hm Z).commShift
  have : K.IsTriangulated := (chosenColours hm Z).isTriangulated
  have : K.IsEquivalence := isEquivalence_underlyingToColours (qcohMonoidal hm Z)
  let adj : K ⊣ K.inv := K.asEquivalence.toAdjunction
  let : K.inv.CommShift ℤ := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have := adj.isTriangulated_rightAdjoint
  refine ⟨Ψ ⋙ K.inv, inferInstance, inferInstance, fun S hS => ?_, fun J => inferInstance,
    fun V x hx => ?_⟩
  · obtain ⟨δ, hδ⟩ := hexact S hS
    exact ⟨_, K.inv.map_distinguished _ hδ⟩
  · obtain ⟨i⟩ := hΨ V (K.obj (hoObj x)) hx
    exact ⟨K.inv.mapIso i ≪≫ (asIso adj.unit).symm.app _⟩

end MainEquivalence

end
