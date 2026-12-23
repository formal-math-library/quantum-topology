import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.LinearRepresentations
import Canon.Lemmas.SatakeTheory.Existence.Invariants.Proofs.InvariantSections
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.AdditiveSheaves

/-!
# The braided functor of the sheaves of representations

Finite-dimensional representations of an affine group, as complexes in degree zero, are a braided
monoidal functor to complexes of representations.  So their sheaves on the classifying stack are a
braided monoidal functor.  It is additive, and short exact sequences give triangles.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, proof of
Proposition 3.21.

## Main definitions and results

* `SatakeTheory.MainEquivalence.repColours`: representations as complexes, a braided functor.
* `SatakeTheory.MainEquivalence.repSheaves`: the sheaves, a braided functor.
* `SatakeTheory.MainEquivalence.exists_distinguished_repSheaves`: the triangles.
* `SatakeTheory.MainEquivalence.exists_representationFunctor`: the functor on a classifying stack.
-/

noncomputable section

universe u

open CategoryTheory Limits Pretriangulated MonoidalCategory Simplicial Opposite SSet InfinityCat
  InfinityCat.Operators DerivedGeometry DerivedGeometry.ComoduleTuple DerivedGeometry.Prestack
  DerivedGeometry.PerfectStacks DerivedGeometry.TrivialTorsors LanglandsSpectral
  LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

/-- Isomorphic functors give the same triangles. -/
theorem exists_distinguished_of_iso {C D : Type*} [Category* C] [Category* D] [HasShift D ℤ]
    [HasZeroObject D] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    {F G : C ⥤ D} (e : F ≅ G) {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {δ : F.obj Z ⟶ (F.obj X)⟦(1 : ℤ)⟧}
    (h : Triangle.mk (F.map f) (F.map g) δ ∈ distTriang D) :
    ∃ δ', Triangle.mk (G.map f) (G.map g) δ' ∈ distTriang D := by
  refine ⟨e.inv.app Z ≫ δ ≫ (e.hom.app X)⟦1⟧' , isomorphic_distinguished _ h _ (Triangle.isoMk _ _
    (e.app X).symm (e.app Y).symm (e.app Z).symm (e.inv.naturality f) (e.inv.naturality g) ?_)⟩
  change (e.inv.app Z ≫ δ ≫ (e.hom.app X)⟦1⟧' ) ≫ (e.inv.app X)⟦1⟧' = e.inv.app Z ≫ δ
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app,
    CategoryTheory.Functor.map_id, Category.comp_id]

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The product of two representations in degree zero is their tensor product. -/
def tensorRepColour (V W : FDComod.{u, u} k H) : repColour V ⊗ repColour W ≅ repColour (V ⊗ W) :=
  descIso (x := (repColour V ⊗ repColour W : ComplexColours k H)) (y := repColour (V ⊗ W))
    (isColourPair_projHom V W).isUniversalArrow_join
    (isUniversalArrow_of_isStronglyCocartesian (isStronglyCocartesian_multiply V W))
    ((selection_combine _ _ _ _).trans isUnion_multiply.symm)

/-- Maps out of a product of two representations are known from the pair. -/
theorem join_tensorRepColour (V W : FDComod.{u, u} k H) :
    (isColourPair_projHom V W).join ≫ (tensorRepColour V W).hom.1 = multiply V W :=
  fac_descIso (x := (repColour V ⊗ repColour W : ComplexColours k H)) (y := repColour (V ⊗ W))
    (f := (isColourPair_projHom V W).join) (g := multiply V W)

variable (k H) in
/-- Representations in degree zero, in the monoidal category of complexes. -/
abbrev repColours : FDComod.{u, u} k H ⥤ ComplexColours k H :=
  degreeZeroPoint k H

/-- The trivial representation in degree zero is the unit. -/
theorem nonempty_unit_iso_repColour :
    Nonempty (𝟙_ (ComplexColours k H) ≅ repColour (𝟙_ (FDComod.{u, u} k H))) := by
  let F : ComplexColours k k ⥤ ComplexColours k H := restrictColours (Bialgebra.unitBialgHom k H)
  let e : (𝟙_ (FDComod.{u, u} k k)).restrict (Bialgebra.unitBialgHom k H : k →ₗc[k] H) ≅
      𝟙_ (FDComod.{u, u} k H) := (FDComod.corestrictεIso (Bialgebra.unitBialgHom k H)).symm
  exact ⟨Functor.Monoidal.εIso F ≪≫ F.mapIso (asIso (elementColour (V := 𝟙_ (FDComod.{u, u} k k))
    (1 : k))) ≪≫ (degreeZeroPoint k H).mapIso e⟩

/-- The product of two representations is natural. -/
theorem tensorRepColour_natural {V V' W W' : FDComod.{u, u} k H} (f : V ⟶ V') (g : W ⟶ W') :
    ((repColours k H).map f ⊗ₘ (repColours k H).map g) ≫ (tensorRepColour V' W').hom =
      (tensorRepColour V W).hom ≫ (repColours k H).map (f ⊗ₘ g) := by
  obtain ⟨e, -, h₁, h₂, h₃⟩ := StepTuple.exists_map_pair f g
  exact (isColourPair_projHom V W).desc_naturality (isColourPair_projHom V' W') isUnion_multiply
    isUnion_multiply (e := e.map) (congrArg StepTuple.Hom.map h₁)
    (congrArg StepTuple.Hom.map h₂) (congrArg StepTuple.Hom.map h₃)

/-- A choice of two members is universal. -/
theorem isUniversalArrow_toPair {T : StepTuple k H} {V W : FDComod.{u, u} k H}
    {h : T ⟶ StepTuple.ofReps ![V, W]}
    (h₀ : IsUniversalArrow (toFinPtd k H) (h ≫ StepTuple.first V W).map)
    (h₁ : IsUniversalArrow (toFinPtd k H) (h ≫ StepTuple.second V W).map) :
    IsUniversalArrow (toFinPtd k H) h.map :=
  IsOperatorTuple.isUniversalArrow_of_components
    (isStronglyCocartesian_projHom fun a => degreeZero (![V, W] a))
    (isOperatorCategory_toFinPtd k H) rfl h.map (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)

/-- The products of three representations agree. -/
theorem tensorRepColour_assoc (U V W : FDComod.{u, u} k H) :
    (tensorRepColour U V).hom ▷ (repColours k H).obj W ≫ (tensorRepColour (U ⊗ V) W).hom ≫
        (repColours k H).map (α_ U V W).hom =
      (α_ (repColour U : ComplexColours k H) (repColour V) (repColour W)).hom ≫
        (repColours k H).obj U ◁ (tensorRepColour V W).hom ≫ (tensorRepColour U (V ⊗ W)).hom := by
  obtain ⟨a, b, l, r, -, ⟨a₁, a₂, b₁, b₂⟩, ⟨l₁, l₂, r₁, r₂⟩, h⟩ := StepTuple.exists_triple U V W
  have key {X Y Y' Z : StepTuple k H} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z}
      (h : f ≫ g = f' ≫ g') : f.map ≫ g.map = f'.map ≫ g'.map := congrArg StepTuple.Hom.map h
  have hu (i : Fin 3) := isUniversalArrow_of_isStronglyCocartesian
    (isStronglyCocartesian_projHom (fun a => degreeZero (![U, V, W] a)) i)
  have hp : IsUniversalArrow (toFinPtd k H) a.map :=
    isUniversalArrow_toPair (a₁ ▸ hu 0) (a₂ ▸ hu 1)
  have hq : IsUniversalArrow (toFinPtd k H) b.map :=
    isUniversalArrow_toPair (b₁ ▸ hu 1) (b₂ ▸ hu 2)
  let j := isColourPair_projHom (U ⊗ V) W
  let α := (repColours k H).map (α_ U V W).hom
  have hm : IsColourPair.IsUnion (hP := isOperatorCategory_toFinPtd k H) (x := repColour (U ⊗ V))
      (y := repColour W) (z := repColour (U ⊗ V ⊗ W))
      (projHom (fun a => degreeZero (![U ⊗ V, W] a)) 0)
      (projHom (fun a => degreeZero (![U ⊗ V, W] a)) 1) (multiply (U ⊗ V) W ≫ α.1) :=
    (selection_comp_colourHom _ α).trans isUnion_multiply
  have hα : (tensorRepColour (U ⊗ V) W).hom ≫ α = j.desc (multiply (U ⊗ V) W ≫ α.1) hm :=
    colourHom_ext j.isUniversalArrow_join ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ α.1) (join_tensorRepColour (U ⊗ V) W)).trans (j.join_desc hm).symm))
  rw [hα]
  have hT : Operators.Disjoint (selection (x := repColour U) (a ≫ StepTuple.first U V).map)
      (selection (x := repColour W) (b ≫ StepTuple.second V W).map) := by
    rw [a₁, b₂]
    refine (congrArg₂ Operators.Disjoint
      (selection_of_isHomLift (x := repColour U) _ (isStronglyCocartesian_projHom
        (fun a => degreeZero (![U, V, W] a)) 0).toIsHomLift)
      (selection_of_isHomLift (x := repColour W) _ (isStronglyCocartesian_projHom
        (fun a => degreeZero (![U, V, W] a)) 2).toIsHomLift)).mpr ?_
    exact (disjoint_rho (i := (0 : Fin 3)) (j := 2) (by decide)).comp _
  exact ((isColourPair_projHom U V).desc_assoc_iff isUnion_multiply (isColourPair_projHom V W)
    isUnion_multiply j hm (isColourPair_projHom U (V ⊗ W)) isUnion_multiply hp hq
    (key (a₂.trans b₁.symm) :) hT (key l₁ :) (key l₂ :) (key r₁ :) (key r₂ :)).2
      (congrArg StepTuple.Hom.map h)

/-- Products of two representations can be exchanged. -/
theorem tensorRepColour_braiding (V W : FDComod.{u, u} k H) :
    (tensorRepColour V W).hom ≫ (repColours k H).map (β_ V W).hom =
      (β_ (repColour V : ComplexColours k H) (repColour W)).hom ≫ (tensorRepColour W V).hom := by
  obtain ⟨s, h₁, h₂, h⟩ := StepTuple.exists_swap V W
  have hs : (isColourPair_projHom V W).join ≫
      (β_ (repColour V : ComplexColours k H) (repColour W)).hom.1 =
        s.map ≫ (isColourPair_projHom W V).join :=
    (combine_swap _ _ _ _).trans ((combine_congr _ (congrArg StepTuple.Hom.map h₁).symm
      (congrArg StepTuple.Hom.map h₂).symm _).trans ((isColourPair_projHom W V).comp_join _).symm)
  refine colourHom_ext (isColourPair_projHom V W).isUniversalArrow_join ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ((repColours k H).map (β_ V W).hom).1)
    (join_tensorRepColour V W)).trans ((congrArg StepTuple.Hom.map h).trans ?_))
  exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (tensorRepColour W V).hom.1) hs).trans
    ((Category.assoc _ _ _).trans (congrArg (s.map ≫ ·) (join_tensorRepColour W V))))).symm

variable (k H) in
/-- The monoidal structure of representations as complexes in degree zero. -/
theorem exists_coreMonoidal_repColours : ∃ h : (repColours k H).CoreMonoidal,
    h.μIso = tensorRepColour :=
  exists_coreMonoidal (repColours k H) tensorRepColour tensorRepColour_natural
    tensorRepColour_assoc nonempty_unit_iso_repColour.some

/-- **Representations as complexes in degree zero** are a monoidal functor. -/
instance : (repColours k H).Monoidal :=
  (exists_coreMonoidal_repColours k H).choose.toMonoidal

/-- The products of its values. -/
theorem μ_repColours (V W : FDComod.{u, u} k H) :
    Functor.LaxMonoidal.μ (repColours k H) V W = (tensorRepColour V W).hom :=
  congrArg (fun m => (m V W).hom) (exists_coreMonoidal_repColours k H).choose_spec

/-- It is braided. -/
instance : (repColours k H).Braided where
  braided V W := by rw [μ_repColours, μ_repColours, tensorRepColour_braiding]

/-- Short exact sequences of finite-dimensional representations. -/
theorem shortExact_toComod {S : ShortComplex (FDComod.{u, u} k H)} (hS : S.ShortExact) :
    (ShortComplex.mk ((toComod k H).map S.f) ((toComod k H).map S.g)
      (congrArg (toComod k H).map S.zero)).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  exact
  { exact := (ShortComplex.exact_map_iff_of_faithful _ (Comod.forget k H)).1
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
        (LinearMap.exact_iff.2 (FDComod.range_eq_ker_of_shortExact hS).symm))
    mono_f := Comod.mono_of_injective' _ (FDComod.injective_of_mono S.f)
    epi_g := (Comod.forget k H).epi_of_epi_map
      ((ModuleCat.epi_iff_surjective _).2 (FDComod.surjective_of_epi S.g)) }

section Sheaves

variable [CharZero k] [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {Z : Prestack k} {G : (sections k H : SSet.{u + 1}) ⟶ (qcohMonoidal hm Z).total}
  (hG : IsSymMonFunctor (sectionsProj k H) (qcohProj Z) G)

/-- **The sheaves of representations**, as a braided functor. -/
abbrev repSheaves : FDComod.{u, u} k H ⥤ ColoursQCoh hm Z :=
  repColours k H ⋙ complexColours (D := qcohMonoidal hm Z) (isSymMonFunctor_toSections_comp hG)

attribute [local instance] quasicategory_underlyingSSet_qcohMonoidal preadditive_hoQCoh
  hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh pretriangulated_hoQCoh
  preadditiveColours hasShiftColours hasZeroObjectColours additiveShiftColours
  pretriangulatedColours

/-- **Short exact sequences of representations** give triangles of sheaves. -/
theorem exists_distinguished_repSheaves (hGe : InfinityCat.IsEquivalence G)
    {S : ShortComplex (FDComod.{u, u} k H)} (hS : S.ShortExact) :
    ∃ δ : (repSheaves hG).obj S.X₃ ⟶ ((repSheaves hG).obj S.X₁)⟦(1 : ℤ)⟧,
      Triangle.mk ((repSheaves hG).map S.f) ((repSheaves hG).map S.g) δ ∈ distTriang _ := by
  have hS' := (isSymmetricMonoidal_sectionsProj k H).isCoCartesianFibration
  have hQ := (qcohMonoidal hm Z).isSymmetricMonoidal.isCoCartesianFibration
  have := hS'.1
  have := hQ.1
  have hg : InfinityCat.IsEquivalence (InfinityCat.underlyingMap G hG.1) :=
    (hGe.isEquivalenceOver hS' hQ hG.1).isEquivalence_underlyingMap
  let L : hoFunctor.obj (underlyingSSet (qcohMonoidal hm Z)) ⥤ ColoursQCoh hm Z :=
    underlyingToColours (qcohMonoidal hm Z)
  let : L.CommShift ℤ := (chosenColours hm Z).commShift
  have : L.IsTriangulated := (chosenColours hm Z).isTriangulated
  obtain ⟨δ, hδ⟩ := exists_distinguished_representationClass exists_isPresentable_moduleCategory
    (suspensionHoQCoh hm Z) (fun _ => Iff.rfl) (isStableCategory_underlyingSSet_qcohMonoidal hm Z)
    hg (shortExact_toComod hS)
  let Ψ : Point k H ⥤ ColoursQCoh hm Z :=
    complexColours (D := qcohMonoidal hm Z) (isSymMonFunctor_toSections_comp hG)
  let e : toComod k H ⋙ representationClass k H (InfinityCat.underlyingMap G hG.1) ⋙ L ≅
      repSheaves hG := Functor.isoWhiskerLeft (toComod k H) (representationColoursIso hG) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight degreeZeroPointIso Ψ
  have h := L.map_distinguished _ hδ
  exact exists_distinguished_of_iso e (f := S.f) (g := S.g)
    (δ := L.map δ ≫ (L.commShiftIso (1 : ℤ)).hom.app _) h

end Sheaves

variable [CharZero k] [Algebra.FiniteType k H] {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}

attribute [local instance] additiveColours

/-- **The sheaves of representations** on a classifying stack are an additive braided functor. -/
theorem exists_representationFunctor (hη : IsClassifyingStack k H η) :
    ∃ (V : FDComod.{u, u} k H ⥤ sheafColours Z) (_ : V.Braided), V.Additive ∧
      ∀ U, IsRepresentationClass η (SatakeTheory.degreeZero U) (toSkeleton (V.obj U)) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨s, hs⟩ : ∃ s : nerve (TrivialTorsors k H) ⟶ (dgPoints Z : SSet.{u + 1}),
      IsResolvedLift (nerveMap (toBase k H)) η.left s := exists_isResolvedLift (Over.w η)
  obtain ⟨G, hG, hGe, hGR⟩ := exists_sectionsInverse hη hs
  refine ⟨repSheaves (hm := hm) hG, inferInstance, ?_, fun U =>
    isRepresentationClass_complexSheaf hs hG.1 hGR _⟩
  have : PreservesFiniteCoproducts (repSheaves (hm := hm) hG) := by
    let := preadditiveColours hm Z
    have : (repSheaves (hm := hm) hG).Additive := additive_repColours hG hGe
    infer_instance
  have : HasZeroObject (sheafColours Z) := hasZeroObjectColours hm Z
  exact additive_of_preservesFiniteCoproducts _

end SatakeTheory.MainEquivalence

end
