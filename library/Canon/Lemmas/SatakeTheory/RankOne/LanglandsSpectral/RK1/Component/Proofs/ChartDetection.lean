import Canon.Lemmas.InfinityCat.Stable.ShiftObjects
import Canon.Lemmas.InfinityCat.UnitVertexObject
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.IndCoherent.Proofs.CoherentGenerationInputs
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ZariskiRestriction.Proofs.PushforwardCriterion
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.SkyscraperUnits

/-!
# Pushforwards from finitely many affine charts detect

On a prestack with affine diagonal and finitely many affine charts containing its points with
values in fields, the pushforwards of the structure sheaves of the charts detect zero sheaves by
maps from their shifts, and skyscrapers see their invertible endomorphisms.  No ample bundle is
needed: every sheaf is built from pushforwards from the charts by finitely many triangles, and
the endomorphisms of one pushforward are the functions on the chart.

See more: Ben-Zvi, Francis and Nadler, Proposition 3.19.

## Main results

* `LanglandsSpectral.RK1.exists_detecting_charts`
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial Opposite
  MonoidalCategory DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack DerivedGeometry.PerfectStacks
  SatakeTheory.RankOne.DerivedGeometry.PerfectStacks InfinityCat InfinityCat.Operators
  InfinityFoundations
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k]

/-- In the modules at a point the shifts of an object with the class of the unit detect zero. -/
theorem isZero_of_forall_hom_shift_unit {v : (DGAlgebra k) _⦋0⦌}
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hv : v = algebraVertex R)
    [HasShift (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) ℤ]
    [Preadditive (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))]
    [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) n).Additive]
    (φ : SuspensionIso (underlying (modProj v) : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) (1 : ℤ)))
    {o : hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})}
    (ho : Nonempty ((underlyingToColours (moduleTensorCategoryAt v)).obj o ≅ 𝟙_ _))
    (b : hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))
    (hb : ∀ (n : ℤ) (f : o⟦n⟧ ⟶ b), f = 0) : IsZero b := by
  subst hv
  have := quasicategory_dgAlgebra k
  let D := moduleTensorCategoryAt (algebraVertex R)
  let LD := underlyingToColours D
  have : LD.IsEquivalence := isEquivalence_underlyingToColours D
  obtain ⟨c⟩ := ho
  obtain ⟨i⟩ := nonempty_objColour_iso_unit (C := D) (x := unitObject R)
    (isUnitObject_unitObject R D.isSymmetricMonoidal)
  let v₀ : (underlyingSSet D : SSet.{u + 1}) _⦋0⦌ := unitObject R
  let i' : LD.obj (hoObj v₀) ≅ 𝟙_ _ := i
  let e : o ≅ hoObj v₀ := LD.preimageIso (c ≪≫ i'.symm)
  refine isZero_of_forall_hom_unit_eq_zero φ b fun n f => ?_
  have h : SemifreeModule.unit R.1.obj = (SemifreeModule.unit R.1.obj).shift 0 :=
    (SemifreeModule.unit_shift_zero _).symm
  let e' : (hoObj v₀ : hoFunctor.obj (underlying (modProj (algebraVertex R)) : SSet.{u + 1})) =
      hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift 0)) :=
    congrArg (fun M => hoObj (moduleObject R M)) h
  have := hb n ((shiftFunctor _ n).map (e.hom ≫ eqToHom e') ≫ f)
  rwa [Preadditive.IsIso.comp_left_eq_zero] at this

section Units

variable [IsAlgClosed k] {U : Prestack k} (hY : IsSymmetricMonoidal (qcohProj U))

omit [IsAlgClosed k] in
/-- Evaluation at a point commutes with the passage to monoidal homotopy categories. -/
theorem nonempty_evaluationColours_iso (y : (dgPoints U : SSet.{u + 1}) _⦋0⦌) :
    Nonempty ((hoFunctor.map (underlyingEvaluation U y)).toFunctor ⋙
        underlyingToColours (moduleTensorCategoryAt ((dgPoints.algebra U).app _ y)) ≅
      underlyingToColours (qcohTensorCategory U hY) ⋙ evaluationColours hY y) := by
  let LC := underlyingToColours (qcohTensorCategory U hY)
  have : LC.IsEquivalence := isEquivalence_underlyingToColours _
  exact ⟨(Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight LC.asEquivalence.unitIso _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft LC (evaluationColoursIso hY y)⟩

/-- An endomorphism of a sheaf that is the unit on a chart is invertible on it, unless it
vanishes at a rational point of the chart. -/
theorem exists_rationalPoint_of_not_isIso {y : (dgPoints U : SSet.{u + 1}) _⦋0⦌}
    [Algebra.FiniteType k (schemeRing y)] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : (dgPoints.algebra U).app _ y = algebraVertex R) {A : HomotopyQCoh U hY}
    (η₀ : 𝟙_ _ ⟶ A) (hη : IsIso ((pointFunctor hY hR).map η₀)) (a : A ⟶ A)
    (ha : ¬IsIso ((pointFunctor hY hR).map a)) :
    ∃ (z : (dgPoints U : SSet.{u + 1}) _⦋0⦌) (S : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (hS : (dgPoints.algebra U).app _ z = algebraVertex S),
      IsRationalPoint z ∧ IsIso ((pointFunctor hY hS).map η₀) ∧
        letI := hoPreadditive (isStableCategory_moduleCategory S)
        (pointFunctor hY hS).map a = 0 := by
  have := quasicategory_dgAlgebra k
  obtain rfl : algebraOf ((dgPoints.algebra U).app _ y) = R := congrArg algebraOf hR
  let R := algebraOf ((dgPoints.algebra U).app _ y)
  obtain ⟨K, hK, ⟨eK⟩, ⟨k₁⟩⟩ := exists_pointFunctor_iso hY hR
  let w : (pointFunctor hY hR).obj A ≅ hoObj (unitObject R) :=
    (asIso ((pointFunctor hY hR).map η₀)).symm ≪≫ (eK.app _).symm ≪≫
      K.mapIso (Functor.Monoidal.εIso (evaluationColours hY y)).symm ≪≫ k₁
  have hst := isStableCategory_moduleCategory R
  have := hst.quasicategory
  let : Preadditive (hoFunctor.obj (moduleCategory R)) := hoPreadditive hst
  have := hasFiniteBiproducts_hoFunctor hst
  have : HasBinaryBiproducts (hoFunctor.obj (moduleCategory R)) :=
    hasBinaryBiproducts_of_finite_biproducts _
  obtain ⟨t, ht⟩ := (bijective_scalarEnd_unitObject (R := R)).2
    (w.inv ≫ (pointFunctor hY hR).map a ≫ w.hom)
  replace ht : (pointFunctor hY hR).map a = w.hom ≫ scalarEnd t _ ≫ w.inv := by
    rw [show scalarEnd t _ = _ from ht]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  have hu : ¬IsUnit t := fun hu => ha (by
    have := isIso_scalarEnd hu (hoObj (unitObject R))
    rw [ht]
    infer_instance)
  replace ht : (pointFunctor hY hR).map a = scalarEnd t _ :=
    ht.trans (scalarEnd_eq_conj t w).symm
  by_contra hcon
  refine hu (isUnit_of_forall_algHom_ne_zero (k := k) (A := schemeRing y) fun φ hφ => hcon ?_)
  obtain ⟨z, E, f, e, hE, hcl, he⟩ := exists_classical_edge (MorphismProperty.of_isPullback
    (P := SSet.leftHornInclusions.rlp) (isPullback_dgPoints U) U.2) y k φ.toRingHom
  let S := algebraOf ((dgPoints.algebra U).app _ z)
  have hS : (dgPoints.algebra U).app _ z = algebraVertex S := CoherentNerve.eq_ofNerve_zero _
  let : Preadditive (hoFunctor.obj (moduleCategory S)) :=
    hoPreadditive (isStableCategory_moduleCategory S)
  refine ⟨z, S, hS, ⟨hcl, ?_⟩, ?_, ?_⟩
  · have hk : ∀ c, algebraMap k (schemeRing z) c = e.symm c := fun c => by
      refine (e.eq_symm_apply).2 ?_
      rw [← (CommDGAlgCat.zeroHomologyMap f).commutes c, he]
      exact φ.commutes c
    rw [show (algebraMap k (schemeRing z) : k → schemeRing z) = e.symm from funext hk]
    exact e.symm.bijective
  · obtain ⟨η⟩ := nonempty_pointFunctor_edgeIso hY hR hS f E hE
    rw [NatIso.isIso_map_iff η]
    exact Functor.map_isIso (hoFunctor.map (moduleCategoryBaseChange f)).toFunctor _
  have := (isStableCategory_moduleCategory S).quasicategory
  have := hasFiniteBiproducts_hoFunctor (isStableCategory_moduleCategory S)
  have : HasBinaryBiproducts (hoFunctor.obj (moduleCategory S)) :=
    hasBinaryBiproducts_of_finite_biproducts _
  obtain ⟨η⟩ := nonempty_pointFunctor_edgeIso hY hR hS f E hE
  have h0 : CommDGAlgCat.zeroHomologyMap f t = 0 :=
    e.injective ((he t).trans (hφ.trans (map_zero e).symm))
  have h₁ : (pointFunctor hY hR ⋙ (hoFunctor.map (moduleCategoryBaseChange f)).toFunctor).map a =
      0 := by
    rw [Functor.comp_map, ht, map_baseChange_scalarEnd, h0]
    exact congrArg (fun c : CatCenter _ => c.app _) (map_zero (scalarCenter S))
  rw [← NatIso.naturality_2 η a, h₁, zero_comp, comp_zero]

include hY in
/-- **Skyscrapers see the invertible endomorphisms of a pushforward of the structure sheaf of a
chart.** -/
theorem isIso_chart_of_forall_skyscraper
    [Preadditive (hoFunctor.obj (QCoh U : SSet.{u + 1}))]
    {y : (dgPoints U : SSet.{u + 1}) _⦋0⦌} [Algebra.FiniteType k (schemeRing y)]
    {x : (QCoh U : SSet.{u + 1}) _⦋0⦌}
    (η₀ : hoObj (structureSheaf U) ⟶ hoObj x)
    (hη : IsIso ((hoFunctor.map (underlyingEvaluation U y)).toFunctor.map η₀))
    (hsky : ∀ σ : Prestack.point k ⟶ U, ∃ s, IsSkyscraper σ s) (u : hoObj x ⟶ hoObj x)
    (hu : ∀ σ s, IsSkyscraper σ s → ∀ φ : hoObj x ⟶ hoObj s, φ ≠ 0 →
      ∃ ψ : hoObj x ⟶ hoObj s, u ≫ ψ ≠ 0) :
    IsIso ((hoFunctor.map (underlyingEvaluation U y)).toFunctor.map u) := by
  have := quasicategory_dgAlgebra k
  let C := qcohTensorCategory U hY
  let LC := underlyingToColours C
  have : LC.IsEquivalence := isEquivalence_underlyingToColours C
  let LD := underlyingToColours (moduleTensorCategoryAt ((dgPoints.algebra U).app _ y))
  have : LD.IsEquivalence := isEquivalence_underlyingToColours _
  let R := algebraOf ((dgPoints.algebra U).app _ y)
  have hR : (dgPoints.algebra U).app _ y = algebraVertex R := CoherentNerve.eq_ofNerve_zero _
  obtain ⟨iU⟩ := nonempty_objColour_iso_unit (C := C)
    (IsUnitVertex.isUnitObject _ (isUnitVertex_structureSheaf U))
  let v₀ : (underlyingSSet C : SSet.{u + 1}) _⦋0⦌ := structureSheaf U
  let iU' : LC.obj (hoObj v₀) ≅ 𝟙_ _ := iU
  let η₁ : 𝟙_ _ ⟶ LC.obj (hoObj x) := iU'.inv ≫ LC.map η₀
  obtain ⟨K, hK, ⟨eK⟩, -⟩ := exists_pointFunctor_iso hY hR
  obtain ⟨cy⟩ := nonempty_evaluationColours_iso hY y
  have h₁ : IsIso ((evaluationColours hY y).map (LC.map η₀)) :=
    (NatIso.isIso_map_iff cy η₀).1
      (@Functor.map_isIso _ _ _ _ _ _ LD _ hη)
  have h₂ : IsIso ((pointFunctor hY hR).map η₁) := by
    rw [← NatIso.isIso_map_iff eK, Functor.comp_map, Functor.map_comp]
    infer_instance
  by_contra hc
  have hc' : ¬IsIso ((pointFunctor hY hR).map (LC.map u)) := fun h => hc (by
    have h₃ : IsIso ((evaluationColours hY y).map (LC.map u)) := by
      have : IsIso (K.map ((evaluationColours hY y).map (LC.map u))) :=
        (NatIso.isIso_map_iff eK _).2 h
      exact isIso_of_fully_faithful K _
    have : IsIso (LD.map ((hoFunctor.map (underlyingEvaluation U y)).toFunctor.map u)) :=
      (NatIso.isIso_map_iff cy u).2 h₃
    exact isIso_of_fully_faithful LD _)
  obtain ⟨z, S, hS, hz, hzη, hza⟩ := exists_rationalPoint_of_not_isIso hY hR η₁ h₂ (LC.map u) hc'
  obtain ⟨Kz, hKz, ⟨eKz⟩, -⟩ := exists_pointFunctor_iso hY hS
  let j : 𝟙_ _ ≅ (evaluationColours hY z).obj (PerfectStacks.homotopyClass hY x) :=
    Functor.Monoidal.εIso (evaluationColours hY z) ≪≫
      Kz.preimageIso (eKz.app _ ≪≫ asIso ((pointFunctor hY hS).map η₁) ≪≫ (eKz.app _).symm)
  let : Preadditive (hoFunctor.obj (moduleCategory S)) :=
    hoPreadditive (isStableCategory_moduleCategory S)
  have hv : (hoFunctor.map (Prestack.pointValue hS)).toFunctor.map u = 0 := by
    let F := (hoFunctor.map (Prestack.pointValue hS)).toFunctor
    have e : F.map u ≫ F.map (LC.asEquivalence.unit.app _) =
        F.map (LC.asEquivalence.unit.app _) ≫ F.map (LC.inv.map (LC.map u)) :=
      (F.map_comp _ _).symm.trans ((congrArg F.map
        (LC.asEquivalence.unit.naturality u)).trans (F.map_comp _ _))
    have : IsIso (F.map (LC.asEquivalence.unit.app (hoObj x))) :=
      (F.mapIso (LC.asEquivalence.unitIso.app (hoObj x))).isIso_hom
    exact (cancel_mono (F.map (LC.asEquivalence.unit.app (hoObj x)))).1
      ((e.trans ((congrArg (_ ≫ ·) hza).trans comp_zero)).trans zero_comp.symm)
  obtain ⟨σ, hσ⟩ := exists_forall_skyscraper_map hY hz hS j u hv
  obtain ⟨s, hs⟩ := hsky σ
  obtain ⟨⟨φ, hφ⟩, h₀⟩ := hσ s hs
  obtain ⟨ψ, hψ⟩ := hu σ s hs φ hφ
  exact hψ (h₀ ψ)

end Units

/-- Objects built by triangles from the images of jointly conservative reflections have no maps
to an object receiving none from those images. -/
theorem eq_zero_of_commuting_reflections {C : Type*} [Category C] [HasZeroObject C] [Preadditive C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {ι : Type*} [Finite ι] {D : ι → Type*} [∀ i, Category (D i)] [∀ i, HasZeroObject (D i)]
    [∀ i, Preadditive (D i)] [∀ i, HasShift (D i) ℤ]
    [∀ i (n : ℤ), (shiftFunctor (D i) n).Additive] [∀ i, Pretriangulated (D i)]
    (E : ∀ i, C ⥤ D i) [∀ i, (E i).CommShift ℤ] [∀ i, (E i).IsTriangulated]
    {G : ∀ i, D i ⥤ C} (adj : ∀ i, E i ⊣ G i) [∀ i, (G i).Full] [∀ i, (G i).Faithful]
    (hdet : ∀ X, (∀ i, IsZero ((E i).obj X)) → IsZero X)
    (hcomm : ∀ i j X, IsZero ((E j).obj X) → IsZero ((E j).obj ((G i).obj ((E i).obj X))))
    {Z : C} (hZ : ∀ i (M : D i) (f : (G i).obj M ⟶ Z), f = 0) {X : C} (f : X ⟶ Z) : f = 0 := by
  classical
  have := Fintype.ofFinite ι
  suffices key : ∀ (F : Finset ι) (X : C), (∀ i, i ∉ F → IsZero ((E i).obj X)) →
      ∀ f : X ⟶ Z, f = 0 from key Finset.univ X (fun i hi => (hi (Finset.mem_univ i)).elim) f
  intro F
  induction F using Finset.induction with
  | empty => exact fun X hX f => (hdet X fun i => hX i (Finset.notMem_empty i)).eq_of_src _ _
  | insert a F ha ih =>
    intro X hX f
    let η := (adj a).unit.app X
    obtain ⟨K, p, q, hK⟩ := distinguished_cocone_triangle₁ η
    have hE : IsIso ((E a).map η) := inferInstance
    have hKz : ∀ i, i ∉ F → IsZero ((E i).obj K) := fun i hi => by
      refine (Triangle.isZero₁_iff_isIso₂ _ ((E i).map_distinguished _ hK)).2 ?_
      by_cases h : i = a
      · subst h
        exact hE
      · have hXi := hX i (fun hm => (Finset.mem_insert.1 hm).elim h hi)
        exact ⟨0, hXi.eq_of_src _ _, (hcomm a i X hXi).eq_of_src _ _⟩
    obtain ⟨g, hg⟩ : ∃ g, f = η ≫ g := Triangle.yoneda_exact₂ _ hK f (ih K hKz _)
    rw [hg, hZ a _ g, comp_zero]

variable [IsAlgClosed k] {U : Prestack k} {κ : Type w}

/-- **The pushforwards of the structure sheaves of finitely many charts detect**, and skyscrapers
see their invertible endomorphisms. -/
theorem exists_detecting_charts [Finite κ] (hdiag : HasAffineDiagonal U.proj)
    {hC₀ : Quasicategory (QCoh U : SSet.{u + 1})}
    (hUp : InfinityCat.IsPresentable.{u} (QCoh U : SSet.{u + 1}))
    {y : κ → (dgPoints U : SSet.{u + 1}) _⦋0⦌} (hy : ∀ i, IsAffineOpenPoint U (y i).1.1)
    (hyU : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) U.proj x) →
      ∃ i, Nonempty (Edge (y i).1.1 x))
    (hft : ∀ i, Algebra.FiniteType k (schemeRing (y i))) :
    letI := hoPreadditive (isStableCategory_qcoh U)
    ∃ x : κ → (QCoh U : SSet.{u + 1}) _⦋0⦌,
      (∀ i, (∀ σ : Prestack.point k ⟶ U, ∃ s, IsSkyscraper σ s) →
        ∀ u : hoObj (x i) ⟶ hoObj (x i),
          (∀ σ s, IsSkyscraper σ s → ∀ φ : hoObj (x i) ⟶ hoObj s, φ ≠ 0 →
            ∃ ψ : hoObj (x i) ⟶ hoObj s, u ≫ ψ ≠ 0) → IsIso u) ∧
      ∀ Z : hoFunctor.obj (QCoh U : SSet.{u + 1}),
        (∀ i m (z : (QCoh U : SSet.{u + 1}) _⦋0⦌), IsShift (QCoh U : SSet.{u + 1}) m (x i) z →
          Subsingleton (hoObj z ⟶ Z)) → IsZero Z := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hY := isSymmetricMonoidal_qcohProj hm U
  have hT := isEquivalence_toAnimated k
  have hst := isStableCategory_qcoh U
  have := hst.quasicategory
  let : Preadditive (hoFunctor.obj (QCoh U : SSet.{u + 1})) := hoPreadditive hst
  let : HasShift (hoFunctor.obj (QCoh U : SSet.{u + 1})) ℤ := suspensionHasShift hst
  let φ := suspensionShiftIso hst
  have := hasZeroObject_hoFunctor hst.exists_zero
  have : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj (QCoh U : SSet.{u + 1})) n).Additive :=
    fun n => additive_shiftFunctor_hoFunctor hst n
  let : Pretriangulated (hoFunctor.obj (QCoh U : SSet.{u + 1})) := cofiberPretriangulated hst φ
  have hM : ∀ i, IsStableCategory
      (underlying (modProj ((dgPoints.algebra U).app _ (y i))) : SSet.{u + 1}) := fun i =>
    isStableCategory_underlying_modProj
  have := fun i => (hM i).quasicategory
  let : ∀ i, Preadditive (hoFunctor.obj
      (underlying (modProj ((dgPoints.algebra U).app _ (y i))) : SSet.{u + 1})) :=
    fun i => hoPreadditive (hM i)
  let : ∀ i, HasShift (hoFunctor.obj
      (underlying (modProj ((dgPoints.algebra U).app _ (y i))) : SSet.{u + 1})) ℤ :=
    fun i => suspensionHasShift (hM i)
  let ψ := fun i => suspensionShiftIso (hM i)
  have := fun i => hasZeroObject_hoFunctor (hM i).exists_zero
  have : ∀ i (n : ℤ), (shiftFunctor (hoFunctor.obj
      (underlying (modProj ((dgPoints.algebra U).app _ (y i))) : SSet.{u + 1})) n).Additive :=
    fun i n => additive_shiftFunctor_hoFunctor (hM i) n
  let : ∀ i, Pretriangulated (hoFunctor.obj
      (underlying (modProj ((dgPoints.algebra U).app _ (y i))) : SSet.{u + 1})) :=
    fun i => cofiberPretriangulated (hM i) (ψ i)
  choose P hP hmem hinit using hy
  choose G hGc hadj hfull hfaith hvals using fun i =>
    exists_chart_pushforward hT hdiag (hP i) (hmem i) (hinit i)
  let adj := fun i => Classical.choice (hadj i)
  have := hfull
  have := hfaith
  let E := fun i => (hoFunctor.map (underlyingEvaluation U (y i))).toFunctor
  choose _ hEt using fun i => exists_isTriangulated_of_preservesSmallColimits.{u, u + 1}
    (preservesSmallColimits_underlyingEvaluation U (y i)) (hM i).exists_zero φ (ψ i)
    hst.exists_zero (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh U) fun _ =>
        inferInstance)
    (fun _ => Iff.rfl) fun _ => Iff.rfl
  have hcol : ∀ i, InfinityCat.HasColimitsOfShape (Λ[2, 0] : SSet.{u + 1})
      (underlying (modProj ((dgPoints.algebra U).app _ (y i))) : SSet.{u + 1}) := fun i => by
    obtain ⟨R, hR⟩ : ∃ R, (dgPoints.algebra U).app _ (y i) = algebraVertex R :=
      ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
    rw [hR]
    obtain ⟨hq, hp⟩ := exists_isPresentable_moduleCategory R
    exact hp.hasColimitsOfShape (small_horn_two 0)
  choose _ hGt using fun i => exists_isTriangulated_of_preservesSmallColimits.{u, u + 1}
    (hGc i) hst.exists_zero (ψ i) φ (hM i).exists_zero
    (hcol i)
    (fun _ => Iff.rfl) fun _ => Iff.rfl
  let o := hoObj (X := (QCoh U : SSet.{u + 1})) (structureSheaf U)
  refine ⟨fun i => ((hoFunctor.map (G i)).toFunctor.obj ((E i).obj o)).as.as,
    fun i hsky u hu => ?_, fun Z hZ => ?_⟩
  · have := hft i
    have hη : IsIso ((E i).map ((adj i).unit.app o)) := inferInstance
    have hu' := isIso_chart_of_forall_skyscraper hY (y := y i) ((adj i).unit.app o) hη hsky u hu
    obtain ⟨v, rfl⟩ := (hoFunctor.map (G i)).toFunctor.map_surjective u
    have : IsIso v := by
      have := (NatIso.isIso_map_iff (asIso (adj i).counit) v).1 hu'
      exact this
    exact Functor.map_isIso _ v
  -- maps from the images of the charts
  have hright : ∀ i (M : hoFunctor.obj (underlying (modProj ((dgPoints.algebra U).app _ (y i)))
      : SSet.{u + 1})) (f : (hoFunctor.map (G i)).toFunctor.obj M ⟶ Z), f = 0 := fun i => by
    let D : SSet.QCat.{u + 1} :=
      ⟨(underlying (modProj ((dgPoints.algebra U).app _ (y i))) : SSet.{u + 1}),
          (hM i).quasicategory⟩
    let F : D ⟶ ⟨_, hC₀⟩ := ObjectProperty.homMk (G i)
    obtain ⟨R, hR⟩ : ∃ R, (dgPoints.algebra U).app _ (y i) = algebraVertex R :=
      ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
    obtain ⟨hq, hDp⟩ : ∃ h : Quasicategory D.obj, @InfinityCat.IsPresentable.{u} D.obj h := by
      change ∃ h : Quasicategory (underlying (modProj ((dgPoints.algebra U).app _ (y i))) :
        SSet.{u + 1}), @InfinityCat.IsPresentable.{u} _ h
      rw [hR]
      exact exists_isPresentable_moduleCategory R
    obtain ⟨H, ⟨adjH⟩⟩ := exists_adjunction_of_overObjects F fun d =>
      exists_isStronglyFinal_overObjects hDp (hasSmallFillers_of_locallySmall hUp.2.1) F.hom
        ((preservesSmallColimits_iff _).1 (hGc i)) d
    let a := adjH.homotopyCategoryAdjunction
    have hzero : IsZero ((hoFunctor.map H.hom).toFunctor.obj Z) := by
      let C := qcohTensorCategory U hY
      let LD := underlyingToColours (moduleTensorCategoryAt ((dgPoints.algebra U).app _ (y i)))
      obtain ⟨iU⟩ := nonempty_objColour_iso_unit (C := C)
        (IsUnitVertex.isUnitObject _ (isUnitVertex_structureSheaf U))
      obtain ⟨cy⟩ := nonempty_evaluationColours_iso hY (y i)
      refine isZero_of_forall_hom_shift_unit hR (ψ i) (o := (E i).obj o)
        ⟨cy.app o ≪≫ (evaluationColours hY (y i)).mapIso iU ≪≫
          (Functor.Monoidal.εIso (evaluationColours hY (y i))).symm⟩ _ fun n f => ?_
      let : HasShift ((truncation 2).obj (QCoh U : SSet.{u + 1})).HomotopyCategory ℤ :=
        suspensionHasShift hst
      obtain ⟨z, hz⟩ := Truncated.HomotopyCategory.mk_surjective
        (((hoFunctor.map (G i)).toFunctor.obj ((E i).obj o))⟦n⟧)
      have hs := hZ i n z ((isShift_iff φ hst n _ z).2 ⟨eqToIso hz.symm⟩)
      let c : (hoFunctor.map (G i)).toFunctor.obj (((E i).obj o)⟦n⟧) ≅ hoObj z :=
        ((hoFunctor.map (G i)).toFunctor.commShiftIso n).app _ ≪≫ eqToIso hz.symm
      refine (a.homEquiv _ _).symm.injective ((cancel_epi c.inv).1 (hs.elim _ _))
    intro M f
    exact (a.homEquiv _ _).injective (hzero.eq_of_tgt _ _)
  rw [IsZero.iff_id_eq_zero]
  exact eq_zero_of_commuting_reflections E adj
    (fun X hX => isZero_of_isZero_evaluation hT (fun i => ⟨P i, hP i, hmem i, hinit i⟩) hyU X hX)
    (fun i j X hX => by
      obtain ⟨w, hw, hwinit, hwv⟩ := hvals i (hP j) (hmem j) (hinit j)
      have hwij : w.1.1 ∈ P i ∩ P j := (vertex_mem_fullSubcomplex_iff w).1 hw
      obtain ⟨hci, hcinit⟩ := isStronglyInitial_dgPoints_of_open hT (hP i) (hmem i) (hinit i)
      obtain ⟨hcj, hcjinit⟩ := isStronglyInitial_dgPoints_of_open hT (hP j) (hmem j) (hinit j)
      obtain ⟨e⟩ := hcinit.nonempty_edge ⟨w, (vertex_mem_fullSubcomplex_iff _).2 hwij.1⟩
      obtain ⟨e'⟩ := hcjinit.nonempty_edge ⟨w, (vertex_mem_fullSubcomplex_iff _).2 hwij.2⟩
      exact isZero_evaluation_pushforward (hP i) ((hP i).inter (hP j)) hcinit hwinit
        (e.map (InfinityCat.fullSubcomplex _ _).ι) (adj i) (fun b n => hwv b.as.as n) (hP j)
        hcjinit (e'.map (InfinityCat.fullSubcomplex _ _).ι) X hX)
    hright _

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
