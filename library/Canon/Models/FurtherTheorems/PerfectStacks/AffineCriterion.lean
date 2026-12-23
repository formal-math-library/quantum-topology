import Canon.Lemmas.Algebra.Homology.DerivedCategory.CompactRestriction
import Canon.Lemmas.InfinityCat.RightAdjointValueExists
import Canon.Lemmas.FurtherTheorems.PerfectStacks.PerfectDirectImages
import Canon.FurtherTheorems.PerfectStacks.SmoothProper
import Canon.Models.FurtherTheorems.PerfectStacks.CompactModules

/-!
# Smooth and proper affine schemes

Let sheaves on `X` be modules over an ordinary algebra `S`, and sheaves on `X ×_k X` modules over an
ordinary algebra `D`, with the diagonal over `μ : D ⟶ S`.  Then `X` is smooth exactly when `S` is
compact in the derived category of `D`, and proper exactly when it is so in that of `k`.

## Main results

* `FurtherTheorems.PerfectStacks.isDualisable_directImage`
* `FurtherTheorems.PerfectStacks.perfectDirectImages_iff`
* `FurtherTheorems.PerfectStacks.isSmoothProper_iff`
-/

universe w w' u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SimplicialModuleTuple
  DerivedGeometry.FurtherTheory Triangulated.CompactThick FurtherTheory FurtherTheory.QCAffine
  FurtherTheory.SimplicialModules

noncomputable section

namespace FurtherTheorems.PerfectStacks

variable {k : Type u} [CommRing k] {R S : CommAlgCat.{u} k}

/-- If a prestack has one point over each algebra, its simplicial points are the algebras. -/
theorem isIso_algebra_of_isIso_proj {Y : Prestack k} (h : IsIso Y.proj) :
    IsIso (simplicialPointsOf.algebra Y) := by
  have hb : ∀ n, Function.Bijective (Y.proj.app n) := fun n =>
    (isIso_iff_bijective _).1 inferInstance
  have : ∀ n, IsIso ((simplicialPointsOf.algebra Y).app n) := fun n => by
    rw [isIso_iff_bijective]
    refine ⟨fun a b h => ?_, fun s => ?_⟩
    · exact Subtype.ext (Prod.ext ((hb n).1 (a.2.trans ((congrArg _ h).trans b.2.symm))) h)
    · obtain ⟨t, ht⟩ := (hb n).2 ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app n s)
      exact ⟨⟨(t, s), ht⟩, rfl⟩
  exact NatIso.isIso_of_isIso_app _

/-- The points of `Spec k` are the algebras, so every map of algebras is one of points. -/
theorem exists_edge_point {y z : (simplicialPointsOf (point k) : SSet.{u + 1}) _⦋0⦌}
    (hy : (simplicialPointsOf.algebra _).app _ y = nerveEquiv.symm ((constAlgebras k).obj R))
    (hz : (simplicialPointsOf.algebra _).app _ z = nerveEquiv.symm ((constAlgebras k).obj S))
    (f : R ⟶ S) : ∃ ε : SSet.Edge y z, (simplicialPointsOf.algebra (point k)).app _ ε.edge =
      (nerve.edgeMk ((constAlgebras k).map f)).edge := by
  have := point.isIso_algebra k
  have hinj : ∀ n, Function.Bijective ((simplicialPointsOf.algebra (point k)).app n) := fun n =>
    (isIso_iff_bijective _).1 inferInstance
  let e := nerve.edgeMk ((constAlgebras k).map f)
  obtain ⟨a, ha⟩ := (hinj _).2 e.edge
  refine ⟨SSet.Edge.mk a ((hinj _).1 ?_) ((hinj _).1 ?_), ha⟩
  · exact (δ_naturality_apply _ _ _).trans ((congrArg _ ha).trans (e.src_eq.trans hy.symm))
  · exact (δ_naturality_apply _ _ _).trans ((congrArg _ ha).trans (e.tgt_eq.trans hz.symm))

variable {X Y : Prestack k} {x : (simplicialPointsOf X : SSet.{u + 1}) _⦋0⦌}
  (hX : IsEquivalence (qcEvaluation X x))
  (hx : (simplicialPointsOf.algebra X).app _ x = nerveEquiv.symm ((constAlgebras k).obj S))
  {y : (simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌} (hY : IsEquivalence (qcEvaluation Y y))
  (hy : (simplicialPointsOf.algebra Y).app _ y = nerveEquiv.symm ((constAlgebras k).obj R))

/-- Every sheaf has a complex of modules as its value. -/
theorem exists_hasModule (M : (QC Y : SSet.{u + 1}) _⦋0⦌) : ∃ K, HasModule y hy M K := by
  have := isLocalization_moduleHo R
  have := Localization.essSurj (moduleHo R) (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
  exact ⟨_, ⟨((moduleHo R).objObjPreimageIso (hoObj ((evalFibre y hy).app _ M))).symm⟩⟩

include hX hY in
/-- Direct images exist between stacks whose sheaves are modules. -/
theorem exists_directImage (d : X ⟶ Y) (M : (QC X : SSet.{u + 1}) _⦋0⦌) :
    ∃ N, IsRightAdjointValueAt
      (fibreMap (qcPullback d) (qcPullback_proj d) (NFin.pt.{u + 1} 1)) M N := by
  have hX' := (compactlyGenerated_qc hX).1
  have hY' := (compactlyGenerated_qc hY).1
  have := hX'.1
  have := hY'.1
  exact exists_isRightAdjointValueAt hY'.isPresentable (hasSmallFillers_of_locallySmall hX'.2.2.1)
    (preservesSmallColimits_qcPullback (isCoCartesianFamily_simplicialModuleFamilyProj k)
      hasColimitsOfShape_modulesOver (fun L _ _ _ φ => exists_baseChange_preservesColimits L φ) d) M

/-- The algebra `S` as an object of the derived category of modules over `R`. -/
abbrev restricted (f : R ⟶ S) [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    DerivedCategory (ModuleCat.{u} R) :=
  (DerivedCategory.singleFunctor _ 0).obj
    ((ModuleCat.restrictScalars f.hom.toRingHom).obj (ModuleCat.of S S))

/-- An algebra is compact over one that it is isomorphic to. -/
theorem factorsFiniteSums_restricted_of_bijective [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    (f : R ⟶ S) (hf : Function.Bijective f.hom) : factorsFiniteSums.{u} _ (restricted f) := by
  let M := (ModuleCat.restrictScalars f.hom.toRingHom).obj (ModuleCat.of S S)
  let l : R →ₗ[R] M :=
    { toFun := f.hom
      map_add' := map_add f.hom
      map_smul' := map_mul f.hom }
  exact (factorsFiniteSums.{u} _).prop_of_iso ((DerivedCategory.singleFunctor _ 0).mapIso
    (LinearEquiv.ofBijective l hf).toModuleIso) DerivedCategory.factorsFiniteSums_free

section Affine

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)] {d : X ⟶ Y}
  (ε : SSet.Edge y ((simplicialPointsMap d).app _ x)) {f : R ⟶ S}
  (hε : (simplicialPointsOf.algebra Y).app _ ε.edge =
    (nerve.edgeMk ((constAlgebras k).map f)).edge)

include hX hY hx hy ε hε

/-- The direct image of the structure sheaf is perfect exactly when `S` is compact over `R`. -/
theorem isDualisable_directImage_unit_iff {M N} (hM : IsUnitVertex (qcProj X) M.1)
    (hN : IsRightAdjointValueAt
      (fibreMap (qcPullback d) (qcPullback_proj d) (NFin.pt.{u + 1} 1)) M N) :
    IsDualisable (qcProj Y) N ↔ factorsFiniteSums.{u} _ (restricted f) := by
  have h := HasModule.directImage (hx := hx) (hy := hy) d (isEquivalence_evalFibre hX hx)
    (isEquivalence_evalFibre hY hy) ε hε (hasModule_of_isUnitVertex hM) hN
  exact (h.isDualisable_iff hY).trans ((factorsFiniteSums.{u} _).prop_iff_of_iso
    (DerivedCategory.Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex
      (ModuleCat.restrictScalars f.hom.toRingHom) (ComplexShape.up ℤ) 0).app _)))

/-- **If `S` is compact over `R` then direct images of perfect complexes are perfect.** -/
theorem isDualisable_directImage (hS : factorsFiniteSums.{u} _ (restricted f)) {M N}
    (hM : IsDualisable (qcProj X) M) (hN : IsRightAdjointValueAt
      (fibreMap (qcPullback d) (qcPullback_proj d) (NFin.pt.{u + 1} 1)) M N) :
    IsDualisable (qcProj Y) N := by
  let _ := HasDerivedCategory.standard (ModuleCat.{u} S)
  obtain ⟨K, hK⟩ := exists_hasModule hx M
  exact ((hK.directImage (hy := hy) d (isEquivalence_evalFibre hX hx)
    (isEquivalence_evalFibre hY hy) ε hε hN).isDualisable_iff hY).2
      (DerivedCategory.factorsFiniteSums_restrictScalars _ hS ((hK.isDualisable_iff hX).1 hM))

/-- If `S` is compact over `R` then every perfect complex has a perfect direct image. -/
theorem perfectDirectImages (hS : factorsFiniteSums.{u} _ (restricted f)) : PerfectDirectImages d :=
  fun M hM =>
    have ⟨N, hN⟩ := exists_directImage hX hY d M
    ⟨N, isDualisable_directImage hX hx hY hy ε hε hS hM hN, hN⟩

/-- The direct image of the structure sheaf is perfect exactly when `S` is compact over `R`. -/
theorem exists_isUnitAdjointValue_iff :
    (∃ P, IsUnitAdjointValue (qcPullback d) (qcPullback_proj d) P ∧ IsDualisable (qcProj Y) P) ↔
      factorsFiniteSums.{u} _ (restricted f) :=
  ⟨fun ⟨_, ⟨_, hO, hP⟩, h⟩ => (isDualisable_directImage_unit_iff hX hx hY hy ε hε hO hP).1 h,
    fun h => (perfectDirectImages hX hx hY hy ε hε h).exists_isUnitAdjointValue⟩

/-- All perfect complexes have perfect direct images exactly when `S` is compact over `R`. -/
theorem perfectDirectImages_iff :
    PerfectDirectImages d ↔ factorsFiniteSums.{u} _ (restricted f) :=
  ⟨fun h => (exists_isUnitAdjointValue_iff hX hx hY hy ε hε).1 h.exists_isUnitAdjointValue,
    perfectDirectImages hX hx hY hy ε hε⟩

end Affine

/-- The structure map of an algebra. -/
abbrev structureMap (S : CommAlgCat.{u} k) : CommAlgCat.of k k ⟶ S :=
  CommAlgCat.ofHom (Algebra.ofId k S)

section Criterion

variable [HasDerivedCategory.{w} (ModuleCat.{u} (CommAlgCat.of k k))]

include hX hx

/-- **Proper affine schemes.**  The direct images to `Spec k` of perfect complexes are perfect
exactly when `S` is compact over `k`. -/
theorem perfectDirectImages_toPoint_iff :
    PerfectDirectImages (toPoint X) ↔ factorsFiniteSums.{u} _ (restricted (structureMap S)) := by
  obtain ⟨y, hy, hi⟩ := SimplicialQCohInitial.exists_initial_point k
  obtain ⟨ε, hε⟩ := exists_edge_point (R := CommAlgCat.of k k) hy
    (z := (simplicialPointsMap (toPoint X)).app _ x)
    (by rw [← NatTrans.comp_app_apply, simplicialPointsMap_algebra, hx]) (structureMap S)
  exact perfectDirectImages_iff hX hx (SimplicialQCohInitial.isEquivalence_qcEvaluation _ y hi) hy
    ε hε

variable {D : CommAlgCat.{u} k} [HasDerivedCategory.{w'} (ModuleCat.{u} D)]
  {w : (simplicialPointsOf (fibreProduct (toPoint X) (toPoint X)) : SSet.{u + 1}) _⦋0⦌}
  (hW : IsEquivalence (qcEvaluation _ w))
  (hw : (simplicialPointsOf.algebra _).app _ w = nerveEquiv.symm ((constAlgebras k).obj D))
  (ε : SSet.Edge w ((simplicialPointsMap (diagonalOverGround X)).app _ x)) {μ : D ⟶ S}
  (hε : (simplicialPointsOf.algebra _).app _ ε.edge =
    (nerve.edgeMk ((constAlgebras k).map μ)).edge)

include hW hw ε hε

/-- **Smooth and proper affine schemes.**  If sheaves on `X` and on its square are modules over `S`
and `D`, then `X` is smooth and proper exactly when `S` is compact over `D` and over `k`. -/
theorem isSmoothProper_iff : IsSmoothProper X ↔ factorsFiniteSums.{u} _ (restricted μ) ∧
    factorsFiniteSums.{u} _ (restricted (structureMap S)) :=
  and_congr (exists_isUnitAdjointValue_iff hX hx hW hw ε hε) (perfectDirectImages_toPoint_iff hX hx)

end Criterion

end FurtherTheorems.PerfectStacks

end
