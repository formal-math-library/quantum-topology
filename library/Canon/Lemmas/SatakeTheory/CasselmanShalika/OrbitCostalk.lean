import Canon.Lemmas.AlgebraicGeometry.ReducedPointLocus
import Canon.Lemmas.LanglandsSatake.Fibre.CostalkMinimal
import Canon.Lemmas.LanglandsSatake.SmoothOfDimension
import Canon.Lemmas.LanglandsSatake.Weight.ComponentTopology
import Canon.Lemmas.SatakeTheory.CasselmanShalika.ConstantFactor
import Canon.Lemmas.SatakeTheory.ConvolutionNotions.ClosedIntermediate
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.ProductCharts
import Canon.Lemmas.SatakeTheory.PinningPart2.FibreInstance.ClosedProduct

/-!
# Intersection cohomology modules on the orbit

Let `Y` be a smooth irreducible subvariety of dimension `d`.  The inverse image of the intermediate
extension of its functions along a map from a smooth variety of dimension `e` to `Y` is the
functions in degree `d - e`.  This applies to the intersection cohomology modules of the affine
Grassmannian and to their orbits, and to points.

## Main results

* `SatakeTheory.nonempty_holPull_iso_of_range_subset`: intermediate extensions.
* `SatakeTheory.nonempty_holPull_iso_of_range_subset_schubertCell`,
  `SatakeTheory.nonempty_holPull_iso_of_mem_schubertCell`: intersection cohomology modules.
* `SatakeTheory.isZero_holPull_of_notMem_schubertVariety`: they vanish off the Schubert variety.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison DerivedCategory LanglandsSatake LanglandsStatement

namespace SatakeTheory

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (Q : HolonomicPreservation.{w} k) {T : SmoothVariety k}
  (hT : IsHolonomicDModule (structureModule T.obj)) (e : ℕ)
  [SmoothOfRelativeDimension e (toSchemeHom (toPoint T))]

/-- The functions on a smooth variety are the shifted inverse image of those on the point. -/
private theorem nonempty_holPull_toPoint_iso :
    Nonempty ((Q.holPull (toPoint T)).obj holUnit ≅ (moduleComplex T hT)⟦(e : ℤ)⟧) := by
  have := T.property.1
  have := (point (k := k)).property.1
  obtain ⟨a⟩ := nonempty_shriekPullback_single_shift_iso (toPoint T) e
    (structureModule (point (k := k)).obj)
  exact ⟨(holonomicComplexes _).ι.preimageIso (a ≪≫ (shiftFunctor _ (e : ℤ)).mapIso
    ((singleFunctor _ 0).mapIso (transferPullbackEvalIso (toPoint T).hom)) ≪≫
      (((holonomicComplexes _).ι.commShiftIso (e : ℤ)).app (moduleComplex T hT)).symm)⟩

/-- The inverse images of the functions on smooth varieties. -/
private theorem nonempty_holPull_functions_iso {S : SmoothVariety k}
    (hS : IsHolonomicDModule (structureModule S.obj)) (d : ℕ)
    [SmoothOfRelativeDimension d (toSchemeHom (toPoint S))] (z : T ⟶ S) :
    Nonempty ((Q.holPull z).obj (moduleComplex S hS) ≅ (moduleComplex T hT)⟦(e - d : ℤ)⟧) := by
  obtain ⟨a⟩ := nonempty_holPull_toPoint_iso Q hS d
  obtain ⟨b⟩ := nonempty_holPull_toPoint_iso Q hT e
  obtain ⟨c⟩ := Q.nonempty_holPullComp z (toPoint S)
  rw [LanglandsSatake.eq_toPoint (z ≫ toPoint S)] at c
  exact ⟨((shiftFunctorCompIsoId _ (d : ℤ) (-d) (by omega)).app _).symm ≪≫
    (shiftFunctor _ (-(d : ℤ))).mapIso ((((Q.holPull z).commShiftIso (d : ℤ)).app _).symm ≪≫
      (Q.holPull z).mapIso a.symm ≪≫ c.app _ ≪≫ b) ≪≫
        ((shiftFunctorAdd' _ (e : ℤ) (-d) (e - d) (by omega)).app _).symm⟩

variable [IsAlgClosed k]

/-- Intermediate extensions of the functions on closed subvarieties. -/
private theorem nonempty_holPull_iso_of_isClosedImmersion {S W : SmoothVariety k}
    [IrreducibleSpace S.obj.left] (g : S ⟶ W) [hg : IsClosedImmersion g.hom.left]
    {M : SheafOfModules.{u} (differentialOperatorSheaf W.obj)}
    (hM₀ : IsHolonomicDModule M)
    (hM : IsIntermediateExtensionOfStructure W.obj (Set.range g.hom.left) M) (d : ℕ)
    [SmoothOfRelativeDimension d (toSchemeHom (toPoint S))] (z : T ⟶ S) :
    Nonempty ((Q.holPull (z ≫ g)).obj (moduleComplex W hM₀) ≅
      (moduleComplex T hT)⟦(e - d : ℤ)⟧) := by
  have := W.property.1
  have := S.property.1
  obtain ⟨i⟩ := hM.nonempty_iso_pushforwardDModule g.hom
  have hS : IsHolonomicDModule (structureModule S.obj) := isHolonomicDModule_structureModule
  obtain ⟨p⟩ := nonempty_directImage_singleObj_iso g.hom (structureModule S.obj)
  let E : moduleComplex W hM₀ ≅ (Q.holPush g).obj (moduleComplex S hS) :=
    (holonomicComplexes _).ι.preimageIso ((singleFunctor _ 0).mapIso i ≪≫ p.symm)
  obtain ⟨I⟩ := nonempty_holonomicInputs Q
  obtain ⟨adj, _⟩ := I.closedAdj g hg
  obtain ⟨u⟩ := nonempty_holPull_functions_iso Q hT e hS d z
  obtain ⟨c⟩ := Q.nonempty_holPullComp z g
  exact ⟨(c.app _).symm ≪≫ (Q.holPull z).mapIso ((Q.holPull g).mapIso E ≪≫
    (asIso (adj.unit.app (moduleComplex S hS))).symm) ≪≫ u⟩

omit [∀ X : Over (Spec (CommRingCat.of k)),
  HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- Subvarieties with intermediate extensions are smooth and closed in an open. -/
private theorem exists_isClosedImmersion {X : SmoothVariety k} {Y : Set X.obj.left}
    {M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)}
    (hM : IsIntermediateExtensionOfStructure X.obj Y M) (hY : IsLocallyClosed Y)
    (hirr : IsIrreducible Y) {d : ℕ} (hd : topologicalKrullDim Y = d) (y : T ⟶ X)
    (hy : Set.range (toSchemeHom y) ⊆ Y) :
    ∃ (S W : SmoothVariety k) (g : S ⟶ W) (j : W ⟶ X) (z : T ⟶ S), IrreducibleSpace S.obj.left ∧
      IsClosedImmersion g.hom.left ∧ SmoothOfRelativeDimension d (toSchemeHom (toPoint S)) ∧
        (z ≫ g) ≫ j = y ∧ ∃ _ : IsOpenImmersion j.hom.left,
          IsIntermediateExtensionOfStructure W.obj (Set.range g.hom.left)
            ((restrictDModules j.hom).obj M) := by
  have := X.property.1
  have := X.property.2.1
  have := X.property.2.2
  have := T.property.1
  have : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
  have : CompactSpace X.obj.left := compactSpace_of_quasiCompact X.obj
  have : IsNoetherian X.obj.left := {}
  obtain ⟨Z, f, hZi, hZ, _, rfl⟩ := exists_irreducible_smooth_immersion hY hirr hM
  have := f.left.isEmbedding.isInducing.noetherianSpace
  have hZs : IsSeparated Z.hom := by
    rw [← Over.w f]
    infer_instance
  have hZq : QuasiCompact Z.hom := by
    rw [← Over.w f]
    infer_instance
  let S : SmoothVariety k := ⟨Z, hZ, hZs, hZq⟩
  let W := restrictOpen X f.left.coborderRange
  let j : W ⟶ X := openInclusion X f.left.coborderRange
  let g : S ⟶ W := ObjectProperty.homMk (Over.homMk f.left.liftCoborder
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ X.obj.hom) f.left.liftCoborder_ι).trans (Over.w f))))
  have hj : IsOpenImmersion j.hom.left := inferInstanceAs (IsOpenImmersion (Scheme.Opens.ι _))
  have hred : IsReduced T.obj.left := isReduced_of_smooth T.obj.hom
  obtain ⟨z, hz⟩ := exists_lift_over_of_range_subset f y.hom hy
  refine ⟨S, W, g, j, ObjectProperty.homMk z, hZi,
    inferInstanceAs (IsClosedImmersion f.left.liftCoborder), ?_, ?_, hj, ?_⟩
  · refine smoothOfRelativeDimension_of_dimension (X := Z.left) Z.hom ?_
    rw [← hd]
    exact f.left.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq
  · refine ObjectProperty.hom_ext _ ?_
    rw [← hz]
    exact (Category.assoc _ _ _).trans
      (congrArg (z ≫ ·) (Over.OverMorphism.ext f.left.liftCoborder_ι))
  · have h (z) : j.hom.left (g.hom.left z) = f.left z :=
      congrArg (fun φ : Z.left ⟶ X.obj.left => φ z) f.left.liftCoborder_ι
    have hr : j.hom.left ⁻¹' Set.range f.left = Set.range g.hom.left := Set.ext fun w =>
      ⟨fun ⟨z, hz⟩ => ⟨z, j.hom.left.isOpenEmbedding.injective ((h z).trans hz)⟩,
        fun ⟨z, hz⟩ => ⟨z, (h z).symm.trans (congrArg _ hz)⟩⟩
    rw [← hr]
    exact isIntermediateExtensionOfStructure_restrictDModules j.hom hM

omit [IsAlgClosed k] in
/-- Modules on opens. -/
private theorem nonempty_holPull_iso_restrict {W X : SmoothVariety k} (j : W ⟶ X)
    [IsOpenImmersion j.hom.left] {M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)}
    (hM : IsHolonomicDModule M) (hMj : IsHolonomicDModule ((restrictDModules j.hom).obj M)) :
    Nonempty ((Q.holPull j).obj (moduleComplex X hM) ≅ moduleComplex W hMj) := by
  obtain ⟨r⟩ := nonempty_holPull_single_iso (P := Q) j hM
  exact ⟨(holonomicComplexes _).ι.preimageIso r⟩

/-- **Inverse images of intermediate extensions** along maps to the subvariety. -/
theorem nonempty_holPull_iso_of_range_subset {X : SmoothVariety k} {Y : Set X.obj.left}
    {M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)} (hM₀ : IsHolonomicDModule M)
    (hM : IsIntermediateExtensionOfStructure X.obj Y M) (hY : IsLocallyClosed Y)
    (hirr : IsIrreducible Y) {d : ℕ} (hd : topologicalKrullDim Y = d) (y : T ⟶ X)
    (hy : Set.range (toSchemeHom y) ⊆ Y) :
    Nonempty ((Q.holPull y).obj (moduleComplex X hM₀) ≅ (moduleComplex T hT)⟦(e - d : ℤ)⟧) := by
  obtain ⟨S, W, g, j, z, _, _, _, rfl, _, hW⟩ := exists_isClosedImmersion hM hY hirr hd y hy
  have hMj := isHolonomicDModule_restrictDModules_hom j hM₀
  obtain ⟨r⟩ := nonempty_holPull_iso_restrict Q j hM₀ hMj
  obtain ⟨u⟩ := nonempty_holPull_iso_of_isClosedImmersion Q hT e g hMj hW d z
  obtain ⟨c⟩ := Q.nonempty_holPullComp (z ≫ g) j
  exact ⟨(c.app (moduleComplex X hM₀)).symm ≪≫ (Q.holPull (z ≫ g)).mapIso r ≪≫ u⟩

variable {H X : Type u} [CommRing H] [HopfAlgebra k H] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {P : HopfAlgebra.BorelTorus k H X} {ρ : MatrixRealisation k H} {N : ℕ}
  {ν : X →+ ℤ} {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
  (hA₀ : IsHolonomicDModule A) (hA : ρ.IsIntersectionCohomology P N ν A)

include hA in
/-- Intersection cohomology modules vanish off the Schubert variety. -/
theorem isZero_holPull_of_notMem_schubertVariety (x : point ⟶ ambientVariety ρ N)
    (hx : pointImage x ∉ ρ.schubertVariety P N ν) :
    IsZero ((Q.holPull x).obj (moduleComplex (ambientVariety ρ N) hA₀)) := by
  let U : (ambientVariety ρ N).obj.left.Opens :=
    ⟨(closure (ρ.schubertCell P N ν))ᶜ, isClosed_closure.isOpen_compl⟩
  obtain ⟨z, rfl⟩ := exists_comp_of_mem_range (openInclusion _ U) x (U.range_ι.ge fun h =>
    hx (closure_minimal Set.sdiff_subset isClosed_closure h))
  obtain ⟨c⟩ := Q.nonempty_holPullComp z (openInclusion _ U)
  exact ((Q.holPull z).map_isZero (isZero_holPull_openInclusion _ (Iso.refl _) hA.2.2.1)).of_iso
    (c.app _).symm

variable [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  (hν : P.IsDominant ν)

include hA hH hν

private theorem nonempty_holPull_iso_shift (y : T ⟶ ambientVariety ρ N)
    (hy : Set.range (toSchemeHom y) ⊆ ρ.schubertCell P N ν) :
    Nonempty ((Q.holPull y).obj (moduleComplex (ambientVariety ρ N) hA₀) ≅
      (moduleComplex T hT)⟦(e - ν P.twoRho : ℤ)⟧) := by
  have hne := (ρ.schubertPoints_nonempty_iff P).2 hA.1
  obtain ⟨d, hd, h⟩ := exists_le_topologicalKrullDim_schubertCell hH P ρ hne hν
  rw [← hd]
  exact nonempty_holPull_iso_of_range_subset Q hT e (X := ambientVariety ρ N) hA₀ hA.2
    (ρ.isLocallyClosed_schubertCell P ν) (ρ.isIrreducible_schubertCell hH P hν hA.1)
    (le_antisymm ((Topology.IsEmbedding.inclusion
      Set.sdiff_subset).isInducing.topologicalKrullDim_le.trans
        (ρ.topologicalKrullDim_schubertVariety_le hH P hν hne hd)) h) y hy

/-- **Intersection cohomology modules on the orbit** are the functions in one degree. -/
theorem nonempty_holPull_iso_of_range_subset_schubertCell (y : T ⟶ ambientVariety ρ N)
    (hy : Set.range (toSchemeHom y) ⊆ ρ.schubertCell P N ν) :
    Nonempty (((Q.holPull y).obj (moduleComplex (ambientVariety ρ N) hA₀)).obj ≅
      (singleFunctor _ (ν P.twoRho - e)).obj (structureModule T.obj)) := by
  have hT : IsHolonomicDModule (structureModule T.obj) := by
    have := T.property.1
    exact isHolonomicDModule_structureModule
  obtain ⟨a⟩ := nonempty_holPull_iso_shift Q hT e hA₀ hA hH hν y hy
  exact ⟨(holonomicComplexes _).ι.mapIso a ≪≫
    ((holonomicComplexes _).ι.commShiftIso (e - ν P.twoRho)).app (moduleComplex T hT) ≪≫
      ((singleFunctors _).shiftIso (e - ν P.twoRho) (ν P.twoRho - e) 0 (by omega)).app _⟩

/-- **The costalks of intersection cohomology modules on the orbit.** -/
theorem nonempty_holPull_iso_of_mem_schubertCell (x : point ⟶ ambientVariety ρ N)
    (hx : pointImage x ∈ ρ.schubertCell P N ν) :
    Nonempty ((Q.holPull x).obj (moduleComplex (ambientVariety ρ N) hA₀) ≅
      (holUnit : Hol.{w} (point (k := k)))⟦-(ν P.twoRho)⟧) := by
  have : SmoothOfRelativeDimension 0 (toSchemeHom (toPoint (point (k := k)))) :=
    inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 _))
  have := nonempty_holPull_iso_shift Q isHolonomicDModule_structureModule 0 hA₀ hA hH hν x (by
    rw [Set.range_unique]
    exact Set.singleton_subset_iff.2 hx)
  rwa [Nat.cast_zero, zero_sub] at this

end SatakeTheory

end
