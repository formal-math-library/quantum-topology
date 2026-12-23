import Canon.Lemmas.MainEquivalence.InducedRoots.DeepOrthogonal
import Canon.Lemmas.MainEquivalence.InducedRoots.LieSplitting

/-!
# Sections of bundles of representations along morphisms of chains and changes of the chart

The sections of the bundle of a representation off the point are taken to each other by a morphism
of chains and two charts, as half-forms with values in the bundle.  For a part of the Lie algebra of
a larger group this is the map of the adjoint sections of the induced chains.

## Main definitions

* `MainEquivalence.bundleChartPush`: the map of sections of the bundle of a representation.
* `MainEquivalence.inducedPush`: the map of adjoint sections of the induced chains.

## Main results

* `MainEquivalence.bundleChartPush_mem_deepRange`: multiples by a power of the ideal of the point.
* `MainEquivalence.inducedPush_nodePart`: sections with values in a part of the Lie algebra.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral LanglandsTheory.LoopFamilies SatakeTheory
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open LanglandsStatement.FactorisationOperation (colour Label)
open LanglandsTheory.Hecke (topNode le_topNode)
open SatakeTheory.OneLabel (wholeDisc wholeDisc_punctured wholeDiscHom)

namespace MainEquivalence

section

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {𝒜 : HalfFormAtlas X}
  {A B : ChainPoint.{u, w} X (hopfGroup k H)} {W : FDComod.{u, u} k H}
  {hA : (colour A.operation).isHecke = true} {hB : (colour B.operation).isHecke = true}

/-- Multiples by a power of the ideal of the points are those by a power of the coordinate. -/
theorem mem_deepRange_iff {i : 𝒜.Chart} (hi : 𝒜.mem i (wholeDisc A))
    (hone : (wholeDisc A).points.card = 1) {m : ChainNode A.operation} {e : ℕ}
    {x : OuterBundle A W hA} :
    x ∈ deepRange W hA m e ↔ ∃ y ∈ bundleRange W hA m, outerCoordinate 𝒜 A hA i ^ e • y = x := by
  have hI : A.graphsSumIdeal Set.univ ^ e = Ideal.span {(𝒜.coordinate i (A.discOn Set.univ) :
      functionsFunctor.obj (A.discOn Set.univ)) ^ e} :=
    (congrArg (· ^ e) (𝒜.span_coordinate hi (wholeDisc_punctured A) hone)).trans
      (Ideal.span_singleton_pow _ e)
  have h (y : BundleAround A W m) : bundleRestrict (A := A) (n := m.around Set.univ)
      (le_topNode hA m ∅) (((𝒜.coordinate i (A.discOn Set.univ) : functionsFunctor.obj
        (A.discOn Set.univ)) ^ e) • y) = outerCoordinate 𝒜 A hA i ^ e • bundleRestrict (A := A)
          (n := m.around Set.univ) (le_topNode hA m ∅) y := by
    refine (map_smulₛₗ (BundleSections.pullback _ (A.restrict (le_topNode hA m ∅))) _ y).trans ?_
    rw [RingHom.map_pow]
    rfl
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : y ∈ (A.graphsSumIdeal Set.univ ^ e • ⊤ : Submodule
      (functionsFunctor.obj (A.discOn Set.univ)) (BundleAround A W m)) := hy
    rw [hI, Submodule.ideal_span_singleton_smul] at hy'
    obtain ⟨z, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hy'
    exact ⟨_, ⟨z, rfl⟩, (h z).symm⟩
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    have hy : ((𝒜.coordinate i (A.discOn Set.univ) : functionsFunctor.obj
        (A.discOn Set.univ)) ^ e) • y ∈ (A.graphsSumIdeal Set.univ ^ e • ⊤ : Submodule
      (functionsFunctor.obj (A.discOn Set.univ)) (BundleAround A W m)) :=
      Submodule.smul_mem_smul (hI.ge (Ideal.mem_span_singleton_self _)) trivial
    exact ⟨_, hy, h y⟩

variable (f : ChainPoint.Hom A B) (h : topNode hA ≤ (topNode hB).lift f.operation) (i j : 𝒜.Chart)

/-- The map of sections of a bundle off the points, of a morphism of chains and of two charts. -/
def bundleChartPush : OuterBundle A W hA →ₛₗ[f.map.hom.toRingHom] OuterBundle B W hB where
  toFun x := outerChange 𝒜 B hB i j • bundlePush f h x
  map_add' x y := by rw [map_add, smul_add]
  map_smul' r x := by
    rw [map_smulₛₗ]
    exact smul_comm (outerChange 𝒜 B hB i j) (((topNode hB).disc B.points).baseHom _) _

theorem bundleChartPush_apply (x : OuterBundle A W hA) :
    bundleChartPush f h i j x = outerChange 𝒜 B hB i j • bundlePush f h x :=
  rfl

variable {m : ChainNode A.operation} {m' : ChainNode B.operation}
  (hm : m.around Set.univ ≤ (m'.around Set.univ).lift f.operation) {x : OuterBundle A W hA}

include hm in
theorem bundleChartPush_mem (hx : x ∈ bundleRange W hA m) :
    bundleChartPush f h i j x ∈ bundleRange W hB m' := by
  obtain ⟨x, rfl⟩ := hx
  refine ⟨((𝒜.change i j (B.discOn Set.univ) : functionsFunctor.obj (B.discOn Set.univ)) •
    (bundlePush f hm x : BundleAround B W m') : BundleAround B W m'), ?_⟩
  rw [bundleChartPush_apply]
  refine (map_smulₛₗ (BundleSections.pullback _ (B.restrict (le_topNode hB m' ∅))) _ _).trans ?_
  exact congrArg (outerChange 𝒜 B hB i j • ·)
    (bundlePush_bundleRestrict f (le_topNode hA m ∅) (le_topNode hB m' ∅) hm h x).symm

theorem bundleChartPush_coordinate_smul (hi : 𝒜.mem i (wholeDisc A))
    (hone : (wholeDisc A).points.card = 1) (hone' : (wholeDisc B).points.card = 1) (e : ℕ) :
    bundleChartPush f h i j (outerCoordinate 𝒜 A hA i ^ e • x) =
      outerCoordinate 𝒜 B hB i ^ e • bundleChartPush f h i j x := by
  rw [bundleChartPush_apply, bundleChartPush_apply]
  have e' : bundlePush f h (outerCoordinate 𝒜 A hA i ^ e • x) =
      outerCoordinate 𝒜 B hB i ^ e • bundlePush f h x := by
    refine (map_smulₛₗ (BundleSections.pullback (imageHom f h) (imageOver f h)) _ x).trans ?_
    rw [RingHom.map_pow]
    exact congrArg (fun c => c ^ e • bundlePush f h x) (map_outerCoordinate f h hi hone hone')
  rw [e', smul_comm]

include hm in
theorem bundleChartPush_mem_deepRange (hi : 𝒜.mem i (wholeDisc A))
    (hone : (wholeDisc A).points.card = 1) (hone' : (wholeDisc B).points.card = 1) {e : ℕ}
    (hx : x ∈ deepRange W hA m e) : bundleChartPush f h i j x ∈ deepRange W hB m' e := by
  obtain ⟨y, hy, rfl⟩ := (mem_deepRange_iff hi hone).1 hx
  rw [bundleChartPush_coordinate_smul f h i j hi hone hone']
  exact (mem_deepRange_iff (𝒜.mem_of_hom (wholeDiscHom f) hi) hone').2
    ⟨_, bundleChartPush_mem f h i j hm hy, rfl⟩

end

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {𝒜 : HalfFormAtlas X}
  {A B : ChainPoint.{u, w} X (hopfGroup k H₁)} (T : InducedBundles φ A) (U : InducedBundles φ B)
  {W : FDComod.{u, u} k H₁} (ι : W ⟶ (adjointComodule k H₂).restrict φ.toCoalgHom)
  {hA : (colour A.operation).isHecke = true} {hB : (colour B.operation).isHecke = true}
  (f : ChainPoint.Hom A B) (h : topNode hA ≤ (topNode hB).lift f.operation) (i j : 𝒜.Chart)

/-- The map of adjoint sections off the points of the induced chains. -/
def inducedPush : OuterSections T.chain hA →ₛₗ[f.map.hom.toRingHom] OuterSections U.chain hB :=
  chartPush (A := T.chain) (B := U.chain) (InducedBundles.map T U f) h i j

/-- Sections with values in a part of the Lie algebra go to such sections. -/
theorem inducedPush_nodePart (x : OuterBundle A W hA) :
    inducedPush T U f h i j (nodePart T (topNode hA) ι x) =
      nodePart U (topNode hB) ι (bundleChartPush f h i j x) := by
  refine (chartPush_apply (A := T.chain) (B := U.chain) (InducedBundles.map T U f) h i j _).trans ?_
  rw [nodePush_nodePart T U ι f h x]
  exact ((inducedMap (U.along (topNode hB)) ι).map_smul (outerChange 𝒜 B hB i j) _).symm

variable [Algebra.FiniteType k H₁] {F₁ : AdjointForm k H₁} {F : AdjointForm k H₂}
  (S : LieSplitting φ F₁ F)

/-- Adjoint sections of the first chain go to such sections. -/
theorem LieSplitting.inducedPush_leviPart (x : OuterSections A hA) :
    inducedPush T U f h i j (S.leviPart T (topNode hA) x) =
      S.leviPart U (topNode hB) (chartPush f h i j x) :=
  inducedPush_nodePart T U S.levi f h i j x

end MainEquivalence
