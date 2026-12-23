import Canon.Lemmas.SatakeTheory.Existence.Spinor.ChainSpinors
import Canon.Lemmas.SatakeTheory.Existence.Spinor.ChartChange
import Canon.Lemmas.SatakeTheory.Existence.Spinor.SpinorChart

/-!
# Adjoint sections along morphisms of chains and changes of the chart

Sections off the point that are orthogonal to the multiples of a bundle by a power of the ideal of
the point go to such sections, and the sections of a bundle span those of the bundle of the second
chain up to sections orthogonal to given ones.

## Main definitions

* `SatakeTheory.outerCoordinate`: the coordinate of a chart off the points.

## Main results

* `SatakeTheory.polar_chartPush_eq_zero`: sections orthogonal to multiples.
* `SatakeTheory.isLatticeImage_chartPush`: the sections of a bundle.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral QuadraticMap
open LanglandsTheory.Hecke (topNode le_topNode)
open LanglandsTheory.LoopFamilies (imageHom imageHom_map imageSection imageSection_proj)
open LanglandsStatement.FactorisationOperation (colour Label labelMap)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.OneLabel (wholeDisc wholeDisc_punctured wholeDiscHom)

namespace SatakeTheory

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {𝒜 : HalfFormAtlas X} {F : AdjointForm k H} {A B : ChainPoint.{u, w} X (hopfGroup k H)}
  {hA : (colour A.operation).isHecke = true} {hB : (colour B.operation).isHecke = true}
  {i j : 𝒜.Chart}

/-- Multiplication by functions off the points is self-adjoint. -/
theorem polar_chartForm_smul (c : (functionsFunctor.obj ((topNode hA).disc A.points) : Type u))
    (s t : OuterSections A hA) :
    polar (chartForm 𝒜 F A hA i) (c • s) t = polar (chartForm 𝒜 F A hA i) s (c • t) := by
  have e : discForm (A.torsor (topNode hA)) F.basis F.invariant (c • s) t =
      discForm (A.torsor (topNode hA)) F.basis F.invariant s (c • t) :=
    (LinearMap.map_smul₂ _ _ _ _).trans (map_smul _ _ _).symm
  rw [polar_outerForm 𝒜 A hA i F.basis F.invariant F.isSymm,
    polar_outerForm 𝒜 A hA i F.basis F.invariant F.isSymm, e]

variable (𝒜 A) in
/-- The coordinate of a chart off the points. -/
def outerCoordinate (hA : (colour A.operation).isHecke = true) (i : 𝒜.Chart) :
    (functionsFunctor.obj ((topNode hA).disc A.points) : Type u) :=
  (functionsFunctor.map (LanglandsTheory.PointsDescend.toPunctureAll (wholeDisc A))).hom
    (𝒜.coordinate i (wholeDisc A))

omit [CharZero k] in
theorem nodeRestrict_coordinate_smul (m : ChainNode A.operation) (e : ℕ)
    (y : A.SectionsOn Set.univ m) : nodeRestrict (A := A) (n := m.around Set.univ)
      (le_topNode hA m ∅) (((𝒜.coordinate i (A.discOn Set.univ) : functionsFunctor.obj
        (A.discOn Set.univ)) ^ e) • y) = outerCoordinate 𝒜 A hA i ^ e •
          nodeRestrict (A := A) (n := m.around Set.univ) (le_topNode hA m ∅) y := by
  refine (nodeRestrict_smul (A := A) (n := m.around Set.univ) (le_topNode hA m ∅) _ y).trans ?_
  rw [map_pow]
  rfl

/-- Sections orthogonal to the multiples of the sections of a bundle by a power of the coordinate
are in the bundle after multiplication. -/
theorem coordinate_smul_mem {m : ChainNode A.operation}
    (hL : IsLagrangian (chartForm 𝒜 F A hA i) (outerRange hA m)) {e : ℕ} {w : OuterSections A hA}
    (hw : ∀ y ∈ (A.graphsSumIdeal Set.univ ^ e • ⊤ : Submodule
      (functionsFunctor.obj (A.discOn Set.univ)) (A.SectionsOn Set.univ m)),
        polar (chartForm 𝒜 F A hA i) (nodeRestrict (le_topNode hA m ∅) y) w = 0)
    (hi : 𝒜.mem i (wholeDisc A)) (hone : (wholeDisc A).points.card = 1) :
    outerCoordinate 𝒜 A hA i ^ e • w ∈ outerRange hA m := by
  refine hL.mem_of_forall_polar ?_
  rintro _ ⟨y, rfl⟩
  rw [← polar_chartForm_smul]
  have h := hw ((𝒜.coordinate i (A.discOn Set.univ) : functionsFunctor.obj
    (A.discOn Set.univ)) ^ e • y) (Submodule.smul_mem_smul (Ideal.pow_mem_pow ?_ e) trivial)
  · rwa [nodeRestrict_coordinate_smul] at h
  · exact (𝒜.span_coordinate hi (wholeDisc_punctured A) hone).ge (Ideal.mem_span_singleton_self _)

omit [CharZero k] [Algebra.FiniteType k H] in
/-- Morphisms of chains take the coordinate to the coordinate. -/
theorem map_outerCoordinate (f : ChainPoint.Hom A B)
    (h : topNode hA ≤ (topNode hB).lift f.operation) (hi : 𝒜.mem i (wholeDisc A))
    (hone : (wholeDisc A).points.card = 1) (hone' : (wholeDisc B).points.card = 1) :
    (functionsFunctor.map (imageHom f h)).hom (outerCoordinate 𝒜 A hA i) =
      outerCoordinate 𝒜 B hB i :=
  (OneLabel.functions_square (D₁ := punctureAll (wholeDisc A))
    (LanglandsTheory.PointsDescend.toPunctureAll _) (imageHom f h) (wholeDiscHom f)
      (LanglandsTheory.PointsDescend.toPunctureAll (wholeDisc B)) ((Category.id_comp _).trans
        ((imageHom_map f h).trans (Category.comp_id _).symm)) _).trans
    (congrArg (functionsFunctor.map (LanglandsTheory.PointsDescend.toPunctureAll (wholeDisc B))).hom
      (𝒜.map_coordinate (wholeDiscHom f) hi hone hone'))

omit [CharZero k] in
theorem chartPush_coordinate_smul (f : ChainPoint.Hom A B)
    (h : topNode hA ≤ (topNode hB).lift f.operation) (hi : 𝒜.mem i (wholeDisc A))
    (hone : (wholeDisc A).points.card = 1) (hone' : (wholeDisc B).points.card = 1) (e : ℕ)
    (w : OuterSections A hA) : chartPush f h i j (outerCoordinate 𝒜 A hA i ^ e • w) =
      outerCoordinate 𝒜 B hB i ^ e • chartPush f h i j w := by
  rw [chartPush_apply, chartPush_apply, nodePush_smul, map_pow,
    map_outerCoordinate f h hi hone hone', smul_comm]

/-- **Sections orthogonal to multiples** along morphisms of chains. -/
theorem polar_chartPush_eq_zero {m : ChainNode A.operation} {m' : ChainNode B.operation}
    (hL : IsLagrangian (chartForm 𝒜 F A hA i) (outerRange hA m))
    (hL' : IsLagrangian (chartForm 𝒜 F B hB j) (outerRange hB m')) {e : ℕ} {w : OuterSections A hA}
    (hw : ∀ y ∈ (A.graphsSumIdeal Set.univ ^ e • ⊤ : Submodule
      (functionsFunctor.obj (A.discOn Set.univ)) (A.SectionsOn Set.univ m)),
        polar (chartForm 𝒜 F A hA i) (nodeRestrict (le_topNode hA m ∅) y) w = 0)
    (hi : 𝒜.mem i (wholeDisc A)) (hone : (wholeDisc A).points.card = 1)
    (hone' : (wholeDisc B).points.card = 1) (f : ChainPoint.Hom A B)
    (h : topNode hA ≤ (topNode hB).lift f.operation)
    (hm : m.around Set.univ ≤ (m'.around Set.univ).lift f.operation) :
    ∀ y ∈ (B.graphsSumIdeal Set.univ ^ e • ⊤ : Submodule
      (functionsFunctor.obj (B.discOn Set.univ)) (B.SectionsOn Set.univ m')),
        polar (chartForm 𝒜 F B hB j) (nodeRestrict (le_topNode hB m' ∅) y)
          (chartPush f h i j w) = 0 := by
  intro y hy
  have hI : B.graphsSumIdeal Set.univ ^ e = Ideal.span {(𝒜.coordinate i (B.discOn Set.univ) :
      functionsFunctor.obj (B.discOn Set.univ)) ^ e} :=
    (congrArg (· ^ e) (𝒜.span_coordinate (𝒜.mem_of_hom (wholeDiscHom f) hi) (wholeDisc_punctured B)
      hone')).trans (Ideal.span_singleton_pow _ e)
  rw [hI, Submodule.ideal_span_singleton_smul] at hy
  obtain ⟨z, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hy
  obtain ⟨u, hu⟩ := coordinate_smul_mem hL hw hi hone
  rw [nodeRestrict_coordinate_smul, polar_chartForm_smul,
    ← chartPush_coordinate_smul f h hi hone hone', ← hu,
    chartPush_nodeRestrict f h i j rfl _ (le_topNode hB m' ∅) hm]
  exact polar_eq_zero_of_isotropic hL'.isotropic ⟨z, rfl⟩ ⟨_, rfl⟩

variable [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)

include hH in
/-- **Lattices along morphisms of chains and changes of the chart.** -/
theorem isLatticeImage_chartPush [Subsingleton (Label A.operation)] (f : ChainPoint.Hom A B)
    (h : topNode hA ≤ (topNode hB).lift f.operation) (hi : 𝒜.mem i (wholeDisc A))
    (hj : 𝒜.mem j (wholeDisc B)) (hone : (wholeDisc A).points.card = 1)
    (hone' : (wholeDisc B).points.card = 1) {n : ChainNode A.operation} {m : ChainNode B.operation}
    (hm : n.around Set.univ ≤ (m.around Set.univ).lift f.operation)
    (hs : ∃ s : LanglandsTheory.ChainMoves.Disc A (n.around Set.univ) ⟶
      (A.torsor (n.around Set.univ)).tot, s ≫ (A.torsor (n.around Set.univ)).proj = 𝟙 _) :
    IsLatticeImage (chartForm 𝒜 F B hB j) (chartPush f h i j) (outerRange hA n)
      (outerRange hB m) := by
  let _ := f.map.hom.toRingHom.toAlgebra
  have hu : (Set.univ : Set (Label A.operation)) = labelMap f.operation '' Set.univ :=
    (Set.eq_univ_of_forall (s := labelMap f.operation '' Set.univ)
      fun _ => ⟨0, trivial, Subsingleton.elim _ _⟩).symm
  have a := agreesOff_of_eq_univ rfl n n
  have b := agreesOff_of_eq_univ rfl m m
  obtain ⟨s, hs⟩ := hs
  refine (isLatticeImage_of_isParamChange
    (LanglandsTheory.isParamChange_pushSections hH f hu a b hm hm)
    (isPolarised_outerForm F.basis F.invariant hH F.isSymm F.isUnit_det hone hi rfl a
      (le_topNode hA n ∅) (le_topNode hA n ∅) ⟨s, hs⟩)
    (isPolarised_outerForm F.basis F.invariant hH F.isSymm F.isUnit_det hone' hj rfl b
      (le_topNode hB m ∅) (le_topNode hB m ∅) ⟨imageSection f hm s hs, imageSection_proj f⟩)
    (exists_imageStage_le hH f hu a b hm hm) (g := chartPush f h i j)
    (a := 𝒜.change i j (B.discOn Set.univ)) (fun x => ?_) (fun x => ?_)).1
  all_goals
    rw [pushSections_eq_nodePush]
    exact chartPush_nodeRestrict f h i j rfl _ (le_topNode hB m ∅) hm x

end SatakeTheory
