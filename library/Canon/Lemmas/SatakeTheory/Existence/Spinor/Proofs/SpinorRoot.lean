import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.Charts
import Canon.Lemmas.SatakeTheory.Existence.Spinor.ChainSpinors
import Canon.Lemmas.SatakeTheory.Existence.Spinor.ChartChange
import Canon.Lemmas.SatakeTheory.Existence.Spinor.SpinorChart
import Canon.Lemmas.SatakeTheory.Existence.Spinor.SpinorImages

/-!
# The canonical square root of the relative determinants at one point

The vacuum lines of the adjoint sections off the point, for the quadratic form of a chart with
spinors, are square roots of the relative determinants of a chain at one point.  The isometries of
charts make them functorial in the chain.

## Main definitions

* `SatakeTheory.hasSpinorChart`: the chains with a chart with spinors.
* `SatakeTheory.spinorRoot`: the functor that adds the roots.
* `SatakeTheory.spinorRootChain`: it keeps the chains.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral CliffordAlgebra
open LanglandsTheory.Hecke (topNode le_topNode)
open LanglandsStatement.FactorisationOperation (colour Label)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.OneLabel (card_points_of_subsingleton wholeDisc wholeDiscHom wholeDisc_punctured)

set_option linter.unusedSectionVars false -- slow on relative determinants

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))}

section Proper

variable [IsProper X.hom] {A B : ChainPoint.{u, w} X (hopfGroup k H)}
  (hA : (colour A.operation).isHecke = true) {hB : (colour B.operation).isHecke = true}
  {L L' : Set (Label A.operation)} {M : Set (Label B.operation)} (hL : L = Set.univ)
  (hM : M = Set.univ) {n n' : ChainNode A.operation} {m : ChainNode B.operation}

/-- The sections of a bundle around the points, as ones off the points. -/
def outerMap (n : ChainNode A.operation) : A.SectionsOn L n →ₗ[A.algebra] OuterSections A hA :=
  nodeRestrict (A := A) (n := n.around L) (N := topNode hA) (hL ▸ le_topNode hA n ∅)

theorem outerMap_sectionsRestrict (hL' : L' = Set.univ) (hLL : L' ⊆ L)
    (h : n.around L ≤ n'.around L') (x : A.SectionsOn L n) :
    outerMap hA hL' n' (A.sectionsRestrict hLL h x) = outerMap hA hL n x :=
  nodeRestrict_nodeRestrict (A := A) (n := n.around L) (N := n'.around L') h
    (hL' ▸ le_topNode hA n' ∅) x

variable {hA} (f : ChainPoint.Hom A B) (ht : topNode hA ≤ (topNode hB).lift f.operation)

/-- The map of sections off the points of a morphism of chains. -/
def outerPush : OuterSections A hA →ₛₗ[f.map.hom.toRingHom] OuterSections B hB :=
  nodePush f ht

theorem outerPush_outerMap (h : n.around L ≤ (m.around M).lift f.operation)
    (x : A.SectionsOn L n) : outerPush f ht (outerMap hA hL n x) =
      outerMap hB hM m (ChainPoint.pushSections f h x) := by
  rw [pushSections_eq_nodePush]
  exact nodePush_nodeRestrict f _ _ h ht x

variable {q : QuadraticForm A.algebra (OuterSections A hA)}

variable (q) in
/-- The sections of the bundles around the points are polarised. -/
def IsPolarisedOuter : Prop :=
  ∀ ⦃L : Set (Label A.operation)⦄ (hL : L = Set.univ) ⦃n n' : ChainNode A.operation⦄
    (h : ChainNode.AgreesOff n n' L),
      IsPolarised q (outerMap hA hL n) (outerMap hA hL n') (A.graphsSumIdeal L) (A.agreeing h)

variable (q) in
/-- Spinors move the sections of the bundles to each other. -/
def HasOuterSpinors : Prop :=
  ∀ n n' : ChainNode A.operation, ∃ c ∈ vectorGroup q, ∃ ρ ν ε, IsSpinor q ρ ν ε c ∧
    (LinearMap.range (outerMap hA rfl n)).map (ρ : _ →ₗ[A.algebra] _) =
      LinearMap.range (outerMap hA rfl n')

/-- The sections off the points with such a form. -/
def outerSpace (hq : IsPolarisedOuter q) (hs : HasOuterSpinors q) :
    SpinorSpace A (OuterSections A hA) where
  form := q
  res := outerMap hA
  res_restrict hL hL' _ _ := outerMap_sectionsRestrict hA hL hL'
  isPolarised hL _ _ h := hq hL h
  exists_spinor := hs

variable {hq : IsPolarisedOuter q} {hs : HasOuterSpinors q}
  {r : QuadraticForm B.algebra (OuterSections B hB)} {hr : IsPolarisedOuter r}
  {ht' : HasOuterSpinors r}

theorem isPushOf_outerPush {D : RootSet A.operation} {E : RootSet B.operation}
    (h : RootSet.IsComap f.operation D E) (hD : D.labels = Set.univ) (hE : E.labels = Set.univ)
    [Subsingleton (Label A.operation)] [Subsingleton (Label B.operation)] :
    IsPushOf (outerSpace hq hs) (outerSpace hr ht') (f := f) (outerPush f ht) h where
  before := outerPush_outerMap hD hE f ht (n := D.before) (m := E.before) h.before_le_lift
  after := outerPush_outerMap hD hE f ht (n := D.after) (m := E.after) h.after_le_lift

end Proper

variable [CharZero k] [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  [IsSmoothProjectiveCurve X.hom] {𝒜 : HalfFormAtlas X} {F : AdjointForm k H}
  {A B C : ChainPoint.{u, w} X (hopfGroup k H)} {i j l : 𝒜.Chart}

/-- The isometry of two charts takes the sections around the point to each other. -/
theorem chartPush_outerMap_mem {hA : (colour A.operation).isHecke = true}
    {hB : (colour B.operation).isHecke = true} (f : ChainPoint.Hom A B)
    (ht : topNode hA ≤ (topNode hB).lift f.operation) {L : Set (Label A.operation)}
    {M : Set (Label B.operation)} (hL : L = Set.univ) (hM : M = Set.univ)
    {n : ChainNode A.operation} {m : ChainNode B.operation}
    (h : n.around L ≤ (m.around M).lift f.operation) (x : A.SectionsOn L n) :
    chartPush f ht i j (outerMap hA hL n x) ∈ LinearMap.range (outerMap hB hM m) := by
  subst hL hM
  exact ⟨_, (chartPush_nodeRestrict f ht i j rfl (le_topNode hA n ∅) (le_topNode hB m ∅) h x).symm⟩

namespace IsSpinorChart

theorem card_points (h : IsSpinorChart 𝒜 F A i) : (wholeDisc A).points.card = 1 :=
  have := h.subsingleton
  card_points_of_subsingleton A

include hH in
theorem isPolarisedOuter (h : IsSpinorChart 𝒜 F A i) :
    IsPolarisedOuter (chartForm 𝒜 F A h.isHecke i) := fun _ hL n _ h' =>
  isPolarised_outerForm F.basis F.invariant hH F.isSymm F.isUnit_det h.card_points h.mem hL h' _ _
    (hL ▸ h.exists_frame n)

theorem hasOuterSpinors (h : IsSpinorChart 𝒜 F A i) :
    HasOuterSpinors (chartForm 𝒜 F A h.isHecke i) :=
  h.exists_spinor

/-- The sections off the point with the form of a chart with spinors. -/
def toSpinorSpace (h : IsSpinorChart 𝒜 F A i) : SpinorSpace A (OuterSections A h.isHecke) :=
  outerSpace (h.isPolarisedOuter hH) h.hasOuterSpinors

theorem toSpinorSpace_res (h : IsSpinorChart 𝒜 F A i) {L : Set (Label A.operation)}
    (hL : L = Set.univ) (n : ChainNode A.operation) :
    (h.toSpinorSpace hH).res hL n = outerMap h.isHecke hL n :=
  rfl

variable (hA : IsSpinorChart 𝒜 F A i) (hB : IsSpinorChart 𝒜 F B j) (f : ChainPoint.Hom A B)

include hH in
/-- The sections are polarised for the forms of all charts around the point. -/
theorem isPolarisedFor (hi : 𝒜.mem i (wholeDisc B)) [Subsingleton (Label B.operation)] :
    (hB.toSpinorSpace hH).IsPolarisedFor (chartForm 𝒜 F B hB.isHecke i) := fun hL n _ h =>
  isPolarised_outerForm F.basis F.invariant hH F.isSymm F.isUnit_det hB.card_points hi hL h _ _
    (hL ▸ hB.exists_frame n)

variable [Subsingleton (Label A.operation)] [Subsingleton (Label B.operation)]

theorem isPushOf (ht : topNode hA.isHecke ≤ (topNode hB.isHecke).lift f.operation)
    {D : RootSet A.operation} {E : RootSet B.operation} (h : RootSet.IsComap f.operation D E) :
    IsPushOf (hA.toSpinorSpace hH) (hB.toSpinorSpace hH) (f := f) (outerPush f ht) h :=
  isPushOf_outerPush f ht h D.labels_eq_univ E.labels_eq_univ

theorem outerScale_res {M : Set (Label B.operation)} (hM : M = Set.univ)
    (m : ChainNode B.operation) (x : B.SectionsOn M m) :
    outerScale i j ((hB.toSpinorSpace hH).res hM m x) = (hB.toSpinorSpace hH).res hM m
      ((𝒜.change i j (B.discOn M) : functionsFunctor.obj (B.discOn M)) • x) := by
  rw [toSpinorSpace_res]
  exact outerScale_nodeRestrict i j hM _ x

theorem exists_isPushedBy (ht : topNode hA.isHecke ≤ (topNode hB.isHecke).lift f.operation)
    {D : RootSet A.operation} {E : RootSet B.operation} (h : RootSet.IsComap f.operation D E) :
    ∃ (c : (CliffordAlgebra (hA.toSpinorSpace hH).form)ˣ)
      (c' : (CliffordAlgebra (hB.toSpinorSpace hH).form)ˣ) (ω : A.RunDet D) (ω' : B.RunDet E),
        (c' : CliffordAlgebra (hB.toSpinorSpace hH).form) = cliffordMap (chartPush f ht i j)
          (outerForm_chartPush f ht F.basis F.invariant hA.card_points hB.card_points hA.mem hB.mem)
          (c : CliffordAlgebra (hA.toSpinorSpace hH).form) ∧
        (hA.toSpinorSpace hH).IsRunDet D c ω ∧ (hB.toSpinorSpace hH).IsRunDet E c' ω' ∧
          ChainPoint.IsRunPushed f h ω ω' :=
  have hi := 𝒜.mem_of_hom (wholeDiscHom f) hA.mem
  exists_isRunPushed hH (hB.isPolarisedFor hH hi)
    (outerForm_nodePush F.basis F.invariant hA.card_points hB.card_points hA.mem f ht)
    (outerForm_outerScale F.basis F.invariant hB.card_points hi hB.mem)
    (polar_outerScale i j F.basis F.invariant F.isSymm) (outerScale_nodePush f ht i j) _
    (hA.isPushOf hH hB f ht h)
    (map_range_eq_of_smul fun x => (hB.outerScale_res hH E.labels_eq_univ E.before x).symm)
    (map_range_eq_of_smul fun x => (hB.outerScale_res hH E.labels_eq_univ E.after x).symm)
    ((hB.isPolarisedFor hH hi E.labels_eq_univ E.agreesOff_before_after).keepsStages_of_smul
      fun x => (hB.outerScale_res hH E.labels_eq_univ E.before x).symm)

theorem chartPush_mem (ht : topNode hA.isHecke ≤ (topNode hB.isHecke).lift f.operation)
    {D : RootSet A.operation} {E : RootSet B.operation} (h : RootSet.IsComap f.operation D E) :
    ∀ x ∈ (hA.toSpinorSpace hH).before D, chartPush f ht i j x ∈ (hB.toSpinorSpace hH).before E :=
  fun _ e => e.elim fun x hx => hx ▸ chartPush_outerMap_mem f ht D.labels_eq_univ E.labels_eq_univ
    (n := D.before) (m := E.before) h.before_le_lift x

theorem isSpinorMap (ht : topNode hA.isHecke ≤ (topNode hB.isHecke).lift f.operation) :
    IsSpinorMap (hA.toSpinorSpace hH) (hB.toSpinorSpace hH) f (chartPush f ht i j) where
  form_map := outerForm_chartPush f ht F.basis F.invariant hA.card_points hB.card_points hA.mem
    hB.mem
  map_mem := hA.chartPush_mem hH hB f ht
  exists_isPushedBy := hA.exists_isPushedBy hH hB f ht

/-- The isometry of a morphism of chains and of charts with spinors. -/
def toSpinorMap : SpinorMap (hA.toSpinorSpace hH) (hB.toSpinorSpace hH) f :=
  ⟨chartPush f (topNode_le_lift_of_subsingleton _) i j, hA.isSpinorMap hH hB f _⟩

theorem toSpinorMap_id : (hA.toSpinorMap hH hA (ChainPoint.Hom.id A)).toRooted hH =
    𝟙 ((hA.toSpinorSpace hH).toRooted hH) :=
  SpinorMap.toRooted_id hH fun x => chartPush_id hA.mem _ x

theorem toSpinorMap_comp [Subsingleton (Label C.operation)] (hC : IsSpinorChart 𝒜 F C l)
    (g : ChainPoint.Hom B C) :
    (hA.toSpinorMap hH hC (ChainPoint.Hom.comp f g)).toRooted hH =
      (hA.toSpinorMap hH hB f).toRooted hH ≫ (hB.toSpinorMap hH hC g).toRooted hH :=
  SpinorMap.toRooted_comp hH _ fun x => chartPush_chartPush f _ g _ _
    (𝒜.mem_of_hom (wholeDiscHom f) hA.mem) hB.mem hC.mem x

end IsSpinorChart

variable (𝒜 F)

/-- The chains at one point with a chart with spinors. -/
@[reducible] def hasSpinorChart : ObjectProperty (ChainPoint.{u, w} X (hopfGroup k H)) :=
  fun A => ∃ i, IsSpinorChart 𝒜 F A i

/-- **The canonical root**: the vacuum lines of the sections off the point. -/
def spinorRoot : (hasSpinorChart.{u, w} 𝒜 F).FullSubcategory ⥤ RootedChainPoint.{u, w} k H X where
  obj A :=
    have := A.property.choose_spec.subsingleton
    (A.property.choose_spec.toSpinorSpace hH).toRooted hH
  map {A B} f :=
    have := A.property.choose_spec.subsingleton
    have := B.property.choose_spec.subsingleton
    (A.property.choose_spec.toSpinorMap hH B.property.choose_spec f.hom).toRooted hH
  map_id A :=
    have := A.property.choose_spec.subsingleton
    A.property.choose_spec.toSpinorMap_id hH
  map_comp {A B C} f g :=
    have := A.property.choose_spec.subsingleton
    have := B.property.choose_spec.subsingleton
    have := C.property.choose_spec.subsingleton
    A.property.choose_spec.toSpinorMap_comp hH B.property.choose_spec f.hom
      C.property.choose_spec g.hom

/-- The canonical root lies over the chain. -/
def spinorRootChain :
    spinorRoot.{u, w} hH 𝒜 F ⋙ RootedChainPoint.toChain k H X ≅ (hasSpinorChart 𝒜 F).ι :=
  Iso.refl _

end SatakeTheory
