import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.PointTranslate
import Canon.Lemmas.MainEquivalence.RootRatio.BoundedPoles
import Canon.Lemmas.MainEquivalence.RootRatio.ChangedCharts
import Canon.Lemmas.MainEquivalence.RootRatio.ChartAtlas
import Canon.Lemmas.MainEquivalence.RootRatio.DetNatural
import Canon.Lemmas.MainEquivalence.RootRatio.IsomorphicLines
import Canon.Lemmas.MainEquivalence.RootRatio.NormalisedLine
import Canon.Lemmas.MainEquivalence.RootRatio.StepLaws
import Canon.Lemmas.MainEquivalence.RootRatio.StepNatural
import Canon.Lemmas.MainEquivalence.RootRatio.TwoGenerators
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.Charts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.RunNodes

/-!
# Quotients of the values of determinant lines as functions

A map between the values of a line before and after a step of a chain at one point is a function in
each frame along the step and each chart of half forms.  For the determinant line of a
representation and a square root of the canonical bundle these functions fulfil the laws of
determinants.

## Main definitions

* `MainEquivalence.RootRatio.stepScalars`: the functions, for lines with values at complexes.

## Main results

* `MainEquivalence.nonempty_stepScalars`: determinant lines have such functions.
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra LanglandsStatement LanglandsSpectral LanglandsTheory SatakeTheory
open LanglandsStatement.FactorisationOperation (colour Label)
open SatakeTheory.OneLabel (wholeDisc card_points_of_subsingleton)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MainEquivalence.RootRatio

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {V : FDComod.{u, u} k H} {θ : CanonicalSquareRoot X.hom}
  {U₀ U₁ : X.left.affineOpens} {g : Γ(X.left, U₀.1 ⊓ U₁.1)} (hcov : U₀.1 ⊔ U₁.1 = ⊤)
  {L : StackLine (bunStack X (hopfGroup k H))} (ev : TwistedEval V g L)
  {l₀ : Γ(θ.lineBundle.obj, U₀.1)}
  {l₁ : Γ(θ.lineBundle.obj, U₁.1)} (hl₀ : IsGenerator θ.lineBundle.obj l₀)
  (hl₁ : IsGenerator θ.lineBundle.obj l₁)
  (hg : θ.lineBundle.obj.res inf_le_right l₁ = g • θ.lineBundle.obj.res inf_le_left l₀)

section Chart

variable {A : GlobalChain.{u, w} X (hopfGroup k H)} {B : ColourChain.{u, w} X (hopfGroup k H)}
  {hB : (colour B.chain.operation).isHecke = true} {p q : ℕ}

/-- The function of a map of values in a frame along a step, in a chart. -/
abbrev IsChartScalar (f : CrossChain A B) {D : RootSet B.chain.operation}
    (hD : D.labels = Set.univ) {C : HalfFormChart θ} (hC : C.Mem (runDisc B.chain D.labels))
    (e : ℕ) (v : Fin p → OuterBundle B.chain V hB) (u : Fin q → OuterBundle B.chain V hB)
    (r : f.LineRatio L D.before D.after rfl rfl) (t : B.chain.algebra) : Prop :=
  IsStepScalar f hcov ev hD (chartTwist C hl₀ hl₁ hg (le_discOver_runDiscSquare f hC)) e v u r t

omit [IsAlgClosed k] in
/-- The disc of a step of a chain with one label lies in the charts of the chain. -/
theorem mem_runDisc {K : Set (Label B.chain.operation)} (hK : K = Set.univ) {C : HalfFormChart θ}
    (h : C.Mem (wholeDisc B.chain)) : C.Mem (runDisc B.chain K) := by
  subst hK
  exact h

variable [Algebra.FiniteType k H] {n : ℕ} {E : Fin n → HalfFormChart θ}
  {hE : ∀ x, ∃ i, x ∈ (E i).domain} [Subsingleton (Label B.chain.operation)]

/-- A map of values has exactly one function in a frame and a chart. -/
theorem existsUnique_isChartScalar (f : CrossChain A B) {D : RootSet B.chain.operation} {i : Fin n}
    (hi : (halfFormAtlas E hE).mem i (wholeDisc B.chain)) {e : ℕ}
    {v : Fin p → OuterBundle B.chain V hB} {u : Fin q → OuterBundle B.chain V hB}
    (h : IsStepFrame D e v u) (r : f.LineRatio L D.before D.after rfl rfl) :
    ∃! t, IsChartScalar hcov ev hl₀ hl₁ hg f D.labels_eq_univ
      (mem_runDisc (C := E i) D.labels_eq_univ hi) e v u r t := by
  obtain ⟨e', he⟩ := exists_deepRange_le (W := V) (hA := hB) hi
    (card_points_of_subsingleton B.chain) D.after D.before e
  exact existsUnique_isStepScalar h he r

variable (E hE) in
/-- The function of maps of values in a frame, in an atlas. -/
def chartScalar (f : CrossChain A B) {D : RootSet B.chain.operation} {i : Fin n}
    (hi : (halfFormAtlas E hE).mem i (wholeDisc B.chain)) {e : ℕ}
    {v : Fin p → OuterBundle B.chain V hB} {u : Fin q → OuterBundle B.chain V hB}
    (h : IsStepFrame D e v u) :
    f.LineRatio L D.before D.after rfl rfl →ₛₗ[f.map.hom.toRingHom] B.chain.algebra where
  toFun r := (existsUnique_isChartScalar hcov ev hl₀ hl₁ hg f hi h r).choose
  map_add' r r' := ((existsUnique_isChartScalar hcov ev hl₀ hl₁ hg f hi h _).choose_spec.2 _
    ((existsUnique_isChartScalar hcov ev hl₀ hl₁ hg f hi h r).choose_spec.1.add
      (existsUnique_isChartScalar hcov ev hl₀ hl₁ hg f hi h r').choose_spec.1)).symm
  map_smul' a r := ((existsUnique_isChartScalar hcov ev hl₀ hl₁ hg f hi h _).choose_spec.2 _
    ((existsUnique_isChartScalar hcov ev hl₀ hl₁ hg f hi h r).choose_spec.1.smul a)).symm

/-- Its values. -/
theorem isChartScalar_chartScalar (f : CrossChain A B) {D : RootSet B.chain.operation} {i : Fin n}
    (hi : (halfFormAtlas E hE).mem i (wholeDisc B.chain)) {e : ℕ}
    {v : Fin p → OuterBundle B.chain V hB} {u : Fin q → OuterBundle B.chain V hB}
    (h : IsStepFrame D e v u) (r : f.LineRatio L D.before D.after rfl rfl) :
    IsChartScalar hcov ev hl₀ hl₁ hg f D.labels_eq_univ
      (mem_runDisc (C := E i) D.labels_eq_univ hi) e v u r
      (chartScalar hcov ev hl₀ hl₁ hg E hE f hi h r) :=
  (existsUnique_isChartScalar hcov ev hl₀ hl₁ hg f hi h r).choose_spec.1

end Chart

variable [Algebra.FiniteType k H] {n : ℕ} (E : Fin n → HalfFormChart θ)
  (hE : ∀ x, ∃ i, x ∈ (E i).domain)

/-- **The quotients of the values of a line with values at the twisted complexes are functions.** -/
def stepScalars : StepScalars.{u, w} (halfFormAtlas E hE) V L where
  scalar := fun f => fun {_ _ _} hi {_ _ _ _ _} h =>
    chartScalar hcov ev hl₀ hl₁ hg E hE f hi h
  span_range := fun f => fun {_ _ _} hi {_ _ _ _ _} h =>
    span_range_stepScalar h (isChartScalar_chartScalar hcov ev hl₀ hl₁ hg f hi h)
  det_mul := fun f => fun {_ _ _} hi {_ _ _ _ _ _ _} h h' {_ _} ha hb r =>
    (isChartScalar_chartScalar hcov ev hl₀ hl₁ hg f hi h r).det_mul_eq h h' ha hb
      (isChartScalar_chartScalar hcov ev hl₀ hl₁ hg f hi h' r)
  append := fun f => fun {_ _ _} hi {_ _ _ _ _} he {_ _ _} hw h h' r =>
    (isChartScalar_chartScalar hcov ev hl₀ hl₁ hg f hi h r).eq_of_append he hw h h'
      (isChartScalar_chartScalar hcov ev hl₀ hl₁ hg f hi h' r)
  natural := fun e => fun {_ _ _ _} hD h₀ h₁ {_ _} hi hj {_ _ _ _ _} h h' {_ _} hr =>
    (isChartScalar_chartScalar hcov ev hl₀ hl₁ hg _ hi h _).natural e hD h₀ h₁ _
      (mem_runDisc (RootSet.labels_eq_univ _) hi) (mem_runDisc (RootSet.labels_eq_univ _) hj) h h'
      hr (isChartScalar_chartScalar hcov ev hl₀ hl₁ hg _ hj h' _)

end MainEquivalence.RootRatio

namespace MainEquivalence

open RootRatio

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Quotients of the values of the determinant line** of a representation and a square root of the
canonical bundle are functions in frames along steps. -/
theorem nonempty_stepScalars {θ : X.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    (V : FDComod.{u, u} k H) : ∃ 𝒜 : HalfFormAtlas X, Nonempty (StepScalars.{u, w} 𝒜 V
      (sectionsLine (Bun.isLineBundle_normalisedDet V hθ.isVectorBundle))) := by
  obtain ⟨i⟩ := hθω
  let Θ : CanonicalSquareRoot X.hom := ⟨⟨θ, hθ.isInvertible⟩, i⟩
  obtain ⟨U₀, U₁, g, l₀, l₁, hcov, hl₀, hl₁, hg⟩ := exists_twoGenerators X.hom hθ.isInvertible
  obtain ⟨n, E, hE⟩ := exists_covering_halfFormCharts Θ
  obtain ⟨j⟩ := nonempty_iso_repDetLine V hθ.isVectorBundle
  exact ⟨halfFormAtlas E hE, (stepScalars hcov (repDetEval hθ.isVectorBundle hg hl₀ hl₁ hcov)
    hl₀ hl₁ hg E hE).nonempty_of_iso j⟩

end MainEquivalence
