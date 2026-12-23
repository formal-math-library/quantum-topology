import Canon.LanglandsStatement.DetRatio
import Canon.Lemmas.MainEquivalence.InducedRoots.ChartedParts
import Canon.Lemmas.MainEquivalence.InducedRoots.HyperbolicSums

/-!
# Ratios of a line on the stack of bundles as functions

The bundles of a representation before and after a step on a disc agree off its point.  Sections off
the point that are bases of the two modulo a common lattice, the sections before the step that
vanish to some order, are a frame along the step.  For the determinant line of the bundles, twisted
by half forms, the quotients of the values before and after the step are functions in a frame.

## Main definitions

* `MainEquivalence.IsStepFrame`: frames along a step.
* `MainEquivalence.StepScalars`: the functions of the quotients of the values of a line in frames,
  with their laws.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement SatakeTheory
open LanglandsStatement.FactorisationOperation (colour Label)
open SatakeTheory.OneLabel (wholeDisc)

namespace MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))}

/-- **A frame along a step**: sections off the point that are bases of the bundles before and after
the step modulo the sections before it that vanish to an order. -/
structure IsStepFrame [IsProper X.hom] {V : FDComod.{u, u} k H}
    {B : ChainPoint.{u, w} X (hopfGroup k H)} {hB : (colour B.operation).isHecke = true}
    (D : RootSet B.operation) (e : ℕ) {p q : ℕ} (v : Fin p → OuterBundle B V hB)
    (u : Fin q → OuterBundle B V hB) : Prop where
  before : IsBasisModulo (deepRange V hB D.before e) (bundleRange V hB D.before) v
  after : IsBasisModulo (deepRange V hB D.before e) (bundleRange V hB D.after) u

variable [Algebra.FiniteType k H] [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (V : FDComod.{u, u} k H) (R : StackLine (bunStack X (hopfGroup k H)))

/-- **Quotients of the values of a line as functions**: in a frame along a step the maps between the
values of the line before and after the step are functions.  Frames are read in the generators of
the half forms of an atlas. -/
structure StepScalars where
  /-- The function of a map of values in a frame. -/
  scalar {A : GlobalChain.{u, w} X (hopfGroup k H)} {B : ColourChain.{u, w} X (hopfGroup k H)}
    [Subsingleton (Label B.chain.operation)] (f : CrossChain A B)
    {hB : (colour B.chain.operation).isHecke = true} {D : RootSet B.chain.operation} {i : 𝒜.Chart}
    (hi : 𝒜.mem i (wholeDisc B.chain)) {e p q : ℕ} {v : Fin p → OuterBundle B.chain V hB}
    {u : Fin q → OuterBundle B.chain V hB} (h : IsStepFrame D e v u) :
    f.LineRatio R D.before D.after rfl rfl →ₛₗ[f.map.hom.toRingHom] B.chain.algebra
  span_range {A : GlobalChain.{u, w} X (hopfGroup k H)} {B : ColourChain.{u, w} X (hopfGroup k H)}
    [Subsingleton (Label B.chain.operation)] (f : CrossChain A B)
    {hB : (colour B.chain.operation).isHecke = true} {D : RootSet B.chain.operation} {i : 𝒜.Chart}
    (hi : 𝒜.mem i (wholeDisc B.chain)) {e p q : ℕ} {v : Fin p → OuterBundle B.chain V hB}
    {u : Fin q → OuterBundle B.chain V hB} (h : IsStepFrame D e v u) :
    Ideal.span (Set.range (scalar f hi h)) = ⊤
  det_mul {A : GlobalChain.{u, w} X (hopfGroup k H)} {B : ColourChain.{u, w} X (hopfGroup k H)}
    [Subsingleton (Label B.chain.operation)] (f : CrossChain A B)
    {hB : (colour B.chain.operation).isHecke = true} {D : RootSet B.chain.operation} {i : 𝒜.Chart}
    (hi : 𝒜.mem i (wholeDisc B.chain)) {e p q : ℕ} {v v' : Fin p → OuterBundle B.chain V hB}
    {u u' : Fin q → OuterBundle B.chain V hB} (h : IsStepFrame D e v u)
    (h' : IsStepFrame D e v' u') {a : Matrix (Fin p) (Fin p) B.chain.algebra}
    {b : Matrix (Fin q) (Fin q) B.chain.algebra}
    (ha : ∀ l, v' l - ∑ j, a l j • v j ∈ deepRange V hB D.before e)
    (hb : ∀ l, u' l - ∑ j, b l j • u j ∈ deepRange V hB D.before e)
    (r : f.LineRatio R D.before D.after rfl rfl) :
    b.det * scalar f hi h' r = a.det * scalar f hi h r
  append {A : GlobalChain.{u, w} X (hopfGroup k H)} {B : ColourChain.{u, w} X (hopfGroup k H)}
    [Subsingleton (Label B.chain.operation)] (f : CrossChain A B)
    {hB : (colour B.chain.operation).isHecke = true} {D : RootSet B.chain.operation} {i : 𝒜.Chart}
    (hi : 𝒜.mem i (wholeDisc B.chain)) {e e' m p q : ℕ} (he : e ≤ e')
    {w : Fin m → OuterBundle B.chain V hB} {v : Fin p → OuterBundle B.chain V hB}
    {u : Fin q → OuterBundle B.chain V hB} (hw : ∀ l, w l ∈ deepRange V hB D.before e)
    (h : IsStepFrame D e v u) (h' : IsStepFrame D e' (Fin.append w v) (Fin.append w u))
    (r : f.LineRatio R D.before D.after rfl rfl) :
    scalar f hi h' r = scalar f hi h r
  natural {A A' : GlobalChain.{u, w} X (hopfGroup k H)}
    {B B' : ColourChain.{u, w} X (hopfGroup k H)} [Subsingleton (Label B.chain.operation)]
    [Subsingleton (Label B'.chain.operation)] {f : CrossChain A B} {f' : CrossChain A' B'}
    {a : A ⟶ A'} {g : B ⟶ B'} (e : f.postcomp g = f'.precomp a)
    {hB : (colour B.chain.operation).isHecke = true}
    {hB' : (colour B'.chain.operation).isHecke = true} {D : RootSet B.chain.operation}
    {D' : RootSet B'.chain.operation}
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain g)) D D')
    (h₀ : (f.cut D.before rfl).1 ≤ (f'.cut D'.before rfl).1.lift (GlobalChain.Hom.operation a))
    (h₁ : (f.cut D.after rfl).1 ≤ (f'.cut D'.after rfl).1.lift (GlobalChain.Hom.operation a))
    {i j : 𝒜.Chart} (hi : 𝒜.mem i (wholeDisc B.chain)) (hj : 𝒜.mem j (wholeDisc B'.chain))
    {m p q : ℕ} {v : Fin p → OuterBundle B.chain V hB} {u : Fin q → OuterBundle B.chain V hB}
    (h : IsStepFrame D m v u) (h' : IsStepFrame (hB := hB') D' m
      (bundleChartPush (ColourChain.Hom.chain g) (topNode_le_lift_of_subsingleton _) i j ∘ v)
      (bundleChartPush (ColourChain.Hom.chain g) (topNode_le_lift_of_subsingleton _) i j ∘ u))
    {r : f.LineRatio R D.before D.after rfl rfl} {r' : f'.LineRatio R D'.before D'.after rfl rfl}
    (hr : R.Carries (GlobalChain.cutMap a h₀) (GlobalChain.cutMap a h₁) r r') :
    scalar f' hj h' r' = (ChainPoint.Hom.map (ColourChain.Hom.chain g)).hom (scalar f hi h r)

end MainEquivalence
