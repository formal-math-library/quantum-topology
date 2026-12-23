/-
The instantons of a cobordism of singular instanton homology in Sobolev spaces.
-/
import Canon.TopologicalTheories.Excision.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Official.WithForm

/-!
# Instantons of Sobolev class

Kronheimer and Mrowka define the moduli space of a cobordism by the connections `A₀ + u` with `u` in
the Sobolev space `L²_k` that solve `F⁺ + V = 0`, up to the gauge transformations of determinant
one, where `A₀` is a smooth connection that agrees with critical connections `α` and `β` on the two
ends.  Here `k = 5`, as in `FarTopology.Excision.CobordismData.variations`, and `A₀` may also tend
to `α` and `β` exponentially.

## Main definitions

* `RefinedNotions.IsSobolevInstanton`: the solutions `A₀ + u`.
* `RefinedNotions.IsGaugeBetween`: gauge transformations of determinant one of class `C¹`.
* `RefinedNotions.SobolevModuli`: the moduli space of these solutions.
* `RefinedNotions.SmoothModuli`: the isomorphism classes of the smooth instantons with exponential
  decay on the same bundle.
-/

open scoped Manifold ContDiff
open Set InstantonWeb FarTopology.Excision

noncomputable section

namespace RefinedNotions

variable {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'} {left : ℝ × L.Y → W}
  {right : ℝ × L'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  (X : CobordismData a b left right S₄ w₄ φ₄)
  (α : MarkedConnection a.atlas univ L.curve) (β : MarkedConnection b.atlas univ L'.curve)
  (c : MarkedConnection X.atlas univ w₄)

open Classical in
/-- The left side `F⁺ + V` of the perturbed equation at the connection `A₀ + u`, where `A₀` is the
connection of `c` and `u` a smooth form, cut down to the domains of the charts. -/
def equationAt (u : FrameOneForm X.atlas) : FrameZeroForm X.atlas × FrameTwoForm X.atlas :=
  (0, fun i z μ ν => if z ∈ X.atlas.domain i then
    selfDual X.metric (curvature (c.form + u)) i z μ ν + X.perturb α β c (c.form + u) i z μ ν
  else 0)

/-- The form `B` is a connection `A₀ + u` with `u` in `L²₅` that solves the equation `F⁺ + V = 0`,
which is extended from the smooth forms by continuity. -/
def IsSobolevInstanton (B : FrameOneForm X.atlas) : Prop :=
  B - c.form ∈ X.variations c 0 ∧ IsLimitImage c.bundle (equationAt X α β c) (B - c.form) 0

variable {X}

/-- The gauge transformation `τ` of the marked bundle of `c` has determinant one and class `C¹`, and
carries the connection form `B` to `B'`.  If these are `A₀ + u` and `A₀ + u'`, then its covariant
derivative is `τ u - u' τ`: `RefinedNotions.IsGaugeBetween.covariantDeriv_eq`. -/
structure IsGaugeBetween (B B' : FrameOneForm X.atlas) (τ : FrameZeroForm X.atlas) : Prop where
  /-- The class is `C¹`. -/
  contDiffOn : ∀ i, ContDiffOn ℝ 1 (τ i) (X.atlas.domain i)
  /-- The values are rotations of the frames. -/
  isRotation : ∀ i, ∀ x ∈ X.atlas.domain i, IsRotation (τ i x)
  /-- The changes of frames carry them into each other. -/
  transition_mul : ∀ i j x y, X.atlas.IsRegularPoint i x → X.atlas.IsRegularPoint j y →
    X.atlas.chart i x = X.atlas.chart j y →
      c.bundle.transition i j x y * τ i x = τ j y * c.bundle.transition i j x y
  /-- The connections correspond. -/
  carries : Carries τ B B'
  /-- The determinant is one. -/
  isCompatible : c.spin.IsCompatible c.spin (univ \ (S₄ ∪ w₄)) τ

variable (X)

/-- The moduli space of the solutions `A₀ + u` with `u` in `L²₅`. -/
def SobolevModuli : Type _ :=
  Quot fun B B' : {B // IsSobolevInstanton X α β c B} => ∃ τ, IsGaugeBetween c B.1 B'.1 τ

/-- The isomorphism classes of the instantons on the marked bundle of `c`. -/
def SmoothModuli : Type _ :=
  Quot fun B B' : {B // X.IsInstanton α β (c.withForm B)} =>
    ∃ τ, (c.withForm B.1).IsIso (c.withForm B'.1) τ

end RefinedNotions

end
