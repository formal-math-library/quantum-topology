/-
The homotopy from the linearised operator of a cobordism to the operator `∂̄ + ∂̄*`.
-/
import Canon.TopologicalTheories.Excision.Cobordism
import Canon.Lemmas.InstantonFloer.Webs.Dolbeault

/-!
# The standard homotopy from `D_c` to `∂̄_c + ∂̄_c*`

On a cobordism with an almost complex structure the linearised operator `D_c` of a connection, with
its self-dual summand doubled, has the symbol of the complex linear operator `∂̄_c + ∂̄_c*`.  The
straight line between the two is the homotopy that orients the determinant of `D_c`.

## Main definitions

* `FarTopology.Excision.CobordismData.dolbeault`: the operator `∂̄_c + ∂̄_c*` on real forms.
* `FarTopology.Excision.CobordismData.standardHomotopy`: the homotopy.
* `FarTopology.Excision.CobordismData.IsStandardSign`: the signs that it gives.
-/

open scoped Manifold ContDiff Topology
open Filter InstantonWeb
open SingularInstanton (Border TransportSign)

noncomputable section

namespace FarTopology.Excision.CobordismData

variable {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'} {left : ℝ × L.Y → W}
  {right : ℝ × L'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  (X : CobordismData a b left right S₄ w₄ φ₄)
  (α : MarkedConnection a.atlas Set.univ L.curve) (β : MarkedConnection b.atlas Set.univ L'.curve)
  (c : MarkedConnection X.atlas Set.univ w₄)

open Classical in
/-- The operator `∂̄_c + ∂̄_c*` of the almost complex structure and the connection `c`, on real
forms: 1-forms stand for forms of type `(0, 1)`, and pairs of a section and a self-dual 2-form for
pairs of a complex section and a form of type `(0, 2)`.  These are bijections onto the forms of the
types (`InstantonWeb.Dolbeault.bijOn_complexForm`, `InstantonWeb.Dolbeault.bijOn_realPair`), which
respect the complex structures.  Values off the chart domains are `0`. -/
def dolbeault (u : FrameOneForm X.atlas) : FrameZeroForm X.atlas × FrameTwoForm X.atlas :=
  let v (i : X.atlas.Index) :=
    Dolbeault.realOperator (X.metric.gram i) (X.complexField.toFun i) (c.form i) (u i)
  (fun i z => if z ∈ X.atlas.domain i then (v i).1 z else 0,
    fun i z => if z ∈ X.atlas.domain i then (v i).2 z else 0)

/-- The standard homotopy from the linearised operator to `∂̄_c + ∂̄_c*`: for a function `s` of the
points of `W` the operator `(1 - s) D + s (∂̄_c + ∂̄_c*)`, where `D` is the linearised operator with
its self-dual summand doubled.  For constant `s` it is the straight line
(`FarTopology.Excision.CobordismData.standardHomotopy_const`).  It ends at a complex linear operator
(`FarTopology.Excision.ComplexField.dolbeault_oneFormI`). -/
def standardHomotopy (s : W → ℝ) (u : FrameOneForm X.atlas) :
    FrameZeroForm X.atlas × FrameTwoForm X.atlas :=
  let v := deformed.doubled (X.linearised α β c u)
  let v' := X.dolbeault c u
  (fun i z => (1 - s (X.atlas.chart i z)) • v.1 i z + s (X.atlas.chart i z) • v'.1 i z,
    fun i z => (1 - s (X.atlas.chart i z)) • v.2 i z + s (X.atlas.chart i z) • v'.2 i z)

/-- With the same parameter at all points this is the straight line from the linearised operator to
`∂̄_c + ∂̄_c*`. -/
theorem standardHomotopy_const (s : ℝ) (u : FrameOneForm X.atlas) :
    X.standardHomotopy α β c (fun _ => s) u =
      (1 - s) • deformed.doubled (X.linearised α β c u) + s • X.dolbeault c u :=
  rfl

/-- The end of the standard homotopy. -/
theorem standardHomotopy_one : X.standardHomotopy α β c (fun _ => 1) = X.dolbeault c :=
  funext fun u => by
    have h {T : Type} [AddCommGroup T] [Module ℝ T] (v v' : T) :
      (1 - 1 : ℝ) • v + (1 : ℝ) • v' = v' := by module
    exact h (T := FrameZeroForm X.atlas × FrameTwoForm X.atlas) _ _

/-- The connection `c` from `α` to `β` has the sign `σ` by the standard homotopy, for the framings
`f₀` and `f₁` of the operators that are `∂̄ + ∂̄*` at `-∞` and the linearised operators of `α` and
of `β` at `+∞`: for all small weights and then all large `T`, when the switch from `∂̄_c + ∂̄_c*`
to the linearised operator runs from the time `-T` to the time `T`, the framing `f₀` placed early
is carried to a complex framing of `∂̄_c + ∂̄_c*` followed by `f₁` placed late, with the sign `σ`.
Two complex framings differ by the sign one
(`SingularInstanton.TransportSign.eq_one_of_isComplexFraming`), and to double a summand of the
values changes no orientation. -/
def IsStandardSign (f₀ : Border (PairPaths a.atlas) (PairPaths a.atlas))
    (f₁ : Border (PairPaths b.atlas) (PairPaths b.atlas)) (σ : ℤ) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    ∃ f : Border (FrameOneForm X.atlas) (FrameZeroForm X.atlas × FrameTwoForm X.atlas),
      f.IsComplexFraming (X.dolbeault c) X.complexField.oneFormI X.complexField.valueI
          (X.variations c ε) (X.values c ε) (oneFormEvals X.atlas) ∧
        ∀ᶠ T in atTop,
          TransportSign (fun r => X.standardHomotopy α β c (switch (left := left) (right := right)
              T r))
            (X.variations c ε) (X.values c ε) (oneFormEvals X.atlas)
            (X.placeEarly c T f₀) (f.append (X.placeLate c T f₁)) σ

end FarTopology.Excision.CobordismData
