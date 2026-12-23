/-
Rigid trajectories whose spinor vanishes once near a point.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Strands
import Canon.Lemmas.MonopoleFloer.Lines.LabelledFlow
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveLine

/-!
# Trajectories that pass a point once

The action on monopole Floer homology counts the trajectories on which a component of the spinor
vanishes at a given point at the time zero.  We collect what must be known of the trajectories for
an exact one-form in order to find an entry of this action.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.component`: the components of the spinors.
* `FurtherProofs.MonopoleKnot.SliceDatum.PassageLine`: a rigid trajectory that passes a point.
* `FurtherProofs.MonopoleKnot.SliceDatum.HasPassages`: rigid trajectories for all `k`.
-/

open EmbeddedContact.Ends Manifold MonopoleFloer SeibergWitten
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable (D : SliceDatum) {J : Type*} {A : J → ℝ}

/-- The component of the spinor of the pair `c` at the point `y` in the direction `ψ`. -/
def component (ψ : ℍ[ℝ]) (c : MonopoleFloer.Field D.Slice) (y : D.Slice) : ℂ :=
  spinorInner (direction D.isLocalFrameOn D.field y) (c.2 y) ψ

/-- A rigid trajectory for the exact one-form with the primitive `ξ` leads from the label
`(x, k + 1)` to the label `(x, k)`.  At the time zero the component of its spinor in the direction
`ψ` vanishes once near the point `p`, which is `point 0`.  Three means of the curvature are known.
All trajectories of energy at most `E` on which the component vanishes at some point `point c`, or
for which the last mean is at least `level`, change their labels in this way.  The other two means
say for which `c` the component vanishes, and they distinguish the trajectories. -/
structure PassageLine (lab : GradedLabel (fun l : J × ℕ => A l.1 + l.2) →
    Set (MonopoleFloer.Field D.Slice)) (E : ℝ) (p : D.Slice) (ψ : ℍ[ℝ]) (ξ : D.Slice → Fin 3 → ℝ)
    (x : J) (k : ℕ) where
  /-- The late degree. -/
  degree : ℤ
  /-- The early monopole. -/
  left : MonopoleFloer.Field D.Slice
  /-- The late monopole. -/
  right : MonopoleFloer.Field D.Slice
  /-- The rigid trajectory. -/
  path : ℝ → MonopoleFloer.Field D.Slice
  isOnlyPair_left : D.IsOnlyPair lab ⟨(x, k + 1), degree + 2⟩ ξ left
  isOnlyPair_right : D.IsOnlyPair lab ⟨(x, k), degree⟩ ξ right
  isLabelledFlow : D.IsLabelledFlow lab (exactPerturbation D.isLocalFrameOn ξ) E
    ⟨(x, k + 1), degree + 2⟩ ⟨(x, k), degree⟩ path
  /-- The weights of the means. -/
  weight : Fin 3 → Weight
  /-- The one-forms of the means. -/
  test : Fin 3 → D.Slice → Fin 3 → ℝ
  contMDiff_test (i : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (test i)
  isRigidLine : D.IsRigidLine (fun _ => exactForm D.isLocalFrameOn ξ) (-(1 / 2))
    (fun i : Fin 2 => (weight i.castSucc).1) (fun i => test i.castSucc) left right path
  /-- A lower bound of the last mean. -/
  level : ℝ
  level_lt : level < D.curvatureMeans weight test path 2
  /-- The points near `p`. -/
  point : ℂ → D.Slice
  continuous_point : Continuous point
  point_zero : point 0 = p
  /-- The component of the trajectory vanishes only at points inside this radius. -/
  inner : ℝ
  /-- The radius of the points near `p`. -/
  outer : ℝ
  inner_pos : 0 < inner
  inner_lt : inner < outer
  exists_weight_ne_zero :
    ∃ (P : PhaseAtlas D.frame) (i : Fin P.card), ∀ c, ‖c‖ ≤ outer → P.weight i (point c) ≠ 0
  hasWinding : HasWinding (fun t => D.component ψ (path 0)
    (point (outer * Complex.exp (2 * Real.pi * t * Complex.I)))) 1 1
  label_eq {l m : GradedLabel fun l : J × ℕ => A l.1 + l.2} {v : ℝ → MonopoleFloer.Field D.Slice} :
    D.IsLabelledFlow lab (exactPerturbation D.isLocalFrameOn ξ) E l m v → l.degree ≤ m.degree + 2 →
      (∃ c, ‖c‖ ≤ outer ∧ D.component ψ (v 0) (point c) = 0) ∨
        level ≤ D.curvatureMeans weight test v 2 →
          l.label = (m.label.1, m.label.2 + 1) ∧ l.degree = m.degree + 2
  lt_of_eq_zero {l m : GradedLabel fun l : J × ℕ => A l.1 + l.2}
    {v : ℝ → MonopoleFloer.Field D.Slice} :
    D.IsLabelledFlow lab (exactPerturbation D.isLocalFrameOn ξ) E l m v → l.label = (x, k + 1) →
      m.label = (x, k) → l.degree = m.degree + 2 → ∀ c, ‖c‖ ≤ outer →
        D.component ψ (v 0) (point c) = 0 → let T := D.curvatureMeans weight test
        level < T v 2 ∧ (inner ≤ ‖c‖ → 0 < c.re * (T v 0 - T path 0) + c.im * (T v 1 - T path 1))
  /-- A second point. -/
  other : D.Slice
  /-- The direction at the second point. -/
  unit : ℍ[ℝ]
  exists_eq {l m : GradedLabel fun l : J × ℕ => A l.1 + l.2} {v : ℝ → MonopoleFloer.Field D.Slice} :
    D.IsLabelledFlow lab (exactPerturbation D.isLocalFrameOn ξ) E l m v → l.label = (x, k + 1) →
      m.label = (x, k) → l.degree = m.degree + 2 → let T := D.curvatureMeans weight test
      level ≤ T v 2 → D.component unit (v 0) other ≠ 0 ∧ (T v 0 = T path 0 → T v 1 = T path 1 →
        ∃ g ∈ gaugeGroup D.Slice, ∀ t, gaugeField D.isLocalFrameOn D.field g (v t) = path t)

/-- For the exact one-form `v` all trajectories of energy at most `E` on which a component of the
spinor vanishes at some point `p` at the time zero change their labels by one point.  For each `k`
there is a rigid one from `(x, k + 1)` to `(x, k)`. -/
def HasPassages (lab : GradedLabel (fun l : J × ℕ => A l.1 + l.2) →
    Set (MonopoleFloer.Field D.Slice)) (v : D.Slice → Fin 3 → ℝ) (a E : ℝ) (x : J) : Prop :=
  ∃ (p : D.Slice) (ψ : ℍ[ℝ]) (ξ : D.Slice → Fin 3 → ℝ), v = exactForm D.isLocalFrameOn ξ ∧
    (∀ {l m z}, D.IsLabelledFlow lab (fun _ => (v, 0)) E l m z → l.degree ≤ m.degree + 2 →
      D.component ψ (z 0) p = 0 →
        l.label = (m.label.1, m.label.2 + 1) ∧ l.degree = m.degree + 2) ∧
    ∀ k : ℕ, A x + (k + 1) ≤ a → Nonempty (D.PassageLine lab E p ψ ξ x k)

end FurtherProofs.MonopoleKnot.SliceDatum
