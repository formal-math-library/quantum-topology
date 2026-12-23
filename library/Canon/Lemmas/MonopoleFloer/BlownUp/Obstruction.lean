/-
Obstructions along trajectories on the blow-up, and the perturbations which detect them.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.TameFamily
import Canon.MonopoleFloer.Trajectory

/-!
# Obstructions on the blow-up

What is missing for the linearised equation along a trajectory on the blow-up to be solvable are the
decaying variations which are orthogonal to its image.  A perturbation moves the vector field on the
blow-up, and a family of perturbations detects the obstructions along a trajectory if none of them
is orthogonal to all these variations.

The integrals with a variation along a trajectory are those of a variation of its image, which may
grow where the image tends to a reducible pair.  So families have to separate paths of pairs also
for such variations.  Paths of reducible pairs carry a second variation, that of the spinor.

## Main definitions

* `MonopoleFloer.tangentInner e v w`: the scalar product of two variations on the blow-up.
* `MonopoleFloer.IsObstructionWithin he u q T γ κ`: the obstructions along `γ`.
* `MonopoleFloer.liftedValue e p c`: the variation of the vector field by the perturbation `p`.
* `MonopoleFloer.IsPointFamilyAt he u q T F s γ`: families of points which belong to the moduli
  space near a trajectory.
* `FurtherProofs.MonopoleKnot.TameFamily.IsFlatOn`,
  `FurtherProofs.MonopoleKnot.TameFamily.DetectsWithin`,
  `FurtherProofs.MonopoleKnot.TameFamily.SeparatesIrreducibly`,
  `FurtherProofs.MonopoleKnot.TameFamily.SeparatesReducibly`: families of perturbations.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter SeibergWitten

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y)

variable (e) in
/-- The scalar product of the variations `(b, t, η)` and `(b', t', η')`. -/
def tangentInner (v w : Tangent Y) : ℝ :=
  fieldInner e (v.1, v.2.2) (w.1, w.2.2) + v.2.1 * w.2.1

/-- The path `κ` of variations along `γ` is an *obstruction within `T`*: it decays exponentially and
is orthogonal to the images of the paths in `T` with compact support in time. -/
structure IsObstructionWithin (T : Set (ℝ → Tangent Y)) (γ : ℝ → BlownUp Y)
    (κ : ℝ → Tangent Y) : Prop where
  mem : κ ∈ T
  isTangentAlong : IsTangentAlong e γ κ
  exists_tangentInner_le : ∃ C δ : ℝ, 0 < δ ∧
    ∀ t, tangentInner e (κ t) (κ t) ≤ C * Real.exp (-δ * |t|)
  integral_eq_zero : ∀ v ∈ T, IsTangentAlong e γ v → (∃ R : ℝ, ∀ t, R ≤ |t| → v t = 0) →
    ∫ t, tangentInner e (κ t) (linearisedFlow he u q γ v t) = 0

variable (e) in
/-- The change of the number `Λ` of a point by the perturbation `p`. -/
def liftedRate (p : Field Y → Field Y) (c : BlownUp Y) : ℝ :=
  ∫ y, ⟪c.spinor y, blownPerturbation p c y⟫ ∂frameVolume e

variable (e) in
/-- The change of the vector field on the blow-up by the perturbation `p`. -/
def liftedValue (p : Field Y → Field Y) (c : BlownUp Y) : Tangent Y :=
  ((p c.blowDown).1, liftedRate e p c * c.radius,
    fun y => blownPerturbation p c y - liftedRate e p c • c.spinor y)

/-- The member `F s` of a family of points is that of the trajectory `γ` at time zero, and the
variations of the family there extend to solutions in `T` of the linearised equation along `γ` which
decay modulo gauge. -/
structure IsPointFamilyAt {k : ℕ} (T : Set (ℝ → Tangent Y)) (F : (Fin k → ℝ) → BlownUp Y)
    (s : Fin k → ℝ) (γ : ℝ → BlownUp Y) : Prop where
  apply_zero : γ 0 = F s
  exists_isDecaying (v : Fin k → ℝ) : ∃ h ∈ T, IsDecaying he u γ h ∧
    linearisedFlow he u q γ h = 0 ∧
      h 0 = tangentTimeDeriv (coordinates fun t : ℝ => F (s + t • v)) 0

end MonopoleFloer

namespace FurtherProofs.MonopoleKnot.TameFamily

open MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (Q : TameFamily he u E)

/-- The perturbations vanish at the pairs of `C` with their derivatives up to the order `n`. -/
def IsFlatOn (n : ℕ) (C : Set (MonopoleFloer.Field Y)) : Prop :=
  ∀ x ∈ C, ∀ ε, ∀ m ≤ n, ∀ hs : Fin m → MonopoleFloer.Field Y, (∀ i, IsSmoothField (hs i)) →
    fieldDerivative (Q.map ε) hs x = 0

/-- The perturbations *detect* the obstructions within `T` along `γ`: none of them is orthogonal to
all changes of the vector field. -/
def DetectsWithin (T : Set (ℝ → Tangent Y)) (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y)
    (γ : ℝ → BlownUp Y) : Prop :=
  ∀ κ, IsObstructionWithin he u q T γ κ →
    (∀ ε, ∫ t, tangentInner e (κ t) (liftedValue e (Q.map ε) (γ t)) = 0) → κ = 0

/-- The perturbations *separate irreducible paths* off `C`.  Let `z` be a path of irreducible pairs
between pairs of `C` which does not meet `C` and does not come back to a gauge class.  Then a path
of variations along `z` which is integrable with the norm of the spinor as its weight and orthogonal
to all perturbations is tangent to `z` modulo gauge. -/
def SeparatesIrreducibly (C : Set (MonopoleFloer.Field Y)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ z w : ℝ → MonopoleFloer.Field Y, IsSmoothFamily z → IsSmoothFamily w →
    TendsToField e atBot z x → TendsToField e atTop z y → (∀ t, (z t).2 ≠ 0 ∧ z t ∉ C) →
    (∀ s t, ∀ g ∈ gaugeGroup Y, z s = gaugeField he u g (z t) → s = t) →
    (∀ t f, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → timeDeriv 1 z t ≠ orbitDirection he u (z t) f) →
    Integrable (fun t => fieldNorm e 0 (0, (z t).2) * fieldNorm e 0 (w t)) →
    (∀ ε, ∫ t, fieldInner e (Q.map ε (z t)) (w t) = 0) →
    ∀ t, ∃ (r : ℝ) (f : Y → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
      w t = r • timeDeriv 1 z t + orbitDirection he u (z t) f

/-- The perturbations *separate reducible paths* off `C`.  Let `a` be a path of reducible pairs
between pairs of `C` which does not meet `C` and does not come back to a gauge class, with spinors
`φ`.  Then a decaying path of variations `(β, η)` which is orthogonal to the values of all
perturbations and to their derivatives along `φ` is tangent to `a` modulo gauge, and `η` is a
multiple of `i φ`. -/
def SeparatesReducibly (C : Set (MonopoleFloer.Field Y)) : Prop :=
  ∀ a b : Y → Fin 3 → ℝ, (a, 0) ∈ C → (b, 0) ∈ C → ∀ z w : ℝ → MonopoleFloer.Field Y,
    IsSmoothFamily z → IsSmoothFamily w → (∀ t, (z t).2 ≠ 0) → (∀ t, ((z t).1, 0) ∉ C) →
    TendsToField e atBot (fun t => ((z t).1, 0)) (a, 0) →
    TendsToField e atTop (fun t => ((z t).1, 0)) (b, 0) →
    (∃ K, ∀ t, fieldNorm e 0 (0, (z t).2) ≤ K) →
    (∀ s t, ∀ g ∈ gaugeGroup Y, ((z s).1, 0) = gaugeField he u g ((z t).1, 0) → s = t) →
    (∀ t f, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      (timeDeriv 1 z t).1 ≠ (orbitDirection he u (z t) f).1) →
    Integrable (fun t => fieldNorm e 0 (w t)) →
    (∀ ε, ∫ t, fieldInner e ((Q.map ε ((z t).1, 0)).1,
      (fieldDerivative (Q.map ε) ![(0, (z t).2)] ((z t).1, 0)).2) (w t) = 0) →
    ∀ t, (∃ (r : ℝ) (f : Y → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
      (w t).1 = r • (timeDeriv 1 z t).1 + (orbitDirection he u (z t) f).1) ∧
      ∃ l : ℝ, (w t).2 = fun y => l • spinorSMul (direction he u y) Complex.I ((z t).2 y)

end FurtherProofs.MonopoleKnot.TameFamily
