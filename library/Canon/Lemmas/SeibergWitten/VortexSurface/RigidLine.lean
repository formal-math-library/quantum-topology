/-
Solutions for moving one-forms that are isolated for a given time, and small further terms.
-/
import Canon.Lemmas.MonopoleFloer.Levels.LineFamily
import Canon.Lemmas.MonopoleFloer.Stable.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.QuietTimes
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.TameFamily
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingLine

/-!
# Rigid solutions for moving one-forms

On the product of the line with a closed three-manifold the Seiberg-Witten equations are perturbed
by a one-form that moves for a bounded time. The means of the curvature against fixed forms serve as
clocks. We consider solutions that are isolated for given times of some clocks, and even the only
ones in a region of all pairs. Their number of clocks is their dimension. The equations of monopole
Floer theory have small further terms: those of the ends, which make all solutions regular, and a
small one-form.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine`: isolated solutions.
* `FurtherProofs.MonopoleKnot.SliceDatum.smallChange`: the moving one-form with further terms.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine.IsNearbySequence`: solutions near these.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine.IsOnlyIn`: the only solution in a region.
* `FurtherProofs.MonopoleKnot.DataPath.IsSmallChange`: the equations of the moving cylinder.
* `FurtherProofs.MonopoleKnot.DataPath.clock`: the clocks on the moving cylinder.
-/

open Filter Manifold MonopoleFloer Set
open SeibergWitten.VortexSurface
open Real (smoothTransition)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

namespace SliceDatum

variable (D : SliceDatum) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

/-- The path `z` solves the equations of the datum `D` for the moving one-form `w`, which rests
before the time `-S` and after the time `S`, so always if `S` is negative. It leads from `x` to `y`,
it has the dimension `m`, and it is isolated for given means of the curvature against the `m` forms
`b i η i`. -/
structure IsRigidLine (w : ℝ → D.Slice → Fin 3 → ℝ) (S : ℝ) (b : Fin m → ℝ → ℝ)
    (η : Fin m → D.Slice → Fin 3 → ℝ) (x y : MonopoleFloer.Field D.Slice)
    (z : ℝ → MonopoleFloer.Field D.Slice) : Prop where
  neg_half_le : -(1 / 2) ≤ S
  contMDiff_form : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × D.Slice => w p.1 p.2
  isTame (t : ℝ) : IsTame D.isLocalFrameOn D.field fun _ => (w t, 0)
  eq_left {t : ℝ} : t ≤ -S → w t = w (-S)
  eq_right {t : ℝ} : S ≤ t → w t = w S
  isNondegenerate_left : (D.perturb (isTame (-S))).IsNondegenerate x
  isNondegenerate_right : (D.perturb (isTame S)).IsNondegenerate y
  contDiff_weight (i : Fin m) : ContDiff ℝ ∞ (b i)
  hasCompactSupport_weight (i : Fin m) : HasCompactSupport (b i)
  contMDiff_test (i : Fin m) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η i)
  isMovingLine : IsMovingLine D.isLocalFrameOn D.field w x y z
  tendsto_atTop : TendsToField D.frame atTop z y
  flow_eq : (D.perturb (isTame 0)).flow x y = m
  isRigidWith :
    IsRigidWith D.isLocalFrameOn D.field (fun i => clockField D.isLocalFrameOn (b i) (η i)) z

/-- The function `B` of paths of pairs does not see gauge transformations, and it is continuous for
the convergence of all derivatives at bounded times. -/
def IsPathCondition (B : (ℝ → MonopoleFloer.Field D.Slice) → ℝ) : Prop :=
  ∀ (y : ℕ → ℝ → MonopoleFloer.Field D.Slice) (y₀ : ℝ → MonopoleFloer.Field D.Slice)
    (g : ℕ → D.Slice → ℂ), (∀ n, IsSmoothFamily (y n) ∧ g n ∈ gaugeGroup D.Slice) →
    IsSmoothFamily y₀ → TendsToPath D.frame univ
      (fun n t => gaugeField D.isLocalFrameOn D.field (g n) (y n t)) y₀ →
    Tendsto (fun n => B (y n)) atTop (𝓝 (B y₀))

variable {D} {w : ℝ → D.Slice → Fin 3 → ℝ} {S : ℝ} {b : Fin m → ℝ → ℝ}
  {η : Fin m → D.Slice → Fin 3 → ℝ} {x y : MonopoleFloer.Field D.Slice}
  {z : ℝ → MonopoleFloer.Field D.Slice}

/-- The difference of the functional for the left end at `x'` and that for the right end at `y'`. -/
def IsRigidLine.drop (h : D.IsRigidLine w S b η x y z) (x' y' : MonopoleFloer.Field D.Slice) : ℝ :=
  (D.perturb (h.isTame (-S))).functional x' - (D.perturb (h.isTame S)).functional y'

/-- The moving one-form `w` with small further terms: the form `θ`, and members of the family `Q`
before the time `-S` and after the time `S`. -/
def smallChange (Q : TameFamily D.isLocalFrameOn D.field E) (w θ : ℝ → D.Slice → Fin 3 → ℝ) (S : ℝ)
    (ε : E × E) (t : ℝ) (x : MonopoleFloer.Field D.Slice) : MonopoleFloer.Field D.Slice :=
  (w t + θ t, 0) + Q.map (smoothTransition (-t - S) • ε.1 + smoothTransition (t - S) • ε.2) x

/-- The paths `z' n` solve the equations with further terms that tend to zero. They lead from
monopoles near `x` to monopoles near `y`, and their dimension is that of `z`. -/
structure IsRigidLine.IsNearbySequence (h : D.IsRigidLine w S b η x y z)
    (Q : TameFamily D.isLocalFrameOn D.field E) (ε : ℕ → E × E) (θ : ℕ → ℝ → D.Slice → Fin 3 → ℝ)
    (x' y' : ℕ → MonopoleFloer.Field D.Slice) (z' : ℕ → ℝ → MonopoleFloer.Field D.Slice) :
    Prop where
  tendsto_term : Tendsto ε atTop (𝓝 0)
  contMDiff_form (n : ℕ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × D.Slice => θ n p.1 p.2
  form_eq_zero (n : ℕ) (t : ℝ) : S ≤ |t| → θ n t = 0
  tendsToPath_form : TendsToPath D.frame univ (fun n t => (θ n t, 0)) 0
  isStationary (n : ℕ) :
    IsStationary D.isLocalFrameOn D.field
        ((D.perturb (h.isTame (-S))).change Q (ε n).1).perturbation (x' n) ∧
      IsStationary D.isLocalFrameOn D.field
        ((D.perturb (h.isTame S)).change Q (ε n).2).perturbation (y' n)
  isNearPair (r : ℝ) : 0 < r → ∀ᶠ n in atTop, IsNearPair D.isLocalFrameOn D.field 0 r (x' n) x ∧
    IsNearPair D.isLocalFrameOn D.field 0 r (y' n) y
  isPerturbedLine (n : ℕ) : IsPerturbedLine D.isLocalFrameOn D.field (smallChange Q w (θ n) S (ε n))
    (x' n) (y' n) (z' n)
  tendsToField (n : ℕ) : TendsToField D.frame atTop (z' n) (y' n)
  exists_hasDegree (n : ℕ) : ∃ k, ((D.perturb (h.isTame (-S))).change Q (ε n).1).HasDegree (x' n)
    (k + m) ∧ ((D.perturb (h.isTame S)).change Q (ε n).2).HasDegree (y' n) k

/-- Up to gauge transformations, `z` is the only solution on the line with the same means of the
curvature in the region `B ≤ 0`, among the limits of solutions for small changes of the equations.
For these the functional falls no more than for `z`. -/
def IsRigidLine.IsOnlyIn (h : D.IsRigidLine w S b η x y z)
    (Q : TameFamily D.isLocalFrameOn D.field E) (B : (ℝ → MonopoleFloer.Field D.Slice) → ℝ) :
    Prop :=
  ∀ v, IsFlowOn D.isLocalFrameOn D.field (fun t _ => (w t, 0)) univ v →
    (∀ i, curvatureMean D.isLocalFrameOn D.field (b i) (η i) v =
      curvatureMean D.isLocalFrameOn D.field (b i) (η i) z) →
    B v ≤ 0 → (∀ T ≥ S, h.drop (v (-T)) (v T) ≤ h.drop x y) →
    (∃ ε θ x' y' z', h.IsNearbySequence Q ε θ x' y' z' ∧ ∃ g : ℕ → D.Slice → ℂ,
      (∀ n, g n ∈ gaugeGroup D.Slice) ∧ TendsToPath D.frame univ
        (fun n t => gaugeField D.isLocalFrameOn D.field (g n) (z' n t)) v) →
      ∃ g ∈ gaugeGroup D.Slice, ∀ t, gaugeField D.isLocalFrameOn D.field g (v t) = z t

end SliceDatum

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (P : DataPath Y)
  {s s' : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The equations on the moving cylinder are those of the path of data, with the small further terms
of `SliceDatum.smallChange`. -/
structure IsSmallChange (L : TimeLine s s')
    (Q : TameFamily (P.datum 0).isLocalFrameOn (P.datum 0).field E) (ε : E × E)
    (θ : ℝ → Y → Fin 3 → ℝ) (F : (P.line L).Family Unit) : Prop where
  metric_eq_one : F.metric () = 1
  term_eq (v : ℝ × Y → PairSpace) : (P.line L).theory.IsField v → F.term () v =
    (P.datum 0).pathEquiv (0, fun t => SliceDatum.smallChange Q (fun t => P.form (L.toFun t)) θ
      (L.bound + 21) ε t (((P.datum 0).pathEquiv.symm v).2 t))

/-- The clocks: the means of the curvature against `b i η i`, less those of the path `z`. -/
def clock {m : ℕ} (b : Fin m → ℝ → ℝ) (η : Fin m → Y → Fin 3 → ℝ) (z : ℝ → MonopoleFloer.Field Y)
    (v : ℝ × Y → PairSpace) (i : Fin m) : ℝ :=
  letI : MeasurableSpace Y := borel Y
  haveI : BorelSpace Y := ⟨rfl⟩
  curvatureMean (P.datum 0).isLocalFrameOn (P.datum 0).field (b i) (η i)
      ((P.datum 0).pathEquiv.symm v).2 -
    curvatureMean (P.datum 0).isLocalFrameOn (P.datum 0).field (b i) (η i) z

end DataPath

end FurtherProofs.MonopoleKnot
