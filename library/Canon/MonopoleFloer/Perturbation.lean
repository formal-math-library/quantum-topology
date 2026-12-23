/-
Tame perturbations of the Chern-Simons-Dirac functional: gradients of gauge invariant functions
whose four-dimensional extensions obey the Sobolev estimates of monopole Floer theory.
-/
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Canon.MonopoleFloer.Configuration

/-!
# Tame perturbations

Let `Y` be a closed three-manifold with an oriented frame `e` and a field `u` without zeros.  A
perturbation is recorded by its gradient `q`, a map of fields.  Applied slice by slice to paths of
fields it gives a map on the cylinder `[0, 1] × Y`, and `q` is tame when it is the gradient of a
gauge invariant function and this map satisfies Kronheimer and Mrowka's Sobolev estimates.

The estimates are stated on smooth fields, with the Sobolev norms written through derivatives in
the time and along the frame.  That a map defined on smooth paths extends continuously to a
completion is stated as: Cauchy sequences go to Cauchy sequences.  For the derivatives of every
order, as multilinear maps with the operator norm, this says that the extension is smooth.

## Main definitions

* `MonopoleFloer.fieldInner e x y`: the `L²` scalar product of fields.
* `MonopoleFloer.slicewiseDerivative q hs z`: a derivative of the slicewise map of `q`.
* `MonopoleFloer.pathNormNat e k z`, `MonopoleFloer.dualPathNorm e k z`: the `L²_k` and the
  `L²_{-k}` norm on the cylinder.
* `MonopoleFloer.IsTame he u q`: `q` is a tame perturbation.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace MonopoleFloer

variable {Y : Type*}

/-- The `m`-th derivative of `q` at `x` along the fields `hs 0, …, hs (m - 1)`, taken point by
point; it is `0` at a point where a derivative does not exist. -/
def fieldDerivative (q : Field Y → Field Y) :
    {m : ℕ} → (Fin m → Field Y) → Field Y → Field Y
  | 0, _, x => q x
  | _ + 1, hs, x =>
    (fun y => deriv (fun s : ℝ => (fieldDerivative q (Fin.tail hs) (x + s • hs 0)).1 y) 0,
      fun y => deriv (fun s : ℝ => (fieldDerivative q (Fin.tail hs) (x + s • hs 0)).2 y) 0)

/-- The `m`-th derivative at the path `z`, along the paths `hs 0, …, hs (m - 1)`, of the map of
paths that applies `q` at every time.  For `m = 0` it is that map. -/
def slicewiseDerivative (q : Field Y → Field Y) {m : ℕ} (hs : Fin m → ℝ → Field Y)
    (z : ℝ → Field Y) : ℝ → Field Y :=
  fun t => fieldDerivative q (fun i => hs i t) (z t)

/-- The `j`-th derivative in the time of a path of fields, point by point. -/
def timeDeriv (j : ℕ) (z : ℝ → Field Y) : ℝ → Field Y := fun t =>
  (fun y => iteratedDeriv j (fun s => (z s).1 y) t,
    fun y => iteratedDeriv j (fun s => (z s).2 y) t)

variable [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- The family of fields is smooth in the parameter and the point together. -/
def IsSmoothFamily {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (z : P → Field Y) : Prop :=
  ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : P × Y => (z p.1).1 p.2) ∧
    ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : P × Y => (z p.1).2 p.2)

variable (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)

/-- The sum of the squares of the derivatives of order `l` of `f` along the frame at a point. -/
def derivNormSq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ℕ → (Y → V) → Y → ℝ
  | 0, f, y => ‖f y‖ ^ 2
  | l + 1, f, y => ∑ i, derivNormSq l (frameDeriv e i f) y

variable [MeasurableSpace Y] [BorelSpace Y]

/-- The scalar product `∫ Re ⟨Φ, Ψ⟩ + (1/4) a · b` of the fields `(a, Φ)` and `(b, Ψ)` for the
volume of the frame: the metric in which the gradient of the functional is taken, `a` and `b`
being variations of the connection on the determinant line.

See more: kmos-monopoles-lens-space-surgeries p.16
Convention: frame model; one-forms are the real forms of variations of the connection on the determinant line, so their squares carry the factor 1/4; meant for closed `Y`, where the integral of smooth fields is finite. -/
def fieldInner (x y : Field Y) : ℝ :=
  ∫ p, ⟪x.2 p, y.2 p⟫ + (1 / 4) * ∑ k, x.1 p k * y.1 p k ∂frameVolume e

/-- The `L²_k` norm of a field: all derivatives along the frame up to order `k`. -/
def fieldNorm (k : ℕ) (x : Field Y) : ℝ :=
  √(∑ l ∈ Finset.range (k + 1),
    ∫ y, derivNormSq e l x.2 y + ∑ i, derivNormSq e l (fun p => x.1 p i) y ∂frameVolume e)

/-- The pairing of two paths of fields on the cylinder `[0, 1] × Y`. -/
def pathPairing (z w : ℝ → Field Y) : ℝ :=
  ∫ t in Icc (0 : ℝ) 1, fieldInner e (z t) (w t)

/-- The `L²_k` norm of a path of fields on the cylinder `[0, 1] × Y`: derivatives in the time and
along the frame of total order at most `k`. -/
def pathNormNat (k : ℕ) (z : ℝ → Field Y) : ℝ :=
  √(∑ j ∈ Finset.range (k + 1), ∫ t in Icc (0 : ℝ) 1, fieldNorm e (k - j) (timeDeriv j z t) ^ 2)

/-- The norm of a path on the cylinder as a functional on the smooth paths that vanish near the
two ends, normed by `L²_k`: the `L²_{-k}` norm. -/
def dualPathNorm (k : ℕ) (z : ℝ → Field Y) : ℝ :=
  sSup {r : ℝ | ∃ w : ℝ → Field Y, IsSmoothFamily w ∧ tsupport w ⊆ Ioo 0 1 ∧
    pathNormNat e k w ≤ 1 ∧ r = pathPairing e z w}

/-- The `m`-th derivative of the slicewise map of `q`, with the argument in slot `i` measured by
the norm `σ i` and the value by the norm `l`, extends to a continuous map from the `L²_k`
completion to bounded multilinear maps: at each smooth path it is bounded, and along a Cauchy
sequence of smooth paths it is a Cauchy sequence in operator norm. -/
def ExtendsContinuously (q : Field Y → Field Y) (k : ℕ) {m : ℕ}
    (σ : Fin m → (ℝ → Field Y) → ℝ) (l : (ℝ → Field Y) → ℝ) : Prop :=
  (∀ z : ℝ → Field Y, IsSmoothFamily z →
      ∃ C : ℝ, ∀ hs : Fin m → ℝ → Field Y, (∀ i, IsSmoothFamily (hs i)) →
        l (slicewiseDerivative q hs z) ≤ C * ∏ i, σ i (hs i)) ∧
    ∀ z : ℕ → ℝ → Field Y, (∀ i, IsSmoothFamily (z i)) →
      Filter.Tendsto (fun p : ℕ × ℕ => pathNormNat e k (z p.1 - z p.2)) Filter.atTop (nhds 0) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ × ℕ in Filter.atTop,
        ∀ hs : Fin m → ℝ → Field Y, (∀ i, IsSmoothFamily (hs i)) →
          l (slicewiseDerivative q hs (z p.1) - slicewiseDerivative q hs (z p.2)) ≤
            ε * ∏ i, σ i (hs i)

variable {e} (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- The `L²_{1,A}` norm squared on the cylinder of a path of fields, for the connection with time
component `c` and slices `a`: the spinor is differentiated covariantly, in the time by
`∂ + i c / 2` and along the frame by `SeibergWitten.spinorDeriv`. -/
def covariantNormSq (c : ℝ → Y → ℝ) (a : ℝ → Y → Fin 3 → ℝ) (w : ℝ → Field Y) : ℝ :=
  ∫ t in Icc (0 : ℝ) 1, ∫ y,
    ‖(w t).2 y‖ ^ 2 + ∑ i, (w t).1 y i ^ 2 +
      ‖deriv (fun s => (w s).2 y) t + (c t y / 2) •
        SeibergWitten.spinorSMul (SeibergWitten.direction he u y) Complex.I ((w t).2 y)‖ ^ 2 +
      ∑ i, ‖SeibergWitten.spinorDeriv he u y (a t y) ((w t).2 y)
        (fun j => frameDeriv e j (w t).2 y) i‖ ^ 2 +
      ∑ i, deriv (fun s => (w s).1 y i) t ^ 2 +
      ∑ i, ∑ j, frameDeriv e j (fun p => (w t).1 p i) y ^ 2 ∂frameVolume e

variable (e) in
/-- The `L²_1` norm squared on the cylinder of a function, the time component of a one-form. -/
def functionNormSq (c : ℝ → Y → ℝ) : ℝ :=
  ∫ t in Icc (0 : ℝ) 1, ∫ y,
    c t y ^ 2 + deriv (fun s => c s y) t ^ 2 + ∑ j, frameDeriv e j (c t) y ^ 2 ∂frameVolume e

/-- A *tame perturbation* of the Chern-Simons-Dirac functional on the closed three-manifold `Y`,
given by its gradient `q`.  The metric is the one for which the frame `e` is orthonormal, and the
spin-c structure is that of the field `u`, which is smooth and has no zeros.  The map `q` is the
formal gradient of a gauge invariant function, and the map that applies `q` slice by slice to
configurations on `[0, 1] × Y`
* is smooth from `L²_k` to `L²_k` for every `k ≥ 2`;
* is continuous from `L²_j` to `L²_j` for every `j ≥ 1`;
* has a derivative that extends smoothly to maps of `L²_j` to `L²_j` for `|j| ≤ k`, `k ≥ 2`;
* has a value whose `L²_{1,A}` norm is bounded by a function of the `L²_{1,A₀}` norm of
  `(A - A₀, Φ)`;
and on `Y` the map `q` has `L²` norm at most a multiple of `‖Φ‖ + 1` and is of class `C¹` from
`L²_1` to `L²`.  The bound on the `L²` norm makes the function continuous, so this is not asked.

Original citation: Kronheimer, Mrowka, Monopoles and Three-Manifolds.
See more: Lidman–Manolescu, The equivalence of two Seiberg-Witten Floer homologies, arXiv:1603.00582,
Definition 4.3.1.
Convention: frame model: `e` orthonormal, spin-c structure of the smooth nowhere zero field `u`; kept for all fields `u`, with direction zero at zeros; the function is continuous by the bound on `q`; smooth fields stand for completions, extension meaning Cauchy to Cauchy (derivatives in operator norm); one-forms as real forms on the determinant line; cylinder `[0, 1] × Y`, other intervals rescaled; negative orders dual to paths vanishing near both ends. -/
structure IsTame [T2Space Y] [CompactSpace Y] (q : Field Y → Field Y) : Prop where
  /-- `q` is the formal gradient of a function that is invariant under the gauge group. -/
  exists_gradient : ∃ f : Field Y → ℝ,
    (∀ g ∈ gaugeGroup Y, ∀ x, IsSmoothField x → f (gaugeField he u g x) = f x) ∧
      ∀ x h, IsSmoothField x → IsSmoothField h →
        HasDerivAt (fun s : ℝ => f (x + s • h)) (fieldInner e (q x) h) 0
  /-- Smooth families go to smooth families. -/
  smooth : ∀ (n : ℕ) (z : (Fin n → ℝ) → Field Y), IsSmoothFamily z →
    IsSmoothFamily fun p => q (z p)
  /-- On the cylinder the map is smooth from `L²_k` to `L²_k` for `k ≥ 2`. -/
  smooth_sobolev : ∀ k : ℕ, 2 ≤ k → ∀ m : ℕ,
    ExtendsContinuously e q k (fun _ : Fin m => pathNormNat e k) (pathNormNat e k)
  /-- On the cylinder the map is continuous from `L²_j` to `L²_j` for `j ≥ 1`. -/
  continuous_sobolev : ∀ j : ℕ, 1 ≤ j →
    ExtendsContinuously e q j (fun _ : Fin 0 => pathNormNat e j) (pathNormNat e j)
  /-- The derivative extends to maps of `L²_j` to `L²_j`, smoothly in the point of `L²_k`. -/
  derivative_sobolev : ∀ k : ℕ, 2 ≤ k → ∀ j : ℕ, j ≤ k → ∀ m : ℕ,
    ExtendsContinuously e q k (Fin.cons (pathNormNat e j) fun _ : Fin m => pathNormNat e k)
      (pathNormNat e j)
  /-- The derivative extends to maps of `L²_{-j}` to `L²_{-j}`, smoothly in the point of `L²_k`. -/
  derivative_sobolev_dual : ∀ k : ℕ, 2 ≤ k → ∀ j : ℕ, j ≤ k → ∀ m : ℕ,
    ExtendsContinuously e q k (Fin.cons (dualPathNorm e j) fun _ : Fin m => pathNormNat e k)
      (dualPathNorm e j)
  /-- The `L²` norm of the value grows at most linearly in that of the spinor. -/
  linear_bound : ∃ C : ℝ, ∀ x, IsSmoothField x →
    fieldNorm e 0 (q x) ≤ C * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) + 1)
  /-- The covariant `L²_1` norm of the value is bounded by that of the argument. -/
  covariant_bound : ∀ (c₀ : ℝ → Y → ℝ) (a₀ : ℝ → Y → Fin 3 → ℝ),
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => c₀ p.1 p.2) →
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => a₀ p.1 p.2) →
    ∃ μ : ℝ → ℝ, ∀ (c : ℝ → Y → ℝ) (z : ℝ → Field Y),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => c p.1 p.2) →
      IsSmoothFamily z →
      √(covariantNormSq he u c (fun t => (z t).1) fun t => q (z t)) ≤
        μ √(covariantNormSq he u c₀ a₀ (fun t => ((z t).1 - a₀ t, (z t).2)) +
          functionNormSq e (c - c₀))
  /-- On `Y` the map is continuous from `L²_1` to `L²`. -/
  continuous_slice : ∀ x : ℕ → Field Y, (∀ i, IsSmoothField (x i)) →
    Filter.Tendsto (fun p : ℕ × ℕ => fieldNorm e 1 (x p.1 - x p.2)) Filter.atTop (nhds 0) →
    Filter.Tendsto (fun p : ℕ × ℕ => fieldNorm e 0 (q (x p.1) - q (x p.2))) Filter.atTop (nhds 0)
  /-- On `Y` the derivative is bounded from `L²_1` to `L²`. -/
  derivative_slice : ∀ x, IsSmoothField x → ∃ C : ℝ, ∀ h, IsSmoothField h →
    fieldNorm e 0 (fieldDerivative q ![h] x) ≤ C * fieldNorm e 1 h
  /-- On `Y` the derivative is continuous in operator norm on the `L²_1` completion. -/
  derivative_slice_continuous : ∀ x : ℕ → Field Y, (∀ i, IsSmoothField (x i)) →
    Filter.Tendsto (fun p : ℕ × ℕ => fieldNorm e 1 (x p.1 - x p.2)) Filter.atTop (nhds 0) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ × ℕ in Filter.atTop, ∀ h, IsSmoothField h →
      fieldNorm e 0 (fieldDerivative q ![h] (x p.1) - fieldDerivative q ![h] (x p.2)) ≤
        ε * fieldNorm e 1 h

end MonopoleFloer
