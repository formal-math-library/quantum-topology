/-
Solutions of the Seiberg-Witten equations for a large field that changes in time.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Basic
import Canon.Lemmas.SeibergWitten.LargeField.LineCurvature

/-!
# Solutions for a large field that changes in time

On the product of the line with a closed three-manifold consider the Seiberg-Witten equations with
the perturbation `r v` for large `r`, where the field `v` and its length depend on the time and the
point. Where `v` has no zeros a solution is near the vacuum, except near a surface that is
holomorphic for the complex structure given by `v`. The estimates are local and do not depend on the
field, but only on a bound for its derivatives.

## Main definitions

* `SeibergWitten.MovingPath.IsFieldAt`: fields without zeros, with bounded derivatives.
* `SeibergWitten.MovingPath.IsPathAt`: the equations near a time and a point.
* `SeibergWitten.MovingPath.alphaField`, `SeibergWitten.MovingPath.betaField`: the parts of a spinor
  along the vacuum and across it.
* `SeibergWitten.MovingPath.IsBoundedAt`: the expected size of a solution at a point.
* `SeibergWitten.MovingPath.IsFieldChart`: coordinates with bounded derivatives.
* `SeibergWitten.MovingPath.fieldCoordinate`: the part along the vacuum in coordinates.

## Main results

* `SeibergWitten.MovingPath.isPathAt_const_iff`: fields that do not move.
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open EmbeddedContact SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- The sum of the lengths of the derivatives of `f` up to the order `k`, in the time and along the
frame. -/
def derivSize {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) : ℕ → (ℝ → Y → V) → ℝ → Y → ℝ
  | 0, f, t, y => ‖f t y‖
  | k + 1, f, t, y => ‖f t y‖ + ∑ i, derivSize e k (pathDeriv e i f) t y

/-- Near the time `t` and the point `y` the direction `v` of a field is a unit vector. There the
length `l` of the field is not small, and the derivatives are bounded. -/
structure IsFieldAt (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (D : ℝ) (l : ℝ → Y → ℝ)
    (v : ℝ → Y → Fin 3 → ℝ) (t : ℝ) (y : Y) : Prop where
  smooth_length : IsSmoothFunctionFamily l
  smooth_direction : IsSmoothFunctionFamily v
  eventually_dotProduct_self : ∀ᶠ p in 𝓝 (t, y), v p.1 p.2 ⬝ᵥ v p.1 p.2 = 1
  one_le : 1 ≤ D * l t y
  derivSize_length_le : derivSize e 3 l t y ≤ D
  derivSize_direction_le : derivSize e 3 v t y ≤ D

variable [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (y : Y) → TangentSpace (𝓡 3) y) (l : ℝ → Y → ℝ) (v : ℝ → Y → Fin 3 → ℝ)

/-- Near the time `t` and the point `y` the smooth path `z` solves the equations with the
perturbation `r l v`. The spinor of the theory is `√r` times that of `z`. -/
structure IsPathAt (r : ℝ) (z : ℝ → MonopoleFloer.Field Y) (t : ℝ) (y : Y) : Prop where
  smooth : IsSmoothFamily z
  deriv_form : ∀ᶠ p in 𝓝 (t, y), ∀ k, deriv (fun s => (z s).1 p.2 k) p.1 =
    -starCurvature he u (z p.1).1 p.2 k +
      r * (spinorVector (direction he u p.2) ((z p.1).2 p.2) k - l p.1 p.2 * v p.1 p.2 k)
  deriv_spinor : ∀ᶠ p in 𝓝 (t, y), deriv (fun s => (z s).2 p.2) p.1 =
    dirac he u p.2 ((z p.1).1 p.2) ((z p.1).2 p.2) fun i => frameDeriv e i (z p.1).2 p.2

/-- The part of the spinors of a path along the vacuum. -/
def alphaField (z : ℝ → MonopoleFloer.Field Y) (t : ℝ) (y : Y) : ℍ[ℝ] :=
  alphaPart (v t y) (direction he u y) ((z t).2 y)

/-- The part of the spinors of a path across the vacuum. -/
def betaField (z : ℝ → MonopoleFloer.Field Y) (t : ℝ) (y : Y) : ℍ[ℝ] :=
  betaPart (v t y) (direction he u y) ((z t).2 y)

omit [IsManifold (𝓡 3) ∞ Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [TopologicalSpace Y] in
/-- The difference of the squares of the lengths of the vacuum and the spinor. -/
def defect (z : ℝ → MonopoleFloer.Field Y) (t : ℝ) (y : Y) : ℝ := l t y - ‖(z t).2 y‖ ^ 2

/-- The length of the part of the curvature that the equations do not determine, compared with the
expected value. -/
def excess (r : ℝ) (z : ℝ → MonopoleFloer.Field Y) (t : ℝ) (y : Y) : ℝ :=
  smoothNorm (fun t y => imQ (antiSelfDual he u (fun t => (z t).1) t y)) t y - r * defect l z t y

/-- The expected size of a solution near the time `t` and the point `y`. -/
structure IsBoundedAt (κ r : ℝ) (z : ℝ → MonopoleFloer.Field Y) (t : ℝ) (y : Y) : Prop
    extends IsPathAt he u l v r z t y where
  defect_nonneg : 0 ≤ defect l z t y + κ / r
  norm_sq_betaField_le : r * ‖betaField he u v z t y‖ ^ 2 ≤ κ * (defect l z t y + κ / r)
  gradientNorm_sq_le : gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 ≤
    κ * r * (defect l z t y + κ / r)
  gradientNorm_sq_betaField_le :
    gradientNorm he u (fun t => (z t).1) (betaField he u v z) t y ^ 2 ≤ κ
  excess_le : excess he u l r z t y ≤ κ * √r

/-- In the coordinates `Φ` on the set `V` left multiplication by the direction `v` is the almost
complex structure `J`, which is nearly standard. The constant `K` bounds the derivatives. -/
structure IsFieldChart (K : ℝ) (V : Set (ℂ × ℂ)) (Φ : ℂ × ℂ → ℝ × Y)
    (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ V
  injOn : InjOn Φ V
  contDiffOn : ContDiffOn ℝ ∞ J V
  isNearlyStandard : IsNearlyStandard J K V
  boxQuaternion_apply (p : ℂ × ℂ) (hp : p ∈ V) (x : ℂ × ℂ) :
    boxQuaternion he Φ p (J p x) = imQ (v (Φ p).1 (Φ p).2) * boxQuaternion he Φ p x
  norm_le (p : ℂ × ℂ) (hp : p ∈ V) (x : ℂ × ℂ) : ‖x‖ ≤ K * ‖boxQuaternion he Φ p x‖
  norm_iteratedFDeriv_le (p : ℂ × ℂ) (hp : p ∈ V) (k : ℕ) (hk : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (boxQuaternion he Φ) p‖ ≤ K

/-- The part of the path `z` along the vacuum in the coordinates `Φ`, as a multiple of the vacuum.
Here `q` is a unit section of the line bundle of the vacuum. -/
def fieldCoordinate (z : ℝ → MonopoleFloer.Field Y) (Φ : ℂ × ℂ → ℝ × Y) (q : ℂ × ℂ → ℍ[ℝ])
    (p : ℂ × ℂ) : ℂ :=
  spinorInner (direction he u (Φ p).2) ((z (Φ p).1).2 (Φ p).2) (q p) / √(l (Φ p).1 (Φ p).2)

variable {he u}

/-- A unit field that does not move. -/
theorem isPathAt_const_iff {v : Y → Fin 3 → ℝ} {r : ℝ} {z : ℝ → MonopoleFloer.Field Y} {t : ℝ}
    {y : Y} : IsPathAt he u (fun _ _ => 1) (fun _ => v) r z t y ↔
      LargeField.IsPathAt he u v 0 r z t y := by
  constructor
  · intro h
    exact ⟨h.smooth, h.deriv_form.mono fun p hp k => by simpa using hp k, h.deriv_spinor⟩
  · intro h
    exact ⟨h.smooth, h.deriv_form.mono fun p hp k => by simpa using hp k, h.deriv_spinor⟩

end SeibergWitten.MovingPath
