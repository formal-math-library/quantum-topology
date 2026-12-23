/-
Perturbations which push the critical points off the boundary of the blow-up.
-/
import Canon.MonopoleFloer.CriticalPoint
import Canon.MonopoleFloer.Perturbation

/-!
# Pushing critical points into the interior

A function of the norm of the spinor changes the vector field on the blow-up in the radial direction
only.  If it is a hill near the boundary with a dip in front of it, the critical points on the
boundary are out of reach from afar.  Each of them is replaced by one or two critical points near
the boundary: one on the inner slope for every critical point in a range of rates, and one more on
the outer slope for every unstable one.

## Main definitions

* `MonopoleFloer.radialTerm e κ`: the gradient of a function of the norm of the spinor.
* `MonopoleFloer.IsHillProfile k C K`: the functions that are used.
* `MonopoleFloer.IsPush k q δ q'`: sequences of hills with smaller and smaller supports.
* `MonopoleFloer.TendsToPair`: convergence of points of the blow-up.
* `MonopoleFloer.IsLift`: critical points near a critical point on the boundary.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace MonopoleFloer

/-- The function `k` rises up to `1 / 2`, from the depth `-C` at `1 / 4` to the height `K`, falls
between `1 / 2` and `1` and is zero from `1` on. -/
structure IsHillProfile (k : ℝ → ℝ) (C K : ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ k
  eq_zero (x : ℝ) : 1 ≤ x → k x = 0
  deriv_neg (x : ℝ) : x ∈ Ioo (1 / 2) 1 → deriv k x < 0
  deriv_pos (x : ℝ) : x < 1 / 2 → 0 < deriv k x
  apply_half : k (1 / 2) = K
  apply_quarter : k (1 / 4) = -C

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)

/-- The gradient of a function of the norm of the spinor: at `(a, Φ)` it is `(0, κ (‖Φ‖²) Φ)`, with
the norm of `L²`. -/
def radialTerm (κ : ℝ → ℝ) (x : Field Y) : Field Y :=
  (0, κ (∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) • x.2)

/-- The perturbations `q' n` are `q` with hills of the profile `k` whose radii `δ n` tend to
zero. -/
structure IsPush (k : ℝ → ℝ) (q : Field Y → Field Y) (δ : ℕ → ℝ) (q' : ℕ → Field Y → Field Y) :
    Prop where
  pos (n : ℕ) : 0 < δ n
  tendsto : Tendsto δ atTop (𝓝 0)
  eq_add (n : ℕ) : q' n = q + radialTerm e fun x => k (x / δ n ^ 2)

/-- The points `c n` of the blow-up tend to `c₀`, in all Sobolev norms. -/
structure TendsToPair (c : ℕ → BlownUp Y) (c₀ : BlownUp Y) : Prop where
  tendsto_fieldNorm (m : ℕ) : Tendsto (fun n =>
    fieldNorm e m ((c n).form - c₀.form, (c n).spinor - c₀.spinor)) atTop (𝓝 0)
  tendsto_radius : Tendsto (fun n => (c n).radius) atTop (𝓝 c₀.radius)

variable {e} (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- The points `c n` are critical for the perturbations `q' n` and tend to the point `c₀` on the
boundary, and the squares of their radii are about `s * δ n ^ 2`. -/
structure IsLift (q' : ℕ → Field Y → Field Y) (δ : ℕ → ℝ) (s : ℝ) (c : ℕ → BlownUp Y)
    (c₀ : BlownUp Y) : Prop where
  eventually_isCriticalPoint : ∀ᶠ n in atTop, IsCriticalPoint he u (q' n) (c n)
  tendsToPair : TendsToPair e c c₀
  tendsto_div : Tendsto (fun n => (c n).radius ^ 2 / δ n ^ 2) atTop (𝓝 s)

end MonopoleFloer
