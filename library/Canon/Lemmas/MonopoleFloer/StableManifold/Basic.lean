/-
The stable and the unstable manifolds of monopole Floer theory, and their tangent spaces.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Obstruction
import Canon.Lemmas.MonopoleFloer.Limits.Basic
import Canon.MonopoleFloer.Count

/-!
# Stable and unstable manifolds

The stable manifold of a critical point consists of the points of the blow-up from which a half-line
trajectory leads to it, and the unstable manifold of those to which one leads from it.  They are
manifolds, but a trajectory from a critical point to itself makes its stable manifold come back near
itself.  So their smooth curves are the smooth families of half-line trajectories whose speed is
bounded along the half-line, and their tangent vectors the combinations of the velocities of such
curves.  As the manifolds may have a boundary, the curves start at the point.

All points are taken before the quotient by the gauge group, so the manifolds are unions of gauge
orbits.

## Main definitions

* `MonopoleFloer.IsHalfTrajectory he u q I l b γ`: trajectories at the times in the half-line `I`
  which tend to `b` along its end `l`.
* `MonopoleFloer.stableManifold he u q b`, `MonopoleFloer.unstableManifold he u q a`
* `MonopoleFloer.IsHalfTrajectoryCurve he u q I l b Γ`: smooth curves of half-line trajectories.
* `MonopoleFloer.stableTangentSpace he u q b c`, `MonopoleFloer.unstableTangentSpace he u q a c`:
  the tangent spaces at `c`.
-/

open scoped Manifold ContDiff
open Set Manifold Filter

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y)

/-- The path `γ` is a trajectory at the times in the half-line `I`, and along the end `l` of this
half-line it tends to a representative of the class `b`. -/
structure IsHalfTrajectory (I : Set ℝ) (l : Filter ℝ) (b : CriticalClass he u q)
    (γ : ℝ → BlownUp Y) : Prop extends IsTrajectoryOn he u (fun _ => q) I γ where
  exists_tendsToPoint : ∃ c, b.IsRepresentedBy he u q c ∧ TendsToPoint e l γ c

/-- The *stable manifold* `S_b`: the points from which a half-line trajectory leads to `b`. -/
def stableManifold (b : CriticalClass he u q) : Set (BlownUp Y) :=
  {c | ∃ γ, IsHalfTrajectory he u q (Ici 0) atTop b γ ∧ γ 0 = c}

/-- The *unstable manifold* `U_a`: the points to which a half-line trajectory leads from `a`. -/
def unstableManifold (a : CriticalClass he u q) : Set (BlownUp Y) :=
  {c | ∃ γ, IsHalfTrajectory he u q (Iic 0) atBot a γ ∧ γ 0 = c}

/-- The velocity of the family `Γ` of paths at the parameter zero and the time `t`. -/
def curveVelocity {Y : Type*} (Γ : ℝ → ℝ → BlownUp Y) (t : ℝ) : Tangent Y :=
  tangentTimeDeriv (coordinates fun s => Γ s t) 0

/-- The half-line trajectories `Γ s` for the parameters `s ≥ 0` form a smooth curve, whose speed at
its start is bounded along the half-line. -/
structure IsHalfTrajectoryCurve (I : Set ℝ) (l : Filter ℝ) (b : CriticalClass he u q)
    (Γ : ℝ → ℝ → BlownUp Y) : Prop where
  isSmoothPointFamily : IsSmoothPointFamily fun x : Fin 2 → ℝ => Γ (x 0) (x 1)
  isHalfTrajectory (s : ℝ) : 0 ≤ s → IsHalfTrajectory he u q I l b (Γ s)
  exists_tangentInner_le : ∃ C, ∀ t ∈ I,
    tangentInner e (curveVelocity Γ t) (curveVelocity Γ t) ≤ C

/-- The *tangent space of the stable manifold* of `b` at `c`, spanned by the velocities of the
smooth curves in it which start at `c`. -/
def stableTangentSpace (b : CriticalClass he u q) (c : BlownUp Y) : Submodule ℝ (Tangent Y) :=
  Submodule.span ℝ {w | ∃ Γ, IsHalfTrajectoryCurve he u q (Ici 0) atTop b Γ ∧ Γ 0 0 = c ∧
    curveVelocity Γ 0 = w}

/-- The *tangent space of the unstable manifold* of `a` at `c`, spanned by the velocities of the
smooth curves in it which start at `c`. -/
def unstableTangentSpace (a : CriticalClass he u q) (c : BlownUp Y) : Submodule ℝ (Tangent Y) :=
  Submodule.span ℝ {w | ∃ Γ, IsHalfTrajectoryCurve he u q (Iic 0) atBot a Γ ∧ Γ 0 0 = c ∧
    curveVelocity Γ 0 = w}

variable {he u q} {I : Set ℝ} {l : Filter ℝ} {b : CriticalClass he u q} {Γ : ℝ → ℝ → BlownUp Y}

omit [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Paths which agree from some time on have the same limit. -/
theorem TendsToPoint.congr {γ β : ℝ → BlownUp Y} {c : BlownUp Y} (h : TendsToPoint e l γ c)
    (hβ : β =ᶠ[l] γ) : TendsToPoint e l β c := by
  refine ⟨fun w ε hε => ?_, h.2.1.congr' (hβ.mono fun t ht => congrArg BlownUp.radius ht.symm),
    fun w ε hε => ?_⟩
  · filter_upwards [h.1 w ε hε, hβ] with t h1 h2
    rwa [h2]
  · filter_upwards [h.2.2 w ε hε, hβ] with t h1 h2
    rwa [h2]

/-- The forms and the spinors of a curve of half-line trajectories are smooth. -/
theorem IsHalfTrajectoryCurve.isSmoothFamily (h : IsHalfTrajectoryCurve he u q I l b Γ) :
    IsSmoothFamily fun p : ℝ × ℝ => ((Γ p.1 p.2).form, (Γ p.1 p.2).spinor) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) (𝓘(ℝ, Fin 2 → ℝ).prod (𝓡 3)) ∞
      fun p : (ℝ × ℝ) × Y => (![p.1.1, p.1.2], p.2) := by
    refine ContMDiff.prodMk ?_ contMDiff_snd
    refine ContDiff.contMDiff (f := fun p : ℝ × ℝ => ![p.1, p.2]) ?_ |>.comp contMDiff_fst
    exact contDiff_pi.2 fun i => by fin_cases i <;> [exact contDiff_fst; exact contDiff_snd]
  exact ⟨h.isSmoothPointFamily.1.1.comp h1, h.isSmoothPointFamily.1.2.comp h1⟩

/-- The radii of a curve of half-line trajectories are smooth. -/
theorem IsHalfTrajectoryCurve.contDiff_radius (h : IsHalfTrajectoryCurve he u q I l b Γ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => (Γ p.1 p.2).radius :=
  h.isSmoothPointFamily.2.comp (g := fun x : Fin 2 → ℝ => (Γ (x 0) (x 1)).radius)
    (f := fun p : ℝ × ℝ => ![p.1, p.2])
    (contDiff_pi.2 fun i => by fin_cases i <;> [exact contDiff_fst; exact contDiff_snd])

end MonopoleFloer
