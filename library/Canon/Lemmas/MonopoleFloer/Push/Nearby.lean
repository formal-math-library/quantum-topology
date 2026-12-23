/-
Critical classes and trajectories near a hill.
-/
import Canon.Lemmas.MonopoleFloer.Push.Datum

/-!
# Near a hill

When the hills get smaller and smaller, the critical points near them tend to those of the datum
without a hill.  A critical class that is not unstable is the limit of one sequence of classes.  An
unstable class is the limit of two: the radial direction is unstable at the first one, outside the
top of the hill, and stable at the second one, on the inner slope.

The distance of two trajectories is measured at each time in Coulomb gauge on the cylinder, up to
constant gauge transformations.

## Main definitions

* `MonopoleFloer.IsCoulombGauge he u γ θ`: the gauge transformations `exp (i θ)` move the path `γ`
  into Coulomb gauge.
* `MonopoleFloer.TendsToPath he u γ' γ`: sequences of paths which converge uniformly in the time.
* `MonopoleFloer.Reaches`: broken trajectories between two classes.
* `FurtherProofs.MonopoleKnot.SliceDatum.Push.IsFirstLift`,
  `FurtherProofs.MonopoleKnot.SliceDatum.Push.IsSecondLift`: the classes which tend to a class.
* `FurtherProofs.MonopoleKnot.SliceDatum.Push.IsLiftFamily`: lifts of finitely many classes.
* `FurtherProofs.MonopoleKnot.SliceDatum.Push.IsLiftable`: trajectories which can be replaced by
  trajectories between lifts.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter MonopoleFloer
open FurtherProofs.MonopoleKnot (orbitAdjoint)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The point `c'` is within the distance `r` of `c`, in the norm of `L²_m`. -/
def IsNear (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x) (m : ℕ) (r : ℝ) (c c' : BlownUp Y) : Prop :=
  fieldNorm e m (c'.form - c.form, c'.spinor - c.spinor) < r ∧ |c'.radius - c.radius| < r

variable {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- The gauge transformations `exp (i θ)` move the path `γ` into *Coulomb gauge* on the cylinder:
`θ'' = div (a - 2 dθ) / 2` for its one-forms `a`, the mean of `θ` is constant, and `θ` has limits at
both ends. -/
structure IsCoulombGauge (γ : ℝ → BlownUp Y) (θ : ℝ → Y → ℝ) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2
  integral_deriv (t : ℝ) : ∫ y, deriv (fun s => θ s y) t ∂frameVolume e = 0
  iteratedDeriv_two (t : ℝ) (y : Y) : iteratedDeriv 2 (fun s => θ s y) t = orbitAdjoint he u 0
    (fun y k => (γ t).form y k - 2 * frameDeriv e k (θ t) y, 0) y
  exists_tendsSmoothly {l : Filter ℝ} : l = atBot ∨ l = atTop → ∃ θ₀ : Y → ℝ,
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ₀ ∧ TendsSmoothly e l θ θ₀ ∧
      TendsSmoothly e l (fun t y => deriv (fun s => θ s y) t) 0

/-- The paths `γ' n` tend to `γ` up to gauge transformations, with all derivatives along the
manifold and uniformly in the time.  They are compared in Coulomb gauge, at each time up to a
constant. -/
def TendsToPath (γ' : ℕ → ℝ → BlownUp Y) (γ : ℝ → BlownUp Y) : Prop :=
  ∃ (g : Y → ℂ) (g' : ℕ → Y → ℂ) (θ : ℝ → Y → ℝ) (θ' : ℕ → ℝ → Y → ℝ),
    g ∈ gaugeGroup Y ∧ IsCoulombGauge he u (fun t => (γ t).gauge he u g) θ ∧
    (∀ᶠ n in atTop, g' n ∈ gaugeGroup Y ∧
      IsCoulombGauge he u (fun t => (γ' n t).gauge he u (g' n)) (θ' n)) ∧
    ∀ m r, 0 < r → ∀ᶠ n in atTop, ∀ t,
      fieldNorm e m (fun y _ => deriv (fun s => θ' n s y - θ s y) t, 0) < r ∧ ∃ α : ℝ, IsNear e m r
        ((γ t).gauge he u fun y => g y * Complex.exp ((θ t y + α) * Complex.I))
        ((γ' n t).gauge he u fun y => g' n y * Complex.exp (θ' n t y * Complex.I))

variable {he u} in
/-- There is a broken trajectory from the class `a` to the class `b`, possibly without parts, whose
radii lie in `I`. -/
def Reaches {q : Field Y → Field Y} (I : Set ℝ) (a b : CriticalClass he u q) : Prop :=
  Relation.ReflTransGen (fun a b => ∃ γ, IsTrajectory he u q a b γ ∧
    ¬ IsConstantModuloGauge (e := e) he u γ ∧ ∀ t, (γ t).radius ∈ I) a b

end MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum.Push

variable {D : SliceDatum} {p : D.Slice} {σ : BlownUp D.Slice → ℂ} {k : ℝ → ℝ} (P : D.Push p σ k)

/-- The classes `x n` have representatives which tend to one of the class `a`, and the squares of
their radii lie in `I` on the scale of the hills. -/
def IsLiftIn (I : Set ℝ) (x : ∀ n, (P.datum n).BlownUpClass) (a : D.BlownUpClass) : Prop :=
  ∃ (c : ℕ → BlownUp D.Slice) (c₀ : BlownUp D.Slice), a.IsRepresentedBy _ _ _ c₀ ∧
    TendsToPair D.frame c c₀ ∧ ∀ᶠ n in atTop, (x n).IsRepresentedBy _ _ _ (c n) ∧
      (c n).radius ^ 2 / P.radius n ^ 2 ∈ I

open Classical in
/-- The first lifts of a class: on the inner slope for a stable class, and outside the top of the
hill for the others. -/
def IsFirstLift (x : ∀ n, (P.datum n).BlownUpClass) (a : D.BlownUpClass) : Prop :=
  P.IsLiftIn (if a ∈ stableClasses _ _ _ then Ioo (1 / 4) (1 / 2) else Ioi (1 / 2)) x a

/-- The second lifts of an unstable class: on the inner slope. -/
def IsSecondLift (x : ∀ n, (P.datum n).BlownUpClass) (a : D.BlownUpClass) : Prop :=
  a ∈ unstableClasses _ _ _ ∧ P.IsLiftIn (Ioo (1 / 4) (1 / 2)) x a

/-- The classes `i n a`, for `a` in the finite set `Q`, are first lifts, and the classes `j n a`,
for the unstable ones, are second lifts, and they are all different. -/
structure IsLiftFamily (Q : Set D.BlownUpClass)
    (i j : ∀ n, D.BlownUpClass → (P.datum n).BlownUpClass) : Prop where
  finite : Q.Finite
  isFirstLift {a : D.BlownUpClass} : a ∈ Q → P.IsFirstLift (fun n => i n a) a
  isSecondLift {a : D.BlownUpClass} : a ∈ Q ∩ unstableClasses _ _ _ →
    P.IsSecondLift (fun n => j n a) a
  eventually_injOn : ∀ᶠ n in atTop, InjOn (i n) Q ∧ InjOn (j n) (Q ∩ unstableClasses _ _ _) ∧
    ∀ a ∈ Q, ∀ b ∈ Q ∩ unstableClasses _ _ _, i n a ≠ j n b

/-- The trajectory `γ` from `a` to `b` is to be replaced by trajectories from `x` to `y`, and `T`
are its variations.  Either it lies off the boundary, or it lies in the boundary and moves to the
inner slope. -/
structure IsLiftable (x y : ∀ n, (P.datum n).BlownUpClass) (a b : D.BlownUpClass)
    (γ : ℝ → BlownUp D.Slice) (T : Set (ℝ → Tangent D.Slice)) : Prop where
  isTrajectory : IsTrajectory _ _ _ a b γ
  cases : T = univ ∧ (∀ t, 0 < (γ t).radius) ∧ P.IsFirstLift x a ∧ P.IsFirstLift y b ∨
    T = boundaryVariations ∧ (∀ t, (γ t).radius = 0) ∧
      (∀ t, -rate D.isLocalFrameOn D.field D.perturbation (γ t) ∈ Ioo (k (1 / 4)) (k (1 / 2))) ∧
      P.IsLiftIn (Ioo (1 / 4) (1 / 2)) x a ∧ P.IsLiftIn (Ioo (1 / 4) (1 / 2)) y b

end FurtherProofs.MonopoleKnot.SliceDatum.Push
