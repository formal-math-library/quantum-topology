/-
Solutions of the Seiberg-Witten equations near a point.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Setting

/-!
# Solutions near a point

A path of pairs on a three-manifold may solve the equations with the perturbation `r v - b` only
near some points, for instance where the perturbation has this form.

## Main definitions

* `SeibergWitten.LargeField.IsPathAt`: the equations near a time and a point.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MonopoleFloer Filter

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (v b : Y → Fin 3 → ℝ) (r : ℝ)

/-- The smooth path `z` solves the equations with the perturbation `r v - b` near the time `t` and
the point `y`. -/
structure IsPathAt (z : ℝ → MonopoleFloer.Field Y) (t : ℝ) (y : Y) : Prop where
  smooth : IsSmoothFamily z
  deriv_form : ∀ᶠ p in 𝓝 (t, y), ∀ k, deriv (fun s => (z s).1 p.2 k) p.1 =
    -starCurvature he u (z p.1).1 p.2 k +
      r * (spinorVector (direction he u p.2) ((z p.1).2 p.2) k - v p.2 k) + b p.2 k
  deriv_spinor : ∀ᶠ p in 𝓝 (t, y), deriv (fun s => (z s).2 p.2) p.1 =
    dirac he u p.2 ((z p.1).1 p.2) ((z p.1).2 p.2) fun i => frameDeriv e i (z p.1).2 p.2

variable {he u v b r} {z : ℝ → MonopoleFloer.Field Y}

theorem IsPath.isPathAt (h : IsPath he u v b r z) (t : ℝ) (y : Y) : IsPathAt he u v b r z t y :=
  ⟨h.smooth, .of_forall fun p => h.deriv_form p.1 p.2, .of_forall fun p => h.deriv_spinor p.1 p.2⟩

theorem IsPathAt.eventually {t : ℝ} {y : Y} (h : IsPathAt he u v b r z t y) :
    ∀ᶠ p in 𝓝 (t, y), IsPathAt he u v b r z p.1 p.2 :=
  (h.deriv_form.eventually_nhds.and h.deriv_spinor.eventually_nhds).mono fun _ hp =>
    ⟨h.smooth, hp.1, hp.2⟩

end SeibergWitten.LargeField
