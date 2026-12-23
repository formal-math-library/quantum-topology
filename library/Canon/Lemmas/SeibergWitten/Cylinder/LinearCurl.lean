/-
The curl in a frame is linear.
-/
import Canon.Lemmas.Manifold.FrameStokes

/-!
# The curl in a frame is linear

The curl of a one-form on a framed three-manifold is linear in the one-form.

## Main results

* `SeibergWitten.Cylinder.frameCurl_add_smul`: the curl of a sum and of a multiple.
-/

open Set Manifold
open scoped ContDiff

namespace SeibergWitten.Cylinder

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}

/-- The curl of a one-form through its value and derivatives. -/
theorem frameCurl_eq_of_mdifferentiableAt {c : M → Fin 3 → ℝ} {x : M}
    (hc : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) c x) (k : Fin 3) :
    frameCurl he (fun i y => c y i) k x =
      frameDeriv e (k + 1) c x (k + 2) - frameDeriv e (k + 2) c x (k + 1)
        - ∑ l, structureFunction he (k + 1) (k + 2) l x * c x l := by
  have h : ∀ i j, frameDeriv e i (fun y => c y j) x = frameDeriv e i c x j := fun i j =>
    frameDeriv_clm_apply e i
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) hc
  simp only [frameCurl, h]

/-- The curl is linear in the one-form. -/
theorem frameCurl_add_smul {c d : M → Fin 3 → ℝ} (hc : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ c)
    (hd : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (r : ℝ) (k : Fin 3) (x : M) :
    frameCurl he (fun i y => (c y + r • d y) i) k x =
      frameCurl he (fun i y => c y i) k x + r * frameCurl he (fun i y => d y i) k x := by
  have hc' := hc.mdifferentiableAt (x := x) (n := ∞) (by simp)
  have hd' := hd.mdifferentiableAt (x := x) (n := ∞) (by simp)
  have hrd : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) (fun y => r • d y) x :=
    ((r • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hd).mdifferentiableAt (n := ∞)
      (by simp)
  have h2 : ∀ i, frameDeriv e i (fun y => r • d y) x = r • frameDeriv e i d x := fun i =>
    frameDeriv_clm_apply e i (r • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) hd'
  have hcd : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) (fun y => c y + r • d y) x :=
    (hc.add ((r • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hd)).mdifferentiableAt
      (n := ∞) (by simp)
  rw [frameCurl_eq_of_mdifferentiableAt hcd, frameCurl_eq_of_mdifferentiableAt hc',
    frameCurl_eq_of_mdifferentiableAt hd', frameDeriv_fun_add e _ hc' hrd,
    frameDeriv_fun_add e _ hc' hrd, h2, h2]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum, mul_left_comm r, mul_sub]
  ring

/-- The zero form is closed. -/
theorem frameCurl_zero_form (k : Fin 3) (x : M) :
    frameCurl he (fun _ _ => (0 : ℝ)) k x = 0 := by
  have h : ∀ i, frameDeriv e i (fun _ : M => (0 : ℝ)) x = 0 := fun i => by
    simp [frameDeriv]
    rfl
  simp [frameCurl, h]

end SeibergWitten.Cylinder
