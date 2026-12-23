/-
Functions of paths along trajectories whose points at one time converge.
-/
import Canon.Lemmas.MonopoleFloer.Limits.SlabTrajectories
import Canon.Lemmas.MonopoleFloer.PathSections.Continuity
import Canon.Lemmas.MonopoleFloer.Push.RateBounds

/-!
# Functions of paths along converging trajectories

Trajectories whose points at time zero converge to a point of a trajectory converge with all
derivatives over bounded intervals, if their energies and rates are bounded.  So the values of a
smooth function of paths converge.  The bounds hold for the trajectories between two classes, if the
background has a flat connection.

## Main results

* `MonopoleFloer.IsPathFunction.tendsto_of_le`: trajectories with bounds.
* `MonopoleFloer.IsPathFunction.tendsto`: trajectories between two classes.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter
open FurtherProofs.MonopoleKnot (SliceDatum)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (ha : IsAdmissiblePerturbation he u q) {U : Set (ℝ → BlownUp Y)} {F : (ℝ → BlownUp Y) → ℂ}
  (hF : IsPathFunction U F) {γ : ℕ → ℝ → BlownUp Y} {γ₀ : ℝ → BlownUp Y}
  {a₀ b₀ : CriticalClass he u q} (hγ₀ : IsTrajectory he u q a₀ b₀ γ₀) (h₀ : γ₀ ∈ U)
  (h : TendsToPair e (fun i => γ i 0) (γ₀ 0))

include hu hu0 hq ha hF hγ₀ h₀ h

/-- **Functions of paths along trajectories through converging points** converge, if the energies
and the rates are bounded. -/
theorem IsPathFunction.tendsto_of_le {A L : ℝ} {a b : ℕ → CriticalClass he u q}
    (hγ : ∀ i, IsTrajectory he u q (a i) (b i) (γ i))
    (hA : ∀ i s t, ∫ τ in s..t, fieldNorm e 0 (gradient he u q (γ i τ).blowDown) ^ 2 ≤ A)
    (hL : ∀ i t, |rate he u q (γ i t)| ≤ L) : Tendsto (fun i => F (γ i)) atTop (𝓝 (F γ₀)) :=
  hF.tendsto_of_tendsToPath he (fun i => (hγ i).1) (fun i => (hγ i).2.1) hγ₀.1 hγ₀.2.1 h₀
    (h.tendsToPath_toPair hu hu0 hq ha.1 hγ hA hL hγ₀)

/-- **Functions of paths along trajectories between two classes** converge, if the points at time
zero do. -/
theorem IsPathFunction.tendsto (hf : HasFlatConnection he u) {a b : CriticalClass he u q}
    (hγ : ∀ i, IsTrajectory he u q a b (γ i)) : Tendsto (fun i => F (γ i)) atTop (𝓝 (F γ₀)) := by
  borelize Y
  let D : SliceDatum := ⟨Y, e, he, u, hu, hu0, q, hq, univ, fun _ _ _ _ => trivial⟩
  obtain ⟨B, hB⟩ := hq.linear_bound
  obtain ⟨A, hA⟩ := exists_integral_gradient_le_of_isLinearlyBounded hu hu0 hf B
  obtain ⟨L, hL, -⟩ := D.exists_abs_rate_le hf ha a b
  exact hF.tendsto_of_le hu hu0 hq ha hγ₀ h₀ h hγ (fun i => hA q hq hB a b _ (hγ i))
    fun i => hL _ (hγ i)

end MonopoleFloer
