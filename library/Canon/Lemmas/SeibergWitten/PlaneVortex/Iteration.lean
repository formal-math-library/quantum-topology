/-
Convergence of iterations for semilinear equations.
-/
import Canon.Lemmas.Analysis.LaplacianDecay
import Canon.Lemmas.FloerAnalysis.CPT.SmoothAscoli
import Canon.Lemmas.FloerAnalysis.REG.BoundedDerivs
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Iterations for semilinear equations

Bounds on the derivatives of a family of functions and of their Laplacians give bounds of one order
more. So a monotone and locally bounded sequence with `Δ w' = Ψ (z, w, w')` for successive members
`w` and `w'` converges to a smooth solution of `Δ g = Ψ (z, g, g)`.

## Main results

* `SeibergWitten.PlaneVortex.hasUniformDerivBounds_succ`: the bounds.
* `SeibergWitten.PlaneVortex.exists_tendsto_of_laplacian_eq`: the limit.
-/

open Filter FloerAnalysis InnerProductSpace Laplacian Metric Set
open scoped ContDiff Topology

noncomputable section

namespace SeibergWitten.PlaneVortex

universe u

variable {ι : Type*} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ι → E → F}

/-- Bounds for the derivatives of a family of functions from bounds for their differentials. -/
private theorem hasUniformDerivBounds_of_fderiv (hf : ∀ i, ContDiff ℝ ∞ (f i)) {n m : ℕ} {r s : ℝ}
    (hsr : s ≤ r) (h : HasUniformDerivBounds m f (ball 0 r))
    (h' : HasUniformDerivBounds n (fun i => fderiv ℝ (f i)) (ball 0 s)) :
    HasUniformDerivBounds (n + 1) f (ball 0 s) := by
  obtain ⟨M, -, hM⟩ := h.exists_norm_le
  exact .of_fderivWithin isOpen_ball.uniqueDiffOn
    (fun i x hx => hM i x (ball_subset_ball hsr hx))
    (fun i => ((hf i).differentiable (by simp)).differentiableOn)
    (h'.congr fun i x hx => fderivWithin_of_isOpen isOpen_ball hx)

variable [FiniteDimensional ℝ E]

/-- **Bounds for families**: bounds on the derivatives of a family of functions and of their
Laplacians on a disc give bounds of one order more on a smaller disc. -/
theorem hasUniformDerivBounds_succ (hf : ∀ i, ContDiff ℝ ∞ (f i)) {k : ℕ} {r s : ℝ}
    (hsr : s + 2 ≤ r) (h : HasUniformDerivBounds k f (ball 0 r))
    (h' : HasUniformDerivBounds k (fun i => Δ (f i)) (ball 0 r)) :
    HasUniformDerivBounds (k + 1) f (ball 0 s) := by
  have h1 (i : ι) : ContDiff ℝ ∞ (fderiv ℝ (f i)) := (hf i).fderiv_right (by simp)
  refine hasUniformDerivBounds_of_fderiv hf (by linarith) h ?_
  induction k generalizing F with
  | zero =>
    obtain ⟨M, -, hM⟩ := h.exists_norm_le
    obtain ⟨N, -, hN⟩ := h'.exists_norm_le
    refine ⟨fun i => ((h1 i).of_le (by simp)).contDiffOn, fun j hj => ?_⟩
    obtain rfl : j = 0 := by simpa using hj
    refine ⟨Module.finrank ℝ E * M / 2 + N * 2 / 2, fun i x hx => ?_⟩
    have h2 : closedBall x 2 ⊆ ball 0 r := closedBall_subset_ball' (by linarith [mem_ball.1 hx])
    exact norm_iteratedFDerivWithin_zero.trans_le (LaplacianDecay.norm_fderiv_le_of_contDiffOn
      two_pos isOpen_univ (subset_univ _) (contDiff_infty.1 (hf i) 2).contDiffOn
        (fun w hw => hM i w (h2 hw)) fun w hw => hN i w (h2 hw))
  | succ k ih =>
    have h2 := (h.fderivWithin (m := k) isOpen_ball.uniqueDiffOn (by simp)).congr
      fun i x hx => (fderivWithin_of_isOpen isOpen_ball hx).symm
    have h3 := (h'.fderivWithin (m := k) isOpen_ball.uniqueDiffOn (by simp)).congr
      fun i x hx => (LaplacianDecay.laplacian_fderiv (contDiff_infty.1 (hf i) 3) x).trans
        (fderivWithin_of_isOpen isOpen_ball hx).symm
    exact_mod_cast hasUniformDerivBounds_of_fderiv h1 (by linarith) h2
      (ih h1 h2 h3 fun i => (h1 i).fderiv_right (by simp))

/-- **Convergence of a monotone iteration** for a semilinear equation. -/
theorem exists_tendsto_of_laplacian_eq {Ψ : E × ℝ × ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) {w : ℕ → E → ℝ}
    (hw : ∀ n, ContDiff ℝ ∞ (w n)) (hmono : ∀ z, Monotone fun n => w n z)
    (hb : ∀ r, ∃ M, ∀ n, ∀ z ∈ ball (0 : E) r, |w n z| ≤ M)
    (h : ∀ r, ∀ᶠ n in atTop, ∀ z ∈ ball (0 : E) r, Δ (w (n + 1)) z = Ψ (z, w n z, w (n + 1) z)) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ (∀ z, Tendsto (fun n => w n z) atTop (𝓝 (g z))) ∧
      ∀ z, Δ g z = Ψ (z, g z, g z) := by
  have h1 (k : ℕ) (r : ℝ) : ∃ N, HasUniformDerivBounds k (fun i => w (N + i)) (ball 0 r) := by
    induction k generalizing r with
    | zero =>
      obtain ⟨M, hM⟩ := hb r
      refine ⟨0, fun i => ((hw _).of_le (by simp)).contDiffOn, fun j hj => ⟨M, fun i z hz => ?_⟩⟩
      obtain rfl : j = 0 := by simpa using hj
      exact norm_iteratedFDerivWithin_zero.trans_le (hM _ z hz)
    | succ k ih =>
      obtain ⟨N₁, hN₁⟩ := ih (r + 2)
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (h (r + 2))
      obtain ⟨M, hM⟩ := hb (r + 2)
      let N := max N₁ N₂
      have h2 (m : ℕ) (hm : N₁ ≤ m) :
          HasUniformDerivBounds k (fun i => w (m + i)) (ball 0 (r + 2)) := by
        refine (hN₁.comp_index fun i => m - N₁ + i).congr fun i z _ => ?_
        simp only [← add_assoc, Nat.add_sub_cancel' hm]
      refine ⟨N + 1, mod_cast hasUniformDerivBounds_succ (fun i => hw _) le_rfl
        (h2 (N + 1) (by lia)) ?_⟩
      have hs : UniqueDiffOn ℝ (ball (0 : E) (r + 2)) := isOpen_ball.uniqueDiffOn
      have h3 : HasUniformDerivBounds k (fun _ : ℕ => Ψ) (ball 0 (max (r + 2) (M + 1))) :=
        .of_contDiffOn_isCompact (hΨ.of_le (mod_cast le_top)).contDiffOn uniqueDiffOn_univ
          (isCompact_closedBall 0 _) (subset_univ _) ball_subset_closedBall isOpen_ball.uniqueDiffOn
      refine (h3.comp ((HasUniformDerivBounds.of_clm (.id ℝ E) isBounded_ball hs).prodMk
        ((h2 N (by lia)).prodMk (h2 (N + 1) (by lia)) hs) hs) isOpen_ball.uniqueDiffOn hs
        fun i z hz => ?_).congr fun i z hz => ?_
      · have h4 (n : ℕ) : ‖w n z‖ < M + 1 := (hM n z hz).trans_lt (lt_add_one M)
        rw [mem_ball_zero_iff, Prod.norm_def, Prod.norm_def]
        exact max_lt (lt_max_of_lt_left (mem_ball_zero_iff.1 hz))
          (lt_max_of_lt_right (max_lt (h4 _) (h4 _)))
      · simp only [Nat.add_right_comm N 1]
        exact hN₂ (N + i) (by lia) z hz
  obtain ⟨φ, g, hφ, hg, hg0, hgk⟩ := exists_subseq_contDiffOn_tendsto convex_univ uniqueDiffOn_univ
    (f := w) fun x _ => ⟨1, one_pos, Eventually.of_forall fun n => (hw n).contDiffOn, fun k => by
      obtain ⟨N, hN⟩ := h1 k (‖x‖ + 1)
      obtain ⟨C, hC⟩ := hN.2 k le_rfl
      refine ⟨C, (eventually_ge_atTop N).mono fun n hn y hy => ?_⟩
      have h2 : y ∈ ball (0 : E) (‖x‖ + 1) :=
        ball_subset_ball' (by rw [dist_zero_right, add_comm]) hy.2
      have h3 : ‖iteratedFDerivWithin ℝ k (w (N + (n - N))) (ball 0 (‖x‖ + 1)) y‖ ≤ C :=
        hC (n - N) y h2
      rwa [iteratedFDerivWithin_of_isOpen k isOpen_ball h2, Nat.add_sub_cancel' hn,
        ← iteratedFDerivWithin_univ] at h3⟩
  have h2 (z : E) : Tendsto (fun n => w n z) atTop (𝓝 (g z)) := by
    obtain ⟨M, hM⟩ := hb (‖z‖ + 1)
    have h3 := tendsto_atTop_ciSup (hmono z) ⟨M, forall_mem_range.2 fun n =>
      (le_abs_self _).trans (hM n z (mem_ball_zero_iff.2 (lt_add_one _)))⟩
    rwa [tendsto_nhds_unique (h3.comp hφ.tendsto_atTop) (hg0.tendsto_at (mem_univ z))] at h3
  refine ⟨g, contDiffOn_univ.1 hg, h2, fun z => ?_⟩
  have h3 (m : Fin 2 → E) : Tendsto (fun n => iteratedFDeriv ℝ 2 (w (φ n)) z m) atTop
      (𝓝 (iteratedFDeriv ℝ 2 g z m)) := by
    have h4 := (hgk 2).tendsto_at (mem_univ z)
    simp only [iteratedFDerivWithin_univ] at h4
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ m).continuous.tendsto _).comp h4
  have h4 : Tendsto (fun n => Δ (w (φ n)) z) atTop (𝓝 (Δ g z)) := by
    simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    exact tendsto_finsetSum _ fun i _ => h3 _
  have h5 : Tendsto (fun n => φ n - 1) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp hφ.tendsto_atTop
  refine tendsto_nhds_unique h4 (((hΨ.continuous.tendsto (z, g z, g z)).comp
    (tendsto_const_nhds.prodMk_nhds (((h2 z).comp h5).prodMk_nhds
      ((h2 z).comp hφ.tendsto_atTop)))).congr' ?_)
  filter_upwards [h5.eventually (h (‖z‖ + 1)), hφ.tendsto_atTop.eventually_ge_atTop 1] with n hn h6
  rw [Nat.sub_add_cancel h6] at hn
  exact (hn z (mem_ball_zero_iff.2 (lt_add_one _))).symm

end SeibergWitten.PlaneVortex
