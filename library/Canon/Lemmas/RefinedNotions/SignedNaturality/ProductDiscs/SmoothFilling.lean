/-
Smooth maps of the plane that extend a map of a ring and have a given value at the origin.
-/
import Canon.Lemmas.FloerAnalysis.CLS.SphereClass
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SmoothHomotopy
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth fillings

Read the plane as the open unit disc.  A smooth map of a ring to a manifold whose restriction to a
circle is homotopic to a point extends, after a change inside a square, to a smooth map of the whole
plane with this point as its value at the origin.

## Main results

* `RefinedNotions.SignedNaturality.exists_smoothFilling`: the extension.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The absolute value of a point of the plane, read in the open unit disc. -/
theorem norm_univUnitBall (z : ℂ) :
    ‖OpenPartialHomeomorph.univUnitBall z‖ = ‖z‖ / √(1 + ‖z‖ ^ 2) := by
  rw [OpenPartialHomeomorph.univUnitBall_apply, norm_smul, norm_inv,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_mul_eq_div]

/-- **Smooth fillings.**  A map that is smooth on a ring and, on a circle of it, homotopic to a
point is, far out in the plane read as the open unit disc, a smooth map of the whole plane with this
point as its value at the origin. -/
theorem exists_smoothFilling {g : ℂ → X} {r ρ : ℝ} (hr : r < ρ) (hρ : 0 < ρ) (hρ' : ρ ≤ 9 / 10)
    (hg : ∀ w, r < ‖w‖ → ‖w‖ < 1 → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ g w) {x : X}
    (F : C(unitInterval × Circle, X)) (hF : ∀ ζ : Circle, F (0, ζ) = g (ρ * ζ))
    (hF' : ∀ ζ, F (1, ζ) = x) :
    ∃ H : ℝ × ℝ → X, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ H ∧
      (∀ p : ℝ × ℝ, 5 ≤ ‖p‖ →
        H p = g (OpenPartialHomeomorph.univUnitBall (Complex.equivRealProdCLM.symm p))) ∧
      H 0 = x := by
  -- the disc bounded by the circle
  obtain ⟨f, hf, hf'⟩ := exists_continuousOn_annulus
    (F.comp ⟨fun a : unitInterval × Circle => (unitInterval.symm a.1, a.2), by fun_prop⟩)
    (c := .const _ x) (fun ζ => by simpa using hF' ζ) (g := fun _ => x) continuousOn_const
    fun _ => rfl
  have hfd : ∀ w : ℂ, ‖w‖ = ρ → diskExtension f (w / ρ) = g w := fun w hw => by
    have h1 : ‖w / (ρ : ℂ)‖ = 1 := by
      rw [norm_div, hw, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_self hρ.ne']
    have h2 : (ρ : ℂ) * direction (w / ρ) = w := by
      have h3 : w / (ρ : ℂ) ≠ 0 := norm_ne_zero_iff.1 (h1 ▸ one_ne_zero)
      simp [direction, h3, hw, abs_of_pos hρ, hρ.ne', mul_div_cancel₀]
    have h3 : projIcc (0 : ℝ) 1 zero_le_one (2 * ‖w / (ρ : ℂ)‖ - 1) = 1 := by
      rw [h1]
      norm_num
    rw [diskExtension, dif_pos (mem_closedBall_zero_iff.2 h1.le), hf' _ (by rw [h1]; norm_num)]
    refine (congrArg (fun t => F (unitInterval.symm t, direction (w / ρ))) h3).trans ?_
    rw [unitInterval.symm_one, hF, h2]
  have hf0 : ∀ w : ℂ, ‖w‖ ≤ ρ / 2 → diskExtension f (w / ρ) = x := fun w hw => by
    have h1 : ‖w / (ρ : ℂ)‖ ≤ 1 / 2 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_le_iff₀ hρ]
      linarith
    rw [diskExtension, dif_pos (mem_closedBall_zero_iff.2 (h1.trans (by norm_num)))]
    exact hf _ h1
  -- the continuous map
  set D : ℝ × ℝ → ℂ := fun p => OpenPartialHomeomorph.univUnitBall (Complex.equivRealProdCLM.symm p)
    with hD
  have hDs : ContDiff ℝ ∞ D :=
    OpenPartialHomeomorph.contDiff_univUnitBall.comp Complex.equivRealProdCLM.symm.contDiff
  have hDn : Continuous fun p => ‖D p‖ := hDs.continuous.norm
  have hD1 : ∀ p, ‖D p‖ < 1 := fun p => mem_ball_zero_iff.1
    (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ _))
  have hD5 : ∀ p : ℝ × ℝ, 5 ≤ ‖p‖ → ρ < ‖D p‖ := fun p hp => by
    set z := Complex.equivRealProdCLM.symm p
    have hz : 5 ≤ ‖z‖ := hp.trans (max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z))
    have h1 : √(1 + ‖z‖ ^ 2) < 10 / 9 * ‖z‖ := (Real.sqrt_lt' (by positivity)).2 (by nlinarith)
    rw [hD, norm_univUnitBall, lt_div_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg (1 + ‖z‖ ^ 2)]
  have hgD : ∀ p, r < ‖D p‖ → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (fun p => g (D p)) p :=
    fun p hp => (hg _ hp (hD1 p)).comp p (contMDiff_iff_contDiff.2 hDs p)
  set H₀ : ℝ × ℝ → X := fun p => if ‖D p‖ ≤ ρ then diskExtension f (D p / ρ) else g (D p)
  have hH₀ : Continuous H₀ := by
    refine continuous_if (fun p hp => hfd _ (frontier_le_subset_eq hDn continuous_const hp)) ?_ ?_
    · rw [(isClosed_le hDn continuous_const).closure_eq]
      refine (MultiplicityUnique.continuousOn_diskExtension f).comp
        (hDs.continuous.div_const _).continuousOn fun p hp => mem_closedBall_zero_iff.2 ?_
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le]
      exact (div_le_one hρ).2 hp
    · refine fun p hp => (hgD p (hr.trans_le ?_)).continuousAt.continuousWithinAt
      simp only [not_le] at hp
      exact closure_lt_subset_le continuous_const hDn hp
  have hout : ∀ p, ρ < ‖D p‖ → ∀ᶠ q in 𝓝 p, H₀ q = g (D q) := fun p hp => by
    filter_upwards [continuousAt_const.eventually_lt hDn.continuousAt hp] with q hq
    exact if_neg (not_le.2 hq)
  have hin : ∀ p, ‖D p‖ < ρ / 2 → ∀ᶠ q in 𝓝 p, H₀ q = x := fun p hp => by
    filter_upwards [hDn.continuousAt.eventually_lt continuousAt_const hp] with q hq
    exact (if_pos (hq.le.trans (by linarith))).trans (hf0 _ hq.le)
  have hD0 : ‖D 0‖ < ρ / 2 := by simp [hD, hρ]
  -- smoothed
  set A : Set (ℝ × ℝ) := {p | 5 ≤ ‖p‖} ∪ {0}
  have hA : IsSmoothNear (Fin d → ℂ) univ A H₀ := fun p hp => by
    rw [nhdsWithin_univ]
    rcases hp.1 with hp | rfl
    · filter_upwards [(continuousAt_const.eventually_lt hDn.continuousAt (hD5 p hp))] with q hq
      exact ((hgD q (hr.trans hq)).congr_of_eventuallyEq (hout q hq)).contMDiffWithinAt
    · filter_upwards [hDn.continuousAt.eventually_lt continuousAt_const hD0] with q hq
      exact (contMDiffAt_const.congr_of_eventuallyEq (hin q hq)).contMDiffWithinAt
  obtain ⟨G, hG, hG1⟩ := exists_smoothingHomotopy (V := Fin d → ℂ) (ι := Empty)
    (S := fun i => i.elim) (T := fun i => i.elim) isClosed_univ (fun i => i.elim)
    ((isClosed_le continuous_const continuous_norm).union isClosed_singleton)
    (fun z => ⟨chartAt (Fin d → ℂ) z, IsManifold.chart_mem_maximalAtlas z, mem_chart_source _ z,
      fun i => i.elim⟩)
    hH₀.continuousOn (fun i => i.elim) hA (isCompact_closedBall 0 5) fun p _ => by
      by_cases h : 5 ≤ ‖p‖
      · exact Or.inl (Or.inl h)
      · exact Or.inr (mem_closedBall_zero_iff.2 (not_le.1 h).le)
  exact ⟨G 1, contMDiffOn_univ.1 hG1, fun p hp =>
    (hG.fixed 1 ⟨zero_le_one, le_rfl⟩ ⟨Or.inl hp, mem_univ _⟩).trans
      (hout p (hD5 p hp)).self_of_nhds,
    (hG.fixed 1 ⟨zero_le_one, le_rfl⟩ ⟨Or.inr rfl, mem_univ _⟩).trans (hin 0 hD0).self_of_nhds⟩

end RefinedNotions.SignedNaturality
