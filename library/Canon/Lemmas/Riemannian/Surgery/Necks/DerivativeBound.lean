/-
The derivatives of the curvature on the middle sphere of a neck.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.Slice
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.Scaling
import Canon.Lemmas.Riemannian.Surgery.Necks.ScalarCurvature
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.CapDerivBounds

/-!
# Derivatives of the curvature on necks

Forms close to the cylinder in the norms of necks converge to it with all derivatives near the
middle sphere, so at the centres of necks of small quality the first derivatives of the curvature
are bounded at the scale of the neck by constants that do not depend on the quality.

* `Riemannian.Surgery.exists_forall_abs_sub_lt_near_cylinder`: quantities continuous in the
  metric are near their values on the cylinder.
* `Riemannian.Surgery.exists_derivSq_le_near_cylinder`: the bound in coordinates.
* `Riemannian.Surgery.exists_derivSq_le_neck`: the bound on necks.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter Metric

noncomputable section

set_option maxSynthPendingDepth 4

namespace Riemannian.Surgery

open Coord (Space)

/-- A quantity that converges along forms converging to the cylinder is, near the middle sphere,
uniformly close to its value on the cylinder for forms close enough to it in the norms of necks. -/
theorem exists_forall_abs_sub_lt_near_cylinder
    {q : (Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) → Space 3 → ℝ}
    (hq : ∀ (G : ℕ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) (y : Space 3), y ∈ shell 3 1 →
      (∀ᶠ i in atTop, IsMetricOn (G i) (shell 3 1)) → IsMetricOn cylinder (shell 3 1) →
      SmoothConvergence.TendstoNear atTop G cylinder y →
      SmoothConvergence.TendstoNear atTop (fun i => q (G i)) (q cylinder) y)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ G : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ,
      IsMetricOn G (shell 3 ε⁻¹) →
      (∀ j : ℕ, (j : ℝ) ≤ ε⁻¹ → ∀ x ∈ shell 3 ε⁻¹,
        ‖x‖ ^ (2 + j) * ‖iteratedFDeriv ℝ j (fun z => G z - cylinder z) x‖ ≤ ε) →
      ∀ u ∈ sphere (0 : Space 3) 1, |q G u - q cylinder u| < η := by
  by_contra! hne
  choose ε hε hεle G hG hclose u hu hbad using
    fun i : ℕ => hne (1 / (i + 1)) (by positivity)
  have hinv : ∀ i : ℕ, (i : ℝ) + 1 ≤ (ε i)⁻¹ := fun i => by
    rw [le_inv_comm₀ (by positivity) (hε i), ← one_div]
    exact hεle i
  have hU : IsOpen (shell 3 1) := isOpen_shell 3 1
  have hC : IsMetricOn (cylinder (E := Space 3)) (shell 3 1) :=
    ⟨hU, Neck.isMetricOn_cylinder.contDiffOn.mono fun z hz => ne_zero_of_mem_shell hz,
      Neck.isMetricOn_cylinder.symm,
      fun z hz => Neck.isMetricOn_cylinder.pos z (ne_zero_of_mem_shell hz)⟩
  have hsub : ∀ i, shell 3 1 ⊆ shell 3 (ε i)⁻¹ := fun i =>
    shell_mono (le_trans (le_add_of_nonneg_left (Nat.cast_nonneg i)) (hinv i))
  have hmet : ∀ᶠ i in atTop, IsMetricOn (G i) (shell 3 1) := Eventually.of_forall fun i =>
    ⟨hU, (hG i).contDiffOn.mono (hsub i), (hG i).symm, fun z hz => (hG i).pos z (hsub i hz)⟩
  have hnear : ∀ y ∈ shell 3 1, SmoothConvergence.TendstoNear atTop G cylinder y := by
    refine fun y hy => ⟨shell 3 1, hU, hy, hmet.mono fun i hi => hi.contDiffOn, hC.contDiffOn,
      fun _ j _ η hη => ?_⟩
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (j : ℝ)),
      tendsto_natCast_atTop_atTop.eventually
        (eventually_gt_atTop (Real.exp 1 ^ (2 + j) / η))] with i hij hiη z hz
    have h := hclose i j (by linarith [hinv i]) z (hsub i hz)
    have hz1 : 1 ≤ Real.exp 1 * ‖z‖ := by
      calc (1 : ℝ) = Real.exp 1 * Real.exp (-1) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ ≤ _ := mul_le_mul_of_nonneg_left hz.1.le (Real.exp_pos _).le
    refine lt_of_le_of_lt ((le_mul_of_one_le_left (norm_nonneg _)
      (one_le_pow₀ hz1 (n := 2 + j))).trans ?_)
      (show Real.exp 1 ^ (2 + j) * ε i < η from ?_)
    · rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    · rw [div_lt_iff₀ hη] at hiη
      have h1 : ((i : ℝ) + 1) * ε i ≤ 1 := by
        have := mul_le_mul_of_nonneg_right (hinv i) (hε i).le
        rwa [inv_mul_cancel₀ (hε i).ne'] at this
      have h2 : 0 < Real.exp 1 ^ (2 + j) := by positivity
      nlinarith [hε i, mul_lt_mul_of_pos_right hiη (hε i)]
  obtain ⟨i, hi⟩ := (eventually_forall_norm_sub_lt (isCompact_sphere (0 : Space 3) 1)
    (fun y hy =>
      have hy' : y ∈ shell 3 1 :=
        mem_shell_of_norm_eq_one one_pos (mem_sphere_zero_iff_norm.1 hy)
      hq G y hy' hmet hC (hnear y hy')) hη).exists
  exact (hbad i).not_gt (hi (u i) (hu i))

/-- Metrics close to the cylinder on a long shell have bounded derivatives of curvature on the unit
sphere. -/
theorem exists_derivSq_le_near_cylinder (m : ℕ) :
    ∃ ε₀ > 0, ∃ B : ℝ, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ G : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ,
      IsMetricOn G (shell 3 ε⁻¹) →
      (∀ j : ℕ, (j : ℝ) ≤ ε⁻¹ → ∀ x ∈ shell 3 ε⁻¹,
        ‖x‖ ^ (2 + j) * ‖iteratedFDeriv ℝ j (fun z => G z - cylinder z) x‖ ≤ ε) →
      ∀ u ∈ sphere (0 : Space 3) 1, ∀ k ≤ m, Coord.derivSq G k u ≤ B := by
  choose e he hclose using fun j : Fin (m + 1) =>
    exists_forall_abs_sub_lt_near_cylinder (q := fun G => Coord.derivSq G j)
      (fun G y hy hG hC h => Coord.tendstoNear_derivSq h hG hC hy j) one_pos
  choose D hD using fun j : Fin (m + 1) =>
    (isCompact_sphere (0 : Space 3) 1).exists_bound_of_continuousOn
      (f := Coord.derivSq (cylinder (E := Space 3)) j)
      ((Coord.contDiffOn_derivSq Neck.isMetricOn_cylinder _).continuousOn.mono
        fun y hy => ne_zero_of_mem_unit_sphere ⟨y, hy⟩)
  refine ⟨Finset.univ.inf' Finset.univ_nonempty e, (Finset.lt_inf'_iff _).2 fun j _ => he j,
    Finset.univ.sup' Finset.univ_nonempty D + 1, fun ε hε hle G hG hc u hu k hk => ?_⟩
  let j : Fin (m + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  have h1 := abs_lt.1 (hclose j ε hε (hle.trans (Finset.inf'_le _ (Finset.mem_univ j))) G hG hc u hu)
  have h2 : Coord.derivSq cylinder j u ≤ D j :=
    (Real.le_norm_self _).trans (hD j u hu)
  linarith [Finset.le_sup' D (Finset.mem_univ j)]

/-- On the middle sphere of a neck of small quality the derivatives of the curvature up to a given
order are bounded at the scale of the neck. -/
theorem exists_derivSq_le_neck (m : ℕ) :
    ∃ ε₀ > 0, ∃ B : ℝ, ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M]
      [IsManifold (𝓡 3) ∞ M]
      (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
      {ε Q : ℝ} {φ : Space 3 → M}, IsNeck g ε Q φ → ε ≤ ε₀ →
      ∀ u : Space 3, ‖u‖ = 1 → ∀ k ≤ m, Global.derivSq g k (φ u) ≤ B * Q ^ (2 + k) := by
  obtain ⟨ε₁, hε₁, B, hB⟩ := exists_derivSq_le_near_cylinder m
  refine ⟨min ε₁ 1, lt_min hε₁ one_pos, B, fun {M} _ _ _ g {ε Q φ} hφ hε u hu k hk => ?_⟩
  have hε2 : ε < 2 := by linarith [hε.trans (min_le_right _ _)]
  have hus := mem_shell_of_norm_eq_one (inv_pos.2 hφ.quality_pos) hu
  have hQ := hφ.scale_pos
  have hinj : ∀ y ∈ shell 3 ε⁻¹, Function.Injective (mfderiv (𝓡 3) (𝓡 3) φ y) := fun y hy =>
    hφ.injective_mfderiv hε2 hy
  have hP := isMetricOn_pullback_of_injective_mfderiv g (isOpen_shell 3 _) hφ.contMDiffOn hinj
  have h1 := hB ε hφ.quality_pos (hε.trans (min_le_left _ _)) _ (hφ.isMetricOn hε2) hφ.close u
    (mem_sphere_zero_iff_norm.2 hu) k hk
  rw [Coord.derivSq_smul hQ hP hus,
    derivSq_pullback_of_contMDiffOn g (isOpen_shell 3 _) hφ.contMDiffOn hinj hus k,
    inv_mul_le_iff₀ (pow_pos hQ _)] at h1
  linarith

end Riemannian.Surgery

end
