/-
The evolution and the gradient of the scalar curvature of a pinched flow with bounded derivatives.
-/
import Canon.Lemmas.Riemannian.PositiveRicci.ChartInvariance
import Canon.Lemmas.Riemannian.PositiveRicci.Comparable
import Canon.Lemmas.Riemannian.PositiveRicci.DerivPointwise
import Canon.Lemmas.Riemannian.PositiveRicci.GlobalScalars
import Canon.Lemmas.Riemannian.PositiveRicci.ScalarContractions

/-!
# Bounds on the scalar curvature from the derivative bounds

With `|∇^k Rm|² ≤ C R^(k+2-d)` for `k = 1, 2` a pinched flow has
`Riemannian.Global.HasScalarBounds`: the input of the comparison of `R` at all points.

* `Riemannian.Coord.sq_fderiv_le`: `(df v)² ≤ |df|² g(v, v)`.
* `Riemannian.Global.IsPinchedFlow.exists_hasScalarBounds`.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Riemannian

namespace Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}

/-- A differential on a vector is bounded by its norm and the length of the vector. -/
theorem sq_fderiv_le (hg : IsMetricOn g U) (hy : y ∈ U) (f : Space n → ℝ) (v : Space n) :
    fderiv ℝ f y v ^ 2 ≤ gradInner g f f y * g y v v := by
  have h := sq_sum_le hg hy (m := 1) (fun a => pd (a 0) f) fun _ => v
  have e : ∑ I : Fin 1 → Fin n, (∏ s, v (I s)) * pd (I 0) f y = fderiv ℝ f y v := by
    rw [fderiv_apply_eq_sum]
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) _ _ fun a => by simp
  rwa [e, compSq, compInner_pd, Fin.prod_univ_one] at h

end Coord

namespace Global.IsPinchedFlow

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)} {T ρ d C : ℝ}

/-- A pinched flow with bounded first and second derivatives of the curvature has the bounds on
the evolution and the gradient of the scalar curvature. -/
theorem exists_hasScalarBounds (h : IsPinchedFlow g T ρ d C)
    (hD : ∀ k, 1 ≤ k → ∃ C', ∀ t ∈ Ico 0 T, ∀ x,
      derivSq (g t) k x ≤ C' * scal (g t) x ^ (k + 2 - d)) :
    ∃ C₁, HasScalarBounds g T d C₁ := by
  set c : ℝ := (3 : ℝ) ^ 6
  have hgrad : ∀ {G : Coord.Space 3 → Coord.Space 3 →L[ℝ] Coord.Space 3 →L[ℝ] ℝ}
      {U : Set (Coord.Space 3)} {y : Coord.Space 3}, IsMetricOn G U → y ∈ U →
      Coord.gradInner G (Coord.scal G) (Coord.scal G) y ≤ c * Coord.derivSq G 1 y :=
    fun hg hy => (Coord.gradInner_scal_le_derivSq_one hg hy).trans
      (mul_le_mul_of_nonneg_right (by norm_num [c]) (Coord.compSq_nonneg hg hy _))
  have hlap : ∀ {G : Coord.Space 3 → Coord.Space 3 →L[ℝ] Coord.Space 3 →L[ℝ] ℝ}
      {U : Set (Coord.Space 3)} {y : Coord.Space 3}, IsMetricOn G U → y ∈ U →
      Coord.lap G (Coord.scal G) y ^ 2 ≤ c * Coord.derivSq G 2 y :=
    fun hg hy => by simpa [c] using Coord.sq_lap_scal_le hg hy
  obtain ⟨B₁, hB₁⟩ := hD 1 le_rfl
  obtain ⟨B₂, hB₂⟩ := hD 2 one_le_two
  have hd := h.exponent_pos
  refine ⟨max (|c| * |B₁|) (√(|c| * |B₂|) + 2 * |C| * ρ ^ (-(d / 2))), ⟨fun t ht x => ?_, ?_⟩⟩
  · have ht' : t ∈ Ico 0 T := ⟨ht.1.le, ht.2⟩
    refine ⟨_, (h.flow.hasDerivWithinAt_scal ht' x).hasDerivAt (Ico_mem_nhds ht.1 ht.2), ?_⟩
    set R := scal (g t) x with hR
    have hR0 : 0 < R := h.scal_pos ht' x
    have hm : IsMetricOn (chartG (g t) x) (chartAt (EuclideanSpace ℝ (Fin 3)) x).target :=
      isMetricOn_chartG (g t) x
    have hlapeq : lap (g t) (scal (g t)) x =
        Coord.lap (chartG (g t) x) (Coord.scal (chartG (g t) x)) (chartPt x) := by
      refine Entropy.lap_congr ?_
      filter_upwards [(chartAt (EuclideanSpace ℝ (Fin 3)) x).open_target.mem_nhds
        (chartPt_mem x)] with z hz
      rw [Function.comp_apply, scal_eq _ (chart_mem_atlas _ x) ((chartAt _ x).map_target hz),
        (chartAt _ x).right_inv hz]
      rfl
    have h1 : |lap (g t) (scal (g t)) x| ≤ √(|c| * |B₂|) * R ^ (2 - d / 2) := by
      have hf0 : 0 ≤ derivSq (g t) 2 x := Coord.compSq_nonneg hm (chartPt_mem x)
        (Coord.covIter (chartG (g t) x) 2 (Coord.rmComp (chartG (g t) x)))
      have h2 : lap (g t) (scal (g t)) x ^ 2 ≤ |c| * |B₂| * R ^ (4 - d) := by
        rw [hlapeq]
        refine (hlap hm (chartPt_mem x)).trans ((mul_le_mul_of_nonneg_right (le_abs_self c)
          hf0).trans ?_)
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ((hB₂ t ht' x).trans ?_) (abs_nonneg c)
        rw [← hR, show ((2 : ℕ) : ℝ) + 2 - d = 4 - d by push_cast; ring]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hR0.le _)
      refine (Real.abs_le_sqrt h2).trans (le_of_eq ?_)
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (R ^ (4 - d)), ← Real.rpow_mul hR0.le,
        show (4 - d) * (1 / 2 : ℝ) = 2 - d / 2 by ring]
    have e : lap (g t) (scal (g t)) x + 2 * ricNormSq (g t) x - 2 / 3 * R ^ 2 =
        lap (g t) (scal (g t)) x + 2 * tfSq (g t) x := by
      have e0 := Coord.tfSq_eq_sub hm (chartPt_mem x)
      rw [ricNormSq, hR]
      simp only [scal, tfSq]
      norm_num at e0 ⊢
      linarith
    have h3 : |2 * tfSq (g t) x| ≤ 2 * |C| * ρ ^ (-(d / 2)) * R ^ (2 - d / 2) := by
      have h0 : 0 ≤ tfSq (g t) x :=
        Coord.compSq_nonneg hm (chartPt_mem x) (Coord.tfRic (chartG (g t) x))
      rw [abs_of_nonneg (by positivity), mul_assoc (2 : ℝ), mul_assoc (2 : ℝ)]
      refine mul_le_mul_of_nonneg_left ((h.tfSq_le t ht' x).trans ?_) zero_le_two
      rw [mul_assoc]
      refine mul_le_mul (le_abs_self _) ?_ (Real.rpow_nonneg hR0.le _) (abs_nonneg _)
      rw [← hR, show 2 - d = -(d / 2) + (2 - d / 2) by ring, Real.rpow_add hR0]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos h.rho_pos
        (h.rho_le_scal t ht' x) (by linarith)) (Real.rpow_nonneg hR0.le _)
    calc |lap (g t) (scal (g t)) x + 2 * ricNormSq (g t) x - 2 / 3 * R ^ 2|
        ≤ (√(|c| * |B₂|) + 2 * |C| * ρ ^ (-(d / 2))) * R ^ (2 - d / 2) := by
          rw [e, add_mul]
          exact (abs_add_le _ _).trans (add_le_add h1 h3)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hR0.le _)
  · intro t ht e he y hy v
    have hm : IsMetricOn (chartMetric (g t).inner e) e.target := isMetricOn_chartMetric (g t) he
    have hR0 := h.scal_pos ht (e.symm y)
    have hv : 0 ≤ chartMetric (g t).inner e y v v := by
      rcases eq_or_ne v 0 with rfl | hv
      exacts [by simp, (hm.pos y hy v hv).le]
    have heq : scal (g t) ∘ e.symm =ᶠ[𝓝 y] Coord.scal (chartMetric (g t).inner e) := by
      filter_upwards [e.open_target.mem_nhds hy] with z hz
      rw [Function.comp_apply, scal_eq (g t) he (e.map_target hz), e.right_inv hz]
    rw [heq.fderiv_eq]
    refine (Coord.sq_fderiv_le hm hy _ v).trans (mul_le_mul_of_nonneg_right ?_ hv)
    have hf0 : 0 ≤ Coord.derivSq (chartMetric (g t).inner e) 1 y := Coord.compSq_nonneg hm hy _
    refine (hgrad hm hy).trans ((mul_le_mul_of_nonneg_right (le_abs_self c) hf0).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hR0.le _))
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    have h5 := hB₁ t ht (e.symm y)
    rw [derivSq_eq (g t) he (e.map_target hy), e.right_inv hy,
      show ((1 : ℕ) : ℝ) + 2 - d = 3 - d by push_cast; ring] at h5
    exact h5.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hR0.le _))

end Global.IsPinchedFlow

end Riemannian
