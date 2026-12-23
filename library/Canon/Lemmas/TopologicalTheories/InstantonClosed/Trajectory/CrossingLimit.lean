/-
Coefficients in a Hilbert basis: maps given by them, limits of paths, and a bound of Grönwall.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.CrossingScale

/-!
# Coefficients across a time

A map into a Hilbert space is given by coefficient functionals with a bound of their sums of
squares; a bounded path all whose coefficients have limits converges weakly.

## Main results

* `FarTopology.InstantonClosed.exists_clm_of_sum_sq_le`: the map of coefficient functionals.
* `FarTopology.InstantonClosed.exists_tendsto_inner_of_coeff`: weak limits.
* `FarTopology.InstantonClosed.intervalIntegral_le_of_le_add_right`: the bound of Grönwall towards
  the earlier times.
* `FarTopology.InstantonClosed.countable_of_finite_windows`: countably many eigenvalues.
-/

open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **The map with given coefficient functionals**, bounded in square sum. -/
theorem exists_clm_of_sum_sq_le {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (b : HilbertBasis ι ℝ H) (L : ι → S →ₗ[ℝ] ℝ) {C : ℝ}
    (hL : ∀ (F : Finset ι) z, ∑ k ∈ F, L k z ^ 2 ≤ (C * ‖z‖) ^ 2) :
    ∃ K : S →L[ℝ] H, ∀ k z, ⟪b k, K z⟫ = L k z := by
  have hmem : ∀ z, Memℓp (fun k => L k z) 2 := fun z =>
    memℓp_gen' (C := (C * ‖z‖) ^ 2) fun F => by
      simpa [Real.norm_eq_abs, sq_abs] using hL F z
  set y : S → H := fun z => b.repr.symm ⟨fun k => L k z, hmem z⟩
  have hy : ∀ z k, ⟪b k, y z⟫ = L k z := fun z k => by
    rw [← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  have hext : ∀ {x x' : H}, (∀ k, ⟪b k, x⟫ = ⟪b k, x'⟫) → x = x' := fun h =>
    b.repr.injective (lp.ext (funext fun k => by rw [b.repr_apply_apply, b.repr_apply_apply, h]))
  let Y : S →ₗ[ℝ] H :=
    { toFun := y
      map_add' := fun z w => hext fun k => by simp [inner_add_right, hy]
      map_smul' := fun c z => hext fun k => by simp [real_inner_smul_right, hy] }
  refine ⟨Y.mkContinuous |C| fun z => ?_, fun k z => hy z k⟩
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (IsCrossingSolution.norm_sq_le_of_sum (b := b) _
    fun F => ?_)
  simp only [Y, LinearMap.coe_mk, AddHom.coe_mk, hy, mul_pow, sq_abs]
  rw [← mul_pow]
  exact hL F z

/-- **Weak limits**: a bounded path all whose coefficients converge converges weakly. -/
theorem exists_tendsto_inner_of_coeff {α : Type*} {l : Filter α} [l.NeBot]
    (b : HilbertBasis ι ℝ H) {u : α → H} {R : ℝ} (hu : ∀ᶠ x in l, ‖u x‖ ≤ R)
    (hc : ∀ k, ∃ c, Tendsto (fun x => ⟪b k, u x⟫) l (𝓝 c)) (h : H) :
    ∃ c, Tendsto (fun x => ⟪h, u x⟫) l (𝓝 c) := by
  refine CompleteSpace.complete (f := map (fun x => ⟪h, u x⟫) l) (Metric.cauchy_iff.2
    ⟨inferInstance, fun ε hε => ?_⟩)
  choose c hc using hc
  obtain ⟨F, hF⟩ := ((b.hasSum_repr h).eventually (Metric.ball_mem_nhds h
    (show 0 < ε / (4 * (|R| + 1)) by positivity))).exists
  set h' := ∑ k ∈ F, b.repr h k • b k
  have hlim : Tendsto (fun x => ⟪h', u x⟫) l (𝓝 (∑ k ∈ F, b.repr h k * c k)) := by
    simp only [h', sum_inner, real_inner_smul_left]
    exact tendsto_finsetSum F fun k _ => (hc k).const_mul _
  refine ⟨(fun x => ⟪h, u x⟫) '' {x | ‖u x‖ ≤ R ∧
      |⟪h', u x⟫ - ∑ k ∈ F, b.repr h k * c k| < ε / 4},
    image_mem_map (hu.and (Metric.tendsto_nhds.1 hlim (ε / 4) (by positivity))), ?_⟩
  have hnear : ∀ x, ‖u x‖ ≤ R → |⟪h, u x⟫ - ⟪h', u x⟫| ≤ ε / 4 := fun x hx => by
    rw [← inner_sub_left]
    have hd : ‖h - h'‖ < ε / (4 * (|R| + 1)) := by
      rw [norm_sub_rev]
      exact mem_ball_iff_norm.1 hF
    rw [lt_div_iff₀ (by positivity)] at hd
    refine (abs_real_inner_le_norm _ _).trans ?_
    nlinarith [norm_nonneg (h - h'), mul_le_mul_of_nonneg_left (hx.trans (le_abs_self R))
      (norm_nonneg (h - h'))]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
  rw [Real.dist_eq]
  have h1 := hnear x hx.1
  have h2 := hnear x' hx'.1
  rw [abs_lt]
  constructor <;>
    linarith [abs_le.1 h1, abs_le.1 h2, abs_lt.1 hx.2, abs_lt.1 hx'.2]

/-- **The bound of Grönwall** towards the earlier times. -/
theorem intervalIntegral_le_of_le_add_right {f p : ℝ → ℝ} {s t L : ℝ} (hst : s ≤ t) (hL : 0 ≤ L)
    (hf : ContinuousOn f (Icc s t)) (hp : IntervalIntegrable p volume s t)
    (hp0 : ∀ x ∈ Ioo s t, 0 ≤ p x)
    (h : ∀ x ∈ Ioo s t, f x ≤ p x + L * ∫ y in x..t, f y) :
    ∫ y in s..t, f y ≤ Real.exp (L * (t - s)) * ∫ y in s..t, p y := by
  have hI : ∀ x ∈ Icc (-t) (-s), -x ∈ Icc s t := fun x hx =>
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h' := intervalIntegral_le_of_le_add (f := fun x => f (-x)) (p := fun x => p (-x))
    (neg_le_neg hst) hL (hf.comp continuous_neg.continuousOn hI)
    ((IntervalIntegrable.iff_comp_neg (a := s) (b := t)).1 hp).symm
    (fun x hx => hp0 _ ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    (fun x hx => by
      simpa using h (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  simpa [← sub_eq_neg_add] using h'

/-- Eigenvalues with finitely many in each bounded set are countably many. -/
theorem countable_of_finite_windows {lam : ι → ℝ}
    (h : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|) : Countable ι := by
  choose F hF using fun n : ℕ => h n
  refine countable_univ_iff.1 ((countable_iUnion fun n => (F n).countable_toSet).mono fun k _ => ?_)
  obtain ⟨n, hn⟩ := exists_nat_gt |lam k|
  by_contra hk
  exact hn.not_ge (hF n k fun hk' => hk (mem_iUnion.2 ⟨n, hk'⟩))

end FarTopology.InstantonClosed
