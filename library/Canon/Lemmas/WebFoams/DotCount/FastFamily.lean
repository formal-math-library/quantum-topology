/-
A sequence of smooth functions that tends to zero fast lies on one smooth family.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Smooth families through a sequence

Let smooth functions tend to zero uniformly with all derivatives.  Then a subsequence lies on a
smooth family with one real parameter: the function number `k` stands at the time `2 ^ (-k)`, and
the family is zero at the time `0`.  So a function which is smooth along smooth families is
continuous.

## Main results

* `WebFoams.exists_bumps`: functions of the time with disjoint supports around the times `2 ^ (-k)`.
* `WebFoams.eventually_norm_iteratedFDeriv_smul_le`,
  `WebFoams.eventually_norm_iteratedFDeriv_cut_le`: functions that tend to zero with all
  derivatives, times a fixed function.
* `WebFoams.exists_contDiff_tsum`: the family.
-/

open scoped ContDiff Topology
open Filter Set

namespace WebFoams

/-- **Functions of the time with disjoint supports** around the times `2 ^ (-k)`. -/
theorem exists_bumps : ∃ (β : ℕ → ℝ → ℝ) (κ : ℝ → ℕ), (∀ k, ContDiff ℝ ∞ (β k)) ∧
    (∀ k, HasCompactSupport (β k)) ∧ (∀ t k, k ≠ κ t → β k t = 0) ∧
      (∀ k, β k (2⁻¹ ^ k) = 1) ∧ ∀ k, β k 0 = 0 := by
  let f : ContDiffBump (0 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let β (k : ℕ) (t : ℝ) : ℝ := f (2 ^ k * t - 1)
  have hne {k : ℕ} {t : ℝ} (h : β k t ≠ 0) : |2 ^ k * t - 1| < 1 / 4 := by
    by_contra! h'
    exact h (f.zero_of_le_dist (by rwa [dist_zero_right]))
  have hlt {k l : ℕ} {t : ℝ} (hk : β k t ≠ 0) (hl : β l t ≠ 0) : ¬ k < l := fun h => by
    have h1 := abs_lt.1 (hne hk)
    have h2 := abs_lt.1 (hne hl)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    have h3 : (2 : ℝ) ^ (k + d + 1) * t = 2 ^ d * 2 * (2 ^ k * t) := by ring
    have h4 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ one_le_two
    nlinarith
  classical
  refine ⟨β, fun t => if h : ∃ k, β k t ≠ 0 then h.choose else 0, fun k =>
    f.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const), fun k => ?_,
    fun t k hk => ?_, fun k => ?_, fun k => ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 2))
      fun t ht => ?_
    have h1 := abs_lt.1 (hne ht)
    have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
    constructor <;> nlinarith
  · by_contra h
    have h' : ∃ k, β k t ≠ 0 := ⟨k, h⟩
    replace hk : k ≠ h'.choose := by simpa only [dif_pos h'] using hk
    exact hk (le_antisymm (not_lt.1 (hlt h'.choose_spec h)) (not_lt.1 (hlt h h'.choose_spec)))
  · have h1 : (2 : ℝ) ^ k * 2⁻¹ ^ k - 1 = 0 := by
      rw [← mul_pow]
      norm_num
    exact (congrArg f h1).trans (f.one_of_mem_closedBall (by simp [f]))
  · exact f.zero_of_le_dist (by norm_num [Real.dist_eq, f])

variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {β : ℕ → ℝ → ℝ}

/-- **Products with a fixed function.**  The functions `f k` tend to zero on a set with all
derivatives.  Then so do their products with a function whose derivatives are bounded there. -/
theorem eventually_norm_iteratedFDeriv_smul_le {O K : Set F} (hO : IsOpen O) (hK : K ⊆ O)
    {g : F → ℝ} {f : ℕ → F → V} (hg : ContDiffOn ℝ ∞ g O) (hf : ∀ k, ContDiffOn ℝ ∞ (f k) O)
    (hC : ∀ i, ∃ C, ∀ x ∈ K, ‖iteratedFDeriv ℝ i g x‖ ≤ C)
    (h0 : ∀ m, ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ K, ‖iteratedFDeriv ℝ m (f k) x‖ ≤ ε) (m : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x ∈ K, ‖iteratedFDeriv ℝ m (fun x => g x • f k x) x‖ ≤ ε := by
  choose C hC using hC
  let D := ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * |C i|
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => by positivity
  have hδ : 0 < ε / (D + 1) := by positivity
  filter_upwards [(Finset.range (m + 1)).eventually_all.2 fun i _ => h0 (m - i) _ hδ] with k hk x hx
  have h1 := norm_iteratedFDerivWithin_smul_le hg (hf k) hO.uniqueDiffOn (hK hx) (n := m)
    (mod_cast le_top)
  simp only [iteratedFDerivWithin_of_isOpen _ hO (hK hx)] at h1
  calc _ ≤ _ := h1
    _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * |C i| * (ε / (D + 1)) :=
        Finset.sum_le_sum fun i hi => by
          gcongr
          exacts [(hC i x hx).trans (le_abs_self _), hk i hi x hx]
    _ = D * (ε / (D + 1)) := by rw [← Finset.sum_mul]
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

/-- The product of a function with support in an open set and a function which is smooth there. -/
theorem contDiff_smul_of_tsupport_subset {θ : F → ℝ} {O : Set F} (hθ : ContDiff ℝ ∞ θ)
    (hO : IsOpen O) (h : tsupport θ ⊆ O) {g : F → V} (hg : ContDiffOn ℝ ∞ g O) :
    ContDiff ℝ ∞ fun y => θ y • g y := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y ∈ tsupport θ
  · exact hθ.contDiffAt.smul (hg.contDiffAt (hO.mem_nhds (h hy)))
  · refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
    rw [hz, Pi.zero_apply, zero_smul]

/-- **Cut-off functions.**  The functions `f k` tend to zero with all derivatives on the compact
support of a function.  Then their products with it tend to zero everywhere. -/
theorem eventually_norm_iteratedFDeriv_cut_le {θ : F → ℝ} {O : Set F} (hθ : ContDiff ℝ ∞ θ)
    (hθ' : HasCompactSupport θ) (hO : IsOpen O) (h : tsupport θ ⊆ O) {f : ℕ → F → V}
    (hf : ∀ k, ContDiffOn ℝ ∞ (f k) O)
    (h0 : ∀ m, ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ tsupport θ, ‖iteratedFDeriv ℝ m (f k) x‖ ≤ ε) (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x, ‖iteratedFDeriv ℝ m (fun x => θ x • f k x) x‖ ≤ ε := by
  filter_upwards [eventually_norm_iteratedFDeriv_smul_le hO h hθ.contDiffOn hf (fun i => by
    obtain ⟨C, hC⟩ := (hθ.continuous_iteratedFDeriv (m := i)
      (mod_cast le_top)).bounded_above_of_compact_support (hθ'.iteratedFDeriv i)
    exact ⟨C, fun x _ => hC x⟩) h0 m hε] with k hk x
  by_cases hx : x ∈ tsupport θ
  · exact hk x hx
  · have h1 : iteratedFDeriv ℝ m (fun x => θ x • f k x) x = 0 := by
      by_contra h2
      exact hx (tsupport_smul_subset_left θ (f k) (support_iteratedFDeriv_subset m h2))
    rw [h1, norm_zero]
    exact hε.le

/-- Derivatives of composites with projections. -/
private theorem norm_iteratedFDeriv_comp_clm_le {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] {f : F → V} (hf : ContDiff ℝ ∞ f) {L : F' →L[ℝ] F} (hL : ‖L‖ ≤ 1) (x : F')
    (i : ℕ) : ‖iteratedFDeriv ℝ i (fun x => f (L x)) x‖ ≤ ‖iteratedFDeriv ℝ i f (L x)‖ := by
  refine (congrArg norm (L.iteratedFDeriv_comp_right hf x (mod_cast le_top))).trans_le ?_
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)

/-- The products of a function of the time with smooth functions that tend to zero with all
derivatives. -/
private theorem eventually_norm_le {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hb' : HasCompactSupport b)
    {G : ℕ → F → V} (hG : ∀ k, ContDiff ℝ ∞ (G k))
    (h0 : ∀ m, ∀ ε > 0, ∀ᶠ k in atTop, ∀ x, ‖iteratedFDeriv ℝ m (G k) x‖ ≤ ε) (m : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ p, ‖iteratedFDeriv ℝ m (fun p : ℝ × F => b p.1 • G k p.2) p‖ ≤ ε := by
  refine (eventually_norm_iteratedFDeriv_smul_le isOpen_univ (subset_univ univ)
    (hb.comp contDiff_fst).contDiffOn (fun k => ((hG k).comp contDiff_snd).contDiffOn)
    (fun i => ?_) (fun m ε hε => (h0 m ε hε).mono fun k hk p _ =>
      (norm_iteratedFDeriv_comp_clm_le (hG k) (ContinuousLinearMap.norm_snd_le ℝ ℝ F) p _).trans
        (hk p.2)) m hε).mono fun k hk p => hk p (mem_univ p)
  obtain ⟨C, hC⟩ := (hb.continuous_iteratedFDeriv (m := i)
    (mod_cast le_top)).bounded_above_of_compact_support (hb'.iteratedFDeriv i)
  exact ⟨C, fun p _ => (norm_iteratedFDeriv_comp_clm_le hb (ContinuousLinearMap.norm_fst_le ℝ ℝ F)
    p i).trans (hC p.1)⟩

/-- **Smooth families through sequences.**  Finitely many sequences of functions tend to zero with
all derivatives, and the functions `β k` of the time have compact supports.  Then there are
subsequences with the same indices of which the sums with these functions as coefficients are
smooth. -/
theorem exists_contDiff_tsum (hβ : ∀ k, ContDiff ℝ ∞ (β k)) (hβ' : ∀ k, HasCompactSupport (β k))
    {ι : Type*} [Finite ι] {G : ι → ℕ → F → V} (hG : ∀ j k, ContDiff ℝ ∞ (G j k))
    (h0 : ∀ j m, ∀ ε > 0, ∀ᶠ k in atTop, ∀ x, ‖iteratedFDeriv ℝ m (G j k) x‖ ≤ ε)
    [CompleteSpace V] :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ j, ContDiff ℝ ∞ fun p : ℝ × F => ∑' k, β k p.1 • G j (φ k) p.2 := by
  obtain ⟨φ, hφ, h⟩ := extraction_forall_of_eventually fun k => eventually_all.2 fun j =>
    (Finset.range (k + 1)).eventually_all.2 fun m _ =>
      eventually_norm_le (hβ k) (hβ' k) (hG j) (h0 j) m (ε := (1 / 2) ^ k) (by positivity)
  refine ⟨φ, hφ, fun j => contDiff_tsum_of_eventually (v := fun _ k => (1 / 2) ^ k)
    (fun k => ((hβ k).comp contDiff_fst).smul ((hG j _).comp contDiff_snd))
    (fun _ _ => summable_geometric_two) fun m _ => ?_⟩
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop m] with k hk
  exact h k j m (Finset.mem_range.2 (Nat.lt_succ_of_le hk))

end WebFoams
