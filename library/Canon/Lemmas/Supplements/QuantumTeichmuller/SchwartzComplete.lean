import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# The Schwartz space is complete

A sequence of Schwartz functions that is fast Cauchy in all seminorms converges: the series of its
differences converges with all derivatives.  So the Schwartz space is a Fréchet space, hence
barrelled, and pointwise limits of tempered distributions are tempered distributions.

## Main results

* `Supplements.completeSpace_schwartzMap`
* `Supplements.barrelledSpace_schwartzMap`
-/

open Filter Topology
open scoped SchwartzMap Uniformity

namespace Supplements

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A sequence of Schwartz functions whose `n`-th difference is at most `2⁻ⁿ` in the first `n`
seminorms converges. -/
theorem exists_tendsto_schwartzMap [CompleteSpace F] (u : ℕ → 𝓢(E, F))
    (hu : ∀ n k l, k ≤ n → l ≤ n → SchwartzMap.seminorm ℝ k l (u (n + 1) - u n) ≤ (1 / 2) ^ n) :
    ∃ f : 𝓢(E, F), Tendsto u atTop (𝓝 f) := by
  set g : ℕ → E → F := fun i x => u (i + 1) x - u i x with hg
  have hgs : ∀ (m : ℕ∞) i, ContDiff ℝ m (g i) := fun m i =>
    ((u (i + 1)).smooth m).sub ((u i).smooth m)
  have hd : ∀ n k l, k ≤ n → l ≤ n → ∀ i x,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ l (g (i + n)) x‖ ≤ (1 / 2) ^ n * (1 / 2) ^ i :=
    fun n k l hk hl i x => by
      have h := (SchwartzMap.le_seminorm ℝ k l (u (i + n + 1) - u (i + n)) x).trans
        (hu (i + n) k l (by omega) (by omega))
      rwa [pow_add, mul_comm ((1 / 2 : ℝ) ^ i)] at h
  have hsum : ∀ n : ℕ, HasSum (fun i : ℕ => (1 / 2 : ℝ) ^ n * (1 / 2) ^ i) ((1 / 2) ^ n * 2) :=
    fun n => hasSum_geometric_two.mul_left _
  -- the tails of the series of the differences, with their derivatives
  set R : ℕ → E → F := fun n x => ∑' i, g (i + n) x with hR
  have h0 : ∀ n l : ℕ, l ≤ n → ∀ (j i : ℕ) (y : E), (j : ℕ∞) ≤ l →
      ‖iteratedFDeriv ℝ j (g (i + n)) y‖ ≤ (1 / 2) ^ n * (1 / 2) ^ i := fun n l hl j i y hj => by
    simpa using hd n 0 j (Nat.zero_le _) ((Nat.cast_le.1 hj).trans hl) i y
  have hRs : ∀ n l : ℕ, l ≤ n → ContDiff ℝ l (R n) := fun n l hl =>
    contDiff_tsum (N := l) (fun i => hgs l (i + n)) (fun _ _ => (hsum n).summable) (h0 n l hl)
  have hRb : ∀ n k l, k ≤ n → l ≤ n → ∀ x,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ l (R n) x‖ ≤ (1 / 2) ^ n * 2 := fun n k l hk hl x => by
    have h : ‖∑' i, ‖x‖ ^ k • iteratedFDeriv ℝ l (g (i + n)) x‖ ≤ (1 / 2) ^ n * 2 :=
      tsum_of_norm_bounded (hsum n) fun i => by
        rw [norm_smul, norm_pow, norm_norm]
        exact hd n k l hk hl i x
    rwa [tsum_const_smul'', norm_smul, norm_pow, norm_norm,
      ← iteratedFDeriv_tsum_apply (N := l) (fun i => hgs l (i + n))
        (fun _ _ => (hsum n).summable) (h0 n l hl) le_rfl x] at h
  -- the limit
  set f : E → F := fun x => u 0 x + R 0 x with hf
  have hfR : ∀ n, f = fun x => u n x + R n x := fun n => funext fun x => by
    have hs : Summable fun i => g i x := .of_norm_bounded (hsum 0).summable fun i => by
      simpa using h0 0 0 le_rfl 0 i x le_rfl
    have h := hs.sum_add_tsum_nat_add n
    rw [Finset.sum_range_sub (fun i => u i x) n] at h
    simp only [hf, hR, add_zero, ← h]
    abel
  have hsm : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_infty.2 fun n => by
    rw [hfR n]
    exact ((u n).smooth n).add (hRs n n le_rfl)
  have hdec : ∀ n k l, k ≤ n → l ≤ n → ∀ x,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ l (fun y => f y - u n y) x‖ ≤ (1 / 2) ^ n * 2 :=
    fun n k l hk hl x => by
      rw [show (fun y => f y - u n y) = R n from funext fun y => by
        rw [hfR n]
        exact add_sub_cancel_left _ _]
      exact hRb n k l hk hl x
  let f' : 𝓢(E, F) := {
    toFun := f
    smooth' := hsm
    decay' := fun k l => ⟨SchwartzMap.seminorm ℝ k l (u (max k l)) + (1 / 2) ^ max k l * 2,
      fun x => by
        have h : iteratedFDeriv ℝ l f x =
            iteratedFDeriv ℝ l (u (max k l)) x + iteratedFDeriv ℝ l (R (max k l)) x := by
          rw [hfR (max k l)]
          exact iteratedFDeriv_add_apply ((u _).smooth l).contDiffAt
            (hRs _ l (le_max_right _ _)).contDiffAt
        rw [h]
        exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans
          ((mul_add _ _ _).trans_le (add_le_add (SchwartzMap.le_seminorm ℝ k l _ x)
            (hRb _ k l (le_max_left _ _) (le_max_right _ _) x)))⟩ }
  refine ⟨f', (schwartz_withSeminorms ℝ E F).tendsto_nhds _ _ |>.2 fun ⟨k, l⟩ ε hε => ?_⟩
  have hlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * 2) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_const 2
  filter_upwards [eventually_ge_atTop (max k l), hlim.eventually_lt_const hε] with n hn hn'
  rw [map_sub_rev]
  exact (SchwartzMap.seminorm_le_bound ℝ k l (f' - u n) (by positivity)
    (hdec n k l ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn))).trans_lt hn'

/-- The Schwartz space is complete. -/
theorem completeSpace_schwartzMap [CompleteSpace F] : CompleteSpace 𝓢(E, F) := by
  have : (𝓤 𝓢(E, F)).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  refine UniformSpace.complete_of_convergent_controlled_sequences
    (fun n => {p | ∀ k ∈ Finset.range (n + 1), ∀ l ∈ Finset.range (n + 1),
      SchwartzMap.seminorm ℝ k l (p.2 - p.1) ≤ (1 / 2) ^ n}) (fun n => ?_) fun u hu =>
    exists_tendsto_schwartzMap u fun n k l hk hl => hu n n (n + 1) le_rfl n.le_succ k
      (Finset.mem_range_succ_iff.2 hk) l (Finset.mem_range_succ_iff.2 hl)
  rw [uniformity_eq_comap_nhds_zero]
  refine ⟨{h | ∀ k ∈ Finset.range (n + 1), ∀ l ∈ Finset.range (n + 1),
    SchwartzMap.seminorm ℝ k l h ≤ (1 / 2) ^ n}, ?_, fun p hp => hp⟩
  refine (Finset.eventually_all _).2 fun k _ => (Finset.eventually_all _).2 fun l _ => ?_
  have h : Tendsto (SchwartzMap.seminorm ℝ k l : 𝓢(E, F) → ℝ) (𝓝 0) (𝓝 0) := by
    have := ((schwartz_withSeminorms ℝ E F).continuous_seminorm (k, l)).tendsto 0
    rwa [map_zero] at this
  exact (h.eventually_lt_const (by positivity)).mono fun _ => le_of_lt

/-- The Schwartz space is barrelled. -/
theorem barrelledSpace_schwartzMap [CompleteSpace F] {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] [NormedAlgebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 F] :
    BarrelledSpace 𝕜 𝓢(E, F) := by
  have := completeSpace_schwartzMap (E := E) (F := F)
  have : (𝓤 𝓢(E, F)).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  infer_instance

end Supplements
