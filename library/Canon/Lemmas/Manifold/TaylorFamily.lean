/-
Smooth families of functions on a manifold with given Taylor coefficients.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Parametrix.Borel
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Quotient
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# Taylor coefficients of families of functions

Let `f (t, x)` be a family of functions of the points `x` of a manifold that is smooth in the time
`t` and the point together.  Its Taylor coefficients at time zero can be any sequence of smooth
functions, by Borel's lemma in charts.  If they all vanish the part of the family at positive times,
continued by zero, is smooth.

## Main results

* `Manifold.exists_family_taylor`: **Borel's lemma** on a manifold.
* `Manifold.contMDiff_positive_part`: the part at positive times.
-/

open Set Filter Function Finset
open scoped Topology ContDiff Manifold Nat

noncomputable section

namespace Manifold

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless] {V : Type u}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivatives of the product with the time at time zero. -/
private theorem iteratedDeriv_smul_zero {g : ℝ → V} (hg : ContDiff ℝ ∞ g) (k : ℕ) :
    iteratedDeriv (k + 1) (fun t => t • g t) 0 = ((k + 1 : ℕ) : ℝ) • iteratedDeriv k g 0 := by
  have hd (j : ℕ) (t : ℝ) : HasDerivAt (iteratedDeriv j g) (iteratedDeriv (j + 1) g t) t := by
    rw [iteratedDeriv_succ]
    exact (hg.differentiable_iteratedDeriv j (by exact_mod_cast WithTop.coe_lt_top _) t).hasDerivAt
  have h (t : ℝ) : iteratedDeriv (k + 1) (fun t => t • g t) t =
      t • iteratedDeriv (k + 1) g t + ((k + 1 : ℕ) : ℝ) • iteratedDeriv k g t := by
    induction k generalizing t with
    | zero =>
      have h1 : HasDerivAt (fun t => t • g t) (t • deriv g t + (1 : ℝ) • g t) t :=
        (hasDerivAt_id t).smul (hg.differentiable (by simp) t).hasDerivAt
      simpa [iteratedDeriv_one] using h1.deriv
    | succ k ih =>
      rw [iteratedDeriv_succ, funext ih]
      refine (((hasDerivAt_id t).smul (hd (k + 1) t)).add ((hd k t).const_smul _)).deriv.trans ?_
      push_cast
      simp only [one_smul, add_smul, id]
      abel
  simp [h 0]

variable [CompleteSpace V]

/-- A smooth family with given derivatives at time zero. -/
private theorem exists_contMDiff_iteratedDeriv_eq [T2Space M] [SigmaCompactSpace M]
    {c : ℕ → M → V} (hc : ∀ n, ContMDiff I 𝓘(ℝ, V) ∞ (c n)) : ∃ F : ℝ × M → V,
      ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, V) ∞ F ∧
        ∀ x n, iteratedDeriv n (fun t => F (t, x)) 0 = (n ! : ℝ) • c n x := by
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source I M
  choose Φ hΦ hΦ' using fun i : M => Gauge.AxelrodSinger.Parametrix.exists_smooth_iteratedDeriv_eq
    (isOpen_extChartAt_target (I := I) i) (fun n x => c n ((extChartAt I i).symm x)) fun n =>
      contMDiffOn_iff_contDiffOn.1 ((hc n).comp_contMDiffOn (contMDiffOn_extChartAt_symm i))
  have hs (i : M) : tsupport (ρ i) ⊆ (extChartAt I i).source := by
    rw [extChartAt_source]
    exact hρ i
  have h1 (i : M) : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, V) ∞
      (fun p : ℝ × M => Φ i (extChartAt I i p.2) p.1) (univ ×ˢ (extChartAt I i).source) := by
    have h2 : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, E × ℝ) ∞
        (fun p : ℝ × M => (extChartAt I i p.2, p.1)) (univ ×ˢ (extChartAt I i).source) := by
      refine ContMDiffOn.prodMk_space ?_ contMDiffOn_fst
      refine (contMDiffOn_extChartAt (x := i)).comp contMDiffOn_snd fun p hp => ?_
      simpa [extChartAt_source] using hp.2
    exact (hΦ i).contMDiffOn.comp h2 fun p hp => ⟨(extChartAt I i).map_source hp.2, trivial⟩
  have h2 (x : M) : (support fun i => ρ i x).Finite := ρ.locallyFinite.point_finite x
  refine ⟨fun p => ∑ᶠ i, ρ i p.2 • Φ i (extChartAt I i p.2) p.1,
    contMDiff_finsum (fun i => contMDiff_of_tsupport fun p hp => ?_) ?_, fun x n => ?_⟩
  · have h3 : p.2 ∈ tsupport (ρ i) := by
      have h4 : tsupport (fun p : ℝ × M => ρ i p.2 • Φ i (extChartAt I i p.2) p.1) ⊆
          Prod.snd ⁻¹' tsupport (ρ i) :=
        closure_minimal (fun p hp => subset_tsupport _ fun h => hp (by simp [h]))
          ((isClosed_tsupport _).preimage continuous_snd)
      exact h4 hp
    exact ((ρ i).contMDiff.comp contMDiff_snd).contMDiffAt.smul ((h1 i).contMDiffAt
      ((isOpen_univ.prod (isOpen_extChartAt_source i)).mem_nhds ⟨trivial, hs i h3⟩))
  · refine (ρ.locallyFinite.preimage_continuous (continuous_snd (X := ℝ))).subset fun i p hp => ?_
    exact fun h => hp (by simp [h])
  · have h3 (t : ℝ) : ∑ᶠ i, ρ i x • Φ i (extChartAt I i x) t =
        ∑ i ∈ (h2 x).toFinset, ρ i x • Φ i (extChartAt I i x) t :=
      finsum_eq_sum_of_support_subset _ fun i hi => by
        simpa using fun h : ρ i x = 0 => hi (by simp [h])
    have h4 (i : M) (hi : i ∈ (h2 x).toFinset) : x ∈ (extChartAt I i).source :=
      hs i (subset_tsupport _ (by simpa using hi))
    have h5 (i : M) (hi : i ∈ (h2 x).toFinset) : ContDiff ℝ ∞ (Φ i (extChartAt I i x)) := by
      rw [← contDiffOn_univ]
      exact (hΦ i).comp (contDiff_const.prodMk contDiff_id).contDiffOn fun t _ =>
        ⟨(extChartAt I i).map_source (h4 i hi), trivial⟩
    simp only [h3]
    rw [iteratedDeriv_fun_sum fun i hi => ((h5 i hi).const_smul _).contDiffAt.of_le
      (by exact_mod_cast le_top)]
    have h6 : ∑ i ∈ (h2 x).toFinset, ρ i x = 1 := by
      rw [← ρ.sum_eq_one (mem_univ x)]
      exact (finsum_eq_sum_of_support_subset _ fun i hi => by simpa using hi).symm
    rw [← one_smul ℝ ((n ! : ℝ) • c n x), ← h6, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [iteratedDeriv_fun_const_smul_field, hΦ' i _ ((extChartAt I i).map_source (h4 i hi)),
      (extChartAt I i).left_inv (h4 i hi)]

/-- **Borel's lemma** on a manifold: any sequence of smooth functions consists of the Taylor
coefficients at time zero of a smooth family. -/
theorem exists_family_taylor [T2Space M] [SigmaCompactSpace M] {c : ℕ → M → V}
    (hc : ∀ n, ContMDiff I 𝓘(ℝ, V) ∞ (c n)) : ∃ F : ℝ × M → V,
      ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, V) ∞ F ∧
        ∀ n, ∃ G : ℝ × M → V, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, V) ∞ G ∧
          ∀ t x, F (t, x) = ∑ k ∈ range n, t ^ k • c k x + t ^ n • G (t, x) := by
  obtain ⟨F, hF, hFc⟩ := exists_contMDiff_iteratedDeriv_eq hc
  refine ⟨F, hF, fun n => ?_⟩
  clear hc
  induction n generalizing F c with
  | zero => exact ⟨F, hF, fun t x => by simp⟩
  | succ n ih =>
    obtain ⟨G, hG, hFG⟩ := FurtherProofs.MonopoleKnot.exists_quotient hF
    have hGx (x : M) : ContDiff ℝ ∞ fun t => G (t, x) :=
      (hG.comp (contMDiff_id.prodMk contMDiff_const)).contDiff
    obtain ⟨G', hG', h⟩ := ih (c := fun k => c (k + 1)) G hG fun x n => by
      have h1 := hFc x (n + 1)
      rw [funext fun t => hFG t x, iteratedDeriv_const_add (by simp),
        iteratedDeriv_smul_zero (hGx x), Nat.factorial_succ, Nat.cast_mul, mul_smul] at h1
      exact smul_right_injective V (by positivity) h1
    refine ⟨G', hG', fun t x => ?_⟩
    have h0 : F (0, x) = c 0 x := by simpa using hFc x 0
    rw [hFG, h, h0, Finset.sum_range_succ', smul_add, Finset.smul_sum]
    simp only [pow_succ', mul_smul, pow_zero, one_smul]
    abel

/-- The positive part of a power. -/
private theorem contDiff_max_pow (n : ℕ) : ContDiff ℝ n fun t : ℝ => max t 0 ^ (n + 1) := by
  induction n with
  | zero => exact contDiff_zero.2 (by fun_prop)
  | succ n ih =>
    have h1 (t : ℝ) (ht : t ≠ 0) : HasDerivAt (fun t : ℝ => max t 0 ^ (n + 1 + 1))
        (((n + 1 + 1 : ℕ) : ℝ) * max t 0 ^ (n + 1)) t := by
      rcases ht.lt_or_gt with ht | ht
      · rw [max_eq_right ht.le, zero_pow n.succ_ne_zero, mul_zero]
        refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [gt_mem_nhds ht] with s hs
        simp [max_eq_right hs.le]
      · rw [max_eq_left ht.le]
        refine (hasDerivAt_pow (n + 1 + 1) t).congr_of_eventuallyEq ?_
        filter_upwards [lt_mem_nhds ht] with s hs
        rw [max_eq_left hs.le]
    have h2 := hasDerivAt_of_hasDerivAt_of_ne' (x := 0) h1 (by fun_prop) (by fun_prop)
    rw [Nat.cast_succ]
    refine contDiff_succ_iff_deriv.2 ⟨fun t => (h2 t).differentiableAt, by simp, ?_⟩
    rw [funext fun t => (h2 t).deriv]
    exact contDiff_const.mul ih

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [CompleteSpace V] in
/-- **The part of a family at positive times** is smooth if the family vanishes at time zero with
all derivatives. -/
theorem contMDiff_positive_part {f : ℝ × M → V}
    (hf : ∀ n : ℕ, ∃ g : ℝ × M → V, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, V) ∞ g ∧
      ∀ t x, f (t, x) = t ^ n • g (t, x)) :
    ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, V) ∞ fun p : ℝ × M => if 0 < p.1 then f p else 0 := by
  refine contMDiff_infty.2 fun n => ?_
  obtain ⟨g, hg, h⟩ := hf (n + 1)
  refine (((contDiff_max_pow n).contMDiff.comp contMDiff_fst).smul
    (hg.of_le (by exact_mod_cast le_top))).congr fun p => ?_
  change _ = max p.1 0 ^ (n + 1) • g p
  rcases lt_or_ge 0 p.1 with hp | hp
  · rw [if_pos hp, max_eq_left hp.le]
    exact h p.1 p.2
  · simp [if_neg hp.not_gt, max_eq_right hp]

end Manifold
