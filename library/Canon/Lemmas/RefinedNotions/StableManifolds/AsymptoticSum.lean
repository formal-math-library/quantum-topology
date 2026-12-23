/-
Asymptotic sums of smooth families on a closed manifold.
-/
import Canon.Lemmas.Analysis.DiracSystem.OpenSet
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Gauge.AxelrodSinger.Parametrix.Borel
import Canon.Lemmas.Manifold.SmoothRetraction

/-!
# Asymptotic sums of smooth families

Smooth maps `c 0, c 1, …` of the time and the points of a closed manifold have an asymptotic sum: a
smooth map that differs from `∑ k < n, t ^ k c k` by a smooth multiple of `t ^ n`, for every `n`.
A smooth map that is a multiple of every power of a smooth function stays smooth when it is replaced
by zero where the function is negative.

## Main results

* `RefinedNotions.exists_contMDiff_eq_sum_add`: **asymptotic sums**, a form of Borel's lemma.
* `RefinedNotions.contMDiff_ite_of_flat`: cutting at the zeros of a function.
-/

open Set Filter Manifold Finset
open scoped Topology ContDiff Manifold Nat

noncomputable section

namespace RefinedNotions

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The powers of the positive part of a number are differentiable. -/
private theorem contDiff_max_pow (n : ℕ) : ContDiff ℝ n fun t : ℝ => max t 0 ^ (n + 1) := by
  induction n with
  | zero => exact contDiff_zero.2 (by fun_prop)
  | succ n ih =>
    have hd (x : ℝ) : HasDerivAt (fun t : ℝ => max t 0 ^ (n + 2))
        ((n + 2) * max x 0 ^ (n + 1)) x := by
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · rw [max_eq_right hx.le, zero_pow n.succ_ne_zero, mul_zero]
        refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [gt_mem_nhds hx] with y hy
        rw [max_eq_right hy.le, zero_pow (by simp)]
      · rw [max_self, zero_pow n.succ_ne_zero, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
        refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound' ?_)
          (Asymptotics.isLittleO_pow_id (show 1 < n + 2 by omega))
        refine Filter.Eventually.of_forall fun y => ?_
        rcases le_total y 0 with hy | hy
        · simp [max_eq_right hy]
        · simp [max_eq_left hy]
      · rw [max_eq_left hx.le]
        refine HasDerivAt.congr_of_eventuallyEq
          ((hasDerivAt_pow (n + 2) x).congr_deriv (by push_cast; ring_nf)) ?_
        filter_upwards [lt_mem_nhds hx] with y hy
        rw [max_eq_left hy.le]
    have h1 : deriv (fun t : ℝ => max t 0 ^ (n + 2)) = fun x : ℝ =>
        ((n : ℝ) + 2) * max x 0 ^ (n + 1) := funext fun x => (hd x).deriv
    refine (contDiff_succ_iff_deriv (n := n)).2 ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
    rw [h1]
    exact contDiff_const.mul ih

/-- **Cutting at the zeros of a function.**  A smooth map that is a multiple of every power of the
smooth function `τ` stays smooth when it is replaced by zero where `τ` is negative. -/
theorem contMDiff_ite_of_flat {τ : M → ℝ} (hτ : ContMDiff I 𝓘(ℝ, ℝ) ∞ τ) {f : M → V}
    (hf : ∀ n : ℕ, ∃ R : M → V, ContMDiff I 𝓘(ℝ, V) ∞ R ∧ ∀ x, f x = τ x ^ n • R x) :
    ContMDiff I 𝓘(ℝ, V) ∞ fun x => if 0 ≤ τ x then f x else 0 := by
  refine contMDiff_infty.2 fun n => ?_
  obtain ⟨R, hR, h⟩ := hf (n + 1)
  refine (((contDiff_max_pow n).contMDiff.comp (hτ.of_le (WithTop.coe_le_coe.2 le_top))).smul
    (hR.of_le (WithTop.coe_le_coe.2 le_top))).congr fun x => ?_
  split_ifs with hx
  · simp [h, max_eq_left hx]
  · simp [max_eq_right (not_le.1 hx).le]

/-- The derivatives of `t ^ n • g t` at zero up to the order `n`. -/
private theorem iteratedDeriv_pow_smul {g : ℝ → V} (hg : ContDiff ℝ ∞ g) {j n : ℕ} (h : j ≤ n) :
    iteratedDeriv j (fun t => t ^ n • g t) 0 = if j = n then (n ! : ℝ) • g 0 else 0 := by
  rw [← iteratedDerivWithin_univ]
  refine (iteratedDerivWithin_smul (mem_univ _) uniqueDiffOn_univ
    (contDiff_id.pow n).contDiffWithinAt
    (hg.of_le (WithTop.coe_le_coe.2 le_top)).contDiffWithinAt).trans ?_
  simp only [iteratedDerivWithin_univ, iteratedDeriv_fun_pow_zero]
  split_ifs with hj
  · subst hj
    rw [Finset.sum_eq_single_of_mem j (by simp) fun i _ hi => by simp [hi]]
    simp
  · exact Finset.sum_eq_zero fun i hi => by
      rw [if_neg (by simp at hi; omega), Nat.cast_zero, zero_smul, smul_zero]

/-- The derivatives in the time depend smoothly on the parameter. -/
private theorem contDiff_iteratedDeriv_fst {F : ℝ × P → V} (hF : ContDiff ℝ ∞ F) (j : ℕ) :
    ContDiff ℝ ∞ fun q : ℝ × P => iteratedDeriv j (fun t => F (t, q.2)) q.1 := by
  induction j with
  | zero => simpa using hF
  | succ j ih =>
    have h (q : ℝ × P) : iteratedDeriv (j + 1) (fun t => F (t, q.2)) q.1 =
        fderiv ℝ (fun q : ℝ × P => iteratedDeriv j (fun t => F (t, q.2)) q.1) q (1, 0) := by
      rw [iteratedDeriv_succ]
      exact ((ih.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.1
        ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv
    simp only [h]
    exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

variable [CompleteSpace V]

/-- A smooth map that vanishes at time zero is a multiple of the time. -/
private theorem exists_smul_eq {F : ℝ × P → V} (hF : ContDiff ℝ ∞ F) (h0 : ∀ p, F (0, p) = 0) :
    ∃ G : ℝ × P → V, ContDiff ℝ ∞ G ∧ ∀ q, F q = q.1 • G q := by
  have h1 : ContDiff ℝ ∞ fun r : (ℝ × P) × ℝ => fderiv ℝ F (r.2 * r.1.1, r.1.2) (1, 0) :=
    ((hF.fderiv_right (m := ∞) (by simp)).comp
      ((contDiff_snd.mul contDiff_fst.fst).prodMk contDiff_fst.snd)).clm_apply contDiff_const
  refine ⟨_, contDiff_intervalIntegral_of_contDiff (ψ := fun (q : ℝ × P) s =>
    fderiv ℝ F (s * q.1, q.2) (1, 0)) h1, fun q => ?_⟩
  have h2 (s : ℝ) : HasDerivAt (fun s => F (s * q.1, q.2))
      (q.1 • fderiv ℝ F (s * q.1, q.2) (1, 0)) s := by
    refine ((hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      (((hasDerivAt_id s).mul_const q.1).prodMk (hasDerivAt_const s q.2))).congr_deriv ?_
    rw [← map_smul]
    simp
  have h3 : Continuous fun s : ℝ => fderiv ℝ F (s * q.1, q.2) (1, 0) :=
    h1.continuous.comp (continuous_const.prodMk continuous_id)
  rw [← intervalIntegral.integral_smul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => h2 s) ((continuous_const.smul h3).intervalIntegrable _ _)]
  simp [h0]

/-- A smooth map whose derivatives in the time of order less than `n` vanish at time zero is a
multiple of the `n`-th power of the time. -/
private theorem exists_pow_smul_eq {F : ℝ × P → V} (hF : ContDiff ℝ ∞ F) (n : ℕ)
    (h0 : ∀ j < n, ∀ p, iteratedDeriv j (fun t => F (t, p)) 0 = 0) :
    ∃ G : ℝ × P → V, ContDiff ℝ ∞ G ∧ ∀ q, F q = q.1 ^ n • G q := by
  induction n with
  | zero => exact ⟨F, hF, fun q => by simp⟩
  | succ n ih =>
    obtain ⟨G, hG, hFG⟩ := ih fun j hj => h0 j (hj.trans n.lt_succ_self)
    obtain ⟨G', hG', hGG'⟩ := exists_smul_eq hG fun p => by
      have h1 : ContDiff ℝ ∞ fun t => G (t, p) := hG.comp (contDiff_prodMk_left p)
      have h2 := h0 n n.lt_succ_self p
      simp only [hFG] at h2
      rw [iteratedDeriv_pow_smul h1 le_rfl, if_pos rfl] at h2
      exact (smul_eq_zero.1 h2).resolve_left (Nat.cast_ne_zero.2 n.factorial_ne_zero)
    exact ⟨G', hG', fun q => by rw [hFG, hGG', smul_smul, pow_succ]⟩

/-- Asymptotic sums of maps with support in one compact set of a vector space. -/
private theorem exists_contDiff_eq_sum_add {c : ℕ → ℝ × P → V} (hc : ∀ k, ContDiff ℝ ∞ (c k))
    {K : Set P} (hK : IsCompact K) (h0 : ∀ k t, ∀ p ∉ K, c k (t, p) = 0) :
    ∃ W : ℝ × P → V, ContDiff ℝ ∞ W ∧ ∀ n, ∃ R : ℝ × P → V, ContDiff ℝ ∞ R ∧
      ∀ q, W q = ∑ k ∈ range n, q.1 ^ k • c k q + q.1 ^ n • R q := by
  set S : ℕ → ℝ × P → V := fun n q => ∑ k ∈ range n, q.1 ^ k • c k q with hSdef
  have hS (n : ℕ) : ContDiff ℝ ∞ (S n) := ContDiff.sum fun k _ => (contDiff_fst.pow k).smul (hc k)
  have hd (j n : ℕ) (h : j < n) (p : P) : iteratedDeriv j (fun t => S n (t, p)) 0 =
      iteratedDeriv j (fun t => S (j + 1) (t, p)) 0 := by
    have h1 (k : ℕ) : ContDiff ℝ ∞ fun t => c k (t, p) := (hc k).comp (contDiff_prodMk_left p)
    have h2 (n k : ℕ) (_ : k ∈ range n) : ContDiffAt ℝ j (fun t : ℝ => t ^ k • c k (t, p)) 0 :=
      (((contDiff_id.pow k).smul (h1 k)).of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
    simp only [hSdef]
    rw [iteratedDeriv_fun_sum (h2 n), iteratedDeriv_fun_sum (h2 (j + 1))]
    refine (Finset.sum_subset (range_subset_range.2 h) fun k _ hk => ?_).symm
    rw [iteratedDeriv_pow_smul (h1 k) (by simp at hk; omega), if_neg (by simp at hk; omega)]
  obtain ⟨Φ, hΦ, hΦd, -⟩ := Gauge.AxelrodSinger.Parametrix.exists_contDiff_iteratedDeriv_eq
    (d := fun n p => (n ! : ℝ)⁻¹ • iteratedDeriv n (fun t => S (n + 1) (t, p)) 0)
    (fun n => contDiff_const.smul ((contDiff_iteratedDeriv_fst (hS _) n).comp
      (contDiff_prodMk_right (0 : ℝ))))
    fun n => HasCompactSupport.intro hK fun p hp => by simp [hSdef, h0 _ _ p hp]
  have hΦ' : ContDiff ℝ ∞ fun q : ℝ × P => Φ q.2 q.1 := hΦ.comp (contDiff_snd.prodMk contDiff_fst)
  refine ⟨_, hΦ', fun n => ?_⟩
  obtain ⟨R, hR, h⟩ := exists_pow_smul_eq (hΦ'.sub (hS n)) n fun j hj p => by
    have h1 (G : ℝ × P → V) (hG : ContDiff ℝ ∞ G) : ContDiffAt ℝ j (fun t => G (t, p)) 0 :=
      ((hG.comp (contDiff_prodMk_left p)).of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
    rw [iteratedDeriv_fun_sub (h1 _ hΦ') (h1 _ (hS n)), hd j n hj, hΦd,
      smul_inv_smul₀ (Nat.cast_ne_zero.2 j.factorial_ne_zero), sub_self]
  exact ⟨R, hR, fun q => by rw [← h q, add_sub_cancel]⟩

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M] [CompactSpace M] [T2Space M]

/-- **Asymptotic sums** of smooth families on a closed manifold. -/
theorem exists_contMDiff_eq_sum_add {c : ℕ → ℝ × M → V}
    (hc : ∀ k, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ, V) ∞ (c k)) :
    ∃ W : ℝ × M → V, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ, V) ∞ W ∧ ∀ n, ∃ R : ℝ × M → V,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ, V) ∞ R ∧
        ∀ q, W q = ∑ k ∈ range n, q.1 ^ k • c k q + q.1 ^ n • R q := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨0, contMDiff_const, fun n => ⟨0, contMDiff_const, fun q => isEmptyElim q.2⟩⟩
  obtain ⟨N, ι, U, r, hι, hU, hr, hιU, hrι⟩ := exists_smooth_retraction (n := m) (M := M)
  obtain ⟨χ, hχ, hχc, hχU, -, W₀, -, hW₀, hχ1⟩ := DiracSystem.exists_cutoff
    (isCompact_range hι.continuous) hU (range_subset_iff.2 hιU)
  have h1 (k : ℕ) : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin N) =>
      χ q.2 • c k (q.1, r q.2) := by
    refine contDiff_iff_contDiffAt.2 fun q => ?_
    by_cases hq : q.2 ∈ tsupport χ
    · refine (hχ.comp contDiff_snd).contDiffAt.smul (contMDiffAt_iff_contDiffAt.1 ?_)
      exact (hc k _).comp q (contDiff_fst.contMDiff.contMDiffAt.prodMk
        ((hr.contMDiffAt (hU.mem_nhds (hχU hq))).comp q contDiff_snd.contMDiff.contMDiffAt))
    · refine (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
      filter_upwards [((isClosed_tsupport χ).isOpen_compl.preimage continuous_snd).mem_nhds hq]
        with x hx
      rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  obtain ⟨W, hW, h⟩ := exists_contDiff_eq_sum_add h1 hχc fun k t p hp => by
    rw [image_eq_zero_of_notMem_tsupport hp, zero_smul]
  have h2 {G : ℝ × EuclideanSpace ℝ (Fin N) → V} (hG : ContDiff ℝ ∞ G) :
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ, V) ∞ fun q : ℝ × M => G (q.1, ι q.2) :=
    hG.contMDiff.comp (contMDiff_fst.prodMk_space (hι.comp contMDiff_snd))
  refine ⟨_, h2 hW, fun n => ?_⟩
  obtain ⟨R, hR, h3⟩ := h n
  refine ⟨_, h2 hR, fun q => (h3 _).trans ?_⟩
  simp only [hrι, hχ1 _ (hW₀ (mem_range_self q.2)), one_smul]

end RefinedNotions
