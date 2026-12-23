/-
Compactly supported pushes of the model of a handle.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Pushes in the model of a handle

In `ℂ × ℂ` finitely many graphs over a small disc about `(a, 0)`, `a` small, are made horizontal
and blown up to discs of radius more than one by an injective immersion which is the identity
outside a compact subset of a given product of discs.  It is a composite of three kinds of small
fibrewise perturbations of the identity: a straightening, a translation and repeated small
dilations.

## Main results

* `TopologicalFour.TraceSphere.exists_model_push`: the push.
-/

open Function Set Metric Filter
open scoped ContDiff Topology

noncomputable section

namespace TopologicalFour.TraceSphere

section Perturbation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A perturbation of the first coordinate which, in that coordinate, contracts is an injective
immersion. -/
theorem injective_fibrePerturbation {g : E × F → E} (hg : Differentiable ℝ g) {k : ℝ} (hk : k < 1)
    (hb : ∀ p v, ‖fderiv ℝ g p (v, 0)‖ ≤ k * ‖v‖) :
    Injective (fun p : E × F => (p.1 + g p, p.2)) ∧
      ∀ p, Injective (fderiv ℝ (fun p : E × F => (p.1 + g p, p.2)) p) := by
  refine ⟨fun p p' h => ?_, fun p => ?_⟩
  · obtain ⟨x, y⟩ := p
    obtain ⟨x', y'⟩ := p'
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    have hd : ∀ t, HasFDerivAt (fun t => g (t, y))
        ((fderiv ℝ g (t, y)).comp (ContinuousLinearMap.inl ℝ E F)) t := fun t =>
      (hg (t, y)).hasFDerivAt.comp t ((hasFDerivAt_id t).prodMk (hasFDerivAt_const y t))
    have h2 : g (x', y) - g (x, y) = x - x' := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm, ← h1, add_comm]
    have hle : ‖x - x'‖ ≤ (max k 0) * ‖x' - x‖ := by
      rw [← h2]
      refine (convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le (s := univ)
        (f := fun t => g (t, y)) (C := max k 0)
        (fun t _ => (hd t).hasFDerivWithinAt) (fun t _ => ?_) (mem_univ x) (mem_univ x'))
      refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) fun v => ?_
      exact (hb (t, y) v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v))
    rw [norm_sub_rev x' x] at hle
    have : ‖x - x'‖ = 0 := by
      have h3 : max k 0 < 1 := max_lt hk one_pos
      nlinarith [norm_nonneg (x - x')]
    rw [norm_eq_zero, sub_eq_zero] at this
    rw [this]
  · have hd : HasFDerivAt (fun p : E × F => (p.1 + g p, p.2))
        ((ContinuousLinearMap.fst ℝ E F + fderiv ℝ g p).prod (ContinuousLinearMap.snd ℝ E F)) p :=
      (hasFDerivAt_fst.add (hg p).hasFDerivAt).prodMk hasFDerivAt_snd
    rw [hd.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨v, w⟩ := v
    simp only [ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Prod.mk_eq_zero] at hv
    obtain ⟨h1, rfl⟩ := hv
    have h2 : ‖v‖ ≤ k * ‖v‖ := by
      calc ‖v‖ = ‖fderiv ℝ g p (v, 0)‖ := by
            rw [← norm_neg (fderiv ℝ g p (v, 0)), ← eq_neg_of_add_eq_zero_left h1]
        _ ≤ k * ‖v‖ := hb p v
    have : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
    rw [norm_eq_zero] at this
    rw [this]
    rfl

/-- A small multiple of a compactly supported map contracts in the first coordinate. -/
theorem exists_bound_fderiv_smul {G : E × F → E} (hG : ContDiff ℝ ∞ G)
    (hsupp : HasCompactSupport G) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (c : ℝ) (p : E × F) (v : E),
      ‖fderiv ℝ (fun p => c • G p) p (v, 0)‖ ≤ |c| * M * ‖v‖ := by
  obtain ⟨M, hM⟩ := (hG.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hsupp.fderiv ℝ)
  refine ⟨max M 0, le_max_right _ _, fun c p v => ?_⟩
  rw [fderiv_fun_const_smul (hG.differentiable (by simp) p) c, smul_apply,
    norm_smul, Real.norm_eq_abs, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
  calc ‖fderiv ℝ G p (v, 0)‖ ≤ ‖fderiv ℝ G p‖ * ‖((v, 0) : E × F)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ max M 0 * ‖v‖ := mul_le_mul ((hM p).trans (le_max_left _ _))
        (by simp [Prod.norm_def]) (norm_nonneg _) (le_max_right _ _)

/-- The composite of two injective immersions of a vector space is one. -/
theorem injective_fderiv_comp {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {A B : P → P}
    (hA : Differentiable ℝ A) (hB : Differentiable ℝ B)
    (hA' : ∀ p, Injective (fderiv ℝ A p)) (hB' : ∀ p, Injective (fderiv ℝ B p)) (p : P) :
    Injective (fderiv ℝ (A ∘ B) p) := by
  rw [fderiv_comp p (hA _) (hB p)]
  exact (hA' _).comp (hB' p)

end Perturbation

/-- The repeated small dilation: an injective immersion of `ℂ × ℂ` which keeps the second
coordinate, does not bring the first nearer to zero, is the identity outside a compact subset of
`ball 0 s × ball 0 r`, and multiplies the first coordinate by `L` where the result is of norm at
most `R` and the second coordinate is of norm at most `ρ`. -/
theorem exists_dilation {R s ρ r : ℝ} (hR : 0 < R) (hRs : R < s) (hρ : 0 < ρ) (hρr : ρ < r)
    {L : ℝ} (hL : 1 ≤ L) :
    ∃ (D : ℂ × ℂ → ℂ × ℂ) (K : Set (ℂ × ℂ)), ContDiff ℝ ∞ D ∧ Injective D ∧
      (∀ q, Injective (fderiv ℝ D q)) ∧ IsCompact K ∧ K ⊆ ball 0 s ×ˢ ball 0 r ∧
      (∀ q ∉ K, D q = q) ∧ (∀ q, (D q).2 = q.2) ∧ (∀ q, ‖q.1‖ ≤ ‖(D q).1‖) ∧
      ∀ u b : ℂ, L * ‖u‖ ≤ R → ‖b‖ ≤ ρ → D (u, b) = (L • u, b) := by
  let β : ContDiffBump (0 : ℂ) := ⟨R, (R + s) / 2, hR, by linarith⟩
  let χ : ContDiffBump (0 : ℂ) := ⟨ρ, (ρ + r) / 2, hρ, by linarith⟩
  let G : ℂ × ℂ → ℂ := fun q => (χ q.2 * β q.1) • q.1
  have hG : ContDiff ℝ ∞ G :=
    ((χ.contDiff.comp contDiff_snd).mul (β.contDiff.comp contDiff_fst)).smul contDiff_fst
  set K : Set (ℂ × ℂ) := closedBall 0 ((R + s) / 2) ×ˢ closedBall 0 ((ρ + r) / 2) with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hG0 : ∀ q ∉ K, G q = 0 := by
    intro q hq
    simp only [K, mem_prod, not_and_or, mem_closedBall_zero_iff, not_le] at hq
    rcases hq with hq | hq
    · simp [G, β.zero_of_le_dist (x := q.1) (by simpa using hq.le)]
    · simp [G, χ.zero_of_le_dist (x := q.2) (by simpa using hq.le)]
  obtain ⟨M, hM0, hM⟩ := exists_bound_fderiv_smul hG (HasCompactSupport.intro hKc hG0)
  obtain ⟨N, hN0, hN⟩ : ∃ N : ℕ, 0 < N ∧ (Real.exp (Real.log L / N) - 1) * M < 1 := by
    have h : Tendsto (fun N : ℕ => (Real.exp (Real.log L / N) - 1) * M) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => Real.log L / N) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat _
      have h2 := ((Real.continuous_exp.tendsto 0).comp h1).sub_const 1 |>.mul_const M
      simpa using h2
    exact ((Filter.eventually_gt_atTop 0).and (h.eventually (gt_mem_nhds one_pos))).exists
  set c : ℝ := Real.exp (Real.log L / N) - 1 with hc
  have hc0 : 0 ≤ c :=
    sub_nonneg.2 (Real.one_le_exp (div_nonneg (Real.log_nonneg hL) (Nat.cast_nonneg N)))
  have hcN : (1 + c) ^ N = L := by
    rw [hc, add_sub_cancel, ← Real.exp_nat_mul, mul_div_cancel₀ _ (by positivity),
      Real.exp_log (by linarith)]
  let S : ℂ × ℂ → ℂ × ℂ := fun q => (q.1 + c • G q, q.2)
  have hSd : ContDiff ℝ ∞ S := (contDiff_fst.add (hG.const_smul c)).prodMk contDiff_snd
  obtain ⟨hSi, hSd'⟩ := injective_fibrePerturbation (g := fun q => c • G q)
    ((hG.const_smul c).differentiable (by simp)) hN fun p v => by
      simpa [abs_of_nonneg hc0] using hM c p v
  have hSnorm : ∀ q, ‖q.1‖ ≤ ‖(S q).1‖ := fun q => by
    have h0 : 0 ≤ c * (χ q.2 * β q.1) := mul_nonneg hc0 (mul_nonneg χ.nonneg β.nonneg)
    have e : (S q).1 = (1 + c * (χ q.2 * β q.1)) • q.1 := by
      simp only [S, G, smul_smul, add_smul, one_smul]
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
  have hiter : ∀ m : ℕ, ContDiff ℝ ∞ S^[m] ∧ Injective S^[m] ∧
      (∀ q, Injective (fderiv ℝ S^[m] q)) ∧ (∀ q ∉ K, S^[m] q = q) ∧
      (∀ q, (S^[m] q).2 = q.2) ∧ (∀ q, ‖q.1‖ ≤ ‖(S^[m] q).1‖) ∧
      ∀ u b : ℂ, (1 + c) ^ m * ‖u‖ ≤ R → ‖b‖ ≤ ρ → S^[m] (u, b) = ((1 + c) ^ m • u, b) := by
    intro m
    induction m with
    | zero =>
      refine ⟨contDiff_id, injective_id, fun q => ?_, fun q _ => rfl, fun q => rfl,
        fun q => le_rfl, fun u b _ _ => by simp⟩
      rw [iterate_zero, fderiv_id]
      exact injective_id
    | succ m ih =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih
      rw [iterate_succ']
      refine ⟨hSd.comp h1, hSi.comp h2,
        injective_fderiv_comp (hSd.differentiable (by simp)) (h1.differentiable (by simp)) hSd' h3,
        fun q hq => ?_, fun q => h5 q, fun q => (h6 q).trans (hSnorm _), fun u b hu hb => ?_⟩
      · rw [comp_apply, h4 q hq]
        simp [S, hG0 q hq]
      · have h1c : (1 : ℝ) ≤ 1 + c := by linarith
        have hu' : (1 + c) ^ m * ‖u‖ ≤ R :=
          le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1c (Nat.le_succ m))
            (norm_nonneg u)) hu
        rw [comp_apply, h7 u b hu' hb]
        have e1 : β ((1 + c) ^ m • u) = 1 := β.one_of_mem_closedBall (by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (pow_nonneg (le_trans zero_le_one h1c) m)]
          exact hu')
        have e2 : χ b = 1 := χ.one_of_mem_closedBall (by simpa using hb)
        simp only [S, G, e1, e2, mul_one, smul_smul]
        rw [← add_smul, show (1 + c) ^ (m + 1) = (1 + c) ^ m + c * (1 + c) ^ m by ring]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hiter N
  refine ⟨S^[N], K, h1, h2, h3, hKc, ?_, h4, h5, h6, fun u b hu hb => ?_⟩
  · exact prod_mono (closedBall_subset_ball (by linarith)) (closedBall_subset_ball (by linarith))
  · rw [h7 u b (hcN.symm ▸ hu) hb, hcN]

/-- The translation: for small `a` an injective immersion of `ℂ × ℂ` which keeps the second
coordinate, is the identity off `closedBall 0 t × closedBall 0 r'`, and subtracts `a` from the
first coordinate on `closedBall 0 (t / 2) × closedBall 0 ρ`. -/
theorem exists_translation {t ρ r' : ℝ} (ht : 0 < t) (hρ : 0 < ρ) (hρr : ρ < r') :
    ∃ ε > 0, ∀ a : ℂ, ‖a‖ < ε →
      ∃ T : ℂ × ℂ → ℂ × ℂ, ContDiff ℝ ∞ T ∧ Injective T ∧ (∀ q, Injective (fderiv ℝ T q)) ∧
        (∀ q, q ∉ closedBall 0 t ×ˢ closedBall 0 r' → T q = q) ∧ (∀ q, (T q).2 = q.2) ∧
        ∀ u b : ℂ, ‖u‖ ≤ t / 2 → ‖b‖ ≤ ρ → T (u, b) = (u - a, b) := by
  let β : ContDiffBump (0 : ℂ) := ⟨t / 2, t, by linarith, by linarith⟩
  let χ : ContDiffBump (0 : ℂ) := ⟨ρ, r', hρ, hρr⟩
  let G₁ : ℂ × ℂ → ℝ := fun q => χ q.2 * β q.1
  have hG₁ : ContDiff ℝ ∞ G₁ :=
    (χ.contDiff.comp contDiff_snd).mul (β.contDiff.comp contDiff_fst)
  set K : Set (ℂ × ℂ) := closedBall 0 t ×ˢ closedBall 0 r'
  have hG0 : ∀ q ∉ K, G₁ q = 0 := by
    intro q hq
    simp only [K, mem_prod, not_and_or, mem_closedBall_zero_iff, not_le] at hq
    rcases hq with hq | hq
    · simp [G₁, β.zero_of_le_dist (x := q.1) (by simpa using hq.le)]
    · simp [G₁, χ.zero_of_le_dist (x := q.2) (by simpa using hq.le)]
  obtain ⟨M, hM⟩ := (hG₁.continuous_fderiv (by simp)).bounded_above_of_compact_support
    ((HasCompactSupport.intro ((isCompact_closedBall 0 t).prod (isCompact_closedBall 0 r'))
      hG0).fderiv ℝ)
  refine ⟨1 / (max M 0 + 1), by positivity, fun a ha => ?_⟩
  let T : ℂ × ℂ → ℂ × ℂ := fun q => (q.1 + (-(G₁ q • a)), q.2)
  have hg : ContDiff ℝ ∞ fun q => -(G₁ q • a) := (hG₁.smul contDiff_const).neg
  have hk : max M 0 * ‖a‖ < 1 := by
    rw [lt_div_iff₀ (by positivity)] at ha
    nlinarith [norm_nonneg a]
  obtain ⟨hTi, hTd⟩ := injective_fibrePerturbation (g := fun q => -(G₁ q • a))
    (hg.differentiable (by simp)) hk fun p v => by
      have hd : HasFDerivAt (fun q => -(G₁ q • a)) (-((fderiv ℝ G₁ p).smulRight a)) p :=
        (((hG₁.differentiable (by simp)) p).hasFDerivAt.smul_const a).neg
      rw [hd.fderiv, neg_apply, norm_neg,
        ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
      calc |fderiv ℝ G₁ p (v, 0)| * ‖a‖ ≤ ‖fderiv ℝ G₁ p‖ * ‖((v, 0) : ℂ × ℂ)‖ * ‖a‖ :=
            mul_le_mul_of_nonneg_right ((fderiv ℝ G₁ p).le_opNorm _) (norm_nonneg a)
        _ ≤ max M 0 * ‖v‖ * ‖a‖ := by
            gcongr
            · exact (hM p).trans (le_max_left _ _)
            · simp [Prod.norm_def]
        _ = max M 0 * ‖a‖ * ‖v‖ := by ring
  refine ⟨T, (contDiff_fst.add hg).prodMk contDiff_snd, hTi, hTd, fun q hq => ?_, fun q => rfl,
    fun u b hu hb => ?_⟩
  · simp [T, hG0 q hq]
  · simp [T, G₁, β.one_of_mem_closedBall (x := u) (by simpa using hu),
      χ.one_of_mem_closedBall (x := b) (by simpa using hb), sub_eq_add_neg]

/-- The straightening: near `a` graphs through distinct points `z j` are moved to the horizontal
discs at these points by an injective immersion of `ℂ × ℂ` which keeps the first coordinate,
moves the second one by at most `ε`, and is the identity outside a small product about
`(a, 0)`. -/
theorem exists_straightening {n : ℕ} {ρ r' ε δ₁ : ℝ} (hρr : ρ < r') (hε : 0 < ε) (hδ₁ : 0 < δ₁)
    {a : ℂ} {z : Fin n → ℂ} (hz : Injective z) (hzρ : ∀ j, ‖z j‖ ≤ ρ) {σ : Fin n → ℂ → ℂ}
    (hσ : ∀ j, ContDiffOn ℝ ∞ (σ j) (ball a δ₁)) (hσa : ∀ j, σ j a = z j) :
    ∃ δ₀ > 0, δ₀ ≤ δ₁ / 4 ∧ ∀ δ, 0 < δ → δ ≤ δ₀ →
      ∃ S : ℂ × ℂ → ℂ × ℂ, ContDiff ℝ ∞ S ∧ Injective S ∧ (∀ q, Injective (fderiv ℝ S q)) ∧
        (∀ q, q ∉ closedBall a (2 * δ) ×ˢ closedBall 0 r' → S q = q) ∧
        (∀ q, (S q).1 = q.1) ∧ (∀ q, ‖(S q).2 - q.2‖ ≤ ε) ∧
        ∀ j, ∀ u ∈ closedBall a δ, S (u, σ j u) = (u, z j) := by
  -- disjoint bumps about the points
  obtain ⟨d, hd, hdsep, hdr⟩ : ∃ d > 0, (∀ i j, i ≠ j → 2 * d < dist (z i) (z j)) ∧ ρ + d < r' := by
    have h1 : ∀ᶠ d in 𝓝[>] (0 : ℝ), (∀ i j, i ≠ j → 2 * d < dist (z i) (z j)) ∧ ρ + d < r' := by
      refine (eventually_all.2 fun i => eventually_all.2 fun j => ?_).and ?_
      · rcases eq_or_ne i j with h | h
        · exact Eventually.of_forall fun d hij => absurd h hij
        · have := dist_pos.2 (hz.ne h)
          filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds (half_pos this))] with d hd _
          linarith
      · filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds (sub_pos.2 hρr))] with d hd
        linarith
    obtain ⟨d, hd', hd⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨d, hd, hd'⟩
  let γ : ∀ j, ContDiffBump (z j) := fun j => ⟨d / 2, d, by linarith, by linarith⟩
  have hγc : ∀ j, HasCompactSupport (γ j) := fun j => (γ j).hasCompactSupport
  have hMex : ∀ j, ∃ M, ∀ b, ‖fderiv ℝ (γ j : ℂ → ℝ) b‖ ≤ M := fun j =>
    (((γ j).contDiff (n := (⊤ : ℕ∞))).continuous_fderiv (by simp)).bounded_above_of_compact_support
      ((hγc j).fderiv ℝ)
  choose M hM using hMex
  set Mt : ℝ := ∑ j, max (M j) 0 + 1 with hMt
  have hMt0 : 0 < Mt := by positivity
  -- the graphs are near their centres
  set e : ℝ := min (min ε (d / 2)) (1 / (2 * Mt)) with he
  have he0 : 0 < e := by positivity
  have hev : ∀ᶠ u in 𝓝 a, ∀ j, ‖z j - σ j u‖ < e := by
    refine eventually_all.2 fun j => ?_
    have hc : ContinuousAt (σ j) a :=
      (hσ j).continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ₁))
    have h := ((tendsto_const_nhds (x := z j)).sub hc.tendsto).norm
    rw [hσa, sub_self, norm_zero] at h
    exact h.eventually (gt_mem_nhds he0)
  obtain ⟨δ', hδ', hσe⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min (δ' / 3) (δ₁ / 4), by positivity, min_le_right _ _, fun δ hδ hδle => ?_⟩
  have hδ2 : 2 * δ < δ' ∧ 2 * δ < δ₁ := by
    constructor <;> linarith [le_trans hδle (min_le_left _ _), le_trans hδle (min_le_right _ _)]
  let β : ContDiffBump a := ⟨δ, 2 * δ, hδ, by linarith⟩
  -- the displacement of each graph, cut off
  let τ : Fin n → ℂ → ℂ := fun j u => β u • (z j - σ j u)
  have hτ : ∀ j, ContDiff ℝ ∞ (τ j) := fun j => by
    refine contDiff_iff_contDiffAt.2 fun u => ?_
    rcases lt_or_ge (dist u a) δ₁ with hu | hu
    · exact β.contDiff.contDiffAt.smul (contDiffAt_const.sub
        ((hσ j).contDiffAt (isOpen_ball.mem_nhds hu)))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_le (continuous_id.dist continuous_const) continuous_const
        : IsClosed {w | dist w a ≤ 2 * δ}).isOpen_compl.mem_nhds
        (show u ∈ {w | dist w a ≤ 2 * δ}ᶜ by simp only [mem_compl_iff, mem_ofPred_eq]; linarith)]
        with w hw
      simp [τ, β.zero_of_le_dist (x := w) (le_of_not_ge hw)]
  have hτe : ∀ j u, ‖τ j u‖ ≤ e := fun j u => by
    by_cases hu : β u = 0
    · simp [τ, hu, he0.le]
    · have hu' : dist u a < 2 * δ := by
        by_contra h
        exact hu (β.zero_of_le_dist (le_of_not_gt h))
      simp only [τ, norm_smul, Real.norm_eq_abs, abs_of_nonneg β.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) β.le_one).trans
        (hσe (hu'.trans hδ2.1) j).le
  let g : ℂ × ℂ → ℂ := fun p => ∑ j, γ j p.1 • τ j p.2
  have hg : ContDiff ℝ ∞ g :=
    ContDiff.sum fun j _ => ((γ j).contDiff.comp contDiff_fst).smul ((hτ j).comp contDiff_snd)
  have hk : ∑ j, max (M j) 0 * e < 1 := by
    rw [← Finset.sum_mul]
    calc (∑ j, max (M j) 0) * e ≤ (∑ j, max (M j) 0) * (1 / (2 * Mt)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ < 1 := by rw [mul_one_div, div_lt_one (by positivity), hMt]; linarith
  obtain ⟨hi, hd'⟩ := injective_fibrePerturbation (g := g) (hg.differentiable (by simp)) hk
    fun p v => by
      have hder : HasFDerivAt (fun t : ℂ => g (t, p.2))
          (∑ j, (fderiv ℝ (γ j : ℂ → ℝ) p.1).smulRight (τ j p.2)) p.1 :=
        HasFDerivAt.fun_sum fun j _ =>
          (((γ j).contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) p.1).hasFDerivAt.smul_const (τ j p.2)
      have hcomp : HasFDerivAt (fun t : ℂ => g (t, p.2))
          ((fderiv ℝ g p).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) p.1 :=
        HasFDerivAt.comp (g := g) p.1 ((hg.differentiable (by simp) (p.1, p.2)).hasFDerivAt)
          ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const p.2 p.1))
      have hv := congrArg (fun A => A v) (hcomp.unique hder)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        sum_apply, ContinuousLinearMap.smulRight_apply] at hv
      rw [hv, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_smul]
      calc ‖fderiv ℝ (γ j : ℂ → ℝ) p.1 v‖ * ‖τ j p.2‖
          ≤ (max (M j) 0 * ‖v‖) * e := mul_le_mul
            (((fderiv ℝ (γ j : ℂ → ℝ) p.1).le_opNorm v).trans
              (mul_le_mul_of_nonneg_right ((hM j p.1).trans (le_max_left _ _)) (norm_nonneg v)))
            (hτe j _) (norm_nonneg _) (by positivity)
        _ = max (M j) 0 * e * ‖v‖ := by ring
  -- exchange the coordinates
  let w : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) := ContinuousLinearEquiv.prodComm ℝ ℂ ℂ
  let S₀ : ℂ × ℂ → ℂ × ℂ := fun p => (p.1 + g p, p.2)
  have hS₀ : ContDiff ℝ ∞ S₀ := (contDiff_fst.add hg).prodMk contDiff_snd
  let S : ℂ × ℂ → ℂ × ℂ := fun q => w (S₀ (w q))
  have hS : ∀ q, S q = (q.1, q.2 + ∑ j, γ j q.2 • τ j q.1) := fun q => rfl
  refine ⟨S, w.contDiff.comp (hS₀.comp w.contDiff), w.injective.comp (hi.comp w.injective),
    fun q => ?_, fun q hq => ?_, fun q => rfl, fun q => ?_, fun j u hu => ?_⟩
  · have hdq : HasFDerivAt S
        ((w : ℂ × ℂ →L[ℝ] ℂ × ℂ).comp ((fderiv ℝ S₀ (w q)).comp (w : ℂ × ℂ →L[ℝ] ℂ × ℂ))) q :=
      w.hasFDerivAt.comp q (((hS₀.differentiable (by simp) _).hasFDerivAt).comp q w.hasFDerivAt)
    rw [hdq.fderiv]
    exact w.injective.comp ((hd' _).comp w.injective)
  · rw [hS]
    refine Prod.ext rfl ?_
    simp only [mem_prod, not_and_or, mem_closedBall, not_le] at hq
    have : ∀ j, γ j q.2 • τ j q.1 = 0 := fun j => by
      rcases hq with hq | hq
      · simp [τ, β.zero_of_le_dist (x := q.1) hq.le]
      · rw [(γ j).zero_of_le_dist (x := q.2), zero_smul]
        show d ≤ dist q.2 (z j)
        have h1 : dist q.2 0 ≤ dist q.2 (z j) + dist (z j) 0 := dist_triangle _ _ _
        rw [dist_zero_right (z j)] at h1
        linarith [hzρ j]
    simp [this]
  · -- at most one bump is active
    rw [hS, add_sub_cancel_left]
    by_cases h : ∃ j, γ j q.2 ≠ 0
    · obtain ⟨j, hj⟩ := h
      have hjd : dist q.2 (z j) < d := by
        by_contra h'
        exact hj ((γ j).zero_of_le_dist (le_of_not_gt h'))
      rw [Finset.sum_eq_single j]
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (γ j).nonneg]
        exact (mul_le_of_le_one_left (norm_nonneg _) (γ j).le_one).trans
          ((hτe j _).trans ((min_le_left _ _).trans (min_le_left _ _)))
      · intro i _ hij
        rw [(γ i).zero_of_le_dist (x := q.2), zero_smul]
        show d ≤ dist q.2 (z i)
        linarith [hdsep i j hij, dist_triangle_left (z i) (z j) q.2]
      · simp
    · simp only [not_exists, ne_eq, not_not] at h
      simp [h, hε.le]
  · rw [hS]
    refine Prod.ext rfl ?_
    have hu' : dist u a ≤ δ := hu
    have hb : dist (σ j u) (z j) ≤ d / 2 := by
      rw [dist_eq_norm, norm_sub_rev]
      exact ((hσe (lt_of_le_of_lt hu' (by linarith [hδ2.1])) j).le.trans
        ((min_le_left _ _).trans (min_le_right _ _)))
    show σ j u + ∑ i, γ i (σ j u) • τ i u = z j
    rw [Finset.sum_eq_single j]
    · simp [τ, β.one_of_mem_closedBall (x := u) hu, (γ j).one_of_mem_closedBall (x := σ j u) hb]
    · intro i _ hij
      rw [(γ i).zero_of_le_dist (x := σ j u), zero_smul]
      show d ≤ dist (σ j u) (z i)
      linarith [hdsep i j hij, dist_triangle_left (z i) (z j) (σ j u)]
    · simp

/-- **The push.**  Let `ρ < r` and `s` be given, and let `a` be small.  Graphs over a
neighbourhood of `a` through distinct points `z j` of norm at most `ρ` are carried by an
injective immersion, which is the identity outside a compact subset of `ball 0 s × ball 0 r`,
to the horizontal discs of radius `R` at these points; the part over a disc of radius `R` comes
only from the small disc about `a`, and far from zero the first coordinate is not decreased. -/
theorem exists_model_push {R s ρ r : ℝ} (hR : 1 < R) (hRs : R < s) (hρ : 0 < ρ) (hρr : ρ < r) :
    ∃ ε > 0, ∀ (a : ℂ), ‖a‖ < ε → ∀ (n : ℕ) (z : Fin n → ℂ), Injective z → (∀ j, ‖z j‖ ≤ ρ) →
      ∀ (σ : Fin n → ℂ → ℂ) (δ₁ : ℝ), 0 < δ₁ → (∀ j, ContDiffOn ℝ ∞ (σ j) (ball a δ₁)) →
        (∀ j, σ j a = z j) →
      ∀ δ₂ > 0, ∃ δ > 0, δ < δ₂ ∧ δ < δ₁ ∧ ∃ (Ψ : ℂ × ℂ → ℂ × ℂ) (K : Set (ℂ × ℂ)),
        ContDiff ℝ ∞ Ψ ∧ Injective Ψ ∧ (∀ q, Injective (fderiv ℝ Ψ q)) ∧ IsCompact K ∧
        K ⊆ ball 0 s ×ˢ ball 0 r ∧ (∀ q ∉ K, Ψ q = q) ∧
        (∀ j, ∀ v : ℂ, ‖v‖ ≤ R → Ψ (a + (δ / R) • v, σ j (a + (δ / R) • v)) = (v, z j)) ∧
        (∀ u b : ℂ, ‖b‖ ≤ ρ → ‖(Ψ (u, b)).1‖ ≤ R → ‖u - a‖ ≤ δ) ∧
        ∀ u b : ℂ, 1 / 2 ≤ ‖u‖ → ‖u‖ ≤ ‖(Ψ (u, b)).1‖ := by
  set ρ₁ : ℝ := (ρ + r) / 2 with hρ₁
  have hρ₁0 : 0 < ρ₁ := by linarith
  have hρρ₁ : ρ < ρ₁ := by linarith
  set r' : ℝ := (ρ₁ + r) / 2 with hr'
  have hρr' : ρ₁ < r' := by linarith
  obtain ⟨εT, hεT, hT⟩ := exists_translation (t := 1 / 4) (ρ := ρ₁) (r' := r') (by norm_num)
    hρ₁0 hρr'
  refine ⟨min εT (1 / 16), by positivity, fun a ha n z hz hzρ σ δ₁ hδ₁ hσ hσa δ₂ hδ₂ => ?_⟩
  obtain ⟨T, hTd, hTi, hTd', hTK, hT2, hTeq⟩ := hT a (ha.trans_le (min_le_left _ _))
  have ha' : ‖a‖ < 1 / 16 := ha.trans_le (min_le_right _ _)
  obtain ⟨δ₀, hδ₀, hδ₀le, hS⟩ := exists_straightening (ρ := ρ) (r' := r') (a := a)
    (by linarith) (sub_pos.2 hρρ₁) hδ₁ hz hzρ hσ hσa
  set δ : ℝ := min δ₀ (min (δ₂ / 2) (1 / 16)) with hδdef
  have hδ : 0 < δ := by positivity
  have hδle₀ : δ ≤ δ₀ := min_le_left _ _
  have hδ16 : δ ≤ 1 / 16 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨S, hSd, hSi, hSd', hSK, hS1, hS2, hSeq⟩ := hS δ hδ hδle₀
  have hL : 1 ≤ R / δ := by
    rw [one_le_div hδ]
    linarith
  obtain ⟨D, K₀, hDd, hDi, hDd', hK₀, hK₀sub, hDK, hD2, hD1, hDeq⟩ :=
    exists_dilation (by linarith : 0 < R) hRs hρ₁0 (by linarith : ρ₁ < r) hL
  set K : Set (ℂ × ℂ) := K₀ ∪ closedBall 0 (1 / 2) ×ˢ closedBall 0 r' with hK
  have hball : closedBall a (2 * δ) ⊆ closedBall (0 : ℂ) (1 / 2) :=
    closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith)
  have hDT : ∀ u b : ℂ, ‖b‖ ≤ ρ₁ → ‖u - a‖ ≤ δ → D (T (u, b)) = ((R / δ) • (u - a), b) := by
    intro u b hb hu
    have hu' : ‖u‖ ≤ 1 / 4 / 2 := by
      linarith [norm_le_insert' u a, norm_sub_rev u a]
    rw [hTeq u b hu' hb, hDeq _ b ?_ hb]
    calc R / δ * ‖u - a‖ ≤ R / δ * δ := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = R := div_mul_cancel₀ R hδ.ne'
  refine ⟨δ, hδ, ?_, ?_, D ∘ T ∘ S, K, hDd.comp (hTd.comp hSd), hDi.comp (hTi.comp hSi),
    injective_fderiv_comp (hDd.differentiable (by simp))
      ((hTd.comp hSd).differentiable (by simp)) hDd'
      (injective_fderiv_comp (hTd.differentiable (by simp)) (hSd.differentiable (by simp))
        hTd' hSd'),
    hK₀.union ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)), ?_, fun q hq => ?_,
    fun j v hv => ?_, fun u b hb hR' => ?_, fun u b hu => ?_⟩
  · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  · exact hδle₀.trans_lt (hδ₀le.trans_lt (by linarith))
  · exact union_subset hK₀sub (prod_mono (closedBall_subset_ball (by linarith))
      (closedBall_subset_ball (by linarith)))
  · simp only [K, mem_union, not_or] at hq
    have h1 : q ∉ closedBall a (2 * δ) ×ˢ closedBall 0 r' := fun h => hq.2 ⟨hball h.1, h.2⟩
    have h2 : q ∉ closedBall (0 : ℂ) (1 / 4) ×ˢ closedBall 0 r' := fun h =>
      hq.2 ⟨closedBall_subset_closedBall (by norm_num) h.1, h.2⟩
    rw [comp_apply, comp_apply, hSK q h1, hTK q h2, hDK q hq.1]
  · set u : ℂ := a + (δ / R) • v with hu
    have hR0 : (0 : ℝ) < R := by linarith
    have hua : ‖u - a‖ ≤ δ := by
      rw [hu, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc δ / R * ‖v‖ ≤ δ / R * R := mul_le_mul_of_nonneg_left hv (by positivity)
        _ = δ := div_mul_cancel₀ δ hR0.ne'
    rw [comp_apply, comp_apply, hSeq j u (by rwa [mem_closedBall, dist_eq_norm]),
      hDT u (z j) ((hzρ j).trans hρρ₁.le) hua, hu, add_sub_cancel_left, smul_smul,
      div_mul_div_cancel₀ hδ.ne', div_self hR0.ne', one_smul]
  · have hR0 : (0 : ℝ) < R := by linarith
    set v := (D (T (S (u, b)))).1 with hv
    have hv' : ‖v‖ ≤ R := hR'
    set b' := (S (u, b)).2 with hb'
    have hb'1 : ‖b'‖ ≤ ρ₁ := by
      linarith [norm_le_insert' b' b, hS2 (u, b), norm_sub_rev b' b]
    set u' : ℂ := a + (δ / R) • v with hu'
    have hua : ‖u' - a‖ ≤ δ := by
      rw [hu', add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc δ / R * ‖v‖ ≤ δ / R * R := mul_le_mul_of_nonneg_left hv' (by positivity)
        _ = δ := div_mul_cancel₀ δ hR0.ne'
    have h2 : D (T (u', b')) = D (T (S (u, b))) := by
      rw [hDT u' b' hb'1 hua, hu', add_sub_cancel_left, smul_smul,
        div_mul_div_cancel₀ hδ.ne', div_self hR0.ne', one_smul]
      exact Prod.ext rfl (by rw [hD2, hT2])
    have h3 : u' = (S (u, b)).1 := congrArg Prod.fst (hTi (hDi h2))
    rw [hS1] at h3
    rwa [← show u' = u from h3]
  · have h1 : (u, b) ∉ closedBall a (2 * δ) ×ˢ closedBall (0 : ℂ) r' := fun h => by
      have := h.1
      rw [mem_closedBall, dist_eq_norm] at this
      linarith [norm_le_insert' u a, norm_sub_rev u a]
    have h2 : (u, b) ∉ closedBall (0 : ℂ) (1 / 4) ×ˢ closedBall (0 : ℂ) r' := fun h => by
      have := mem_closedBall_zero_iff.1 h.1
      simp only at this
      linarith
    rw [comp_apply, comp_apply, hSK _ h1, hTK _ h2]
    exact hD1 (u, b)

end TopologicalFour.TraceSphere
