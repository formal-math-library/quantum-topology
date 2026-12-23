import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.PairSwap
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.EndpointTransport
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.Slab

/-!
# A collapsed pair under a half turn

Let a pair of neighbours turn by the angle `θ s`, where `exp (θ I) = -1`, about its midpoint, the
other points resting. If `G` collapses at the pair to `G'`, the solution along the turn that
starts as `G` arrives as `Y exp (θ I C)`, where `C` is the chord of the pair and `Y` is the
solution of the family with the pair exchanged that collapses to the same `G'`. As a function of
the relative position `u` of the pair the form is `(C / u + ρ u) du` with `ρ` holomorphic, so this
is the moving end point of a tangential solution.
-/

noncomputable section

open Set Filter Topology NormedSpace

namespace Canon.NilpotentODE

open Kontsevich (kzForm gaudin kzForm_eq_half)
open IsInfinitesimalBraidFamily (merge merge_of_ne)

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] {n : ℕ}

/-- On real configurations the complex KZ form is the real one. -/
theorem configForm_eq_kzForm {T : Fin n → Fin n → 𝔸} (hT : IsInfinitesimalBraidFamily T)
    (x v : Fin n → ℝ) :
    configForm T x v = kzForm T Finset.univ (fun a => (x a : ℂ)) fun a => (v a : ℂ) := by
  rw [kzForm_eq_half hT, configForm_apply, ← Complex.coe_smul]
  simp only [dlogSub, ← Complex.coe_smul, Complex.ofReal_div, Complex.ofReal_sub]
  norm_num

omit [NormedAlgebra ℂ 𝔸] in
/-- The family with the strands renamed by a permutation. -/
theorem isInfinitesimalBraidFamily_comp_perm {T : Fin n → Fin n → 𝔸}
    (hT : IsInfinitesimalBraidFamily T) (σ : Equiv.Perm (Fin n)) :
    IsInfinitesimalBraidFamily fun a b => T (σ a) (σ b) where
  symm _ _ := hT.symm _ _
  diag _ := hT.diag _
  disjoint h₁ h₂ h₃ h₄ h₅ h₆ := hT.disjoint (σ.injective.ne h₁) (σ.injective.ne h₂)
    (σ.injective.ne h₃) (σ.injective.ne h₄) (σ.injective.ne h₅) (σ.injective.ne h₆)
  fourTerm h₁ h₂ h₃ := hT.fourTerm (σ.injective.ne h₁) (σ.injective.ne h₂) (σ.injective.ne h₃)

omit [NormedAlgebra ℂ 𝔸] in
/-- Renaming inside clusters does not change the merged family. -/
theorem merge_comp_perm {m : ℕ} {f : Fin n → Fin m} {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ a, f (σ a) = f a) (T : Fin n → Fin n → 𝔸) :
    merge f (fun a b => T (σ a) (σ b)) = merge f T := by
  funext a b
  rcases eq_or_ne a b with rfl | hab
  · simp [merge]
  rw [merge_of_ne _ _ hab, merge_of_ne _ _ hab]
  refine Finset.sum_equiv σ (fun k => by simp [hσ]) fun k _ => ?_
  exact Finset.sum_equiv σ (fun l => by simp [hσ]) fun l _ => rfl

variable (i : Fin n)

/-- The members of the cluster of the pair are the two points of the pair. -/
theorem predAbove_eq_self_iff {a : Fin (n + 1)} :
    i.predAbove a = i ↔ a = i.castSucc ∨ a = i.succ := by
  refine ⟨fun h => ?_, ?_⟩
  · rcases lt_trichotomy i.castSucc a with hlt | heq | hgt
    · exact Or.inr (eq_pair_of_predAbove_eq i ((predAbove_castSucc_pair i).trans h.symm) hlt).2
    · exact Or.inl heq.symm
    · exact absurd (eq_pair_of_predAbove_eq i (h.trans (predAbove_castSucc_pair i).symm) hgt).2
        (Fin.castSucc_lt_succ (i := i)).ne
  · rintro (rfl | rfl)
    exacts [predAbove_castSucc_pair i, predAbove_succ_pair i]

/-- Points outside the pair rest. -/
theorem splitDir_of_predAbove_ne {a : Fin (n + 1)} (h : i.predAbove a ≠ i) : splitDir i a = 0 := by
  rw [ne_eq, predAbove_eq_self_iff, not_or] at h
  simp [splitDir, h.1, h.2]

/-- The configuration in which the pair at `i` has midpoint `p i` and relative position `u`. -/
def turnConfig (p : Fin n → ℝ) (u : ℂ) (a : Fin (n + 1)) : ℂ :=
  (p (i.predAbove a) : ℂ) + u * splitDir i a

/-- At a real relative position this is the opened pair. -/
theorem turnConfig_ofReal (p : Fin n → ℝ) (w : ℝ) (a : Fin (n + 1)) :
    turnConfig i p w a = (splitPair i p w a : ℂ) := by
  simp [turnConfig, splitPair]

/-- At the opposite relative position the two points have changed places. -/
theorem turnConfig_neg (p : Fin n → ℝ) (u : ℂ) (a : Fin (n + 1)) :
    turnConfig i p (-u) a = turnConfig i p u (pairSwap i a) := by
  rw [turnConfig, turnConfig, predAbove_pairSwap]
  rcases eq_or_ne a i.castSucc with rfl | h₁
  · simp [pairSwap, splitDir_castSucc, splitDir_succ]
  rcases eq_or_ne a i.succ with rfl | h₂
  · simp [pairSwap, splitDir_castSucc, splitDir_succ]
  rw [pairSwap, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  simp [splitDir, h₁, h₂]

/-- The regular part of the form at the relative position `u` of the pair. -/
def turnField (T : Fin (n + 1) → Fin (n + 1) → 𝔸) (p : Fin n → ℝ) (u : ℂ) : 𝔸 :=
  (2 : ℂ)⁻¹ • ∑ b with i.predAbove b ≠ i,
    ((turnConfig i p u i.succ - turnConfig i p u b)⁻¹ • T i.succ b -
      (turnConfig i p u i.castSucc - turnConfig i p u b)⁻¹ • T i.castSucc b)

variable {T : Fin (n + 1) → Fin (n + 1) → 𝔸} {p : Fin n → ℝ}

/-- The regular part lies in any space containing the family. -/
theorem turnField_mem {I : Submodule ℂ 𝔸} (hI : ∀ a b, T a b ∈ I) (u : ℂ) :
    turnField i T p u ∈ I :=
  I.smul_mem _ (I.sum_mem fun _ _ => I.sub_mem (I.smul_mem _ (hI _ _)) (I.smul_mem _ (hI _ _)))

/-- The KZ form on a velocity of the relative position: a simple pole and the regular part. -/
theorem kzForm_turnConfig (hT : IsInfinitesimalBraidFamily T) (u v : ℂ) :
    kzForm T Finset.univ (turnConfig i p u) (fun a => v * splitDir i a) =
      (v / u) • pairChord i T + v • turnField i T p u := by
  have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
  have hpair : (Finset.univ.filter fun b => ¬i.predAbove b ≠ i) = {i.castSucc, i.succ} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Finset.mem_insert,
      Finset.mem_singleton, predAbove_eq_self_iff]
  have hd : turnConfig i p u i.succ - turnConfig i p u i.castSucc = u := by
    simp only [turnConfig, predAbove_castSucc_pair, predAbove_succ_pair, splitDir_castSucc,
      splitDir_succ]
    push_cast
    ring
  have hg : ∀ a, gaudin T Finset.univ (turnConfig i p u) a =
      (∑ b with i.predAbove b ≠ i, (turnConfig i p u a - turnConfig i p u b)⁻¹ • T a b) +
        ((turnConfig i p u a - turnConfig i p u i.castSucc)⁻¹ • T a i.castSucc +
          (turnConfig i p u a - turnConfig i p u i.succ)⁻¹ • T a i.succ) := fun a => by
    rw [gaudin, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b => i.predAbove b ≠ i),
      hpair, Finset.sum_pair hne]
  rw [kzForm, Fintype.sum_eq_add i.castSucc i.succ hne fun a ha => by
    simp [splitDir, ha.1, ha.2]]
  rw [hg, hg, sub_self, sub_self, inv_zero, zero_smul, zero_smul, zero_add, add_zero,
    show turnConfig i p u i.castSucc - turnConfig i p u i.succ = -u by linear_combination -hd, hd,
    hT.symm i.succ i.castSucc, turnField, Finset.sum_sub_distrib, splitDir_castSucc, splitDir_succ,
    inv_neg, div_eq_mul_inv, pairChord]
  push_cast
  module

/-- The regular part is holomorphic while the pair keeps clear of the other points. -/
theorem differentiableOn_turnField {u₀ : ℝ} (h : splitPair i p u₀ ∈ clusterDomain i.predAbove) :
    DifferentiableOn ℂ (turnField i T p) (Metric.ball 0 u₀) := by
  have hsep : ∀ u ∈ Metric.ball (0 : ℂ) u₀, ∀ b, i.predAbove b ≠ i → ∀ a, i.predAbove a = i →
      turnConfig i p u a - turnConfig i p u b ≠ 0 := by
    intro u hu b hb a ha h0
    have hre : |u.re| < u₀ := (Complex.abs_re_le_norm u).trans_lt (by simpa using hu)
    rw [abs_lt] at hre
    have e : p i + u.re * splitDir i a = p (i.predAbove b) := by
      have := congrArg Complex.re h0
      simp [turnConfig, ha, splitDir_of_predAbove_ne i hb] at this
      linarith
    have hx : splitPair i p u₀ b = p (i.predAbove b) := by
      simp [splitPair, splitDir_of_predAbove_ne i hb]
    have hl : splitPair i p u₀ i.castSucc = p i - u₀ / 2 := by
      simp only [splitPair, Pi.add_apply, Function.comp_apply, predAbove_castSucc_pair,
        Pi.smul_apply, smul_eq_mul, splitDir_castSucc]
      ring
    have hr : splitPair i p u₀ i.succ = p i + u₀ / 2 := by
      simp only [splitPair, Pi.add_apply, Function.comp_apply, predAbove_succ_pair,
        Pi.smul_apply, smul_eq_mul, splitDir_succ]
      ring
    rcases (predAbove_eq_self_iff i).1 ha with rfl | rfl <;>
      simp only [splitDir_castSucc, splitDir_succ] at e <;>
      rcases lt_or_gt_of_ne hb with hlt | hlt
    all_goals first
      | linarith [h b i.castSucc (by rwa [predAbove_castSucc_pair]), hx, hl]
      | linarith [h i.succ b (by rwa [predAbove_succ_pair]), hx, hr]
  have hz : ∀ a, Differentiable ℂ fun u => turnConfig i p u a := fun a => by
    unfold turnConfig; fun_prop
  have hinv : ∀ b, i.predAbove b ≠ i → ∀ a, i.predAbove a = i → DifferentiableOn ℂ
      (fun u => (turnConfig i p u a - turnConfig i p u b)⁻¹ • T a b) (Metric.ball 0 u₀) :=
    fun b hb a ha => by
      have hd : DifferentiableOn ℂ (fun u => turnConfig i p u a - turnConfig i p u b)
          (Metric.ball 0 u₀) := ((hz a).fun_sub (hz b)).differentiableOn
      exact (hd.fun_inv fun u hu => hsep u hu b hb a ha).smul_const (T a b)
  have hsum : DifferentiableOn ℂ (fun u => ∑ b with i.predAbove b ≠ i,
      ((turnConfig i p u i.succ - turnConfig i p u b)⁻¹ • T i.succ b -
        (turnConfig i p u i.castSucc - turnConfig i p u b)⁻¹ • T i.castSucc b))
      (Metric.ball 0 u₀) := DifferentiableOn.fun_sum fun b hb =>
    (hinv b (Finset.mem_filter.1 hb).2 _ (predAbove_succ_pair i)).sub
      (hinv b (Finset.mem_filter.1 hb).2 _ (predAbove_castSucc_pair i))
  exact hsum.const_smul (2 : ℂ)⁻¹

/-- Exchanging the pair turns the regular part round. -/
theorem turnField_pairExchange (u : ℂ) :
    turnField i (fun a b => T (pairSwap i a) (pairSwap i b)) p u = -turnField i T p (-u) := by
  simp only [turnField, ← smul_neg, ← Finset.sum_neg_distrib, neg_sub]
  refine congrArg _ (Finset.sum_congr rfl fun b hb => ?_)
  have hb' := (Finset.mem_filter.1 hb).2
  rw [ne_eq, predAbove_eq_self_iff, not_or] at hb'
  simp only [turnConfig_neg, pairSwap, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hb'.1 hb'.2]

variable [CompleteSpace 𝔸] {I : Submodule ℂ 𝔸} {N : ℕ} {G : (Fin (n + 1) → ℝ) → 𝔸}
  {G' : (Fin n → ℝ) → 𝔸}

/-- A collapsing solution at the distance `w` is the end of the tangential solution times
`w ^ C` times the limit. -/
theorem eq_segment_mul (hN : IsNilpotentSpace I N) (hT : IsInfinitesimalBraidFamily T)
    (hI : ∀ a b, T a b ∈ I) (hG : IsJointSolutionOn (configForm T) G (orderedConfigs (n + 1)))
    (c : IsCollapse i T G G') (hp : p ∈ orderedConfigs n) {w b : ℝ} (hw : 0 < w) (hb : 1 < b)
    (hdom : splitPair i p (b * w) ∈ clusterDomain i.predAbove) {g : ℝ → 𝔸}
    (hg : IsTangentialSolution (pairChord i T) (segmentRegular (turnField i T p) (w : ℂ)) g b) :
    G (splitPair i p w) = g 1 * (logExp (pairChord i T) w * G' p) := by
  set C := pairChord i T
  have hord : ∀ t ∈ Ioo 0 b, splitPair i p (t * w) ∈ orderedConfigs (n + 1) := fun t ht =>
    splitPair_mem_orderedConfigs i (splitPair_mem_clusterDomain_of_le i hp hdom
      (mul_pos ht.1 hw).le (mul_le_mul_of_nonneg_right ht.2.le hw.le)) (mul_pos ht.1 hw)
  have hsol : IsSolutionOn (poleCoeff C (segmentRegular (turnField i T p) (w : ℂ)))
      (fun t => G (splitPair i p (t * w))) (Ioo 0 b) := fun t ht => by
    refine ((hG _ (hord t ht)).comp_hasDerivAt t ((((hasDerivAt_id' t).mul_const w).smul_const
      (splitDir i)).const_add (p ∘ i.predAbove))).congr_deriv ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply']
    congr 1
    rw [configForm_eq_kzForm hT]
    have e : (fun a => ((splitPair i p (t * w) a : ℝ) : ℂ)) = turnConfig i p ((t * w : ℝ) : ℂ) :=
      funext fun a => (turnConfig_ofReal i p _ a).symm
    rw [show (fun a => (((1 * w) • splitDir i) a : ℂ)) = fun a => (w : ℂ) * splitDir i a from
      funext fun a => by simp, e, kzForm_turnConfig i hT, poleCoeff, segmentRegular]
    have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
    push_cast
    rw [show (w : ℂ) / (t * w) = (t : ℂ)⁻¹ by field_simp]
  have h1 : (1 : ℝ) ∈ Ioo 0 b := ⟨one_pos, hb⟩
  have hlim : Tendsto (fun t => logExp (-C) t * G (splitPair i p (t * w))) (𝓝[>] 0)
      (𝓝 (logExp C w * G' p)) := by
    have h0 : Tendsto (fun t : ℝ => t * w) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by
          exact ((continuous_id'.mul continuous_const).tendsto' (0 : ℝ) 0 (zero_mul w)).mono_left
            nhdsWithin_le_nhds,
        eventually_of_mem self_mem_nhdsWithin fun t ht => mul_pos (mem_Ioi.1 ht) hw⟩
    refine (((c p hp).comp h0).const_mul (logExp C w)).congr'
      (eventually_of_mem self_mem_nhdsWithin fun t ht => ?_)
    simp only [Function.comp_apply, ← mul_assoc, logExp_neg_eq, C]
    rw [logExp, ← exp_smul_add, Real.log_mul (ne_of_gt (mem_Ioi.1 ht)) hw.ne']
    push_cast
    ring_nf
  have hlim' := hg.2.mul_const (logExp C w * G' p)
  rw [one_mul] at hlim'
  have := hsol.logGauge.eqOn hN.pow_eq_bot (hg.1.mul_const (logExp C w * G' p)).logGauge
    (fun u _ => logConj_mem hN (hI _ _) (segmentRegular_mem (turnField_mem i hI) _ u)) isOpen_Ioo
    isPreconnected_Ioo (l := 𝓝[>] 0) (Ioo_mem_nhdsGT (one_pos.trans hb)) hlim
    (hlim'.congr fun u => mul_assoc _ _ _) h1
  simpa [logExp_one, ← mul_assoc, logExp_mul_neg] using congrArg (logExp C 1 * ·) this

/-- A half turn of a collapsed pair: the solution that starts as `G` arrives as the solution of
the exchanged family times `exp (θ I C)`. -/
theorem exists_pairTurn (hN : IsNilpotentSpace I N) (hT : IsInfinitesimalBraidFamily T)
    (hI : ∀ a b, T a b ∈ I) {Y : (Fin (n + 1) → ℝ) → 𝔸}
    (hG : IsJointSolutionOn (configForm T) G (orderedConfigs (n + 1)))
    (hY : IsJointSolutionOn (configForm fun a b => T (pairSwap i a) (pairSwap i b)) Y
      (orderedConfigs (n + 1)))
    (cG : IsCollapse i T G G') (cY : IsCollapse i (fun a b => T (pairSwap i a) (pairSwap i b)) Y G')
    (hp : p ∈ orderedConfigs n) (hC : Commute (pairChord i T) (G' p)) {w : ℝ} (hw : 0 < w)
    (hdom : splitPair i p w ∈ clusterDomain i.predAbove) {θ : ℝ}
    (hθ : Complex.exp (θ * Complex.I) = -1) :
    ∃ F : ℝ → 𝔸, IsSolutionOn (fun s => kzForm T Finset.univ
        (turnConfig i p (w * Complex.exp (θ * s * Complex.I)))
        fun a => w * Complex.exp (θ * s * Complex.I) * (θ * Complex.I) * splitDir i a) F
          (Ioo (-1) 2) ∧
      F 0 = G (splitPair i p w) ∧
      F 1 = Y (splitPair i p w) * exp (((θ : ℂ) * Complex.I) • pairChord i T) := by
  set C := pairChord i T
  obtain ⟨b, hb, hbdom⟩ : ∃ b > (1 : ℝ), splitPair i p (b * w) ∈ clusterDomain i.predAbove := by
    have hc : Continuous fun b : ℝ => splitPair i p (b * w) :=
      (continuous_splitPair i).comp (continuous_const.prodMk (continuous_id.mul continuous_const))
    have := hc.continuousAt.eventually_mem (x := 1)
      (isOpen_clusterDomain.mem_nhds (by simpa using hdom))
    obtain ⟨b, hb, hb'⟩ := ((this.filter_mono (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))).and
      self_mem_nhdsWithin).exists
    exact ⟨b, hb', hb⟩
  set q : ℝ → ℂ := fun s => w * Complex.exp (θ * s * Complex.I)
  set q' : ℝ → ℂ := fun s => q s * (θ * Complex.I)
  have hnorm : ∀ s, ‖q s‖ = w := fun s => by
    simp only [q, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw.le, ← Complex.ofReal_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hseg : ∀ s ∈ Ioo (-1 : ℝ) 2, ∀ t ∈ Ico 0 b, (t : ℂ) * q s ∈ Metric.ball 0 (b * w) :=
    fun s _ t ht => by
      rw [mem_ball_zero_iff, norm_mul, hnorm, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact mul_lt_mul_of_pos_right ht.2 hw
  have hρ := differentiableOn_turnField (T := T) i hbdom
  have hρI : ∀ z, turnField i T p z ∈ I := turnField_mem i hI
  have hex : ∀ s, ∃ g, IsTangentialSolution C (segmentRegular (turnField i T p) (q s)) g b :=
    fun s => exists_isTangentialSolution hN (one_pos.trans hb) (hI _ _)
      (continuousOn_segmentRegular hρ.continuousOn fun t ht => by
        rw [mem_ball_zero_iff, norm_mul, hnorm, Complex.norm_real, Real.norm_of_nonneg ht.1]
        exact mul_lt_mul_of_pos_right ht.2 hw) fun t _ => segmentRegular_mem hρI _ t
  choose g hg using hex
  have hd : ∀ s : ℝ, HasDerivAt (fun r : ℝ => (θ : ℂ) * r * Complex.I) (θ * Complex.I) s :=
    fun s => by simpa using ((hasDerivAt_id s).ofReal_comp.const_mul (θ : ℂ)).mul_const Complex.I
  have hq : ∀ s : ℝ, HasDerivAt q (q' s) s := fun s =>
    ((hd s).cexp.const_mul (w : ℂ)).congr_deriv (by simp only [q', q]; ring)
  have hq0 : ∀ s, q s ≠ 0 := fun s h => hw.ne' (by simpa [h] using (hnorm s).symm)
  have hL : ∀ s ∈ Ioo (-1 : ℝ) 2,
      HasDerivAt (fun r : ℝ => (θ : ℂ) * r * Complex.I) (q' s / q s) s := fun s _ =>
    (hd s).congr_deriv (by simp only [q']; field_simp [hq0 s])
  have hend := isSolutionOn_endpoint hN (hI _ _) hρI Metric.isOpen_ball hρ (fun s _ => hq s)
    (fun s _ => ((hq s).differentiableAt.mul_const (θ * Complex.I)).differentiableWithinAt) hL hb
    hseg (fun s _ => hq0 s) fun s _ => hg s
  refine ⟨fun s => g s 1 * exp (((θ : ℂ) * s * Complex.I) • C) * (logExp C w * G' p),
    fun s hs => ?_, ?_, ?_⟩
  · refine ((hend.mul_const (logExp C w * G' p)) s hs).congr_deriv ?_
    simp only [kzForm_turnConfig i hT, radialCoeff]
    simp [q', q, C]
  · have hq0' : q 0 = (w : ℂ) := by simp [q]
    have := eq_segment_mul i hN hT hI hG cG hp hw hb hbdom (hq0' ▸ hg 0)
    simpa [exp_zero, C] using this.symm
  · set T' := fun a b => T (pairSwap i a) (pairSwap i b)
    have hT' : IsInfinitesimalBraidFamily T' := isInfinitesimalBraidFamily_comp_perm hT _
    have hC' : pairChord i T' = C := by
      simp [T', C, pairChord, pairSwap, hT.symm i.succ]
    have hreg : segmentRegular (turnField i T' p) (w : ℂ) =
        segmentRegular (turnField i T p) (q 1) := by
      funext t
      simp [segmentRegular, T', turnField_pairExchange, q, hθ]
    have := eq_segment_mul i hN hT' (fun a b => hI _ _) hY cY hp hw hb hbdom
      (g := g 1) (by rw [hreg, hC']; exact hg 1)
    rw [hC'] at this
    rw [this]
    have hcomm : Commute (exp (((θ : ℂ) * Complex.I) • C)) (logExp C w * G' p) :=
      (((((Commute.refl C).smul_right _).smul_left _).exp)).mul_right (hC.smul_left _).exp_left
    simp only [Complex.ofReal_one, mul_one]
    rw [mul_assoc, hcomm.eq, ← mul_assoc]

end Canon.NilpotentODE
