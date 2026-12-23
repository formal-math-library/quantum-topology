import Canon.Other.Proofs.Lemmas.Analysis.Fragmentation
import Canon.Other.Proofs.Lemmas.Analysis.SmoothFlow
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.TangentFields
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.TangentField

/-!
# Stability of transversal cuts of a cobordism

A part of a cobordism inside the slab cut out by two functions with values in closed sets, such as
a slice over a disc or the surface over a disc during an interval of time, keeps its shape when
the functions move a little, as long as they are independent on the surface where they reach the
frontiers of their sets: a flow tangent to the surface carries the one part onto the other, near
the identity and frontier to frontier.

## Main statements

* `LinkCobordism.exists_stable_cut`.
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology ContDiff NNReal

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} (S : LinkCobordism L₀ L₁)

/-- Values near the constraints are taken only near the set that they cut out. -/
private lemma exists_margin {g : Fin 2 → SpaceTime → ℝ} (hg : ∀ i, Continuous (g i))
    {D : Fin 2 → Set ℝ} (hD : ∀ i, IsClosed (D i)) {O : Set SpaceTime} (hO : IsOpen O)
    (hsub : ∀ p ∈ S.carrier, (∀ i, g i p ∈ D i) → p ∈ O) :
    ∃ ε > 0, ∀ p ∈ S.carrier, ∀ r : Fin 2 → ℝ, (∀ i, r i ∈ D i ∧ |r i - g i p| ≤ ε) → p ∈ O := by
  by_contra hne
  push Not at hne
  choose p hp r hr hpO using fun m : ℕ => hne ((m : ℝ) + 1)⁻¹ (by positivity)
  obtain ⟨a, ha, φ, hφ, hlim⟩ := S.isCompact.tendsto_subseq hp
  have hε : Tendsto (fun m : ℕ => ((φ m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div, Function.comp_def] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have hi : ∀ i, g i a ∈ D i := fun i => by
    have h0 : Tendsto (fun m => r (φ m) i - g i (p (φ m))) atTop (𝓝 0) :=
      squeeze_zero_norm (fun m => (hr (φ m) i).2) hε
    refine (hD i).mem_of_tendsto (f := fun m => r (φ m) i) (b := atTop) ?_
      (Eventually.of_forall fun m => (hr (φ m) i).1)
    simpa using h0.add (((hg i).tendsto a).comp hlim)
  obtain ⟨m, hm⟩ := (hlim.eventually (hO.mem_nhds (hsub a ha hi))).exists
  exact hpO (φ m) hm

/-- A smooth function with compact support inside an open set that is one near a compact set. -/
private lemma exists_cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K O : Set E} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ IsCompact (tsupport χ) ∧
      tsupport χ ⊆ O ∧ ∃ N, IsOpen N ∧ K ⊆ N ∧ ∀ x ∈ N, χ x = 1 := by
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hK hO hKO
  obtain ⟨ρ, hρ, hρ01, hsupp, hsum⟩ :=
    exists_bumps_sum_eq_one (n := 1) hL (W := fun _ => O) (fun _ => hO)
      fun x hx => mem_iUnion.2 ⟨0, hLO hx⟩
  exact ⟨ρ 0, hρ 0, hρ01 0, (hsupp 0).1, (hsupp 0).2, interior L, isOpen_interior, hKL,
    fun x hx => by simpa using hsum x (interior_subset hx)⟩

variable {g : Fin 2 → SpaceTime → ℝ} {C : Fin 2 → Set ℝ}

/-- Two functions that move a little carry the part of the surface that they cut out along a flow
near the identity, frontier to frontier. -/
theorem exists_stable_cut (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hC : ∀ i, IsClosed (C i))
    (hint : ∀ p ∈ S.carrier, (∀ i, g i p ∈ C i) → p.2 ∈ Ioo (0 : ℝ) 1)
    (hreg : ∀ p ∈ S.carrier, (∀ i, g i p ∈ C i) → ∀ c : Fin 2 → ℝ,
      ∃ v ∈ tangentSpan S.carrier p, ∀ i, g i p ∈ frontier (C i) → fderiv ℝ (g i) p v = c i)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ h : Fin 2 → ℝ × SpaceTime → ℝ, (∀ i, ContDiff ℝ ∞ (h i)) →
      (∀ i x, h i (0, x) = g i x) →
      (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ S.carrier, |fderiv ℝ (h i) (s, x) (1, 0)| ≤ ε ∧
        ∀ v, |fderiv ℝ (h i) (s, x) (0, v) - fderiv ℝ (g i) x v| ≤ ε * ‖v‖) →
      ∃ H : SpaceTime → SpaceTime, Continuous H ∧ InjOn H {p ∈ S.carrier | ∀ i, g i p ∈ C i} ∧
        H '' {p ∈ S.carrier | ∀ i, g i p ∈ C i} = {p ∈ S.carrier | ∀ i, h i (1, p) ∈ C i} ∧
        ∀ x ∈ S.carrier, (∀ i, g i x ∈ C i) → ‖H x - x‖ ≤ η ∧
          ∀ i, g i x ∈ frontier (C i) ↔ h i (1, H x) ∈ frontier (C i) := by
  classical
  set Z : Fin 2 → Set SpaceTime :=
    fun i => {p | p ∈ S.carrier ∧ (∀ j, g j p ∈ C j) ∧ g i p ∈ frontier (C i)}
  have hZ : ∀ i, IsClosed (Z i) := fun i => by
    simp only [Z, ofPred_and, ofPred_forall]
    exact S.isCompact.isClosed.inter ((isClosed_iInter fun j =>
      (hC j).preimage (hg j).continuous).inter (isClosed_frontier.preimage (hg i).continuous))
  have hreg' : ∀ p ∈ S.carrier, ∀ c : Fin 2 → ℝ, ∃ v ∈ tangentSpan S.carrier p,
      ∀ i, p ∈ Z i → fderiv ℝ (g i) p v = c i := fun p hp c => by
    by_cases hX : ∀ j, g j p ∈ C j
    · obtain ⟨v, hv, hv'⟩ := hreg p hp hX c
      exact ⟨v, hv, fun i hi => hv' i hi.2.2⟩
    · exact ⟨0, zero_mem _, fun i hi => absurd hi.2.1 hX⟩
  choose V hVs hV using fun j : Fin 2 =>
    S.exists_tangentField hZ hg hreg' fun i => if i = j then 1 else 0
  set O : Fin 2 → Set SpaceTime := fun i =>
    {x | ∀ j, |fderiv ℝ (g i) x (V j x) - if i = j then 1 else 0| < 1 / 4}
  have hO : ∀ i, IsOpen (O i) := fun i => by
    simp only [O, ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt
      ((((hg i).continuous_fderiv (by simp)).clm_apply (hVs j).continuous).sub
        continuous_const).abs continuous_const
  have hZK : ∀ i, IsCompact (Z i) := fun i =>
    S.isCompact.of_isClosed_subset (hZ i) fun p hp => hp.1
  choose χ hχ hχ01 hχc hχO N hN hZN hχ1 using fun i =>
    exists_cutoff (hZK i) (hO i) fun p hp j => by simp [(hV j p hp.1).2 i hp]
  obtain ⟨ε₀, hε₀, hin⟩ := S.exists_margin (fun i => (hg i).continuous) hC
    (isOpen_Ioo.preimage continuous_snd) hint
  have hD : ∀ i j, IsClosed (update C i (frontier (C i)) j) := fun i j => by
    rcases eq_or_ne j i with rfl | hji
    · simpa using isClosed_frontier
    · simpa [hji] using hC j
  have hfr : ∀ i, ∃ ε > 0, ∀ p ∈ S.carrier, ∀ r : Fin 2 → ℝ,
      (∀ j, r j ∈ update C i (frontier (C i)) j ∧ |r j - g j p| ≤ ε) → p ∈ N i := fun i =>
    S.exists_margin (fun j => (hg j).continuous) (hD i) (hN i) fun p hp hpD =>
      hZN i ⟨hp, fun j => by
        rcases eq_or_ne j i with rfl | hji
        · exact (hC j).frontier_subset (by simpa using hpD j)
        · simpa [hji] using hpD j, by simpa using hpD i⟩
  choose εf hεf hfront using hfr
  obtain ⟨B, hB1, hB⟩ : ∃ B ≥ (1 : ℝ), ∀ j, ∀ x ∈ S.carrier, ‖V j x‖ ≤ B := by
    choose B hB using fun j =>
      S.isCompact.exists_bound_of_continuousOn (hVs j).continuous.continuousOn
    exact ⟨max 1 (max (B 0) (B 1)), le_max_left _ _, fun j x hx => (hB j x hx).trans (by
      fin_cases j <;> simp)⟩
  set ε := min (min ε₀ (min (εf 0) (εf 1))) (min (1 / (12 * B)) (η / (10 * B)))
  have hε : 0 < ε := lt_min (lt_min hε₀ (lt_min (hεf 0) (hεf 1))) (lt_min (by positivity)
    (by positivity))
  have hεi : ∀ i, ε ≤ εf i := fun i => (min_le_left _ _).trans ((min_le_right _ _).trans (by
    fin_cases i <;> simp))
  have hεB : ε * B ≤ 1 / 12 := by
    calc ε * B ≤ 1 / (12 * B) * B := by
          gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
      _ = 1 / 12 := by field_simp
  have hεη : 10 * B * ε ≤ η := by
    calc 10 * B * ε ≤ 10 * B * (η / (10 * B)) := by
          gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
      _ = η := by field_simp
  refine ⟨ε, hε, fun h hh h0 hsmall => ?_⟩
  have hclose : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ S.carrier, |h i (s, x) - g i x| ≤ ε :=
    fun i s hs x hx => by
    have hd : ∀ u, HasDerivAt (fun u => h i (u, x)) (fderiv ℝ (h i) (u, x) (1, 0)) u := fun u =>
      (((hh i).differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt u
        ((hasDerivAt_id u).prodMk (hasDerivAt_const u x))
    have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ => (hd u).hasDerivWithinAt) (fun u hu => (hsmall i u hu x hx).1)
      ⟨le_rfl, zero_le_one⟩ hs
    simp only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1, h0] at this
    exact this.trans (mul_le_of_le_one_right hε.le hs.2)
  -- the equations for the field
  set M : Fin 2 → Fin 2 → ℝ × SpaceTime → ℝ := fun i j q =>
    (if i = j then 1 else 0) + χ i q.2 *
      (fderiv ℝ (h i) q (0, V j q.2) - if i = j then 1 else 0)
  set c : Fin 2 → ℝ × SpaceTime → ℝ := fun i q => -(χ i q.2 * fderiv ℝ (h i) q (1, 0))
  set d : ℝ × SpaceTime → ℝ := fun q => M 0 0 q * M 1 1 q - M 0 1 q * M 1 0 q
  have hDh : ∀ i {f : ℝ × SpaceTime → ℝ × SpaceTime}, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun q => fderiv ℝ (h i) q (f q) := fun i {_} hf =>
    ((hh i).fderiv_right (by simp)).clm_apply hf
  have hM : ∀ i j, ContDiff ℝ ∞ (M i j) := fun i j => contDiff_const.add (((hχ i).comp
    contDiff_snd).mul ((hDh i (contDiff_const.prodMk ((hVs j).comp contDiff_snd))).sub
      contDiff_const))
  have hc : ∀ i, ContDiff ℝ ∞ (c i) := fun i =>
    (((hχ i).comp contDiff_snd).mul (hDh i contDiff_const)).neg
  have hd : ContDiff ℝ ∞ d := ((hM 0 0).mul (hM 1 1)).sub ((hM 0 1).mul (hM 1 0))
  set U : ℝ × SpaceTime → SpaceTime := fun q =>
    ((c 0 q * M 1 1 q - M 0 1 q * c 1 q) / d q) • V 0 q.2 +
      ((M 0 0 q * c 1 q - M 1 0 q * c 0 q) / d q) • V 1 q.2
  have hU : ∀ q, d q ≠ 0 → ContDiffAt ℝ ∞ U q := fun q hq =>
    ((((hc 0).mul (hM 1 1)).sub ((hM 0 1).mul (hc 1))).contDiffAt.div hd.contDiffAt hq).smul
        ((hVs 0).comp contDiff_snd).contDiffAt |>.add
      (((((hM 0 0).mul (hc 1)).sub ((hM 1 0).mul (hc 0))).contDiffAt.div hd.contDiffAt hq).smul
        ((hVs 1).comp contDiff_snd).contDiffAt)
  have hkill : ∀ i q, d q ≠ 0 → χ i q.2 = 1 → fderiv ℝ (h i) q (1, U q) = 0 := fun i q hq h1 => by
    have hsplit : ((1 : ℝ), U q) = (1, 0) + ((c 0 q * M 1 1 q - M 0 1 q * c 1 q) / d q) •
        ((0 : ℝ), V 0 q.2) + ((M 0 0 q * c 1 q - M 1 0 q * c 0 q) / d q) • ((0 : ℝ), V 1 q.2) := by
      simp [U]
    have hMi : ∀ j, fderiv ℝ (h i) q (0, V j q.2) = M i j q := fun j => by simp [M, h1]
    have hci : fderiv ℝ (h i) q (1, 0) = -c i q := by simp [c, h1]
    rw [hsplit, map_add, map_add, map_smul, map_smul, hMi, hMi, hci]
    simp only [smul_eq_mul]
    field_simp
    fin_cases i <;> simp [d] <;> ring
  -- its size on the cobordism
  have hbound : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ S.carrier,
      0 < d (s, x) ∧ ‖U (s, x)‖ ≤ 10 * B * ε := fun s hs x hx => by
    have hMe : ∀ i j, |M i j (s, x) - if i = j then 1 else 0| ≤ 1 / 3 := fun i j => by
      rcases eq_or_ne (χ i x) 0 with h0' | h0'
      · simp [M, h0']
      · have hxO : x ∈ O i := hχO i (subset_closure h0')
        simp only [M, add_sub_cancel_left, abs_mul, abs_of_nonneg (hχ01 i x).1]
        refine (mul_le_of_le_one_left (abs_nonneg _) (hχ01 i x).2).trans ?_
        have h2 := ((hsmall i s hs x hx).2 (V j x)).trans
          (mul_le_mul_of_nonneg_left (hB j x hx) hε.le)
        have h3 := abs_sub_le (fderiv ℝ (h i) (s, x) (0, V j x)) (fderiv ℝ (g i) x (V j x))
          (if i = j then 1 else 0)
        linarith [hxO j]
    have hce : ∀ i, |c i (s, x)| ≤ ε := fun i => by
      simp only [c, abs_neg, abs_mul, abs_of_nonneg (hχ01 i x).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hχ01 i x).2).trans (hsmall i s hs x hx).1
    have e₀ := abs_le.1 (hMe 0 0)
    have e₁ := abs_le.1 (hMe 1 1)
    have o₀ := hMe 0 1
    have o₁ := hMe 1 0
    simp at e₀ e₁ o₀ o₁
    have hprod := abs_le.1 ((abs_mul _ _).le.trans
      (mul_le_mul o₀ o₁ (abs_nonneg _) (by norm_num)))
    have hd3 : 1 / 3 ≤ d (s, x) := by
      simp only [d]
      nlinarith [mul_le_mul (show 2 / 3 ≤ M 0 0 (s, x) by linarith [e₀.1])
        (show 2 / 3 ≤ M 1 1 (s, x) by linarith [e₁.1]) (by norm_num)
        (show 0 ≤ M 0 0 (s, x) by linarith [e₀.1]), hprod.2]
    refine ⟨by linarith, ?_⟩
    have hquot : ∀ a b : ℝ, |a| ≤ 4 / 3 * ε → |b| ≤ 1 / 3 * ε →
        |(a - b) / d (s, x)| ≤ 5 * ε := fun a b ha hb => by
      rw [abs_div, abs_of_pos (show 0 < d (s, x) by linarith), div_le_iff₀ (by linarith)]
      nlinarith [abs_sub a b, mul_le_mul_of_nonneg_left hd3 hε.le]
    have hmul : ∀ a m : ℝ, ∀ r, |a| ≤ ε → |m| ≤ r → |a * m| ≤ r * ε := fun a m r ha hm => by
      rw [abs_mul, mul_comm r]
      exact mul_le_mul ha hm (abs_nonneg _) hε.le
    have hM1 : ∀ {m : ℝ}, -(1 / 3) ≤ m - 1 ∧ m - 1 ≤ 1 / 3 → |m| ≤ 4 / 3 := fun {m} hm =>
      abs_le.2 ⟨by linarith [hm.1], by linarith [hm.2]⟩
    simp only [U]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have a₀ := hquot _ _ (hmul _ _ _ (hce 0) (hM1 (m := M 1 1 (s, x))
      (by constructor <;> linarith)))
      (show |M 0 1 (s, x) * c 1 (s, x)| ≤ 1 / 3 * ε by
        rw [mul_comm]; exact hmul _ _ _ (hce 1) (by linarith))
    have a₁ := hquot _ _ (show |M 0 0 (s, x) * c 1 (s, x)| ≤ 4 / 3 * ε by
        rw [mul_comm]; exact hmul _ _ _ (hce 1) (hM1 (by constructor <;> linarith)))
      (show |M 1 0 (s, x) * c 0 (s, x)| ≤ 1 / 3 * ε by
        rw [mul_comm]; exact hmul _ _ _ (hce 0) (by linarith))
    nlinarith [mul_le_mul a₀ (hB 0 x hx) (norm_nonneg _) (by linarith),
      mul_le_mul a₁ (hB 1 x hx) (norm_nonneg _) (by linarith)]
  -- the flow
  obtain ⟨ζ, hζ, -, hζc, hζd, W, hW, hKW, hζ1⟩ :=
    exists_cutoff (O := {q | d q ≠ 0}) ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod S.isCompact)
      (isOpen_ne_fun hd.continuous continuous_const)
      fun q hq => (hbound q.1 hq.1 q.2 hq.2).1.ne'
  set F : ℝ × SpaceTime → ℝ × SpaceTime := fun q => ζ q • ((1 : ℝ), U q)
  have hF : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.2 fun q => by
    by_cases hq : q ∈ tsupport ζ
    · exact hζ.contDiffAt.smul (contDiffAt_const.prodMk (hU q (hζd hq)))
    · refine (contDiffAt_const (c := (0 : ℝ × SpaceTime))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport ζ).isOpen_compl.mem_nhds hq] with y hy
      simp [F, image_eq_zero_of_notMem_tsupport hy]
  have hFc : HasCompactSupport F := HasCompactSupport.intro hζc fun q hq => by
    simp [F, image_eq_zero_of_notMem_tsupport hq]
  obtain ⟨K, hK⟩ := (hF.of_le (by simp) : ContDiff ℝ 1 F).lipschitzWith_of_hasCompactSupport
    hFc one_ne_zero
  obtain ⟨A, hA⟩ := hFc.exists_bound_of_continuous hF.continuous
  obtain ⟨Φ, hΦc, hΦ0, hΦadd, hΦ⟩ :=
    exists_smoothFlow hK (L := ⟨A, (norm_nonneg _).trans (hA 0)⟩) (fun q => hA q) hF
  -- a trajectory stays in the moving part and keeps to the frontiers
  have key : ∀ s₀ ∈ Icc (0 : ℝ) 1, ∀ y ∈ S.carrier, (∀ i, h i (s₀, y) ∈ C i) →
      ∀ u ∈ Icc (0 : ℝ) 1, (Φ (u - s₀) (s₀, y)).1 = u ∧ (Φ (u - s₀) (s₀, y)).2 ∈ S.carrier ∧
        ∀ i, h i (Φ (u - s₀) (s₀, y)) ∈ C i ∧ (h i (s₀, y) ∈ frontier (C i) →
          h i (Φ (u - s₀) (s₀, y)) ∈ frontier (C i)) := by
    intro s₀ hs₀ y hy hyC
    set δ := fun u => Φ (u - s₀) (s₀, y) with hδdef
    have hδ : ∀ u, HasDerivAt δ (F (δ u)) u := fun u => by
      simpa [hδdef] using (hΦ (s₀, y) (u - s₀)).comp_sub_const u s₀
    have hδc : Continuous δ := continuous_iff_continuousAt.2 fun u => (hδ u).continuousAt
    set T : Set ℝ := {u | (δ u).1 = u ∧ (δ u).2 ∈ S.carrier ∧
      ∀ i, h i (δ u) ∈ C i ∧ (h i (s₀, y) ∈ frontier (C i) → h i (δ u) ∈ frontier (C i))}
    have hclosed : IsClosed T := by
      simp only [T, ofPred_and, ofPred_forall]
      exact (isClosed_eq (continuous_fst.comp hδc) continuous_id).inter
        ((S.isCompact.isClosed.preimage (continuous_snd.comp hδc)).inter (isClosed_iInter fun i =>
          ((hC i).preimage ((hh i).continuous.comp hδc)).inter (isClosed_iInter fun _ =>
            isClosed_frontier.preimage ((hh i).continuous.comp hδc))))
    have hopen : ∀ u ∈ T, u ∈ Icc (0 : ℝ) 1 → ∀ᶠ v in 𝓝 u, v ∈ T := by
      rintro u ⟨hu1, hu2, hu3⟩ hu
      have hq : δ u ∈ W := hKW ⟨by rwa [hu1], hu2⟩
      have hevW : ∀ᶠ v in 𝓝 u, δ v ∈ W := hδc.continuousAt.eventually (hW.mem_nhds hq)
      have hne : ∀ q ∈ W, d q ≠ 0 := fun q hqW =>
        hζd (subset_closure (by simp [hζ1 q hqW]))
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hevW
      have hFW : ∀ v ∈ ball u r, HasDerivAt δ (1, U (δ v)) v := fun v hv => by
        simpa [F, hζ1 _ (hball v hv)] using hδ v
      have htime : ∀ v ∈ ball u r, (δ v).1 = v := fun v hv => by
        have h := (convex_ball u r).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun v => (δ v).1 - v) (C := 0)
          (fun w hw => (((ContinuousLinearMap.fst ℝ ℝ SpaceTime).hasFDerivAt.comp_hasDerivAt w
            (hFW w hw)).sub (hasDerivAt_id w)).hasDerivWithinAt)
          (fun w _ => by simp) (mem_ball_self hr) hv
        simpa [hu1, sub_eq_zero] using h
      have hγ : ∀ v ∈ ball u r, HasDerivAt (fun v => (δ v).2) (U (v, (δ v).2)) v := fun v hv => by
        rw [show (v, (δ v).2) = δ v from Prod.ext (htime v hv).symm rfl]
        exact (ContinuousLinearMap.snd ℝ ℝ SpaceTime).hasFDerivAt.comp_hasDerivAt v (hFW v hv)
      have hu' : (u, (δ u).2) = δ u := Prod.ext hu1.symm rfl
      have hint' : (δ u).2.2 ∈ Ioo (0 : ℝ) 1 := hin _ hu2 (fun i => h i (δ u)) fun i =>
        ⟨(hu3 i).1, (by
          rw [← hu']
          exact (hclose i u hu _ hu2).trans ((min_le_left _ _).trans (min_le_left _ _)))⟩
      have hS := S.eventually_mem_of_tangent (U := U) (γ := fun v => (δ v).2)
        (by rw [hu']; exact (hU _ (hne _ hq)).of_le (by simp)) hint' hu2
        (eventually_of_mem (ball_mem_nhds u hr) hγ)
        (Eventually.of_forall fun q hq' => add_mem (Submodule.smul_mem _ _ (hV 0 _ hq').1)
          (Submodule.smul_mem _ _ (hV 1 _ hq').1))
      have hC' : ∀ i, ∀ᶠ v in 𝓝 u, h i (δ v) ∈ C i ∧
          (h i (s₀, y) ∈ frontier (C i) → h i (δ v) ∈ frontier (C i)) := fun i => by
        by_cases hf : h i (δ u) ∈ frontier (C i)
        · have hNi : (δ u).2 ∈ N i := hfront i _ hu2 (fun j => h j (δ u)) fun j => by
            refine ⟨?_, by rw [← hu']; exact (hclose j u hu _ hu2).trans (hεi i)⟩
            rcases eq_or_ne j i with rfl | hji
            · simpa using hf
            · simpa [hji] using (hu3 j).1
          obtain ⟨r', hr', hball'⟩ := Metric.eventually_nhds_iff_ball.1
            (((continuous_snd.comp hδc).continuousAt.eventually ((hN i).mem_nhds hNi)).and
              (ball_mem_nhds u hr))
          filter_upwards [ball_mem_nhds u hr'] with v hv
          have hconst := (convex_ball u r').norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := fun v => h i (δ v)) (C := 0)
            (fun w hw => ((((hh i).differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt w
              (hFW w (hball' w hw).2)).hasDerivWithinAt)
            (fun w hw => by
              rw [hkill i _ (hne _ (hball w (hball' w hw).2)) (hχ1 i _ (hball' w hw).1), norm_zero])
            (mem_ball_self hr') hv
          rw [show h i (δ v) = h i (δ u) by simpa [sub_eq_zero] using hconst]
          exact ⟨(hC i).frontier_subset hf, fun _ => hf⟩
        · have hi : h i (δ u) ∈ interior (C i) := by
            by_contra h'
            exact hf ⟨subset_closure (hu3 i).1, h'⟩
          filter_upwards [((hh i).continuous.comp hδc).continuousAt.eventually
            (isOpen_interior.mem_nhds hi)] with v hv
          exact ⟨interior_subset hv, fun h' => absurd ((hu3 i).2 h') hf⟩
      filter_upwards [hS, eventually_all.2 hC', ball_mem_nhds u hr] with v hv hvC hv'
      exact ⟨htime v hv', hv, hvC⟩
    have hs₀T : s₀ ∈ T := by simp [T, hδdef, hΦ0, hy, hyC]
    have hclopen : IsClopen (Subtype.val ⁻¹' T : Set (Icc (0 : ℝ) 1)) :=
      ⟨hclosed.preimage continuous_subtype_val, isOpen_iff_mem_nhds.2 fun u hu =>
        continuous_subtype_val.continuousAt.eventually (hopen u hu u.2)⟩
    have := hclopen.eq_univ ⟨⟨s₀, hs₀⟩, hs₀T⟩
    intro u hu
    exact (this.symm.subset (mem_univ (⟨u, hu⟩ : Icc (0 : ℝ) 1)) : (u : ℝ) ∈ T)
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  set H : SpaceTime → SpaceTime := fun x => (Φ 1 (0, x)).2
  set H' : SpaceTime → SpaceTime := fun y => (Φ (-1) (1, y)).2
  have hfwd : ∀ x ∈ S.carrier, (∀ i, g i x ∈ C i) → Φ 1 (0, x) = (1, H x) ∧ H x ∈ S.carrier ∧
      ∀ i, h i (1, H x) ∈ C i ∧ (g i x ∈ frontier (C i) → h i (1, H x) ∈ frontier (C i)) :=
    fun x hx hxC => by
    obtain ⟨h1, h2, h3⟩ := key 0 h01.1 x hx (fun i => by rw [h0]; exact hxC i) 1 h01.2
    simp only [sub_zero, h0] at h1 h2 h3
    have he : Φ 1 (0, x) = (1, H x) := Prod.ext h1 rfl
    exact ⟨he, h2, fun i => by simpa [he] using h3 i⟩
  have hbwd : ∀ y ∈ S.carrier, (∀ i, h i (1, y) ∈ C i) → Φ (-1) (1, y) = (0, H' y) ∧
      H' y ∈ S.carrier ∧ ∀ i, g i (H' y) ∈ C i ∧
        (h i (1, y) ∈ frontier (C i) → g i (H' y) ∈ frontier (C i)) := fun y hy hyC => by
    obtain ⟨h1, h2, h3⟩ := key 1 h01.2 y hy hyC 0 h01.1
    simp only [zero_sub] at h1 h2 h3
    have he : Φ (-1) (1, y) = (0, H' y) := Prod.ext h1 rfl
    exact ⟨he, h2, fun i => by simpa [he, h0] using h3 i⟩
  have hleft : ∀ q, Φ (-1) (Φ 1 q) = q := fun q => by rw [← hΦadd]; simp [hΦ0]
  have hright : ∀ q, Φ 1 (Φ (-1) q) = q := fun q => by rw [← hΦadd]; simp [hΦ0]
  have hback : ∀ x ∈ S.carrier, (∀ i, g i x ∈ C i) → H' (H x) = x := fun x hx hxC => by
    simp [H', ← (hfwd x hx hxC).1, hleft]
  refine ⟨H, continuous_snd.comp (hΦc.continuous.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))), ?_, ?_, ?_⟩
  · exact LeftInvOn.injOn (f₁' := H') fun x hx => hback x hx.1 hx.2
  · refine Subset.antisymm (image_subset_iff.2 fun x hx => ?_) fun y hy => ?_
    · obtain ⟨-, h1, h2⟩ := hfwd x hx.1 hx.2
      exact ⟨h1, fun i => (h2 i).1⟩
    · obtain ⟨he, h1, h2⟩ := hbwd y hy.1 hy.2
      exact ⟨H' y, ⟨h1, fun i => (h2 i).1⟩, by simp [H, ← he, hright]⟩
  intro x hx hxC
  obtain ⟨-, hHS, hHC⟩ := hfwd x hx hxC
  refine ⟨?_, fun i => ⟨(hHC i).2, fun hf => ?_⟩⟩
  · set γ := fun u => (Φ u (0, x)).2
    have hγ : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (U (u, γ u)) (Icc 0 1) u ∧
        γ u ∈ S.carrier := fun u hu => by
      obtain ⟨h1, h2, -⟩ := key 0 h01.1 x hx (fun i => by rw [h0]; exact hxC i) u hu
      simp only [sub_zero] at h1 h2
      have he : Φ u (0, x) = (u, γ u) := Prod.ext h1 rfl
      have hW' : Φ u (0, x) ∈ W := hKW (by rw [he]; exact ⟨hu, h2⟩)
      refine ⟨?_, h2⟩
      have h := (ContinuousLinearMap.snd ℝ ℝ SpaceTime).hasFDerivAt.comp_hasDerivAt u (hΦ (0, x) u)
      simp only [F, hζ1 _ hW', one_smul] at h
      rw [← he]
      exact h.hasDerivWithinAt
    have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => (hγ u hu).1) (fun u hu => (hbound u hu _ (hγ u hu).2).2.trans hεη) h01.1 h01.2
    simpa [γ, H, hΦ0] using h
  · have h := ((hbwd _ hHS fun i => (hHC i).1).2.2 i).2 hf
    rwa [hback x hx hxC] at h

end Canon.LinkCobordism
