import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.Loop
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.RoundedLoop
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.Ears

/-!
# Rounded simple polygons are loops

In a compact family of simple polygons all corners can be rounded at one scale so that the loops
stay embedded with nonzero velocity.
-/

noncomputable section

open Complex Set Filter
open scoped Real Topology ContDiff ComplexConjugate

namespace Canon.PlanePolygon

/-- The rounded ramp is within a quarter of the sharp one. -/
lemma edgeRamp_sub_max_le (x : ℝ) : |edgeRamp x - max x 0| ≤ 1 / 4 := by
  rcases le_total x (-(1 / 4)) with h | h
  · rw [edgeRamp_of_le h, max_eq_right (by linarith)]; norm_num
  rcases le_total (1 / 4) x with h' | h'
  · rw [edgeRamp_of_ge h', max_eq_left (by linarith)]; norm_num
  obtain ⟨⟨a, b⟩, -, -⟩ := edgeRamp_mem_Icc (abs_le.2 ⟨h, h'⟩)
  rw [abs_le]
  constructor <;> linarith [le_max_right x 0, le_max_left x 0,
    max_le (le_edgeRamp x) (edgeRamp_nonneg x)]

/-- The velocity direction that increases along both of two vectors not opposite. -/
lemma exists_positive_functional {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ r : ℝ, r < 0 → a ≠ (r : ℂ) * b) :
    ∃ e : ℂ, 0 < (conj e * a).re ∧ 0 < (conj e * b).re := by
  have key : ∀ {a b : ℂ}, a ≠ 0 → b ≠ 0 → (∀ r : ℝ, r < 0 → a ≠ (r : ℂ) * b) →
      0 < (conj (a / (‖a‖ : ℂ) + b / (‖b‖ : ℂ)) * a).re := by
    intro a b ha hb h
    have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
    have hnb : 0 < ‖b‖ := norm_pos_iff.2 hb
    have hab : -(‖a‖ * ‖b‖) < (conj b * a).re := by
      have h1 : |(conj b * a).re| ≤ ‖a‖ * ‖b‖ := by
        refine (abs_re_le_norm _).trans (le_of_eq ?_)
        rw [norm_mul, Complex.norm_conj, mul_comm]
      refine (abs_le.1 h1).1.lt_of_ne fun e => ?_
      have h2 : (conj b * a).im = 0 := by
        have h3 : normSq (conj b * a) = (‖a‖ * ‖b‖) ^ 2 := by
          rw [normSq_eq_norm_sq, norm_mul, Complex.norm_conj, mul_comm ‖b‖]
        rw [normSq_apply, ← e] at h3
        nlinarith
      have h4 : conj b * a = ((-(‖a‖ * ‖b‖) : ℝ) : ℂ) :=
        Complex.ext (by simpa using e.symm) (by simpa using h2)
      refine h (-(‖a‖ / ‖b‖)) (neg_lt_zero.2 (div_pos hna hnb)) ?_
      refine mul_left_cancel₀ ((map_ne_zero (starRingEnd ℂ)).2 hb) ?_
      rw [h4]
      have hbb : conj b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, mul_conj, normSq_eq_norm_sq]
      calc ((-(‖a‖ * ‖b‖) : ℝ) : ℂ) = ((-(‖a‖ / ‖b‖) : ℝ) : ℂ) * ((‖b‖ ^ 2 : ℝ) : ℂ) := by
            rw [← ofReal_mul]; congr 1; field_simp
        _ = _ := by rw [← hbb]; ring
    have e1 : (conj (a / (‖a‖ : ℂ) + b / (‖b‖ : ℂ)) * a).re =
        ‖a‖ + (conj b * a).re / ‖b‖ := by
      rw [map_add, map_div₀, map_div₀, conj_ofReal, conj_ofReal, add_mul, div_mul_eq_mul_div,
        div_mul_eq_mul_div, add_re, div_ofReal_re, div_ofReal_re, mul_comm (conj a) a, mul_conj,
        ofReal_re, normSq_eq_norm_sq]
      field_simp
    rw [e1]
    have : -‖a‖ < (conj b * a).re / ‖b‖ := by
      rw [lt_div_iff₀ hnb]; linarith
    linarith
  refine ⟨a / (‖a‖ : ℂ) + b / (‖b‖ : ℂ), key ha hb h, ?_⟩
  rw [add_comm]
  exact key hb ha fun r hr e => h r⁻¹ (inv_lt_zero.2 hr) (by
    rw [e, ofReal_inv, inv_mul_cancel_left₀ (ofReal_ne_zero.2 hr.ne)])

/-- A family of simple polygons with knots, over the unit interval, can be rounded at one scale. -/
theorem exists_isLoop_roundedLoop {n : ℕ} {P : ℝ → ℤ → ℂ} {T : ℝ → ℤ → ℝ}
    (hP : ∀ i, Continuous fun s => P s i) (hT : ∀ i, Continuous fun s => T s i)
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, IsSimple n (P s)) (hper : ∀ s i, T s (i + n) = T s i + 1)
    (hmono : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, T s i < T s (i + 1)) :
    ∃ κ₀ > 0, ∀ κ ∈ Ioc 0 κ₀, ∀ s ∈ Icc (0 : ℝ) 1,
      IsKnots n (T s) κ ∧ PlaneCurves.IsLoop (roundedLoop (P s) (T s) κ) := by
  classical
  have hn3 : 3 ≤ n := (hs 0 (by simp)).three_le
  have hnpos : (0 : ℤ) < n := by omega
  have hTmul : ∀ s i k, T s (i + k * n) = T s i + (k : ℤ) := by
    intro s i k
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih => rw [add_mul, one_mul, ← add_assoc, hper, ih]; push_cast; ring
    | pred k ih =>
      have := hper s (i + (-(k : ℤ) - 1) * n)
      rw [show i + (-(k : ℤ) - 1) * n + n = i + -(k : ℤ) * n by ring, ih] at this
      push_cast at this ⊢
      linarith
  have hmod : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ∃ r : Fin n, ∃ k : ℤ, i = (r : ℤ) + k * n ∧
      T s i = T s r + k ∧ T s (i + 1) = T s ((r : ℤ) + 1) + k ∧
      P s i = P s r ∧ P s (i + 1) = P s ((r : ℤ) + 1) := by
    intro s hs' i
    obtain ⟨r, hr⟩ : ∃ r : Fin n, ((r : ℕ) : ℤ) = i % n :=
      ⟨⟨(i % (n : ℤ)).toNat, by
          have := Int.emod_lt_of_pos i hnpos
          omega⟩, Int.toNat_of_nonneg (Int.emod_nonneg _ hnpos.ne')⟩
    have hi : i = (r : ℤ) + (i / (n : ℤ)) * n := by rw [hr]; exact (Int.emod_add_ediv_mul _ _).symm
    refine ⟨r, i / n, hi, ?_, ?_, ?_, ?_⟩
    · conv_lhs => rw [hi, hTmul]
    · conv_lhs => rw [hi, add_right_comm, hTmul]
    · conv_lhs => rw [hi, (hs s hs').apply_add_mul]
    · conv_lhs => rw [hi, add_right_comm, (hs s hs').apply_add_mul]
  obtain ⟨g, hg, hgap⟩ : ∃ g > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, g ≤ T s (i + 1) - T s i := by
    have hb : ∀ r : Fin n, ∃ g > 0, ∀ s ∈ Icc (0 : ℝ) 1, g ≤ T s ((r : ℤ) + 1) - T s r := fun r =>
      isCompact_Icc.exists_forall_le' ((hT _).sub (hT _)).continuousOn
        fun s hs' => sub_pos.2 (hmono s hs' _)
    choose g hg hgr using hb
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    refine ⟨Finset.univ.inf' Finset.univ_nonempty g, (Finset.lt_inf'_iff _).2 fun r _ => hg r,
      fun s hs' i => ?_⟩
    obtain ⟨r, k, -, e1, e2, -, -⟩ := hmod s hs' i
    rw [e1, e2, add_sub_add_right_eq_sub]
    exact (Finset.inf'_le _ (Finset.mem_univ r)).trans (hgr r s hs')
  obtain ⟨M, hM⟩ : ∃ M, ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ‖slope (P s) (T s) i‖ ≤ M := by
    have hc : ∀ r : Fin n, ContinuousOn (fun s => slope (P s) (T s) r) (Icc 0 1) := fun r => by
      show ContinuousOn (fun s => (T s ((r : ℤ) + 1) - T s r)⁻¹ • (P s ((r : ℤ) + 1) - P s r)) _
      exact (((hT _).sub (hT _)).continuousOn.inv₀ fun s hs' =>
        (sub_pos.2 (hmono s hs' _)).ne').smul ((hP _).sub (hP _)).continuousOn
    obtain ⟨M, hM⟩ := ((finite_univ (α := Fin n)).isCompact_biUnion fun r _ =>
      isCompact_Icc.image_of_continuousOn (hc r)).isBounded.exists_norm_le
    refine ⟨M, fun s hs' i => ?_⟩
    obtain ⟨r, k, -, e1, e2, e3, e4⟩ := hmod s hs' i
    have : slope (P s) (T s) i = slope (P s) (T s) r := by
      simp only [slope, e1, e2, e3, e4, add_sub_add_right_eq_sub]
    rw [this]
    exact hM _ (mem_iUnion₂.2 ⟨r, mem_univ r, s, hs', rfl⟩)
  -- points of the polygon far apart in time are far apart
  obtain ⟨ρ, hρ, hfar⟩ : ∃ ρ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j : ℤ, ∀ a ∈ Icc (0 : ℝ) 1,
      ∀ b ∈ Icc (0 : ℝ) 1,
      (∀ m : ℤ, g / 2 ≤ |(T s j + b * (T s (j + 1) - T s j)) -
          (T s i + a * (T s (i + 1) - T s i)) - m|) →
      ρ ≤ ‖pt (P s) i a - pt (P s) j b‖ := by
    let τ : ℤ → ℝ → ℝ → ℝ := fun i s a => T s i + a * (T s (i + 1) - T s i)
    let K : Fin n × Fin n → Set (ℝ × ℝ × ℝ) := fun q =>
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩
        ⋂ m : ℤ, {p | g / 2 ≤ |τ q.2 p.1 p.2.2 - τ q.1 p.1 p.2.1 - m|}
    have hτ : ∀ i, Continuous fun p : ℝ × ℝ => τ i p.1 p.2 := fun i =>
      ((hT _).comp continuous_fst).add
        (continuous_snd.mul (((hT _).comp continuous_fst).sub ((hT _).comp continuous_fst)))
    have hK : ∀ q, IsCompact (K q) := fun q => by
      refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
        (isClosed_iInter fun m => ?_)
      exact isClosed_le continuous_const ((((hτ _).comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).sub ((hτ _).comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).sub continuous_const).abs
    have hf : ∀ q : Fin n × Fin n, ∃ ρ > 0, ∀ p ∈ K q,
        ρ ≤ ‖pt (P p.1) q.1 p.2.1 - pt (P p.1) q.2 p.2.2‖ := by
      intro q
      refine (hK q).exists_forall_le' ?_ ?_
      · have hpt : ∀ i, Continuous fun p : ℝ × ℝ => pt (P p.1) i p.2 := fun i => by
          unfold pt
          exact ((hP _).comp continuous_fst).add ((continuous_ofReal.comp continuous_snd).mul
            (((hP _).comp continuous_fst).sub ((hP _).comp continuous_fst)))
        exact ((((hpt _).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).sub
          ((hpt _).comp
            (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).norm).continuousOn
      rintro ⟨s, a, b⟩ ⟨⟨hs', ha, hb⟩, hm⟩
      dsimp only at hs' ha hb ⊢
      refine norm_pos_iff.2 (sub_ne_zero.2 fun e => ?_)
      have hno : ∀ m : ℤ, τ q.2 s b - τ q.1 s a ≠ m := fun m e' => by
        have h0 := mem_iInter.1 hm m
        simp only [Set.mem_ofPred_eq, e', sub_self, abs_zero] at h0
        linarith
      have hS := hs s hs'
      rcases ha.2.eq_or_lt with rfl | ha1 <;> rcases hb.2.eq_or_lt with rfl | hb1
      all_goals simp only [τ] at hno
      · have e' : P s ((q.1 : ℤ) + 1) = P s ((q.2 : ℤ) + 1) := by simpa [pt] using e
        obtain ⟨c, hc⟩ := hS.dvd_of_apply_eq e'
        refine hno c ?_
        rw [show (q.2 : ℤ) + 1 = (q.1 : ℤ) + 1 + c * n by linarith, hTmul]
        ring
      · have e' : pt (P s) ((q.1 : ℤ) + 1) 0 = pt (P s) q.2 b := by simpa [pt] using e
        obtain ⟨⟨c, hc⟩, rfl⟩ := hS.pt_inj (by simp) ⟨hb.1, hb1⟩ e'
        refine hno c ?_
        rw [show (q.2 : ℤ) = (q.1 : ℤ) + 1 + c * n by linarith, hTmul]
        ring
      · have e' : pt (P s) q.1 a = pt (P s) ((q.2 : ℤ) + 1) 0 := by simpa [pt] using e
        obtain ⟨⟨c, hc⟩, rfl⟩ := hS.pt_inj ⟨ha.1, ha1⟩ (by simp) e'
        refine hno c ?_
        rw [show (q.2 : ℤ) + 1 = (q.1 : ℤ) + c * n by linarith, hTmul]
        ring
      · obtain ⟨⟨c, hc⟩, rfl⟩ := hS.pt_inj ⟨ha.1, ha1⟩ ⟨hb.1, hb1⟩ e
        refine hno c ?_
        rw [show (q.2 : ℤ) = (q.1 : ℤ) + c * n by linarith, add_right_comm _ (c * (n : ℤ)) 1,
          hTmul, hTmul]
        ring
    choose ρ hρ hρf using hf
    have : Nonempty (Fin n × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
    refine ⟨Finset.univ.inf' Finset.univ_nonempty ρ, (Finset.lt_inf'_iff _).2 fun q _ => hρ q,
      fun s hs' i j a ha b hb hm => ?_⟩
    obtain ⟨r, k, -, e1, e2, e3, e4⟩ := hmod s hs' i
    obtain ⟨r', k', -, f1, f2, f3, f4⟩ := hmod s hs' j
    rw [show pt (P s) i a = pt (P s) r a by simp only [pt, e3, e4],
      show pt (P s) j b = pt (P s) r' b by simp only [pt, f3, f4]]
    refine (Finset.inf'_le _ (Finset.mem_univ (r, r'))).trans
      (hρf (r, r') (s, a, b) ⟨⟨hs', ha, hb⟩, mem_iInter.2 fun m => ?_⟩)
    have := hm (m + k' - k)
    simp only [e1, e2, f1, f2] at this
    simp only [Set.mem_ofPred_eq, τ]
    refine this.trans (le_of_eq ?_)
    push_cast
    congr 1
    ring
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp) 0)
  set κ₀ : ℝ := min (g / 8) (ρ / (2 * M + 2)) with hκ₀
  refine ⟨κ₀, lt_min (by linarith) (by positivity), fun κ hκ s hs' => ?_⟩
  have hκg : 8 * κ ≤ g := by linarith [hκ.2.trans (min_le_left _ _)]
  have hκρ : κ * (2 * M + 2) ≤ ρ := (le_div_iff₀ (by positivity)).1 (hκ.2.trans (min_le_right _ _))
  have hk : IsKnots n (T s) κ :=
    ⟨hκ.1, by omega, hper s, fun i => by linarith [hgap s hs' i, hκ.1]⟩
  refine ⟨hk, ?_⟩
  have hS := hs s hs'
  have hne : ∀ i, slope (P s) (T s) i ≠ 0 := fun i => by
    refine smul_ne_zero (inv_ne_zero (sub_pos.2 (hmono s hs' i)).ne') (sub_ne_zero.2 fun e => ?_)
    obtain ⟨d, hd⟩ := hS.dvd_of_apply_eq e
    have h1 : d < 0 := by nlinarith
    nlinarith
  have hnotopp : ∀ j, ∀ r : ℝ, r < 0 →
      slope (P s) (T s) (j - 1) ≠ (r : ℂ) * slope (P s) (T s) j := by
    intro j r hr e
    have hd1 := sub_pos.2 (hmono s hs' (j - 1))
    have hd2 := sub_pos.2 (hmono s hs' j)
    rw [sub_add_cancel] at hd1
    simp only [slope, sub_add_cancel, Complex.real_smul] at e
    set α : ℝ := (T s j - T s (j - 1))⁻¹ with hα
    set β : ℝ := (T s (j + 1) - T s j)⁻¹ with hβ
    have hα0 : 0 < α := inv_pos.2 hd1
    have hβ0 : 0 < β := inv_pos.2 hd2
    -- the two edges at `j` would point the same way from it
    have hcr : cross (P s (j - 1) - P s j) (P s (j + 1) - P s j) = 0 := by
      have hre := congrArg Complex.re e
      have him := congrArg Complex.im e
      simp at hre him
      have : α * cross (P s (j - 1) - P s j) (P s (j + 1) - P s j) = 0 := by
        simp only [cross, sub_re, sub_im]
        linear_combination -((P s (j + 1)).im - (P s j).im) * hre +
          ((P s (j + 1)).re - (P s j).re) * him
      exact (mul_eq_zero.1 this).resolve_left hα0.ne'
    obtain ⟨q, hq, he⟩ := hS.exists_neg_of_cross_eq_zero hcr
    have hsub : P s j - P s (j - 1) ≠ 0 := sub_ne_zero.2 fun e' => by
      obtain ⟨d, hd⟩ := hS.dvd_of_apply_eq e'
      have h1 : d < 0 := by nlinarith
      nlinarith
    have e2 : ((α + r * β * q : ℝ) : ℂ) * (P s j - P s (j - 1)) = 0 := by
      push_cast
      rw [he] at e
      linear_combination e
    rcases mul_eq_zero.1 e2 with h | h
    · have h' := ofReal_eq_zero.1 h
      nlinarith [mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hr hβ0) hq]
    · exact hsub h
  have hclose : ∀ t, ∃ i : ℤ, ∃ a ∈ Icc (0 : ℝ) 1, T s i + a * (T s (i + 1) - T s i) = t ∧
      ‖roundedLoop (P s) (T s) κ t - pt (P s) i a‖ ≤ κ * M / 2 := by
    intro t
    obtain ⟨i, h1, h2⟩ := hk.exists_index t
    have hd := sub_pos.2 (hmono s hs' i)
    set a := (t - T s i) / (T s (i + 1) - T s i) with ha
    have ht : T s i + a * (T s (i + 1) - T s i) = t := by rw [ha, div_mul_cancel₀ _ hd.ne']; ring
    have hpt : pt (P s) i a = P s i + (t - T s i) • slope (P s) (T s) i := by
      simp only [pt, slope, ha, Complex.real_smul]
      push_cast
      ring
    refine ⟨i, a, ⟨div_nonneg (sub_nonneg.2 h1) hd.le, by rw [ha, div_le_one hd]; linarith⟩, ht, ?_⟩
    have bound : ∀ j (x : ℝ), x = t - T s j →
        ‖knotCorner (P s) (T s) κ j t - (P s j + x • slope (P s) (T s) (j - 1) +
          (max x 0) • (slope (P s) (T s) j - slope (P s) (T s) (j - 1)))‖ ≤ κ * M / 2 := by
      rintro j x rfl
      rw [knotCorner, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
      have h3 : |κ * edgeRamp ((t - T s j) / κ) - max (t - T s j) 0| ≤ κ * (1 / 4) := by
        have : max (t - T s j) 0 = κ * max ((t - T s j) / κ) 0 := by
          rw [mul_max_of_nonneg _ _ hκ.1.le, mul_div_cancel₀ _ hκ.1.ne', mul_zero]
        rw [this, ← mul_sub, abs_mul, abs_of_pos hκ.1]
        exact mul_le_mul_of_nonneg_left (edgeRamp_sub_max_le _) hκ.1.le
      have h4 : ‖slope (P s) (T s) j - slope (P s) (T s) (j - 1)‖ ≤ 2 * M :=
        (norm_sub_le _ _).trans (by linarith [hM s hs' j, hM s hs' (j - 1)])
      calc _ ≤ κ * (1 / 4) * (2 * M) :=
            mul_le_mul h3 h4 (norm_nonneg _) (mul_nonneg hκ.1.le (by norm_num))
        _ = _ := by ring
    have g1 := hgap s hs' i
    have g0 := hgap s hs' (i - 1)
    have g2 := hgap s hs' (i + 1)
    rw [sub_add_cancel] at g0
    have hκ0 := hκ.1
    by_cases hhalf : t - T s i ≤ T s (i + 1) - t
    · rw [hk.roundedLoop_eq _ (j := i) (by linarith) (by linarith)]
      convert bound i _ rfl using 3
      rw [hpt, max_eq_left (by linarith)]
      module
    · rw [hk.roundedLoop_eq _ (j := i + 1) (by rw [add_sub_cancel_right]; linarith) (by linarith)]
      convert bound (i + 1) _ rfl using 3
      rw [hpt, max_eq_right (by linarith), zero_smul, add_zero, add_sub_cancel_right]
      simp only [slope, Complex.real_smul]
      have : (T s (i + 1) : ℂ) - T s i ≠ 0 := sub_ne_zero.2 fun e => by
        linarith [Complex.ofReal_inj.1 e]
      push_cast
      field_simp
      ring
  have hlocal : ∀ a b : ℝ, a < b → b - a < g / 2 →
      roundedLoop (P s) (T s) κ a ≠ roundedLoop (P s) (T s) κ b := by
    intro a b hab hba
    obtain ⟨i, h1, h2⟩ := hk.exists_index a
    obtain ⟨j, hj1, hj2⟩ : ∃ j, T s (j - 1) + κ < a ∧ b < T s (j + 1) - κ := by
      have g1 := hgap s hs' i
      have g0 := hgap s hs' (i - 1)
      have g2 := hgap s hs' (i + 1)
      rw [sub_add_cancel] at g0
      have hκ0 := hκ.1
      by_cases hb : b < T s (i + 1) - κ
      · exact ⟨i, by linarith, hb⟩
      · exact ⟨i + 1, by rw [add_sub_cancel_right]; linarith, by linarith⟩
    obtain ⟨e, he1, he2⟩ := exists_positive_functional (hne (j - 1)) (hne j) (hnotopp j)
    let f : ℝ → ℝ := fun t => (conj e * roundedLoop (P s) (T s) κ t).re
    have hf : ∀ t ∈ Icc a b, HasDerivAt f
        ((conj e * ((1 - cornerWeight ((t - T s j) / κ)) • slope (P s) (T s) (j - 1) +
          cornerWeight ((t - T s j) / κ) • slope (P s) (T s) j)).re) t := fun t ht =>
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
        ((hk.hasDerivAt_roundedLoop (P s) (by linarith [ht.1]) (by linarith [ht.2])).const_mul _))
    have hpos : ∀ t ∈ interior (Icc a b), 0 < deriv f t := fun t ht => by
      rw [(hf t (interior_subset ht)).deriv]
      obtain ⟨w0, w1⟩ := cornerWeight_mem_Icc ((t - T s j) / κ)
      rw [mul_add, mul_smul_comm, mul_smul_comm, add_re, Complex.smul_re, Complex.smul_re,
        smul_eq_mul, smul_eq_mul]
      rcases w0.eq_or_lt with h0 | h0
      · rw [← h0]; simpa using he1
      · nlinarith
    have hlt := strictMonoOn_of_deriv_pos (convex_Icc a b)
      (fun t ht => (hf t ht).continuousAt.continuousWithinAt) hpos (left_mem_Icc.2 hab.le)
      (right_mem_Icc.2 hab.le) hab
    intro h
    simp [f, h] at hlt
  refine ⟨?_, hk.roundedLoop_periodic _ hS.periodic, ?_, ?_⟩
  · exact (contDiff_roundedLoop (X := ℝ) (P := fun _ => P s) (T := fun _ => T s)
      (κ := fun _ => κ) (fun _ => contDiff_const) (fun _ => contDiff_const) contDiff_const
      fun _ => hk).comp
        ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)
  · intro t t' he
    obtain ⟨i, a, ha, hat, hai⟩ := hclose t
    obtain ⟨j, b, hb, hbt, hbj⟩ := hclose t'
    obtain ⟨m, hm⟩ : ∃ m : ℤ, |t' - t - m| < g / 2 := by
      by_contra hc
      push Not at hc
      have h1 := hfar s hs' i j a ha b hb (by rw [hat, hbt]; exact hc)
      rw [← he] at hbj
      have h2 : ‖pt (P s) i a - pt (P s) j b‖ ≤ κ * M := by
        calc _ = ‖(roundedLoop (P s) (T s) κ t - pt (P s) j b) -
              (roundedLoop (P s) (T s) κ t - pt (P s) i a)‖ := by rw [sub_sub_sub_cancel_left]
          _ ≤ _ := (norm_sub_le _ _).trans (by linarith)
      nlinarith [hκ.1]
    refine ⟨m, ?_⟩
    have hper' := (hk.roundedLoop_periodic _ hS.periodic).sub_int_mul_eq m (x := t')
    rw [mul_one] at hper'
    rw [abs_lt] at hm
    rcases lt_trichotomy (t' - m) t with h | h | h
    · exact absurd (hper'.trans he.symm) (hlocal _ _ h (by linarith))
    · linarith
    · exact absurd (he.trans hper'.symm) (hlocal _ _ h (by linarith))
  · intro t
    obtain ⟨j, h1, h2⟩ := hk.exists_reach t
    rw [(hk.hasDerivAt_roundedLoop (P s) h1 h2).deriv]
    intro h0
    obtain ⟨e, he1, he2⟩ := exists_positive_functional (hne (j - 1)) (hne j) (hnotopp j)
    have := congrArg (fun z => (conj e * z).re) h0
    simp only [mul_add, mul_smul_comm, add_re, Complex.smul_re, smul_eq_mul, mul_zero,
      zero_re] at this
    obtain ⟨w0, w1⟩ := cornerWeight_mem_Icc ((t - T s j) / κ)
    rcases w0.eq_or_lt with hw | hw
    · rw [← hw] at this; linarith
    · nlinarith

end Canon.PlanePolygon

end
