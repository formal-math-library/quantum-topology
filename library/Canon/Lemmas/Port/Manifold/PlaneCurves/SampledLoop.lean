import Canon.Lemmas.Port.Manifold.PlaneCurves.PolygonIsotopy
import Canon.Lemmas.Port.Analysis.StableEmbedding

/-!
# Every loop in the plane is isotopic to a rounded triangle

A loop is close in the first derivative to the rounded polygon of a fine sampling, which is
simple, so the smooth Schoenflies theorem for curves follows from the theorem on two ears.
-/

noncomputable section

open Complex Set Filter
open scoped Real Topology ContDiff ComplexConjugate

namespace Port.PlaneCurves

open PlanePolygon

/-- A loop has continuous periodic velocity, with uniform bounds. -/
lemma IsLoop.exists_velocity_bounds {c : ℝ → ℂ} (h : IsLoop c) :
    ∃ m > 0, ∃ L, (∀ t, m ≤ ‖deriv c t‖) ∧ (∀ t, ‖deriv c t‖ ≤ L) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ u v, |u - v| < δ → ‖deriv c u - deriv c v‖ ≤ ε := by
  have hc : Continuous (deriv c) := h.contDiff.continuous_deriv (by simp)
  have hp : Function.Periodic (deriv c) 1 := fun t => by
    rw [← deriv_comp_add_const, show (fun x => c (x + 1)) = c from funext h.periodic]
  obtain ⟨t₀, -, ht₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
    (nonempty_Icc.2 zero_le_one) hc.norm.continuousOn
  obtain ⟨t₁, -, ht₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    (nonempty_Icc.2 zero_le_one) hc.norm.continuousOn
  refine ⟨‖deriv c t₀‖, norm_pos_iff.2 (h.deriv_ne _), ‖deriv c t₁‖, fun t => ?_, fun t => ?_,
    fun ε hε => ?_⟩
  · obtain ⟨y, hy, hy'⟩ := hp.exists_mem_Ico₀ one_pos t
    rw [hy']; exact ht₀ ⟨hy.1, hy.2.le⟩
  · obtain ⟨y, hy, hy'⟩ := hp.exists_mem_Ico₀ one_pos t
    rw [hy']; exact ht₁ ⟨hy.1, hy.2.le⟩
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 2)).uniformContinuousOn_of_continuous hc.continuousOn)
    ε hε
  refine ⟨min δ 1, lt_min hδ one_pos, fun u v huv => ?_⟩
  have h1 := abs_lt.1 (huv.trans_le (min_le_right _ _))
  have a := Int.floor_le v
  have b := Int.lt_floor_add_one v
  rw [← hp.sub_int_mul_eq ⌊v⌋ (x := u), ← hp.sub_int_mul_eq ⌊v⌋ (x := v), mul_one, ← dist_eq_norm]
  refine (hu _ ⟨by linarith, by linarith⟩ _ ⟨by linarith, by linarith⟩ ?_).le
  rw [Real.dist_eq, sub_sub_sub_cancel_right]
  exact huv.trans_le (min_le_left _ _)

/-- The vertices at the `N` equal steps of a curve. -/
def sample (c : ℝ → ℂ) (N : ℕ) (i : ℤ) : ℂ := c (i / N)

/-- The knots at the multiples of `1 / N`. -/
def sampleKnots (N : ℕ) (i : ℤ) : ℝ := (i : ℝ) / N

/-- The sampling knots move by one over each period. -/
lemma sampleKnots_period {N : ℕ} (hN : 0 < N) (i : ℤ) :
    sampleKnots N (i + N) = sampleKnots N i + 1 := by
  have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  simp only [sampleKnots]; push_cast; field_simp

/-- The sampling knots increase. -/
lemma sampleKnots_lt {N : ℕ} (hN : 0 < N) (i : ℤ) : sampleKnots N i < sampleKnots N (i + 1) :=
  div_lt_div_of_pos_right (by exact_mod_cast lt_add_one i) (Nat.cast_pos.2 hN)

/-- Where the velocity is nearly constant the slope of a chord is near it. -/
lemma norm_slope_sample_sub_le {c : ℝ → ℂ} (hc : Differentiable ℝ c) {N : ℕ} (hN : 0 < N) {i : ℤ}
    {v : ℂ} {b : ℝ}
    (hb : ∀ u ∈ Icc (sampleKnots N i) (sampleKnots N (i + 1)), ‖deriv c u - v‖ ≤ b) :
    ‖slope (sample c N) (sampleKnots N) i - v‖ ≤ b := by
  have hlt := sampleKnots_lt hN i
  have hne := (sub_pos.2 hlt).ne'
  have h := norm_sub_sub_smul_le (V := c) hc (s := sampleKnots N i) (t := sampleKnots N (i + 1))
    (b := b) (v := v) (fun u hu => hb u (by rwa [uIcc_of_le hlt.le] at hu))
  have e : slope (sample c N) (sampleKnots N) i - v = (sampleKnots N (i + 1) - sampleKnots N i)⁻¹ •
      (c (sampleKnots N (i + 1)) - c (sampleKnots N i) -
        (sampleKnots N (i + 1) - sampleKnots N i) • v) := by
    rw [smul_sub, inv_smul_smul₀ hne]
    rfl
  rw [e, norm_smul, norm_inv, Real.norm_eq_abs]
  calc _ ≤ |sampleKnots N (i + 1) - sampleKnots N i|⁻¹ *
        (b * |sampleKnots N (i + 1) - sampleKnots N i|) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.2 (abs_nonneg _))
    _ = b := by field_simp

/-- A fine sampling of a loop is a simple polygon. -/
lemma IsLoop.exists_isSimple_sample {c : ℝ → ℂ} (h : IsLoop c) :
    ∃ N₀, ∀ N, N₀ ≤ N → IsSimple N (sample c N) := by
  obtain ⟨m, hm, L, hmv, hLv, hunif⟩ := h.exists_velocity_bounds
  obtain ⟨δ, hδ, hδc⟩ := hunif (m / 2) (half_pos hm)
  have hdiff : Differentiable ℝ c := h.contDiff.differentiable (by simp)
  let K : Set (ℝ × ℝ) := (Icc (-1 : ℝ) 2 ×ˢ Icc (-1 : ℝ) 2) ∩
    ⋂ k : ℤ, {p | δ / 2 ≤ |p.2 - p.1 - k|}
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_iInter fun k => isClosed_le continuous_const (by fun_prop))
  obtain ⟨ρ, hρ, hfar⟩ := hK.exists_forall_le' (a := (0 : ℝ))
    (f := fun p : ℝ × ℝ => ‖c p.2 - c p.1‖)
    (((h.contDiff.continuous.comp continuous_snd).sub
      (h.contDiff.continuous.comp continuous_fst)).norm.continuousOn) fun p hp => by
      refine norm_pos_iff.2 (sub_ne_zero.2 fun e => ?_)
      obtain ⟨k, hk⟩ := h.inj _ _ e.symm
      have := mem_iInter.1 hp.2 k
      simp only [Set.mem_ofPred_eq, hk, add_sub_cancel_left, sub_self, abs_zero] at this
      linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (max (8 / δ) (8 * (|L| + 1) / ρ)) 4)
  refine ⟨N₀, fun N hN => ?_⟩
  have hN' : max (max (8 / δ) (8 * (|L| + 1) / ρ)) 4 < (N : ℝ) :=
    hN₀.trans_le (Nat.cast_le.2 hN)
  have hN4 : (4 : ℝ) < N := (le_max_right _ _).trans_lt hN'
  have hNpos : (0 : ℝ) < N := by linarith
  have hN3 : 3 ≤ N := by
    have : (4 : ℕ) < N := by exact_mod_cast hN4
    omega
  have hNδ : 8 / N < δ := by
    rw [div_lt_iff₀ hNpos, ← div_lt_iff₀' hδ]
    exact ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hN'
  have hNρ : 8 * (|L| + 1) / N < ρ := by
    rw [div_lt_iff₀ hNpos, ← div_lt_iff₀' hρ]
    exact ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hN'
  have hper : ∀ i, sample c N (i + N) = sample c N i := fun i => by
    simp only [sample]
    push_cast
    rw [add_div, div_self hNpos.ne']
    exact h.periodic _
  refine ⟨hN3, hper, fun i j hi0 hin hj0 hjn s hs t ht he => ?_⟩
  have hperk : ∀ i k : ℤ, ∀ r, pt (sample c N) (i + k * N) r = pt (sample c N) i r := by
    intro i k r
    have hv : ∀ i, sample c N (i + k * N) = sample c N i := fun i => by
      simp only [sample]
      push_cast
      rw [add_div, mul_div_assoc, div_self hNpos.ne']
      exact h.periodic.int_mul k _
    simp only [pt, add_right_comm i (k * (N : ℤ)) 1, hv]
  -- a point of the sampled polygon is near the curve at the same time
  have hnear : ∀ (i : ℤ) (s : ℝ), s ∈ Ico (0 : ℝ) 1 →
      ‖pt (sample c N) i s - c ((i + s) / N)‖ ≤ 2 * |L| / N := by
    intro i s hs
    have hlip : ∀ a b : ℝ, ‖c b - c a‖ ≤ |L| * |b - a| := fun a b => by
      have := Convex.norm_image_sub_le_of_norm_deriv_le (f := c) (s := (univ : Set ℝ))
        (fun x _ => hdiff x) (fun x _ => (hLv x).trans (le_abs_self L)) convex_univ
        (mem_univ a) (mem_univ b)
      simpa [Real.norm_eq_abs] using this
    have e : pt (sample c N) i s - c ((i + s) / N) =
        (c (i / N) - c ((i + s) / N)) + (s : ℂ) * (c ((i + 1) / N) - c (i / N)) := by
      simp [pt, sample]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    have h1 := hlip (((i : ℝ) + s) / N) ((i : ℝ) / N)
    have h2 := hlip ((i : ℝ) / N) (((i : ℝ) + 1) / N)
    rw [← sub_div, abs_div, abs_of_pos hNpos, sub_add_cancel_left, abs_neg,
      abs_of_nonneg hs.1] at h1
    rw [← sub_div, abs_div, abs_of_pos hNpos, add_sub_cancel_left, abs_one] at h2
    have h3 : |L| * (s / N) ≤ |L| / N := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith [abs_nonneg L, hs.2]) hNpos.le
    rw [mul_div_assoc, two_mul]
    have h4 : s * ‖c (((i : ℝ) + 1) / N) - c ((i : ℝ) / N)‖ ≤ |L| / N := by
      calc _ ≤ 1 * (|L| * (1 / N)) :=
            mul_le_mul hs.2.le h2 (norm_nonneg _) zero_le_one
        _ = _ := by ring
    linarith
  obtain ⟨k, hk⟩ : ∃ k : ℤ, |((j : ℝ) + t) / N - ((i : ℝ) + s) / N - k| < δ / 2 := by
    by_contra hc
    push Not at hc
    have hmem : ∀ (a : ℤ) (r : ℝ), 0 ≤ a → a < N → r ∈ Ico (0 : ℝ) 1 →
        ((a : ℝ) + r) / N ∈ Icc (-1 : ℝ) 2 := fun a r h0 h1 hr => by
      have a0 : (0 : ℝ) ≤ a := Int.cast_nonneg h0
      have a1 : (a : ℝ) < N := by exact_mod_cast h1
      exact ⟨by linarith [div_nonneg (add_nonneg a0 hr.1) hNpos.le],
        by rw [div_le_iff₀ hNpos]; linarith [hr.2]⟩
    have := hfar (((i : ℝ) + s) / N, ((j : ℝ) + t) / N)
      ⟨⟨hmem i s hi0 hin hs, hmem j t hj0 hjn ht⟩, mem_iInter.2 hc⟩
    have h1 := hnear i s hs
    have h2 := hnear j t ht
    rw [← he] at h2
    have hb : ‖c (((j : ℝ) + t) / N) - c (((i : ℝ) + s) / N)‖ ≤ 4 * |L| / N := by
      calc _ = ‖(pt (sample c N) i s - c (((i : ℝ) + s) / N)) -
            (pt (sample c N) i s - c (((j : ℝ) + t) / N))‖ := by rw [sub_sub_sub_cancel_left]
        _ ≤ _ := (norm_sub_le _ _).trans
            ((add_le_add h1 h2).trans (le_of_eq (by ring)))
    have : 4 * |L| / N < ρ := lt_of_le_of_lt
      (div_le_div_of_nonneg_right (by nlinarith [abs_nonneg L]) hNpos.le) hNρ
    linarith
  -- near times are told apart by the projection on one velocity
  set j' : ℤ := j - k * N with hj'
  have he' : pt (sample c N) i s = pt (sample c N) j' t := by
    rw [he, ← hperk j' k, hj', sub_add_cancel]
  set v := deriv c ((i : ℝ) / N) with hv
  let F : ℤ → ℝ → ℝ := fun a r => (conj v * pt (sample c N) a r).re
  have hFpos : ∀ a : ℤ, |((a : ℝ) - i) / N| ≤ δ / 2 + 2 / N →
      0 < (conj v * (sample c N (a + 1) - sample c N a)).re := by
    intro a ha
    have hsl : ‖slope (sample c N) (sampleKnots N) a - v‖ ≤ m / 2 := by
      refine norm_slope_sample_sub_le hdiff (by omega) fun u hu => hδc _ _ ?_
      simp only [sampleKnots] at hu
      push_cast at hu
      have e1 : (a : ℝ) / N - (i : ℝ) / N = ((a : ℝ) - i) / N := (sub_div _ _ _).symm
      have e2 : ((a : ℝ) + 1) / N = (a : ℝ) / N + 1 / N := add_div _ _ _
      have e3 : (8 : ℝ) / N = 2 * (1 / N) + 6 * (1 / N) := by ring
      have e4 : (2 : ℝ) / N = 2 * (1 / N) := by ring
      have : (0 : ℝ) < 1 / N := by positivity
      rw [abs_lt]
      obtain ⟨h1, h2⟩ := abs_le.1 ha
      constructor <;> linarith [hu.1, hu.2]
    have hv0 : m ≤ ‖v‖ := hmv _
    have hre : 0 < (conj v * slope (sample c N) (sampleKnots N) a).re := by
      have e : conj v * slope (sample c N) (sampleKnots N) a =
          ((‖v‖ ^ 2 : ℝ) : ℂ) + conj v * (slope (sample c N) (sampleKnots N) a - v) := by
        rw [mul_sub, mul_comm (conj v) v, mul_conj, normSq_eq_norm_sq]; ring
      rw [e, add_re, ofReal_re]
      have := (abs_le.1 (abs_re_le_norm (conj v * (slope (sample c N) (sampleKnots N) a - v)))).1
      rw [norm_mul, Complex.norm_conj] at this
      nlinarith [norm_nonneg v]
    have hgap := sub_pos.2 (sampleKnots_lt (show 0 < N by omega) a)
    rw [PlanePolygon.slope, mul_smul_comm, Complex.smul_re, smul_eq_mul] at hre
    exact pos_of_mul_pos_right hre (inv_nonneg.2 hgap.le)
  have hFlin : ∀ a r, F a r = F a 0 + r * (conj v * (sample c N (a + 1) - sample c N a)).re := by
    intro a r
    simp only [F, pt, mul_add, add_re, ofReal_zero, zero_mul,
      show conj v * ((r : ℂ) * (sample c N (a + 1) - sample c N a)) =
        (r : ℂ) * (conj v * (sample c N (a + 1) - sample c N a)) by ring, re_ofReal_mul]
    simp
  have hFnext : ∀ a, F a 1 = F (a + 1) 0 := fun a => by simp [F, pt]
  have hk' : |((j' : ℝ) + t - i - s) / N| < δ / 2 := by
    have : ((j' : ℝ) + t - i - s) / N = ((j : ℝ) + t) / N - ((i : ℝ) + s) / N - k := by
      rw [hj']; push_cast; field_simp; ring
    rwa [this]
  have hkey : ∀ a b : ℤ, ∀ p q : ℝ, p ∈ Ico (0 : ℝ) 1 → q ∈ Ico (0 : ℝ) 1 → a < b →
      (∀ e, a ≤ e → e ≤ b → |((e : ℝ) - i) / N| ≤ δ / 2 + 2 / N) → F a p < F b q := by
    intro a b p q hp hq hab hwin
    have step : ∀ e, a ≤ e → e ≤ b → F e 0 < F e 1 := fun e h1 h2 => by
      rw [hFlin e 1, one_mul]; linarith [hFpos e (hwin e h1 h2)]
    have chain : ∀ d : ℕ, a + 1 + d ≤ b → F (a + 1) 0 ≤ F (a + 1 + d) 0 := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        intro hd
        have := step (a + 1 + d) (by omega) (by push_cast at hd; omega)
        rw [hFnext] at this
        push_cast at hd
        have h2 := ih (by omega)
        push_cast
        rw [← add_assoc]
        linarith
    obtain ⟨d, hd⟩ := Int.le.dest (show a + 1 ≤ b by omega)
    have h1 := chain d hd.le
    rw [hd] at h1
    have hfa : F a p < F (a + 1) 0 := by
      rw [← hFnext, hFlin a p, hFlin a 1]
      nlinarith [hFpos a (hwin a le_rfl hab.le), hp.2]
    have hfb : F b 0 ≤ F b q := by
      rw [hFlin b q]
      nlinarith [hFpos b (hwin b hab.le le_rfl), hq.1]
    linarith
  have hwin : ∀ e : ℤ, (i ≤ e ∧ e ≤ j') ∨ (j' ≤ e ∧ e ≤ i) →
      |((e : ℝ) - i) / N| ≤ δ / 2 + 2 / N := by
    intro e he
    rw [abs_div, abs_of_pos hNpos] at hk' ⊢
    rw [div_lt_iff₀ hNpos] at hk'
    rw [div_le_iff₀ hNpos, add_mul, div_mul_cancel₀ _ hNpos.ne']
    have : |((e : ℝ) - i)| ≤ |(j' : ℝ) - i| := by
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1' : (i : ℝ) ≤ e := Int.cast_le.2 h1
        have h2' : (e : ℝ) ≤ j' := Int.cast_le.2 h2
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · have h1' : (j' : ℝ) ≤ e := Int.cast_le.2 h1
        have h2' : (e : ℝ) ≤ i := Int.cast_le.2 h2
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
    obtain ⟨a1, a2⟩ := abs_lt.1 hk'
    obtain ⟨hs0, hs1⟩ := hs
    obtain ⟨ht0, ht1⟩ := ht
    have : |(j' : ℝ) - i| ≤ δ / 2 * N + 2 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have hF : F i s = F j' t := by simp [F, he']
  rcases lt_trichotomy i j' with hlt | heq | hgt
  · exact absurd hF (hkey i j' s t hs ht hlt fun e h1 h2 => hwin e (.inl ⟨h1, h2⟩)).ne
  · subst heq
    have hpos := hFpos (j - k * N) (by rw [sub_self, zero_div, abs_zero]; positivity)
    rw [hFlin (j - k * N) s, hFlin (j - k * N) t] at hF
    have hst : s = t := mul_right_cancel₀ hpos.ne' (by linarith)
    have hk0 : k = 0 := by
      have h1 : -1 < k := by nlinarith
      have h2 : k < 1 := by nlinarith
      omega
    exact ⟨by rw [hj', hk0]; ring, hst⟩
  · exact absurd hF.symm (hkey j' i t s ht hs hgt fun e h1 h2 => hwin e (.inr ⟨h1, h2⟩)).ne

/-- The rounded standard triangles are isotopic for all small scales. -/
lemma standard_scale_exists (b : Bool) : ∃ κ > 0, ∀ κ' ∈ Ioc (0 : ℝ) κ, ∀ κ'' ∈ Ioc (0 : ℝ) κ,
    LoopIsotopic (roundedLoop (standardTriangle b) standardKnots κ')
      (roundedLoop (standardTriangle b) standardKnots κ'') :=
  exists_isotopic_of_family (P := fun _ => standardTriangle b) (T := fun _ => standardKnots)
    (fun _ => contDiff_const) (fun _ => contDiff_const) (fun _ _ => standardTriangle_isSimple b)
    (fun _ i => by simp only [standardKnots]; push_cast; ring)
    fun _ _ i => by simp only [standardKnots]; push_cast; linarith

/-- One of the two standard loops: a rounded triangle in either direction. -/
def standardLoop (b : Bool) : ℝ → ℂ :=
  roundedLoop (standardTriangle b) standardKnots (standard_scale_exists b).choose

/-- Every smooth embedded closed curve in the plane is isotopic to a standard one. -/
theorem IsLoop.exists_isotopic_standard {c : ℝ → ℂ} (h : IsLoop c) :
    ∃ b, LoopIsotopic c (standardLoop b) := by
  obtain ⟨m, hm, L, hmv, hLv, hunif⟩ := h.exists_velocity_bounds
  obtain ⟨N₀, hsimp⟩ := h.exists_isSimple_sample
  obtain ⟨ε, hε, hstab⟩ := exists_pos_forall_injective (W := ℂ) (C := fun _ : Fin 1 => c)
    (w := fun _ => 0) (Γ := ⊥) (by simp) (r := 1) one_pos
    (fun g hg _ => AddSubgroup.mem_bot.1 hg) (fun _ => h.contDiff.of_le (by simp))
    (fun _ => AddSubgroup.zero_mem _) (fun _ t => by simpa using h.periodic t)
    (fun _ => h.deriv_ne) (fun i j s t e => ⟨Subsingleton.elim _ _, by
      obtain ⟨k, hk⟩ := h.inj s t (sub_eq_zero.1 (AddSubgroup.mem_bot.1 e)).symm
      exact ⟨k, hk⟩⟩)
  obtain ⟨δ, hδ, hδc⟩ := hunif (min ε (m / 2)) (lt_min hε (half_pos hm))
  obtain ⟨N, hN⟩ := exists_nat_gt (max (max (N₀ : ℝ) (4 / δ)) (max 4 (20 * (|L| + 1) / ε)))
  have hNN₀ : N₀ ≤ N := by
    exact_mod_cast ((le_max_left _ _).trans (le_max_left _ _)).trans hN.le
  have hNpos : (0 : ℝ) < N :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4)
      (((le_max_left _ _).trans (le_max_right _ _)).trans hN.le)
  have hNn : 0 < N := Nat.cast_pos.1 hNpos
  have hNδ : 4 / N < δ := by
    rw [div_lt_iff₀ hNpos, ← div_lt_iff₀' hδ]
    exact ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hN
  have hNε : 20 * (|L| + 1) / N < ε := by
    rw [div_lt_iff₀ hNpos, ← div_lt_iff₀' hε]
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hN
  obtain ⟨b, κ₁, hκ₁, hiso⟩ := PlanePolygon.exists_isotopic_standard (hsimp N hNN₀)
    (sampleKnots_period hNn)
    (sampleKnots_lt hNn)
  obtain ⟨hκb0, hκb⟩ := (standard_scale_exists b).choose_spec
  set κ := min κ₁ (1 / (4 * (N : ℝ))) with hκdef
  set κ' := min κ₁ (standard_scale_exists b).choose with hκ'def
  have hκ : 0 < κ := lt_min hκ₁ (by positivity)
  have hκ' : 0 < κ' := lt_min hκ₁ hκb0
  refine ⟨b, (LoopIsotopic.trans ?_ ((hiso κ ⟨hκ, min_le_left _ _⟩ κ' ⟨hκ', min_le_left _ _⟩).trans
    (hκb κ' ⟨hκ', min_le_right _ _⟩ _ ⟨hκb0, le_rfl⟩)))⟩
  set P := sample c N
  set T := sampleKnots N
  have hk : IsKnots N T κ := ⟨hκ, hNn, sampleKnots_period hNn, fun i => by
    have : κ ≤ 1 / (4 * (N : ℝ)) := min_le_right _ _
    have e : T (i + 1) - T i = 1 / N := by simp only [T, sampleKnots]; push_cast; ring
    have e' : 1 / (4 * (N : ℝ)) = 1 / N / 4 := by ring
    rw [e]; linarith⟩
  set V := roundedLoop P T κ with hV
  have hVd : ContDiff ℝ ∞ V :=
    (contDiff_roundedLoop (X := ℝ) (P := fun _ => P) (T := fun _ => T) (κ := fun _ => κ)
      (fun _ => contDiff_const) (fun _ => contDiff_const) contDiff_const fun _ => hk).comp
      ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)
  have hVp : Function.Periodic V 1 := hk.roundedLoop_periodic P (hsimp N hNN₀).periodic
  have hclose : ∀ t, ‖V t - c t‖ ≤ ε ∧ ‖deriv V t - deriv c t‖ ≤ min ε (m / 2) := by
    intro t
    obtain ⟨j, h1, h2⟩ := hk.exists_reach t
    have hstep : ∀ i : ℤ, T (i + 1) = T i + 1 / N := fun i => by
      simp only [T, sampleKnots]; push_cast; ring
    have e1 := hstep (j - 1)
    have e2 := hstep j
    rw [sub_add_cancel] at e1
    have hn1 : (0 : ℝ) < 1 / N := by positivity
    have e4 : (4 : ℝ) / N = 4 * (1 / N) := by ring
    have htj : |t - T j| ≤ 1 / N := by
      rw [abs_le]; constructor <;> linarith
    have hA : ∀ i : ℤ, (i = j - 1 ∨ i = j) →
        ‖slope P T i - deriv c t‖ ≤ min ε (m / 2) := by
      intro i hi
      refine norm_slope_sample_sub_le (h.contDiff.differentiable (by simp)) hNn fun u hu =>
        hδc _ _ ?_
      obtain ⟨a, b'⟩ := abs_le.1 htj
      change u ∈ Icc (T i) (T (i + 1)) at hu
      rw [hstep] at hu
      rw [abs_lt]
      rcases hi with rfl | rfl <;> constructor <;> linarith [hu.1, hu.2]
    refine ⟨?_, ?_⟩
    · rw [hV, hk.roundedLoop_eq P h1.le h2.le, knotCorner]
      have hb : ∀ i, ‖slope P T i‖ ≤ |L| := fun i => by
        simpa using norm_slope_sample_sub_le (h.contDiff.differentiable (by simp)) hNn
          (v := 0) (b := |L|) (i := i) fun u _ => by simpa using (hLv u).trans (le_abs_self L)
      have hlip : ‖P j - c t‖ ≤ |L| * (1 / N) := by
        have := Convex.norm_image_sub_le_of_norm_deriv_le (f := c) (s := (univ : Set ℝ))
          (fun x _ => h.contDiff.differentiable (by simp) x)
          (fun x _ => (hLv x).trans (le_abs_self L)) convex_univ (mem_univ t) (mem_univ (T j))
        refine this.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg L))
        rwa [Real.norm_eq_abs, abs_sub_comm]
      have hramp : |κ * edgeRamp ((t - T j) / κ)| ≤ 2 * (1 / N) := by
        rw [abs_mul, abs_of_pos hκ, abs_of_nonneg (edgeRamp_nonneg _)]
        have hb' := (abs_le.1 (edgeRamp_sub_max_le ((t - T j) / κ))).2
        have hm' : max ((t - T j) / κ) 0 ≤ 1 / N / κ :=
          max_le (div_le_div_of_nonneg_right (abs_le.1 htj).2 hκ.le) (by positivity)
        have := mul_le_mul_of_nonneg_left (show edgeRamp ((t - T j) / κ) ≤ 1 / N / κ + 1 / 4 by
          linarith) hκ.le
        rw [mul_add, mul_div_cancel₀ _ hκ.ne'] at this
        have hκN : κ ≤ 1 / (4 * (N : ℝ)) := min_le_right _ _
        have e' : 1 / (4 * (N : ℝ)) = 1 / N / 4 := by ring
        linarith
      have n2 : ‖(t - T j) • slope P T (j - 1)‖ ≤ 1 / N * |L| := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul htj (hb _) (norm_nonneg _) (by positivity)
      have n3 : ‖(κ * edgeRamp ((t - T j) / κ)) • (slope P T j - slope P T (j - 1))‖ ≤
          2 * (1 / N) * (2 * |L|) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul hramp ((norm_sub_le _ _).trans (by linarith [hb j, hb (j - 1)]))
          (norm_nonneg _) (by positivity)
      calc _ = ‖(P j - c t) + (t - T j) • slope P T (j - 1) +
            (κ * edgeRamp ((t - T j) / κ)) • (slope P T j - slope P T (j - 1))‖ := by
            congr 1; abel
        _ ≤ |L| * (1 / N) + 1 / N * |L| + 2 * (1 / N) * (2 * |L|) :=
            (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hlip n2)) n3)
        _ = 6 * |L| / N := by ring
        _ ≤ 20 * (|L| + 1) / N :=
            div_le_div_of_nonneg_right (by linarith [abs_nonneg L]) hNpos.le
        _ ≤ ε := hNε.le
    · rw [hV, (hk.hasDerivAt_roundedLoop P h1 h2).deriv]
      obtain ⟨w0, w1⟩ := cornerWeight_mem_Icc ((t - T j) / κ)
      set w := cornerWeight ((t - T j) / κ)
      calc _ = ‖(1 - w) • (slope P T (j - 1) - deriv c t) + w • (slope P T j - deriv c t)‖ := by
            congr 1; module
        _ ≤ (1 - w) * min ε (m / 2) + w * min ε (m / 2) := by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
            · exact mul_le_mul_of_nonneg_left (hA _ (.inl rfl)) (by linarith)
            · exact mul_le_mul_of_nonneg_left (hA _ (.inr rfl)) w0
        _ = _ := by ring
  let Φ : ℝ → ℝ → ℂ := fun s t => c t + (s : ℂ) * (V t - c t)
  have hΦ : ContDiff ℝ ∞ (Function.uncurry Φ) :=
    (h.contDiff.comp contDiff_snd).add ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
      ((hVd.comp contDiff_snd).sub (h.contDiff.comp contDiff_snd)))
  have hΦd : ∀ s t, HasDerivAt (Φ s) (deriv c t + (s : ℂ) * (deriv V t - deriv c t)) t :=
    fun s t => ((h.contDiff.differentiable (by simp) t).hasDerivAt).add
      ((((hVd.differentiable (by simp) t).hasDerivAt).sub
        (h.contDiff.differentiable (by simp) t).hasDerivAt).const_mul _)
  have := LoopIsotopic.of_family hΦ fun s hs => by
    have hsm : ∀ z : ℂ, ‖(s : ℂ) * z‖ ≤ ‖z‖ := fun z => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    refine ⟨hΦ.comp (contDiff_const.prodMk contDiff_id),
      fun t => by simp [Φ, h.periodic t, hVp t], fun t t' e => ?_, fun t e => ?_⟩
    · refine (hstab (fun _ => Φ s) (fun _ x => (hΦd s x).differentiableAt)
        (fun _ x => by simp [Φ, h.periodic x, hVp x]) (fun _ x => ?_) 0 0 t t'
        (by simp [e])).2
      refine ⟨?_, ?_⟩
      · simp only [Φ, add_sub_cancel_left]
        exact (hsm _).trans (hclose x).1
      · rw [(hΦd s x).deriv, add_sub_cancel_left]
        exact (hsm _).trans ((hclose x).2.trans (min_le_left _ _))
    · rw [(hΦd s t).deriv] at e
      have h1 : ‖deriv c t‖ ≤ m / 2 := by
        rw [eq_neg_of_add_eq_zero_left e, norm_neg]
        exact (hsm _).trans ((hclose t).2.trans (min_le_right _ _))
      linarith [hmv t]
  have e0 : Φ 0 = c := funext fun t => by simp [Φ]
  have e1 : Φ 1 = V := funext fun t => by simp [Φ]
  rwa [e0, e1] at this

end Port.PlaneCurves

end
