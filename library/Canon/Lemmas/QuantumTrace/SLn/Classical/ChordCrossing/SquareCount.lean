/-
The parity of the meetings of two chords of the closed unit disc from the turn of their ends.
-/
import Canon.Lemmas.ContinuousLog.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Counting transversal meetings on the square

For two chords `u`, `v` of the disc the difference `u s - v t` vanishes on the square exactly at
the meetings, there to first order like a linear isomorphism.  Divided by these linear parts it
has a logarithm on the square; each linear part turns once round zero along the boundary, and
along each side of the square the difference stays in a half plane.  So the parity of the number
of meetings is given by the logarithms of the ratios at the corners.

## Main statements

* `Surface.IsDiscChordPair.neg_one_pow_ncard`: the parity from `endsTurn`.
* `Surface.exp_half_turn`, `exp_half_turn_eq_one`: the turn of four ratios.
-/

open Set Filter Asymptotics
open scoped Topology ComplexConjugate
open Complex (log exp slitPlane)

noncomputable section

namespace Surface

/-- The turn of `u s - v t` along the boundary of the square, from the ends `a₀`, `a₁` of `u` and
`b₀`, `b₁` of `v`. -/
def endsTurn (a₀ a₁ b₀ b₁ : ℂ) : ℂ :=
  log ((a₁ - b₀) / (a₀ - b₀)) + log ((a₁ - b₁) / (a₁ - b₀)) + log ((a₀ - b₁) / (a₁ - b₁)) +
    log ((a₀ - b₀) / (a₀ - b₁))

/-- The turn of four numbers round zero as a multiple of a whole turn, with the bounds from the
signs of the single turns. -/
private theorem exists_int_turn {z : Fin 4 → ℂ} (hne : ∀ k, (conj (z k) * z (k + 1)).im ≠ 0) :
    ∃ n : ℤ, exp ((∑ k, log (z (k + 1) / z k)) / 2) = (-1) ^ n ∧
      (2 * (n : ℝ) < ∑ k, if 0 < (conj (z k) * z (k + 1)).im then (1 : ℝ) else 0) ∧
      (∑ k, if 0 < (conj (z k) * z (k + 1)).im then (1 : ℝ) else 0) - 4 < 2 * (n : ℝ) := by
  have hz : ∀ k, z k ≠ 0 := fun k h => hne k (by simp [h])
  have hz0 := hz 0; have hz1 := hz 1; have hz2 := hz 2; have hz3 := hz 3
  set r : Fin 4 → ℂ := fun k => z (k + 1) / z k with hr
  have him : ∀ k, (r k).im = (conj (z k) * z (k + 1)).im / Complex.normSq (z k) := fun k => by
    simp only [hr, Complex.div_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hexp : exp (∑ k, log (r k)) = 1 := by
    rw [Complex.exp_sum, Finset.prod_congr rfl fun k _ =>
      Complex.exp_log (div_ne_zero (hz (k + 1)) (hz k))]
    simp only [Fin.prod_univ_four]
    simp [show (3 : Fin 4) + 1 = 0 from rfl, show (2 : Fin 4) + 1 = 3 from rfl,
      show (1 : Fin 4) + 1 = 2 from rfl, show (0 : Fin 4) + 1 = 1 from rfl]
    field_simp
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hexp
  have hnim : ∑ k, (log (r k)).im = n * (2 * Real.pi) := by
    rw [← Complex.im_sum, hn]
    simp
  refine ⟨n, ?_, ?_⟩
  · show exp ((∑ k, log (r k)) / 2) = _
    rw [hn, ← Complex.exp_pi_mul_I, ← Complex.exp_int_mul]
    congr 1
    ring
  have hb : ∀ k, (log (r k)).im <
        Real.pi * (if 0 < (conj (z k) * z (k + 1)).im then (1 : ℝ) else 0) ∧
      Real.pi * (if 0 < (conj (z k) * z (k + 1)).im then (1 : ℝ) else 0) - Real.pi <
        (log (r k)).im := fun k => by
    rw [Complex.log_im]
    split_ifs with h
    · have hk : 0 < (r k).im := him k ▸ div_pos h (Complex.normSq_pos.2 (hz k))
      have h1 : 0 < Complex.arg (r k) := (Complex.arg_nonneg_iff.2 hk.le).lt_of_ne fun e =>
        hk.ne' (Complex.arg_eq_zero_iff.1 e.symm).2
      have h2 : Complex.arg (r k) < Real.pi := Complex.arg_lt_pi_iff.2 (Or.inr hk.ne')
      constructor <;> linarith
    · have hk : (r k).im < 0 := him k ▸ div_neg_of_neg_of_pos
        ((not_lt.1 h).lt_of_ne (hne k)) (Complex.normSq_pos.2 (hz k))
      have h1 := Complex.arg_neg_iff.2 hk
      have h2 := Complex.neg_pi_lt_arg (r k)
      constructor <;> linarith
  simp only [Fin.sum_univ_four] at hnim ⊢
  have hπ := Real.pi_pos
  constructor <;> refine lt_of_mul_lt_mul_left ?_ hπ.le <;> simp only [mul_add, mul_sub] <;>
    linarith [hb 0, hb 1, hb 2, hb 3]

/-- Four numbers which turn the same way round zero, each step by less than a half turn, go round
once: the square root of their turn is `-1`. -/
theorem exp_half_turn {z : Fin 4 → ℂ}
    (h : (∀ k, 0 < (conj (z k) * z (k + 1)).im) ∨ ∀ k, (conj (z k) * z (k + 1)).im < 0) :
    exp ((∑ k, log (z (k + 1) / z k)) / 2) = -1 := by
  have hne : ∀ k, (conj (z k) * z (k + 1)).im ≠ 0 := fun k => by
    rcases h with h | h
    exacts [(h k).ne', (h k).ne]
  obtain ⟨n, hn, h1, h2⟩ := exists_int_turn hne
  rw [hn]
  rcases h with h | h
  · rw [show (∑ k, if 0 < (conj (z k) * z (k + 1)).im then (1 : ℝ) else 0) = 4 by
      rw [Finset.sum_congr rfl fun k _ => if_pos (h k)]
      simp] at h1 h2
    have : n = 1 := by
      have : n < 2 := by exact_mod_cast (show (n : ℝ) < 2 by linarith)
      have : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
      omega
    rw [this, zpow_one]
  · simp only [if_neg (h _).not_gt, Finset.sum_const_zero] at h1 h2
    have : n = -1 := by
      have : n < 0 := by exact_mod_cast (show (n : ℝ) < 0 by linarith)
      have : -2 < n := by exact_mod_cast (show (-2 : ℝ) < n by linarith)
      omega
    simp [this]

/-- Four numbers of which two turn one way and two the other go round no time. -/
theorem exp_half_turn_eq_one {z : Fin 4 → ℂ} (hne : ∀ k, (conj (z k) * z (k + 1)).im ≠ 0)
    (hc : ∑ k, (if 0 < (conj (z k) * z (k + 1)).im then 1 else 0 : ℕ) = 2) :
    exp ((∑ k, log (z (k + 1) / z k)) / 2) = 1 := by
  obtain ⟨n, hn, h1, h2⟩ := exists_int_turn hne
  have hc' : ∑ k, (if 0 < (conj (z k) * z (k + 1)).im then (1 : ℝ) else 0) = 2 := by
    exact_mod_cast hc
  rw [hc'] at h1 h2
  have : n = 0 := by
    have : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
    have : -1 < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith)
    omega
  rw [hn, this, zpow_zero]

/-- Two points in one open half plane bounded by a line through zero are not opposite. -/
theorem div_mem_slitPlane {κ z w : ℂ} (hz : 0 < (κ * z).re) (hw : 0 < (κ * w).re) :
    z / w ∈ slitPlane := by
  by_contra h
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have he : κ * z = ((z / w).re : ℂ) * (κ * w) := by
    rw [show ((z / w).re : ℂ) = z / w from Complex.ext (by simp) (by simp [h.2])]
    field_simp
  rw [he, Complex.re_ofReal_mul] at hz
  nlinarith [h.1]

/-- A point of the closed disc other than the point `c` of the circle is on the side of `0` of the
tangent at `c`. -/
theorem re_conj_mul_sub_pos {c z : ℂ} (hc : ‖c‖ = 1) (hz : ‖z‖ ≤ 1) (hne : z ≠ c) :
    0 < (conj c * (c - z)).re := by
  have h1 : c.re * c.re + c.im * c.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hc, one_pow]
  have h2 : z.re * z.re + z.im * z.im ≤ 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg z) hz
  have h3 : 0 < (z.re - c.re) * (z.re - c.re) + (z.im - c.im) * (z.im - c.im) := by
    simpa [Complex.normSq_apply] using Complex.normSq_pos.2 (sub_ne_zero.2 hne)
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
  nlinarith

/-- The meetings of two chords. -/
def discMeetings (u v : ℝ → ℂ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 ∧ u p.1 = v p.2}

/-- Two chords of the disc with four different ends, transversal where they meet. -/
structure IsDiscChordPair (u v : ℝ → ℂ) : Prop where
  /-- The first chord is continuous. -/
  continuousOn_left : ContinuousOn u (Icc 0 1)
  /-- The second chord is continuous. -/
  continuousOn_right : ContinuousOn v (Icc 0 1)
  /-- The first chord is inside between its ends. -/
  norm_lt_left : ∀ s ∈ Ioo (0 : ℝ) 1, ‖u s‖ < 1
  /-- The second chord is inside between its ends. -/
  norm_lt_right : ∀ t ∈ Ioo (0 : ℝ) 1, ‖v t‖ < 1
  /-- The first chord has its ends on the circle. -/
  norm_left : ‖u 0‖ = 1 ∧ ‖u 1‖ = 1
  /-- The second chord has its ends on the circle. -/
  norm_right : ‖v 0‖ = 1 ∧ ‖v 1‖ = 1
  /-- The ends of one chord differ from those of the other. -/
  ends_ne : u 0 ≠ v 0 ∧ u 0 ≠ v 1 ∧ u 1 ≠ v 0 ∧ u 1 ≠ v 1
  /-- Where the chords meet their velocities are independent. -/
  transversal : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, u s = v t →
    ∃ a b : ℂ, HasDerivAt u a s ∧ HasDerivAt v b t ∧ (conj a * b).im ≠ 0

/-- The first order part of `u s - v t` at a meeting. -/
private def linearPart (a b : ℂ) : ℝ × ℝ →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b

/-- The linear part at a meeting in coordinates. -/
private theorem linearPart_apply (a b : ℂ) (x : ℝ × ℝ) :
    linearPart a b x = (x.1 : ℂ) * a - (x.2 : ℂ) * b := by
  simp [linearPart, Complex.real_smul]

/-- The imaginary part of the pairing of two values of a linear part is a determinant. -/
private theorem im_conj_linearPart_mul (a b : ℂ) (x y : ℝ × ℝ) :
    (conj (linearPart a b x) * linearPart a b y).im =
      -((conj a * b).im * (x.1 * y.2 - x.2 * y.1)) := by
  simp only [linearPart_apply, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- An independent linear part vanishes only at the origin. -/
private theorem eq_zero_of_linearPart_eq_zero {a b : ℂ} (h : (conj a * b).im ≠ 0) {x : ℝ × ℝ}
    (hx : linearPart a b x = 0) : x = 0 := by
  have h1 := im_conj_linearPart_mul a b x (1, 0)
  have h2 := im_conj_linearPart_mul a b x (0, 1)
  rw [hx] at h1 h2
  simp only [map_zero, zero_mul, Complex.zero_im, mul_zero, mul_one, zero_sub, sub_zero,
    mul_neg, neg_neg, zero_eq_mul, zero_eq_neg, mul_eq_zero, h, false_or] at h1 h2
  exact Prod.ext h2 h1

/-- At a transversal meeting the difference divided by its linear part tends to one. -/
private theorem tendsto_sub_div_linearPart {u v : ℝ → ℂ} {p : ℝ × ℝ} {a b : ℂ}
    (hp : u p.1 = v p.2) (ha : HasDerivAt u a p.1) (hb : HasDerivAt v b p.2)
    (hab : (conj a * b).im ≠ 0) :
    Tendsto (fun q => (u q.1 - v q.2) / linearPart a b (q - p)) (𝓝[≠] p) (𝓝 1) := by
  have hd : HasFDerivAt (fun q : ℝ × ℝ => u q.1 - v q.2) (linearPart a b) p := by
    refine ((ha.hasFDerivAt.comp p hasFDerivAt_fst).sub
      (hb.hasFDerivAt.comp p hasFDerivAt_snd)).congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
    simp [linearPart, Complex.real_smul]
  obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith (𝕜 := ℝ)
    (f := (linearPart a b).toLinearMap)
    (LinearMap.ker_eq_bot'.2 fun x hx => eq_zero_of_linearPart_eq_zero hab hx)
  have hbig : (fun q => q - p) =O[𝓝 p] fun q => linearPart a b (q - p) :=
    IsBigO.of_bound K (Eventually.of_forall fun q => by
      simpa using hK.le_mul_norm (map_zero _) (q - p))
  have ho := (hd.isLittleO.trans_isBigO hbig).mono (l := 𝓝[≠] p) nhdsWithin_le_nhds
  have hne : ∀ᶠ q in 𝓝[≠] p, linearPart a b (q - p) ≠ 0 :=
    eventually_mem_nhdsWithin.mono fun q hq h =>
      hq (sub_eq_zero.1 (eq_zero_of_linearPart_eq_zero hab h))
  refine (isEquivalent_iff_tendsto_one hne).1 ?_
  refine ho.congr_left fun q => ?_
  simp only [Pi.sub_apply, hp, sub_self, sub_zero]

/-- Dividing a segment by an independent endpoint stays off the negative real axis. -/
private theorem segment_div_mem_slitPlane {z w : ℂ} (h : (conj z * w).im ≠ 0) {t : ℝ} :
    ((1 - t : ℝ) • z + (t : ℝ) • w) / z ∈ slitPlane := by
  have hz : z ≠ 0 := by rintro rfl; simp at h
  rw [add_div, Complex.real_smul, Complex.real_smul, mul_div_assoc, mul_div_assoc, div_self hz,
    mul_one, Complex.mem_slitPlane_iff]
  by_cases ht : t = 0
  · simp [ht]
  · refine Or.inr ?_
    have hd : (w / z).im = (conj z * w).im / Complex.normSq z := by
      simp only [Complex.div_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul, hd]
    exact mul_ne_zero ht (div_ne_zero h (Complex.normSq_pos.2 hz).ne')

namespace IsDiscChordPair

variable {u v : ℝ → ℂ} (h : IsDiscChordPair u v)
include h

/-- The first chord stays in the disc and off the ends of the second. -/
private theorem left_prop {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖u s‖ ≤ 1 ∧ u s ≠ v 0 ∧ u s ≠ v 1 := by
  rcases eq_or_lt_of_le hs.1 with rfl | h0
  · exact ⟨h.norm_left.1.le, h.ends_ne.1, h.ends_ne.2.1⟩
  rcases eq_or_lt_of_le hs.2 with rfl | h1
  · exact ⟨h.norm_left.2.le, h.ends_ne.2.2.1, h.ends_ne.2.2.2⟩
  have hlt := h.norm_lt_left s ⟨h0, h1⟩
  exact ⟨hlt.le, fun e => by simp [e, h.norm_right.1] at hlt,
    fun e => by simp [e, h.norm_right.2] at hlt⟩

/-- The second chord stays in the disc and off the ends of the first. -/
private theorem right_prop {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖v t‖ ≤ 1 ∧ v t ≠ u 0 ∧ v t ≠ u 1 := by
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · exact ⟨h.norm_right.1.le, h.ends_ne.1.symm, h.ends_ne.2.2.1.symm⟩
  rcases eq_or_lt_of_le ht.2 with rfl | h1
  · exact ⟨h.norm_right.2.le, h.ends_ne.2.1.symm, h.ends_ne.2.2.2.symm⟩
  have hlt := h.norm_lt_right t ⟨h0, h1⟩
  exact ⟨hlt.le, fun e => by simp [e, h.norm_left.1] at hlt,
    fun e => by simp [e, h.norm_left.2] at hlt⟩

/-- The meetings are the zeros of `u s - v t` on the closed square. -/
private theorem mem_discMeetings {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (he : u p.1 = v p.2) : p ∈ discMeetings u v := by
  refine ⟨⟨hp.1.1.lt_of_ne ?_, hp.1.2.lt_of_ne ?_⟩,
    ⟨hp.2.1.lt_of_ne ?_, hp.2.2.lt_of_ne ?_⟩, he⟩ <;> intro e
  · exact (right_prop h hp.2).2.1 (by rw [← he, ← e])
  · exact (right_prop h hp.2).2.2 (by rw [← he, e])
  · exact (left_prop h hp.1).2.1 (by rw [he, ← e])
  · exact (left_prop h hp.1).2.2 (by rw [he, e])

/-- The meetings are finite in number. -/
theorem finite_discMeetings : (discMeetings u v).Finite := by
  set Q := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hc : ContinuousOn (fun q : ℝ × ℝ => u q.1 - v q.2) Q :=
    (h.continuousOn_left.comp continuousOn_fst fun _ hq => hq.1).sub
      (h.continuousOn_right.comp continuousOn_snd fun _ hq => hq.2)
  have heq : discMeetings u v = Q ∩ (fun q : ℝ × ℝ => u q.1 - v q.2) ⁻¹' {0} := by
    ext p
    exact ⟨fun hp => ⟨⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1⟩,
      sub_eq_zero.2 hp.2.2⟩, fun hp => mem_discMeetings h hp.1 (sub_eq_zero.1 hp.2)⟩
  have hcomp : IsCompact (discMeetings u v) := heq ▸
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) isClosed_singleton)
      inter_subset_left
  refine hcomp.finite (isDiscrete_iff_discreteTopology.2 (discreteTopology_subtype_iff.2 ?_))
  intro p hp
  obtain ⟨a, b, ha, hb, hab⟩ := h.transversal _ hp.1 _ hp.2.1 hp.2.2
  have hev := (tendsto_sub_div_linearPart hp.2.2 ha hb hab).eventually_ne one_ne_zero
  rw [inf_principal_eq_bot]
  exact hev.mono fun q hq hm => hq (by rw [sub_eq_zero.2 hm.2.2, zero_div])

/-- **Parity of the meetings from the ends.** -/
theorem neg_one_pow_ncard :
    (-1 : ℂ) ^ (discMeetings u v).ncard = exp (endsTurn (u 0) (u 1) (v 0) (v 1) / 2) := by
  classical
  have hfin := h.finite_discMeetings
  set Q := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  set S := hfin.toFinset
  have hS : ∀ p ∈ S, p ∈ discMeetings u v := fun p hp => hfin.mem_toFinset.1 hp
  choose! a b ha hb hab using fun p (hp : p ∈ S) =>
    h.transversal _ (hS p hp).1 _ (hS p hp).2.1 (hS p hp).2.2
  let D : ℝ × ℝ → ℂ := fun q => u q.1 - v q.2
  let M : ℝ × ℝ → ℝ × ℝ → ℂ := fun p q => linearPart (a p) (b p) (q - p)
  have hMne : ∀ p ∈ S, ∀ q, q ≠ p → M p q ≠ 0 := fun p hp q hq e =>
    hq (sub_eq_zero.1 (eq_zero_of_linearPart_eq_zero (hab p hp) e))
  have hDne : ∀ q ∈ Q, q ∉ S → D q ≠ 0 := fun q hq hqS e =>
    hqS (hfin.mem_toFinset.2 (mem_discMeetings h hq (sub_eq_zero.1 e)))
  let G : ℝ × ℝ → ℂ := fun q =>
    if q ∈ S then (∏ p ∈ S.erase q, M p q)⁻¹ else D q / ∏ p ∈ S, M p q
  have hMc : ∀ p, Continuous (M p) := fun p =>
    (linearPart (a p) (b p)).continuous.comp (continuous_id.sub continuous_const)
  have hprod : ∀ q, ∀ T ⊆ S, q ∉ T → ∏ p ∈ T, M p q ≠ 0 := fun q T hT hqT =>
    Finset.prod_ne_zero_iff.2 fun p hp => hMne p (hT hp) q fun e => hqT (e ▸ hp)
  have hGne : ∀ q ∈ Q, G q ≠ 0 := fun q hq => by
    simp only [G]
    split_ifs with hqS
    · exact inv_ne_zero (hprod q _ (Finset.erase_subset _ _) (Finset.notMem_erase _ _))
    · exact div_ne_zero (hDne q hq hqS) (hprod q _ Finset.Subset.rfl hqS)
  have hDc : ContinuousOn D Q :=
    (h.continuousOn_left.comp continuousOn_fst fun _ hq => hq.1).sub
      (h.continuousOn_right.comp continuousOn_snd fun _ hq => hq.2)
  have hGc : ContinuousOn G Q := by
    intro q hq
    by_cases hqS : q ∈ S
    · rw [← continuousWithinAt_sdiff_self]
      have hr : Tendsto (fun x => D x / M q x * (∏ p ∈ S.erase q, M p x)⁻¹) (𝓝[≠] q)
          (𝓝 (1 * (∏ p ∈ S.erase q, M p q)⁻¹)) :=
        (tendsto_sub_div_linearPart (hS q hqS).2.2 (ha q hqS) (hb q hqS) (hab q hqS)).mul
          ((((continuous_finsetProd _ fun p _ => hMc p).tendsto q).inv₀
            (hprod q _ (Finset.erase_subset _ _) (Finset.notMem_erase _ _))).mono_left
              nhdsWithin_le_nhds)
      show Tendsto G (𝓝[Q \ {q}] q) (𝓝 (G q))
      rw [show G q = 1 * (∏ p ∈ S.erase q, M p q)⁻¹ by simp [G, hqS]]
      refine (hr.congr' ?_).mono_left (nhdsWithin_mono q fun x hx => hx.2)
      have hev : ∀ᶠ x in 𝓝 q, x ∉ S.erase q :=
        (S.erase q).finite_toSet.isClosed.isOpen_compl.eventually_mem (by simp)
      filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hne
      have hxS : x ∉ S := fun hxS => hx (Finset.mem_erase.2 ⟨hne, hxS⟩)
      simp only [G, if_neg hxS, ← Finset.mul_prod_erase S (fun p => M p x) hqS]
      rw [div_mul_eq_div_div, div_eq_mul_inv (D x / M q x)]
    · have hcont : ContinuousWithinAt (fun x => D x / ∏ p ∈ S, M p x) Q q :=
        (hDc q hq).div (continuous_finsetProd _ fun p _ => hMc p).continuousWithinAt
          (hprod q _ Finset.Subset.rfl hqS)
      have hev : ∀ᶠ x in 𝓝[Q] q, x ∉ S :=
        (S.finite_toSet.isClosed.isOpen_compl.eventually_mem (by simpa using hqS)).filter_mono
          nhdsWithin_le_nhds
      exact hcont.congr_of_eventuallyEq (hev.mono fun x hx => by simp [G, hx]) (by simp [G, hqS])
  obtain ⟨Θ, hΘc, hΘ⟩ := ContinuousLog.hasLogOn_of_isCompact_convex
    (isCompact_Icc.prod isCompact_Icc) ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)) hGc hGne
  -- one side of the square
  have hedge : ∀ (e : ℝ → ℝ × ℝ), Continuous e →
      (∀ x ∈ Icc (0 : ℝ) 1, e x ∈ Q ∧ D (e x) / D (e 0) ∈ slitPlane) →
      (∀ x : ℝ, e x = (1 - x) • e 0 + x • e 1) →
      (∀ p ∈ S, (conj (M p (e 0)) * M p (e 1)).im ≠ 0) →
      log (D (e 1) / D (e 0)) =
        Θ (e 1) - Θ (e 0) + ∑ p ∈ S, log (M p (e 1) / M p (e 0)) := by
    intro e he hQe hseg him
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have hD0 : D (e 0) ≠ 0 := fun e0 => Complex.slitPlane_ne_zero (hQe 0 h0).2 (by simp [e0])
    have hDx : ∀ x ∈ Icc (0 : ℝ) 1, D (e x) ≠ 0 := fun x hx e0 =>
      Complex.slitPlane_ne_zero (hQe x hx).2 (by simp [e0])
    have hnot : ∀ x ∈ Icc (0 : ℝ) 1, e x ∉ S := fun x hx hm =>
      hDx x hx (sub_eq_zero.2 (hS _ hm).2.2)
    have hMs : ∀ p ∈ S, ∀ x : ℝ, M p (e x) / M p (e 0) ∈ slitPlane := by
      intro p hp x
      have : M p (e x) = (1 - x) • M p (e 0) + x • M p (e 1) := by
        simp only [M]
        conv_lhs => rw [hseg x, show (1 - x) • e 0 + x • e 1 - p =
          (1 - x) • (e 0 - p) + x • (e 1 - p) by module]
        rw [map_add, map_smul, map_smul]
      rw [this]
      exact segment_div_mem_slitPlane (him p hp)
    let φ : ℝ → ℂ := fun x => log (D (e x) / D (e 0))
    let ψ : ℝ → ℂ := fun x => Θ (e x) - Θ (e 0) + ∑ p ∈ S, log (M p (e x) / M p (e 0))
    have hφ : ContinuousOn φ (Icc 0 1) := by
      refine ContinuousOn.clog ?_ fun x hx => (hQe x hx).2
      exact (hDc.comp he.continuousOn fun x hx => (hQe x hx).1).div_const _
    have hψ : ContinuousOn ψ (Icc 0 1) := by
      refine ((hΘc.comp he.continuousOn fun x hx => (hQe x hx).1).sub continuousOn_const).add
        (continuousOn_finsetSum _ fun p hp => ContinuousOn.clog ?_ fun x _ => hMs p hp x)
      exact (((hMc p).comp he).div_const _).continuousOn
    have hexp : ∀ x ∈ Icc (0 : ℝ) 1, exp (φ x) = exp (ψ x) := by
      intro x hx
      simp only [φ, ψ]
      rw [Complex.exp_log (div_ne_zero (hDx x hx) hD0), Complex.exp_add, Complex.exp_sub,
        ← hΘ _ (hQe x hx).1, ← hΘ _ (hQe 0 h0).1, Complex.exp_sum,
        Finset.prod_congr rfl fun p hp => Complex.exp_log (Complex.slitPlane_ne_zero (hMs p hp x)),
        Finset.prod_div_distrib]
      simp only [G, if_neg (hnot x hx), if_neg (hnot 0 h0)]
      have hx' := hprod (e x) _ Finset.Subset.rfl (hnot x hx)
      have h0' := hprod (e 0) _ Finset.Subset.rfl (hnot 0 h0)
      field_simp
    obtain ⟨n, hn⟩ := ContinuousLog.exists_int_of_exp_eq isPreconnected_Icc hφ hψ hexp h0
    have hn0 := hn 0 h0
    have e1 : φ 0 = 0 := by simp [φ]
    have e2 : ψ 0 = 0 := by
      simp only [ψ, sub_self, zero_add]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hM0 : M p (e 0) ≠ 0 := fun hh => him p hp (by simp [hh])
      rw [div_self hM0, Complex.log_one]
    rw [e1, e2, zero_add] at hn0
    have := hn 1 (right_mem_Icc.2 zero_le_one)
    rw [← hn0, add_zero] at this
    exact this
  have hIoo : ∀ p ∈ S, (0 < p.1 ∧ p.1 < 1) ∧ 0 < p.2 ∧ p.2 < 1 :=
    fun p hp => ⟨(hS p hp).1, (hS p hp).2.1⟩
  have hcross : ∀ p ∈ S, ∀ x y : ℝ × ℝ, (conj (M p x) * M p y).im =
      -((conj (a p) * b p).im * ((x.1 - p.1) * (y.2 - p.2) - (x.2 - p.2) * (y.1 - p.1))) :=
    fun p _ x y => im_conj_linearPart_mul _ _ _ _
  have him : ∀ p ∈ S, ∀ {x y : ℝ × ℝ},
      (x.1 - p.1) * (y.2 - p.2) - (x.2 - p.2) * (y.1 - p.1) ≠ 0 →
      (conj (M p x) * M p y).im ≠ 0 := fun p hp x y hne => by
    rw [hcross p hp]
    exact neg_ne_zero.2 (mul_ne_zero (hab p hp) hne)
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hσ : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → 1 - x ∈ Icc (0 : ℝ) 1 := fun hx =>
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have kleft : ∀ {c : ℂ}, ‖c‖ = 1 → ∀ {z z' : ℂ}, ‖z‖ ≤ 1 → z ≠ c → ‖z'‖ ≤ 1 → z' ≠ c →
      (z - c) / (z' - c) ∈ slitPlane := fun {c} hc {z z'} h1 h2 h3 h4 =>
    div_mem_slitPlane (κ := -conj c)
      (by have := re_conj_mul_sub_pos hc h1 h2; simp [mul_sub, neg_mul] at this ⊢; linarith)
      (by have := re_conj_mul_sub_pos hc h3 h4; simp [mul_sub, neg_mul] at this ⊢; linarith)
  have kright : ∀ {c : ℂ}, ‖c‖ = 1 → ∀ {z z' : ℂ}, ‖z‖ ≤ 1 → z ≠ c → ‖z'‖ ≤ 1 → z' ≠ c →
      (c - z) / (c - z') ∈ slitPlane := fun {c} hc {z z'} h1 h2 h3 h4 => by
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
    exact kleft hc h1 h2 h3 h4
  have l0 := left_prop h hI0
  have l1 := left_prop h hI1
  have r0 := right_prop h hI0
  have r1 := right_prop h hI1
  have hB := hedge (fun x => (x, 0)) (by fun_prop)
    (fun x hx => ⟨⟨hx, hI0⟩, kleft h.norm_right.1 (left_prop h hx).1 (left_prop h hx).2.1 l0.1
      l0.2.1⟩) (fun x => by ext <;> simp)
    (fun p hp => him p hp (by simp; nlinarith [hIoo p hp]))
  have hR := hedge (fun x => (1, x)) (by fun_prop)
    (fun x hx => ⟨⟨hI1, hx⟩, kright h.norm_left.2 (right_prop h hx).1 (right_prop h hx).2.2 r0.1
      r0.2.2⟩) (fun x => by ext <;> simp)
    (fun p hp => him p hp (by simp; nlinarith [hIoo p hp]))
  have hT := hedge (fun x => (1 - x, 1)) (by fun_prop)
    (fun x hx => ⟨⟨hσ hx, hI1⟩, by
      simpa [D] using kleft h.norm_right.2 (left_prop h (hσ hx)).1 (left_prop h (hσ hx)).2.2 l1.1
        l1.2.2⟩) (fun x => by ext <;> simp)
    (fun p hp => him p hp (by simp; nlinarith [hIoo p hp]))
  have hL := hedge (fun x => (0, 1 - x)) (by fun_prop)
    (fun x hx => ⟨⟨hI0, hσ hx⟩, by
      simpa [D] using kright h.norm_left.1 (right_prop h (hσ hx)).1 (right_prop h (hσ hx)).2.1 r1.1
        r1.2.1⟩) (fun x => by ext <;> simp)
    (fun p hp => him p hp (by simp; nlinarith [hIoo p hp]))
  let z : ℝ × ℝ → Fin 4 → ℂ := fun p => ![M p (0, 0), M p (1, 0), M p (1, 1), M p (0, 1)]
  have hturn : endsTurn (u 0) (u 1) (v 0) (v 1) =
      ∑ p ∈ S, ∑ k : Fin 4, log (z p (k + 1) / z p k) := by
    simp only [D, sub_self, sub_zero] at hB hR hT hL
    simp only [endsTurn, Fin.sum_univ_four, Finset.sum_add_distrib, z]
    simp only [show (3 : Fin 4) + 1 = 0 from rfl, show (2 : Fin 4) + 1 = 3 from rfl,
      show (1 : Fin 4) + 1 = 2 from rfl, show (0 : Fin 4) + 1 = 1 from rfl,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination hB + hR + hT + hL
  rw [hturn, Finset.sum_div, Complex.exp_sum,
    Finset.prod_congr rfl fun p hp => exp_half_turn (z := z p) ?_, Finset.prod_const,
    Set.ncard_eq_toFinset_card _ hfin]
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hIoo p hp
  have key : ∀ k, ∃ e : ℝ, 0 < e ∧
      (conj (z p k) * z p (k + 1)).im = -((conj (a p) * b p).im * e) := by
    intro k
    fin_cases k
    · exact ⟨p.2, h3, (hcross p hp (0, 0) (1, 0)).trans (by ring)⟩
    · exact ⟨1 - p.1, by linarith, (hcross p hp (1, 0) (1, 1)).trans (by ring)⟩
    · exact ⟨1 - p.2, by linarith, (hcross p hp (1, 1) (0, 1)).trans (by ring)⟩
    · exact ⟨p.1, h1, (hcross p hp (0, 1) (0, 0)).trans (by ring)⟩
  rcases lt_or_gt_of_ne (hab p hp) with hd | hd
  · refine Or.inl fun k => ?_
    obtain ⟨e, he, hk⟩ := key k
    rw [hk]
    linarith [mul_neg_of_neg_of_pos hd he]
  · refine Or.inr fun k => ?_
    obtain ⟨e, he, hk⟩ := key k
    rw [hk]
    linarith [mul_pos hd he]

end IsDiscChordPair

end Surface
