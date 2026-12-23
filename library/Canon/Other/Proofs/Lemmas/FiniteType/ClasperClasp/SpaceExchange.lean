import Canon.Other.Proofs.Lemmas.FiniteType.ClasperClasp.Exchange
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The exchange in space

Carried to space, the exchange of the two circles of the clasp is an orientation-preserving
diffeomorphism of their complement that is the identity outside a ball.
-/

noncomputable section

open Complex Set Real Topology Filter
open scoped ContDiff Manifold

namespace Canon.ClaspModel

/-- The complement of the clasp. -/
def claspComplement : Set (EuclideanSpace ℝ (Fin 3)) := (circleA ∪ circleB)ᶜ

/-- The exchange in space. -/
def spaceExchange (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ofPair (exchange (toPair x))

/-- The inverse of the exchange in space. -/
def spaceExchangeInv (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ofPair (exchangeInv (toPair x))

/-- The image of a point of space has lengths with squares adding up to one. -/
lemma norm_toPair (x : EuclideanSpace ℝ (Fin 3)) :
    ‖(toPair x).1‖ ^ 2 + ‖(toPair x).2‖ ^ 2 = 1 := by
  simpa [unitPairs, Complex.normSq_eq_norm_sq] using toPair_mem x

/-- Points off the clasp are the points whose image is off the circles. -/
lemma mem_claspComplement {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ claspComplement ↔ toPair x ∈ offCircles := by
  simp only [claspComplement, circleA, circleB, mem_compl_iff, mem_union, mem_ofPred_eq, not_or,
    offCircles, norm_toPair, true_and]
  exact and_comm

/-- A point off the circles is on the sphere. -/
lemma mem_unitPairs_of_mem {q : ℂ × ℂ} (hq : q ∈ offCircles) : q ∈ unitPairs := by
  simpa [unitPairs, Complex.normSq_eq_norm_sq] using hq.1

/-- The pole is in the turn region with cutoff one, and stays fixed. -/
lemma exchange_pole : exchange pole = pole ∧ exchangeInv pole = pole := by
  have h0 : 0 < halfRoot := by unfold halfRoot; positivity
  have hn : ‖(halfRoot : ℂ)‖ = halfRoot := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
  have ht : tilt pole = 0 := by simp [tilt, pole]
  have hb : bias pole = 0 := by simp [bias, pole]
  have hm : pole ∈ turnRegion := by
    refine ⟨by simpa [pole] using h0, by simpa [pole] using h0.ne', by rw [ht, hb]; norm_num, ?_⟩
    have := pole_mem_offCircles.1
    linarith
  have hbump : bump pole = 1 := by
    rw [bump, if_pos hm.1, ht, hb]
    simp only [pole, ofReal_re, hn]
    rw [smoothTransition.zero_of_nonpos (by norm_num), div_self h0.ne',
      smoothTransition.one_of_one_le (by norm_num)]
    norm_num
  have h := exchange_eq_self hm hbump
  refine ⟨h, ?_⟩
  conv_lhs => rw [← h]
  exact (exchange_inverse pole_mem_offCircles).1

/-- The image of a point off the clasp, exchanged, is not the pole. -/
lemma exchange_ne_pole {q : ℂ × ℂ} (hq : q ∈ offCircles) (h : q ≠ pole) :
    exchange q ≠ pole ∧ exchangeInv q ≠ pole := by
  constructor <;> intro e
  · exact h (((exchange_inverse hq).1.symm.trans (congrArg exchangeInv e)).trans exchange_pole.2)
  · exact h (((exchange_inverse hq).2.symm.trans (congrArg exchange e)).trans exchange_pole.1)

/-- The exchange in space keeps the complement of the clasp. -/
lemma toPair_spaceExchange {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ claspComplement) :
    toPair (spaceExchange x) = exchange (toPair x) ∧
      toPair (spaceExchangeInv x) = exchangeInv (toPair x) := by
  have h := mem_claspComplement.1 hx
  exact ⟨toPair_ofPair (mem_unitPairs_of_mem (exchange_mem h).1)
      (exchange_ne_pole h (toPair_ne_pole x)).1,
    toPair_ofPair (mem_unitPairs_of_mem (exchange_mem h).2)
      (exchange_ne_pole h (toPair_ne_pole x)).2⟩

/-- The exchange and its inverse map the complement to itself. -/
lemma spaceExchange_mem {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ claspComplement) :
    spaceExchange x ∈ claspComplement ∧ spaceExchangeInv x ∈ claspComplement := by
  obtain ⟨h1, h2⟩ := toPair_spaceExchange hx
  have h := exchange_mem (mem_claspComplement.1 hx)
  rw [mem_claspComplement, mem_claspComplement, h1, h2]
  exact h

/-- The exchange in space and its inverse cancel on the complement. -/
lemma spaceExchange_inverse {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ claspComplement) :
    spaceExchangeInv (spaceExchange x) = x ∧ spaceExchange (spaceExchangeInv x) = x := by
  obtain ⟨h1, h2⟩ := toPair_spaceExchange hx
  obtain ⟨e1, e2⟩ := exchange_inverse (mem_claspComplement.1 hx)
  exact ⟨by rw [spaceExchangeInv, h1, e1, ofPair_toPair],
    by rw [spaceExchange, h2, e2, ofPair_toPair]⟩

/-- The exchange is injective on the complement and maps it onto itself. -/
lemma bijOn_spaceExchange : BijOn spaceExchange claspComplement claspComplement :=
  ⟨fun _ hx => (spaceExchange_mem hx).1,
    fun x hx y hy e => by rw [← (spaceExchange_inverse hx).1, e, (spaceExchange_inverse hy).1],
    fun x hx => ⟨_, (spaceExchange_mem hx).2, (spaceExchange_inverse hx).2⟩⟩

/-- The complement of the clasp is open. -/
lemma isOpen_claspComplement : IsOpen claspComplement := by
  rw [claspComplement, compl_union]
  exact (isOpen_ne_fun (continuous_snd.comp contDiff_toPair.continuous) continuous_const).inter
    (isOpen_ne_fun (continuous_fst.comp contDiff_toPair.continuous) continuous_const)

/-- The exchange in space and its inverse are smooth on the complement. -/
lemma contDiffAt_spaceExchange {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ claspComplement) :
    ContDiffAt ℝ ∞ spaceExchange x ∧ ContDiffAt ℝ ∞ spaceExchangeInv x := by
  have h := mem_claspComplement.1 hx
  obtain ⟨n1, n2⟩ := exchange_ne_pole h (toPair_ne_pole x)
  obtain ⟨s1, s2⟩ := contDiffAt_exchange h
  exact ⟨(contDiffAt_ofPair (den_ne_zero (mem_unitPairs_of_mem (exchange_mem h).1) n1)).comp x
      (s1.comp x contDiff_toPair.contDiffAt),
    (contDiffAt_ofPair (den_ne_zero (mem_unitPairs_of_mem (exchange_mem h).2) n2)).comp x
      (s2.comp x contDiff_toPair.contDiffAt)⟩

/-- Bounds on `√2 / 2`. -/
lemma halfRoot_bounds : 7 / 10 ≤ halfRoot ∧ halfRoot ≤ 71 / 100 := by
  have h2 := two_mul_halfRoot_sq
  have h0 : 0 ≤ halfRoot := by unfold halfRoot; positivity
  constructor <;> nlinarith

/-- Far from the origin the image is near the pole. -/
lemma toPair_far {x : EuclideanSpace ℝ (Fin 3)} (hx : 10000 ≤ sq3 x) :
    (68 / 100 ≤ (toPair x).1.re ∧ (toPair x).1.re ≤ 73 / 100 ∧ |(toPair x).1.im| ≤ 1 / 50) ∧
      68 / 100 ≤ (toPair x).2.re ∧ (toPair x).2.re ≤ 73 / 100 ∧ |(toPair x).2.im| ≤ 1 / 50 := by
  have hN := sq3_add_one_pos x
  have hb : ∀ i, |2 * x i / (sq3 x + 1)| ≤ 1 / 50 := fun i => by
    have h1 : x i ^ 2 ≤ sq3 x := by
      have := sq_nonneg (x 0)
      have := sq_nonneg (x 1)
      have := sq_nonneg (x 2)
      rw [sq3]; fin_cases i <;> simp <;> linarith
    rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hx (show (0 : ℝ) ≤ sq3 x by linarith)]
  have h2 : 0 ≤ 2 / (sq3 x + 1) ∧ 2 / (sq3 x + 1) ≤ 1 / 5000 :=
    ⟨by positivity, by rw [div_le_iff₀ hN]; linarith⟩
  obtain ⟨a, b⟩ := abs_le.1 (hb 0)
  obtain ⟨l, u⟩ := halfRoot_bounds
  have e1 : (sq3 x - 1 - 2 * x 0) / (sq3 x + 1) =
      1 - 2 / (sq3 x + 1) - 2 * x 0 / (sq3 x + 1) := by field_simp; ring
  have e2 : (sq3 x - 1 + 2 * x 0) / (sq3 x + 1) =
      1 - 2 / (sq3 x + 1) + 2 * x 0 / (sq3 x + 1) := by field_simp; ring
  refine ⟨⟨?_, ?_, hb 1⟩, ?_, ?_, hb 2⟩ <;> simp only [toPair, e1, e2] <;>
    nlinarith [h2.1, h2.2]

/-- The cutoff is one near the pole. -/
lemma bump_eq_one {q : ℂ × ℂ} (hn : ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 = 1)
    (h1 : 68 / 100 ≤ q.1.re ∧ q.1.re ≤ 73 / 100 ∧ |q.1.im| ≤ 1 / 50)
    (h2 : 68 / 100 ≤ q.2.re ∧ q.2.re ≤ 73 / 100 ∧ |q.2.im| ≤ 1 / 50) :
    q ∈ turnRegion ∧ bump q = 1 ∧ q ∈ offCircles := by
  obtain ⟨a, a', ai⟩ := h1
  obtain ⟨b, b', bi⟩ := h2
  have zn := Complex.norm_le_abs_re_add_abs_im q.1
  have wn := Complex.norm_le_abs_re_add_abs_im q.2
  rw [abs_of_pos (show 0 < q.1.re by linarith)] at zn
  rw [abs_of_pos (show 0 < q.2.re by linarith)] at wn
  have zre := Complex.re_le_norm q.1
  have wre := Complex.re_le_norm q.2
  have hz : q.1 ≠ 0 := fun e => by simp [e] at a; linarith
  have hw : q.2 ≠ 0 := fun e => by simp [e] at b; linarith
  have ht : |tilt q| ≤ 1 / 34 := by
    rw [tilt, abs_div, abs_norm, div_le_iff₀ (norm_pos_iff.2 hz)]
    linarith
  have hbias : |bias q| ≤ 1 / 6 := by
    rw [bias, abs_le]; constructor <;> nlinarith
  have hX : tilt q ^ 2 + bias q ^ 2 ≤ 1 / 16 := by
    obtain ⟨t, t'⟩ := abs_le.1 ht
    obtain ⟨d, d'⟩ := abs_le.1 hbias
    nlinarith
  refine ⟨⟨by linarith, hw, by linarith, by linarith⟩, ?_, hn, hz, hw⟩
  have hm : 3 / 4 ≤ q.2.re / ‖q.2‖ := by
    rw [le_div_iff₀ (norm_pos_iff.2 hw)]; linarith
  rw [bump, if_pos (by linarith : 0 < q.1.re), smoothTransition.zero_of_nonpos (by linarith),
    smoothTransition.one_of_one_le (by linarith)]
  norm_num

/-- Far from the origin the exchange does nothing. -/
lemma spaceExchange_eq_self {x : EuclideanSpace ℝ (Fin 3)} (hx : 10000 ≤ sq3 x) :
    x ∈ claspComplement ∧ spaceExchange x = x := by
  obtain ⟨h1, h2⟩ := toPair_far hx
  obtain ⟨hm, hb, hq⟩ := bump_eq_one (norm_toPair x) h1 h2
  exact ⟨mem_claspComplement.2 hq,
    by rw [spaceExchange, exchange_eq_self hm hb, ofPair_toPair]⟩

/-- A parametrisation of the points off the circles by the two arguments and the share of the
second coordinate. -/
def toroidal (v : ℝ × ℝ × ℝ) : ℂ × ℂ :=
  ((√((1 - v.1 / √(1 + v.1 ^ 2)) / 2) : ℂ) * Circle.exp v.2.1,
    (√((1 + v.1 / √(1 + v.1 ^ 2)) / 2) : ℂ) * Circle.exp v.2.2)

/-- The bounds on the share. -/
lemma share_bounds (t : ℝ) :
    0 < (1 - t / √(1 + t ^ 2)) / 2 ∧ 0 < (1 + t / √(1 + t ^ 2)) / 2 := by
  have h : |t| < √(1 + t ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith)
  have hp : 0 < √(1 + t ^ 2) := by positivity
  obtain ⟨a, b⟩ := abs_lt.1 h
  have h1 : t / √(1 + t ^ 2) < 1 := (div_lt_one hp).2 b
  have h2 : -1 < t / √(1 + t ^ 2) := by rw [lt_div_iff₀ hp]; linarith
  constructor <;> linarith

/-- Every point off the circles is in the range of the parametrisation. -/
lemma exists_toroidal {q : ℂ × ℂ} (hq : q ∈ offCircles) : ∃ v, toroidal v = q := by
  obtain ⟨h, h1, h2⟩ := hq
  have a := norm_pos_iff.2 h1
  have b := norm_pos_iff.2 h2
  set d := ‖q.2‖ ^ 2 - ‖q.1‖ ^ 2 with hd
  have hd1 : 0 < 1 - d ^ 2 := by
    have : 1 - d ^ 2 = 4 * ‖q.1‖ ^ 2 * ‖q.2‖ ^ 2 := by
      rw [hd]; linear_combination -(‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 + 1) * h
    rw [this]; positivity
  refine ⟨(d / √(1 - d ^ 2), q.1.arg, q.2.arg), ?_⟩
  have e : √(1 + (d / √(1 - d ^ 2)) ^ 2) = 1 / √(1 - d ^ 2) := by
    rw [div_pow, Real.sq_sqrt hd1.le, ← Real.sqrt_one, ← Real.sqrt_div zero_le_one, Real.sqrt_one]
    congr 1
    field_simp
    ring
  have e' : d / √(1 - d ^ 2) / (1 / √(1 - d ^ 2)) = d := by
    field_simp
  have e1 : (1 - d) / 2 = ‖q.1‖ ^ 2 := by linarith
  have e2 : (1 + d) / 2 = ‖q.2‖ ^ 2 := by linarith
  simp only [toroidal, e, e', e1, e2, Real.sqrt_sq (norm_nonneg _), Circle.coe_exp,
    Complex.norm_mul_exp_arg_mul_I]

/-- The complement of the clasp is connected. -/
lemma isPreconnected_claspComplement : IsPreconnected claspComplement := by
  set S := {v : ℝ × ℝ × ℝ | toroidal v = pole} with hS
  have hcount : S.Countable := by
    have : S ⊆ range fun kl : ℤ × ℤ =>
        ((0 : ℝ), (2 * π * kl.1 : ℝ), (2 * π * kl.2 : ℝ)) := by
      rintro ⟨t, u, w⟩ h
      obtain ⟨p1, p2⟩ := share_bounds t
      have h0 : 0 < halfRoot := by unfold halfRoot; positivity
      obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ (show toroidal (t, u, w) = pole from h)
      have n1 := congrArg norm h1
      simp [Complex.norm_real, abs_of_pos h0, abs_of_nonneg (Real.sqrt_nonneg _)] at n1
      have t0 : t = 0 := by
        have := congrArg (· ^ 2) n1
        rw [div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 1 - t / √(1 + t ^ 2) by linarith),
          Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)] at this
        have h' : t / √(1 + t ^ 2) = 0 := by linarith [two_mul_halfRoot_sq]
        rcases div_eq_zero_iff.1 h' with h' | h'
        · exact h'
        · exact absurd h' (by positivity)
      subst t0
      have hh : √((1 : ℝ) / 2) = halfRoot := by
        rw [halfRoot, Real.sqrt_div zero_le_one, Real.sqrt_one, div_eq_div_iff
          (by positivity) two_ne_zero]
        nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      have key : ∀ r : ℝ, (halfRoot : ℂ) * (Circle.exp r : ℂ) = (halfRoot : ℂ) →
          ∃ k : ℤ, r = 2 * π * k := fun r hr => by
        have : Circle.exp r = 1 := Circle.ext <| by
          rw [Circle.coe_one]
          exact mul_left_cancel₀ (ofReal_ne_zero.2 h0.ne') (hr.trans (mul_one _).symm)
        obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 this
        exact ⟨k, by rw [hk]; ring⟩
      simp only [zero_div, sub_zero, add_zero, hh] at h1 h2
      obtain ⟨k, hk⟩ := key u h1
      obtain ⟨l, hl⟩ := key w h2
      exact ⟨(k, l), by rw [hk, hl]⟩
    exact (countable_range _).mono this
  have hrank : 1 < Module.rank ℝ (ℝ × ℝ × ℝ) := by
    rw [← Module.finrank_eq_rank]; norm_num
  have hrange : claspComplement = (ofPair ∘ toroidal) '' Sᶜ := by
    ext x
    constructor
    · intro hx
      obtain ⟨v, hv⟩ := exists_toroidal (mem_claspComplement.1 hx)
      exact ⟨v, fun e => toPair_ne_pole x (hv ▸ e), by rw [Function.comp_apply, hv, ofPair_toPair]⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨p1, p2⟩ := share_bounds v.1
      have hm : toroidal v ∈ offCircles := by
        refine ⟨?_, ?_, ?_⟩
        · simp only [toroidal, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
            Real.norm_eq_abs, sq_abs, Real.sq_sqrt p1.le, Real.sq_sqrt p2.le]
          ring
        · exact mul_ne_zero (ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 p1)) (Circle.coe_ne_zero _)
        · exact mul_ne_zero (ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 p2)) (Circle.coe_ne_zero _)
      rw [Function.comp_apply, mem_claspComplement, toPair_ofPair (mem_unitPairs_of_mem hm) hv]
      exact hm
  rw [hrange]
  refine (hcount.isPathConnected_compl_of_one_lt_rank hrank).isConnected.isPreconnected.image _
    fun v hv => ?_
  have hm : den (toroidal v) ≠ 0 := by
    obtain ⟨p1, p2⟩ := share_bounds v.1
    refine den_ne_zero ?_ hv
    simp only [unitPairs, mem_ofPred_eq, toroidal, normSq_mul, Circle.normSq_coe, mul_one,
      normSq_ofReal, Real.mul_self_sqrt p1.le, Real.mul_self_sqrt p2.le]
    ring
  have hc : Continuous toroidal := by
    unfold toroidal
    fun_prop (disch := intro x; positivity)
  exact ((contDiffAt_ofPair hm).continuousAt.comp hc.continuousAt).continuousWithinAt

/-- The exchange in space preserves orientation on the complement. -/
lemma preserves_spaceExchange {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ claspComplement) :
    PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) spaceExchange x := by
  let far : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 200
  have hs3 : sq3 far = 40000 := by simp [sq3, far]; norm_num
  have hbij : ∀ y ∈ claspComplement,
      Function.Bijective (differential (𝓡 3) (𝓡 3) spaceExchange y) := by
    intro y hy
    have e : spaceExchangeInv ∘ spaceExchange =ᶠ[𝓝 y] id := by
      filter_upwards [isOpen_claspComplement.mem_nhds hy] with z hz
      exact (spaceExchange_inverse hz).1
    have hd := (contDiffAt_spaceExchange hy).1.differentiableAt (by simp)
    have hd' := (contDiffAt_spaceExchange (spaceExchange_mem hy).1).2.differentiableAt (by simp)
    have hc : (fderiv ℝ spaceExchangeInv (spaceExchange y)).comp (fderiv ℝ spaceExchange y) =
        ContinuousLinearMap.id ℝ _ := by
      rw [← fderiv_comp y hd' hd, e.fderiv_eq, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ spaceExchange y) := fun v w hvw => by
      have h1 := congrArg (fun L => L v) hc
      have h2 := congrArg (fun L => L w) hc
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [← h1, ← h2, hvw]
    rw [differential, mfderiv_eq_fderiv]
    exact ⟨hinj, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ spaceExchange y).toLinearMap)).1 hinj⟩
  refine PreservesOrientationAt.of_isPreconnected isPreconnected_claspComplement
    (fun y hy => ((contDiffAt_spaceExchange hy).1.contMDiffAt).of_le (by simp)) hbij
    (spaceExchange_eq_self (x := far) (by rw [hs3]; norm_num)).1 ?_ hx
  refine PreservesOrientationAt.congr (preservesOrientationAt_id far) ?_
  have hc : Continuous sq3 := by unfold sq3; fun_prop
  filter_upwards [(isOpen_lt continuous_const hc).mem_nhds
    (show (10000 : ℝ) < sq3 far by rw [hs3]; norm_num)] with y hy
  exact (spaceExchange_eq_self hy.le).2

end Canon.ClaspModel

end
