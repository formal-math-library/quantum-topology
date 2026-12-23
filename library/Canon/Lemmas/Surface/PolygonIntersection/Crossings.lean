/-
The signed crossings of two loops of the polygon surface are the symplectic product of their
windings.
-/
import Canon.Lemmas.Surface.PolygonIntersection.Glued
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Data.Sign.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Signed crossings and windings

At a transverse crossing of a path with a loop the count of the loop between the two nearby points
of the path is minus the sign of the crossing, so the potential of the loop jumps by this amount.
Along a whole loop the jumps add up to minus the change of the symplectic product, which gives
`finsum_sign_eq_symplectic_winding`.
-/

open Set Topology Complex Real Metric Filter
open Canon.Skein (Disc)

noncomputable section

namespace Surface.PolygonIntersection

/-- The determinant of two vectors of the plane. -/
def det (v w : ℂ) : ℝ := v.re * w.im - v.im * w.re

theorem abs_det_le (v w : ℂ) : |det v w| ≤ ‖v‖ * ‖w‖ := by
  have h := abs_im_le_norm (starRingEnd ℂ v * w)
  rw [norm_mul, Complex.norm_conj] at h
  have e : det v w = (starRingEnd ℂ v * w).im := by simp [det]; ring
  rwa [e]

/-- A continuous function with integer values on an interval takes one value at both ends. -/
theorem eq_of_forall_int {f : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y) (hf : ContinuousOn f (Icc x y))
    (hz : ∀ u ∈ Icc x y, ∃ n : ℤ, f u = n) : f x = f y := by
  obtain ⟨m, hm⟩ := hz x (left_mem_Icc.2 hxy)
  obtain ⟨n, hn⟩ := hz y (right_mem_Icc.2 hxy)
  by_contra hne
  have hmn : m ≠ n := fun e => hne (by rw [hm, hn, e])
  have key : ((min m n : ℤ) : ℝ) + 1 / 2 ∈ uIcc (f x) (f y) := by
    rw [hm, hn]
    rcases lt_or_gt_of_ne hmn with h | h
    · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
      rw [min_eq_left h.le, uIcc_of_le (by linarith)]
      constructor <;> linarith
    · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
      rw [min_eq_right h.le, uIcc_of_ge (by linarith)]
      constructor <;> linarith
  obtain ⟨u, hu, hfu⟩ := intermediate_value_uIcc (by rwa [uIcc_of_le hxy]) key
  rw [uIcc_of_le hxy] at hu
  obtain ⟨k, hk⟩ := hz u hu
  rw [hk] at hfu
  have h1 : ((min m n : ℤ) : ℝ) < k := by linarith
  have h2 : (k : ℝ) < ((min m n + 1 : ℤ) : ℝ) := by push_cast at hfu ⊢; linarith
  have h1' : min m n < k := by exact_mod_cast h1
  have h2' : k < min m n + 1 := by exact_mod_cast h2
  omega

/-- The change over an interval of a function that is constant away from finitely many small
intervals is the sum of its changes over them. -/
theorem sub_eq_sum_jumps {q : ℝ → ℝ} {a δ : ℝ} (hδ : 0 < δ) (S : Finset ℝ) :
    ∀ b, a ≤ b → (∀ s ∈ S, a < s - δ ∧ s + δ < b) →
      (∀ s ∈ S, ∀ s' ∈ S, s < s' → s + δ < s' - δ) →
      (∀ x y, a ≤ x → x ≤ y → y ≤ b → (∀ s ∈ S, ∀ u ∈ Icc x y, δ ≤ |u - s|) → q x = q y) →
      q b - q a = ∑ s ∈ S, (q (s + δ) - q (s - δ)) := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro b hab _ _ hc
    rw [hc a b le_rfl hab le_rfl (by simp)]
    simp
  | insert M S hlt ih =>
    intro b hab hS hd hc
    have hM := hS M (Finset.mem_insert_self _ _)
    have hlt' : ∀ s ∈ S, s + δ < M - δ := fun s hs =>
      hd s (Finset.mem_insert_of_mem hs) M (Finset.mem_insert_self _ _) (hlt s hs)
    have h1 : q (M + δ) = q b := hc _ _ (by linarith [hM.1]) hM.2.le le_rfl fun s hs u hu => by
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact le_trans (by linarith [hu.1]) (le_abs_self _)
      · exact le_trans (by linarith [hu.1, hlt' s hs]) (le_abs_self _)
    have h2 := ih (M - δ) hM.1.le
      (fun s hs => ⟨(hS s (Finset.mem_insert_of_mem hs)).1, hlt' s hs⟩)
      (fun s hs s' hs' => hd s (Finset.mem_insert_of_mem hs) s' (Finset.mem_insert_of_mem hs'))
      fun x y hx hxy hy hav => hc x y hx hxy (by linarith [hM.2]) fun s hs u hu => by
        rcases Finset.mem_insert.1 hs with rfl | hs
        · exact le_trans (by linarith [hu.2]) (neg_le_abs _)
        · exact hav s hs u hu
    rw [Finset.sum_insert fun h => (hlt M h).false, ← h2, ← h1]
    ring

/-- The determinant of two nearly linear differences. -/
theorem abs_det_sub_le {v w f k : ℂ} {η h u : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) (hu : 0 ≤ u)
    (hf : ‖f‖ ≤ η * (|h| + u)) (hk : ‖k‖ ≤ 2 * η * u) :
    |det (h * w + u * v + f) (h * w - u * v + f + k) - 2 * h * u * det v w| ≤
      η * (2 * ‖w‖ + 4 * ‖v‖ + 4) * u * (|h| + u) := by
  have e : det (h * w + u * v + f) (h * w - u * v + f + k) - 2 * h * u * det v w =
      det ((h : ℂ) * w + u * v) k + det f (-(2 * u : ℂ) * v + k) := by
    simp [det]; ring
  have h1 : ‖(h : ℂ) * w + u * v‖ ≤ (|h| + u) * (‖w‖ + ‖v‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg hu]
    linarith [mul_nonneg (abs_nonneg h) (norm_nonneg v), mul_nonneg hu (norm_nonneg w)]
  have h2 : ‖-(2 * u : ℂ) * v + k‖ ≤ u * (2 * ‖v‖ + 2) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu, Complex.norm_ofNat]
    linarith [mul_le_mul_of_nonneg_right hη1 hu]
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_det_le _ _).trans
    (mul_le_mul h1 hk (norm_nonneg _) (by positivity))) ((abs_det_le _ _).trans
    (mul_le_mul hf h2 (norm_nonneg _) (by positivity)))).trans ?_)
  have k3 : 0 ≤ η * u * (|h| + u) := by positivity
  linarith

/-- The real part along `v` of a nearly linear difference has the sign of its coefficient. -/
theorem re_conj_mul_pos {v w f : ℂ} {η C K h u : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hC : 0 < C)
    (hK : 0 ≤ K) (hηV : η * (K * (‖w‖ + 1) + C) < ‖v‖ * C) (hu : 0 < u)
    (hf : ‖f‖ ≤ η * (|h| + u)) (hh : |h| * C ≤ η * K * u) :
    -(u * ‖v‖ ^ 2) < (starRingEnd ℂ v * (h * w + f)).re ∧
      (starRingEnd ℂ v * (h * w + f)).re < u * ‖v‖ ^ 2 := by
  have hV : 0 < ‖v‖ := by
    by_contra hV
    nlinarith [mul_nonneg hη.le (by positivity : 0 ≤ K * (‖w‖ + 1) + C), norm_nonneg v]
  have hb : |(starRingEnd ℂ v * (h * w + f)).re| ≤ ‖v‖ * (|h| * ‖w‖ + η * (|h| + u)) := by
    refine (abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ hf)) (norm_nonneg v)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h3 : (|h| * ‖w‖ + η * (|h| + u)) * C ≤ u * (η * (K * (‖w‖ + 1) + C)) := by
    have i1 := mul_le_mul_of_nonneg_left hh (norm_nonneg w)
    have i2 := mul_le_mul_of_nonneg_left hh hη.le
    have i3 := mul_le_mul_of_nonneg_left hη1 (by positivity : 0 ≤ η * K * u)
    linarith
  have h4 : (|h| * ‖w‖ + η * (|h| + u)) * C < u * ‖v‖ * C := by
    linarith [mul_lt_mul_of_pos_left hηV hu]
  have h5 := mul_lt_mul_of_pos_left (lt_of_mul_lt_mul_right h4 hC.le) hV
  obtain ⟨hl, hr⟩ := abs_le.1 hb
  constructor <;> linarith

/-- A small enough bound for the estimates at a crossing. -/
theorem exists_small {v w : ℂ} (hcr : det v w ≠ 0) : ∃ η > 0, η ≤ 1 ∧
    η * (2 * ‖w‖ + 4 * ‖v‖ + 4) < |det v w| ∧
    η * ((2 * ‖w‖ + 4 * ‖v‖ + 4) * (‖w‖ + 1) + |det v w|) < ‖v‖ * |det v w| := by
  have hC : 0 < |det v w| := abs_pos.2 hcr
  have hV : 0 < ‖v‖ := by rw [norm_pos_iff]; rintro rfl; simp [det] at hcr
  set B := (2 * ‖w‖ + 4 * ‖v‖ + 4) * (‖w‖ + 1) + |det v w|
  set K := 2 * ‖w‖ + 4 * ‖v‖ + 4
  have e1 : Tendsto (fun η : ℝ => η * K) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).mul_const K
  have e2 : Tendsto (fun η : ℝ => η * B) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).mul_const B
  obtain ⟨η, hη, h1, h2⟩ := (((Ioo_mem_nhdsGT one_pos : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0)) |>
    fun h => ((eventually_mem_set.2 h).and (((e1.eventually (gt_mem_nhds hC)).filter_mono
      nhdsWithin_le_nhds).and ((e2.eventually (gt_mem_nhds (mul_pos hV hC))).filter_mono
      nhdsWithin_le_nhds))).exists)
  exact ⟨η, hη.1, hη.2.le, h1, h2⟩

/-- The estimate at a transverse crossing: with nearly straight paths the segment is seen from the
crossing path as in the linear case. -/
theorem ratio_near_crossing {v w : ℂ} (hcr : det v w ≠ 0) : ∃ η > 0, ∀ {p z x₁ x₂ : ℂ} {h u : ℝ},
    0 < u → ‖z - p - h * w‖ ≤ η * |h| → ‖x₁ - p - u * v‖ ≤ η * u → ‖x₂ - p + u * v‖ ≤ η * u →
      z ≠ x₁ ∧ z ≠ x₂ ∧ ¬((ratio x₁ x₂ z).im = 0 ∧ 0 ≤ (ratio x₁ x₂ z).re) ∧
        (u ≤ |h| → ((ratio x₁ x₂ z).im < 0 ↔ h * det v w < 0)) := by
  obtain ⟨η, hη0, hη1, hηK, hηV⟩ := exists_small hcr
  set C : ℝ := |det v w| with hC
  set K : ℝ := 2 * ‖w‖ + 4 * ‖v‖ + 4 with hK
  have hC0 : 0 < C := abs_pos.2 hcr
  have hK0 : 0 ≤ K := by positivity
  refine ⟨η, hη0, fun {p z x₁ x₂ h u} hu hz h₁ h₂ => ?_⟩
  set e := z - p - h * w
  set e₁ := x₁ - p - u * v
  set e₂ := x₂ - p + u * v
  have hN : z - x₁ = h * w - u * v + (e - e₁) := by simp only [e, e₁]; ring
  have hD : z - x₂ = h * w + u * v + (e - e₂) := by simp only [e, e₂]; ring
  have hf₁ : ‖e - e₁‖ ≤ η * (|h| + u) := (norm_sub_le _ _).trans (by linarith)
  have hf₂ : ‖e - e₂‖ ≤ η * (|h| + u) := (norm_sub_le _ _).trans (by linarith)
  have hg : ‖e₂ - e₁‖ ≤ 2 * η * u := (norm_sub_le _ _).trans (by linarith)
  have hdet : |det (z - x₂) (z - x₁) - 2 * h * u * det v w| ≤ η * K * u * (|h| + u) := by
    rw [hD, show z - x₁ = h * w - u * v + (e - e₂) + (e₂ - e₁) by rw [hN]; ring]
    exact abs_det_sub_le hη0.le hη1 hu.le hf₂ hg
  have hreal : det (z - x₂) (z - x₁) = 0 →
      0 < (starRingEnd ℂ v * (z - x₂)).re ∧ (starRingEnd ℂ v * (z - x₁)).re < 0 := by
    intro h0
    rw [h0, zero_sub, abs_neg, abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos hu, ← hC] at hdet
    have h5 : 2 * |h| * C ≤ η * K * (|h| + u) := le_of_mul_le_mul_right (by linarith) hu
    have hh : |h| * C ≤ η * K * u := by
      have := mul_le_mul_of_nonneg_left hηK.le (abs_nonneg h)
      linarith
    obtain ⟨l2, -⟩ := re_conj_mul_pos hη0 hη1 hC0 hK0 hηV hu hf₂ hh
    obtain ⟨-, r1⟩ := re_conj_mul_pos hη0 hη1 hC0 hK0 hηV hu hf₁ hh
    have hv2 : ‖v‖ ^ 2 = v.re * v.re + v.im * v.im := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [hv2] at l2 r1
    rw [hD, hN]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im] at l2 r1 ⊢
    constructor <;> linarith
  have him : (ratio x₁ x₂ z).im = det (z - x₂) (z - x₁) / normSq (z - x₂) := by
    rw [ratio, Complex.div_im, det, ← sub_div]; ring_nf
  have hz1 : z ≠ x₁ := fun e' => by
    have := (hreal (by simp [e', det])).2; simp [e'] at this
  have hz2 : z ≠ x₂ := fun e' => by
    have := (hreal (by simp [e', det])).1; simp [e'] at this
  have hpos : 0 < normSq (z - x₂) := normSq_pos.2 (sub_ne_zero.2 hz2)
  refine ⟨hz1, hz2, ?_, fun huh => ?_⟩
  · rintro ⟨hi, hr⟩
    rw [him, div_eq_zero_iff, or_iff_left hpos.ne'] at hi
    obtain ⟨p2, p1⟩ := hreal hi
    have hrr : ratio x₁ x₂ z = ((ratio x₁ x₂ z).re : ℂ) := Complex.ext rfl (by
      rw [him, hi, zero_div]; rfl)
    have e' : z - x₁ = ((ratio x₁ x₂ z).re : ℂ) * (z - x₂) := by
      rw [← hrr, ratio, div_mul_cancel₀ _ (sub_ne_zero.2 hz2)]
    rw [e', mul_left_comm, Complex.re_ofReal_mul] at p1
    exact p1.not_ge (mul_nonneg hr p2.le)
  · rw [him, div_lt_iff₀ hpos, zero_mul]
    have hd := abs_le.1 hdet
    have hbig : η * K * u * (|h| + u) < 2 * u * |h * det v w| := by
      rw [abs_mul, ← hC]
      have hh0 : 0 < |h| := hu.trans_le huh
      have i1 := mul_lt_mul_of_pos_right hηK (mul_pos hu hh0)
      have i2 := mul_le_mul_of_nonneg_left huh (by positivity : 0 ≤ η * K * u)
      linarith
    constructor
    · intro h'
      by_contra hn
      rw [abs_of_nonneg (not_lt.1 hn)] at hbig
      linarith
    · intro h'
      rw [abs_of_neg h'] at hbig
      linarith

variable {g : ℕ}

theorem lift_mk {z : Disc} (hz : ‖(z : ℂ)‖ < 1) : lift (Quotient.mk _ z : Space g) = z := by
  obtain e | ⟨-, e, -⟩ := glued_of_mk_eq (Quotient.out_eq (Quotient.mk _ z : Space g))
  · exact congrArg Subtype.val e
  · exact absurd e hz.ne

theorem mk_lift (x : Space g) :
    Quotient.mk _ (⟨lift x, mem_closedBall_zero_iff.2 (norm_lift_le x)⟩ : Disc) = x :=
  Quotient.out_eq x

theorem isClosed_setOf_norm_lift_le {R : ℝ} (hR : R < 1) :
    IsClosed {x : Space g | ‖lift x‖ ≤ R} := by
  have e : {x : Space g | ‖lift x‖ ≤ R} =
      (Quotient.mk _ : Disc → Space g) '' {z | ‖(z : ℂ)‖ ≤ R} := by
    ext x
    refine ⟨fun h => ⟨_, h, mk_lift x⟩, ?_⟩
    rintro ⟨z, hz, rfl⟩
    show ‖lift _‖ ≤ R
    rw [lift_mk (lt_of_le_of_lt hz hR)]
    exact hz
  rw [e]
  exact (isProperMap_mk g).isClosedMap _ (isClosed_le (by fun_prop) continuous_const)

theorem continuousAt_lift_comp {T : Type*} [TopologicalSpace T] {f : T → Space g}
    (hf : Continuous f) {t : T} (ht : ‖lift (f t)‖ < 1) :
    ContinuousAt (fun s => lift (f s)) t := by
  let U : Set (Space g) := {x | ‖lift x‖ < 1}
  have hU : IsOpen U := by
    rw [← isClosed_compl_iff]
    have e : Uᶜ = (Quotient.mk _ : Disc → Space g) '' {z | ‖(z : ℂ)‖ = 1} := by
      ext x
      refine ⟨fun h => ⟨_, le_antisymm (norm_lift_le x) (not_lt.1 h), mk_lift x⟩, ?_⟩
      rintro ⟨z, hz, rfl⟩ hlt
      obtain e | ⟨e, -, -⟩ := glued_of_mk_eq (Quotient.out_eq (Quotient.mk _ z : Space g))
      · exact (show ‖lift _‖ < 1 from hlt).ne (by
          show ‖((Quotient.out _ : Disc) : ℂ)‖ = 1
          rw [e]; exact hz)
      · exact hlt.ne e
    rw [e]
    exact (isProperMap_mk g).isClosedMap _ (isClosed_eq (by fun_prop) continuous_const)
  have hc : ContinuousOn (fun s => lift (f s)) (f ⁻¹' U) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_comp_lift (g := g) (P := Unit) (hf.comp continuous_subtype_val) U
      (fun s : f ⁻¹' U => s.2) (G := fun p => p.2) ?_ ?_).comp (Continuous.prodMk_right ())
    · exact continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    · intro _ z z' hz h
      obtain e | ⟨e, -, -⟩ := glued_of_mk_eq h
      · rw [e]
      · exfalso
        obtain e' | ⟨e', -, -⟩ := glued_of_mk_eq (Quotient.out_eq (Quotient.mk _ z : Space g))
        · exact (show ‖lift (Quotient.mk _ z : Space g)‖ < 1 from hz).ne (by
            show ‖((Quotient.out _ : Disc) : ℂ)‖ = 1
            rw [e']; exact e)
        · exact (show ‖lift (Quotient.mk _ z : Space g)‖ < 1 from hz).ne e'
  exact hc.continuousAt ((hU.preimage hf).mem_nhds ht)

/-- Representatives of a point of the circle in a period. -/
def rep (c : ℝ) (θ : Circle) : ℝ := toIcoMod Real.two_pi_pos c (arg (θ : ℂ))

theorem exp_rep (c : ℝ) (θ : Circle) : Circle.exp (rep c θ) = θ := by
  rw [rep, toIcoMod, zsmul_eq_mul]
  refine (Circle.exp_eq_exp.2 ⟨-toIcoDiv Real.two_pi_pos c (arg (θ : ℂ)), ?_⟩).trans
    (Circle.exp_arg θ)
  push_cast
  ring

theorem rep_mem (c : ℝ) (θ : Circle) : rep c θ ∈ Ico c (c + 2 * π) := toIcoMod_mem_Ico _ _ _

theorem rep_exp {c τ : ℝ} (h : τ ∈ Ico c (c + 2 * π)) : rep c (Circle.exp τ) = τ := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (exp_rep c (Circle.exp τ))
  have h2 := rep_mem c (Circle.exp τ)
  have hlo : (-1 : ℝ) < m := by nlinarith [h.1, h.2, h2.1, h2.2, Real.pi_pos]
  have hhi : (m : ℝ) < 1 := by nlinarith [h.1, h.2, h2.1, h2.2, Real.pi_pos]
  have hlo' : (-1 : ℤ) < m := by exact_mod_cast hlo
  have hhi' : m < 1 := by exact_mod_cast hhi
  rw [show m = 0 by omega, Int.cast_zero, zero_mul, add_zero] at hm
  exact hm

theorem norm_sub_le_of_hasDerivAt {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ h in 𝓝 (0 : ℝ), ‖f (x + h) - f x - h * f'‖ ≤ η * |h| := by
  filter_upwards [(hasDerivAt_iff_isLittleO_nhds_zero.1 hf).bound hη] with h hh
  rwa [Complex.real_smul, Real.norm_eq_abs] at hh

/-- Some time does not lie over a given finite set of points of the circle. -/
theorem exists_exp_notMem (T : Finset Circle) : ∃ c, Circle.exp c ∉ T := by
  obtain ⟨c, hc, hc'⟩ := (Ico_infinite Real.two_pi_pos).exists_notMem_finset (T.image (rep 0))
  exact ⟨c, fun h => hc' (Finset.mem_image.2 ⟨_, h, rep_exp (by simpa using hc)⟩)⟩

/-- A property of all small enough positive numbers. -/
theorem eventually_forall_abs_le {P : ℝ → Prop} (h : ∀ᶠ u in 𝓝 (0 : ℝ), P u) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ u, |u| ≤ δ → P u := by
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ u hu
  exact hP (by rw [Real.dist_eq, sub_zero]; exact hu.trans_lt hδ.2)

/-- A damping that is `1` near a point of the open disc and `0` near the circle. -/
theorem exists_bump {p : ℂ} (hp : ‖p‖ < 1) : ∃ r > 0, ∃ χ : ℂ → ℝ, Continuous χ ∧
    ‖p‖ + r < 1 ∧ (∀ z, ‖z - p‖ ≤ r / 2 → χ z = 1) ∧ ∀ z, r ≤ ‖z - p‖ → χ z = 0 := by
  refine ⟨(1 - ‖p‖) / 2, by linarith,
    fun z => max 0 (min 1 (2 - 2 * ‖z - p‖ / ((1 - ‖p‖) / 2))), by fun_prop, by linarith,
    fun z hz => ?_, fun z hz => ?_⟩
  · beta_reduce
    rw [min_eq_left, max_eq_right zero_le_one]
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by linarith)]
    linarith
  · refine max_eq_left ((min_le_right _ _).trans ?_)
    rw [sub_nonpos, le_div_iff₀ (by linarith)]
    linarith

/-- **The jump at a crossing.**  If a path crosses the loop `β` transversally at each time at
which `β` passes its point `p`, then `β` counts minus the sum of the signs between nearby points. -/
theorem cut_eq_neg_sum_sign (β : C(Circle, Space g)) {p v : ℂ} (hp : ‖p‖ < 1) {a : ℝ → ℂ}
    (ha0 : a 0 = p) (ha : HasDerivAt a v 0) (T : Finset Circle)
    (hT : ∀ t, lift (β t) = p ↔ t ∈ T) {w : Circle → ℂ}
    (hw : ∀ t ∈ T, HasDerivAt (fun u => lift (β (t * Circle.exp u))) (w t) 0 ∧ det v (w t) ≠ 0) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), a u ∉ over β ∧ a (-u) ∉ over β ∧
      cut β (a u) (a (-u)) = -∑ t ∈ T, (SignType.sign (det v (w t)) : ℤ) := by
  obtain ⟨c, hθ₀⟩ := exists_exp_notMem T
  let L : ℝ → ℂ := fun τ => lift (β (Circle.exp τ))
  let S : Finset ℝ := T.image (rep c)
  have hSmem : ∀ s ∈ S, c < s ∧ s < c + 2 * π ∧ Circle.exp s ∈ T ∧ L s = p ∧
      HasDerivAt L (w (Circle.exp s)) s := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
    have hm := rep_mem c t
    refine ⟨hm.1.lt_of_ne fun e => hθ₀ ?_, hm.2, by rwa [exp_rep],
      by simp only [L, exp_rep]; exact (hT t).2 ht, ?_⟩
    · rw [e, exp_rep]; exact ht
    · rw [exp_rep]
      have h : HasDerivAt (fun τ => lift (β (t * Circle.exp (τ - rep c t)))) (w t) (rep c t) :=
        HasDerivAt.comp_sub_const (rep c t) (rep c t) (by rw [sub_self]; exact (hw t ht).1)
      convert h using 3 with τ
      rw [Circle.exp_sub, exp_rep, mul_div_cancel]
  obtain ⟨r, hr, χ, hχ, hpr, hχ1, hχ0⟩ := exists_bump hp
  choose! η hη0 hη using fun s (hs : s ∈ S) =>
    ratio_near_crossing (v := v) (w := w (Circle.exp s)) (hw _ (hSmem s hs).2.2.1).2
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (∀ s ∈ S, c < s - δ ∧ s + δ < c + 2 * π) ∧
      (∀ s ∈ S, ∀ s' ∈ S, s < s' → s + δ < s' - δ) ∧
      ∀ s ∈ S, ∀ h, |h| ≤ δ →
        ‖L (s + h) - p - h * w (Circle.exp s)‖ ≤ η s * |h| ∧ ‖L (s + h) - p‖ ≤ r / 2 := by
    refine (eventually_all_finset S).2 (fun s hs => ?_) |>.and ((eventually_all_finset S).2
      (fun s hs => (eventually_all_finset S).2 fun s' hs' => ?_) |>.and
        ((eventually_all_finset S).2 fun s hs => ?_))
    · have h1 := (hSmem s hs).1
      have h2 := (hSmem s hs).2.1
      filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.2 h1) (sub_pos.2 h2))] with δ hδ
      constructor <;> linarith [hδ.2, min_le_left (s - c) (c + 2 * π - s),
        min_le_right (s - c) (c + 2 * π - s)]
    · rcases lt_or_ge s s' with h | h
      · filter_upwards [Ioo_mem_nhdsGT (half_pos (sub_pos.2 h))] with δ hδ _
        linarith [hδ.2]
      · exact Eventually.of_forall fun _ h' => absurd h' h.not_gt
    · obtain ⟨-, -, -, hLs, hd⟩ := hSmem s hs
      refine eventually_forall_abs_le ?_
      have hc : Tendsto (fun h => ‖L (s + h) - p‖) (𝓝 0) (𝓝 0) := by
        have h := ((hd.continuousAt.tendsto.comp (tendsto_const_nhds.add tendsto_id |>.mono_right
          (le_of_eq (congrArg 𝓝 (add_zero s))))).sub_const p).norm
        simpa [Function.comp_def, hLs] using h
      filter_upwards [norm_sub_le_of_hasDerivAt hd (hη0 s hs), hc.eventually
        (ge_mem_nhds (half_pos hr))] with h h1 h2
      exact ⟨hLs ▸ h1, h2⟩
  obtain ⟨δ, ⟨hSin, hSsep, hSδ⟩, hδ : 0 < δ⟩ := (hsmall.and self_mem_nhdsWithin).exists
  have hexp : ∀ τ ∈ Icc c (c + 2 * π), L τ = p → τ ∈ S := by
    intro τ hτ hLp
    have hm : Circle.exp τ ∈ T := (hT _).1 hLp
    rcases hτ.2.lt_or_eq with h | h
    · exact Finset.mem_image.2 ⟨_, hm, rep_exp ⟨hτ.1, h⟩⟩
    · exact absurd (by rw [h, Circle.exp_add, Circle.exp_two_pi, mul_one] at hm; exact hm) hθ₀
  let A : Set ℝ := {τ | τ ∈ Icc c (c + 2 * π) ∧ ∀ s ∈ S, δ ≤ |τ - s|}
  obtain ⟨ρ, hρ, hρA⟩ : ∃ ρ > 0, ∀ τ ∈ A, ρ ≤ ‖L τ - p‖ := by
    have hAc : IsCompact A := by
      refine isCompact_Icc.of_isClosed_subset ?_ fun τ h => h.1
      have e : A = Icc c (c + 2 * π) ∩ ⋂ s ∈ S, {τ | δ ≤ |τ - s|} := by ext τ; simp [A]
      rw [e]
      exact isClosed_Icc.inter (isClosed_biInter fun s _ => isClosed_le continuous_const (by fun_prop))
    let Q : Set ℂ := (fun z : Disc => (z : ℂ)) '' ((Quotient.mk _ : Disc → Space g) ⁻¹'
      ((fun τ => β (Circle.exp τ)) '' A))
    have hQ : IsCompact Q := ((isProperMap_mk g).isCompact_preimage
      (hAc.image (β.continuous.comp Circle.exp.continuous))).image continuous_subtype_val
    have hpQ : p ∉ Q := by
      rintro ⟨z, ⟨τ, hτ, e⟩, rfl⟩
      have hL : L τ = z := by simp only [L] at *; rw [show β (Circle.exp τ) = Quotient.mk _ z from e, lift_mk hp]
      have := hτ.2 τ (hexp τ hτ.1 hL)
      simp at this
      linarith
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hQ.isClosed.isOpen_compl p hpQ
    refine ⟨ρ, hρ, fun τ hτ => not_lt.1 fun hlt => hsub (mem_ball_iff_norm.2 hlt) ?_⟩
    exact ⟨⟨L τ, mem_closedBall_zero_iff.2 (norm_lift_le _)⟩, ⟨τ, hτ, (mk_lift _).symm⟩, rfl⟩
  have hnear : ∀ᶠ u in 𝓝 (0 : ℝ), ‖a u - p‖ < min ρ (r / 2) ∧
      ∀ s ∈ S, ‖a u - p - u * v‖ ≤ η s * |u| := by
    refine Eventually.and ?_ ((eventually_all_finset S).2 fun s hs => ?_)
    · have hc : Tendsto (fun u => ‖a u - p‖) (𝓝 0) (𝓝 0) := by
        simpa [ha0] using (ha.continuousAt.tendsto.sub_const p).norm
      exact hc.eventually (gt_mem_nhds (lt_min hρ (half_pos hr)))
    · filter_upwards [norm_sub_le_of_hasDerivAt ha (hη0 s hs)] with u hu
      rwa [zero_add, ha0] at hu
  filter_upwards [eventually_forall_abs_le hnear, Ioo_mem_nhdsGT hδ] with u hu hu'
  obtain ⟨hu0, huδ⟩ := hu'
  obtain ⟨h1n, h1b⟩ := hu u (abs_of_pos hu0).le
  obtain ⟨h2n, h2b⟩ := hu (-u) (by rw [abs_neg, abs_of_pos hu0])
  have hseg : ∀ z ∈ segment ℝ (a u) (a (-u)), ‖z - p‖ < min ρ (r / 2) := fun z hz =>
    mem_ball_iff_norm.1 ((convex_ball p (min ρ (r / 2))).segment_subset (mem_ball_iff_norm.2 h1n)
      (mem_ball_iff_norm.2 h2n) hz)
  have hkey : ∀ τ ∈ Icc c (c + 2 * π), (∃ s ∈ S, |τ - s| < δ) ∨ τ ∈ A := fun τ hτ => by
    by_cases h : ∃ s ∈ S, |τ - s| < δ
    · exact Or.inl h
    · exact Or.inr ⟨hτ, fun s hs => not_lt.1 fun h' => h ⟨s, hs, h'⟩⟩
  have hclose : ∀ s ∈ S, ∀ h, |h| ≤ δ → L (s + h) ≠ a u ∧ L (s + h) ≠ a (-u) ∧
      ¬((ratio (a u) (a (-u)) (L (s + h))).im = 0 ∧ 0 ≤ (ratio (a u) (a (-u)) (L (s + h))).re) ∧
      (u ≤ |h| → ((ratio (a u) (a (-u)) (L (s + h))).im < 0 ↔ h * det v (w (Circle.exp s)) < 0)) :=
    fun s hs h hh => by
      have e1 := h1b s hs
      have e2 := h2b s hs
      rw [abs_of_pos hu0] at e1
      rw [abs_neg, abs_of_pos hu0] at e2
      exact hη s hs hu0 (hSδ s hs h hh).1 e1 (by convert e2 using 2; push_cast; ring)
  have hoff : ∀ x ∈ segment ℝ (a u) (a (-u)),
      (∀ s ∈ S, ∀ h, |h| ≤ δ → L (s + h) ≠ x) → x ∉ over β := by
    rintro _ hx hne ⟨z, ⟨θ, hθ⟩, rfl⟩
    have hz : ‖(z : ℂ)‖ < 1 := by
      linarith [(hseg _ hx).trans_le (min_le_right _ _), norm_le_insert' (z : ℂ) p]
    have hL : L (rep c θ) = z := by simp only [L, exp_rep]; rw [hθ, lift_mk hz]
    rcases hkey (rep c θ) (Ico_subset_Icc_self (rep_mem c θ)) with ⟨s, hs, hsτ⟩ | hA
    · exact hne s hs (rep c θ - s) hsτ.le (by rw [add_sub_cancel, hL])
    · have := hρA _ hA
      rw [hL] at this
      linarith [(hseg _ hx).trans_le (min_le_left _ _)]
  have ho1 := hoff _ (left_mem_segment ℝ _ _) fun s hs h hh => (hclose s hs h hh).1
  have ho2 := hoff _ (right_mem_segment ℝ _ _) fun s hs h hh => (hclose s hs h hh).2.1
  have hd : Damps β χ (a u) (a (-u)) := ⟨ho1, ho2,
    fun z _ hz => hχ1 z ((hseg z hz).le.trans (min_le_right _ _)),
    fun z _ hz => hχ0 z (by linarith [norm_le_insert' z p])⟩
  refine ⟨ho1, ho2, ?_⟩
  rw [cut_eq hχ hd]
  obtain ⟨F, hF⟩ := Circle.exists_lift (cutLoop hχ hd)
  let P : ℝ → ℝ := fun τ => χ (L τ) * arg (ratio (a u) (a (-u)) (L τ))
  have hFP : ∀ τ, ∃ n : ℤ, (F τ - P τ) / (2 * π) = n := fun τ => by
    have h := hF τ
    simp only [cutLoop, ContinuousMap.coe_mk, cutPhase] at h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    exact ⟨m, by rw [hm]; simp only [P, L]; field_simp; ring⟩
  have hq : ∀ x y, c ≤ x → x ≤ y → y ≤ c + 2 * π → (∀ s ∈ S, ∀ τ ∈ Icc x y, δ ≤ |τ - s|) →
      (F x - P x) / (2 * π) = (F y - P y) / (2 * π) := by
    intro x y hx hxy hy hav
    refine eq_of_forall_int (f := fun τ => (F τ - P τ) / (2 * π)) hxy ?_ fun τ _ => hFP τ
    refine (F.continuous.continuousOn.sub ?_).div_const _
    intro τ hτ
    refine ContinuousAt.continuousWithinAt ?_
    have hA : τ ∈ A := ⟨⟨hx.trans hτ.1, hτ.2.trans hy⟩, fun s hs => hav s hs τ hτ⟩
    by_cases hin : ‖L τ‖ < 1
    · have hLc : ContinuousAt L τ :=
        continuousAt_lift_comp (β.continuous.comp Circle.exp.continuous) hin
      have hns : L τ ∉ segment ℝ (a u) (a (-u)) := fun h => by
        linarith [hρA τ hA, (hseg _ h).trans_le (min_le_left _ _)]
      have hnb : L τ ≠ a (-u) := fun h => hns (h ▸ right_mem_segment ℝ _ _)
      exact (hχ.continuousAt.comp hLc).mul
        ((continuousAt_arg (ratio_mem_slitPlane hnb hns)).comp
          (f := fun t => ratio (a u) (a (-u)) (L t))
          ((hLc.sub continuousAt_const).div (hLc.sub continuousAt_const) (sub_ne_zero.2 hnb)))
    · have hev : ∀ᶠ t in 𝓝 τ, ‖p‖ + r < ‖L t‖ := by
        have ho := ((isClosed_setOf_norm_lift_le (g := g) hpr).isOpen_compl.preimage
          (β.continuous.comp Circle.exp.continuous)).mem_nhds
          (show ¬‖L τ‖ ≤ ‖p‖ + r by linarith [not_lt.1 hin])
        filter_upwards [ho] with t ht
        exact not_le.1 ht
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hev] with t ht
      rw [show P t = 0 * arg (ratio (a u) (a (-u)) (L t)) by
        simp only [P]; rw [hχ0 _ (by linarith [norm_le_insert' (L t) p])], zero_mul]
  have hjump : ∀ s ∈ S, (F (s + δ) - P (s + δ)) / (2 * π) - (F (s - δ) - P (s - δ)) / (2 * π) =
      -((SignType.sign (det v (w (Circle.exp s))) : ℤ) : ℝ) := by
    intro s hs
    let R : ℝ → ℂ := fun τ => ratio (a u) (a (-u)) (L τ)
    have hcl : ∀ τ ∈ Icc (s - δ) (s + δ), L τ ≠ a (-u) ∧ ¬((R τ).im = 0 ∧ 0 ≤ (R τ).re) ∧
        χ (L τ) = 1 ∧ ‖L τ‖ < 1 := fun τ hτ => by
      have hh : |τ - s| ≤ δ := abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have h1 := hclose s hs _ hh
      have h2 := (hSδ s hs _ hh).2
      rw [add_sub_cancel] at h1 h2
      exact ⟨h1.2.1, h1.2.2.1, hχ1 _ h2, by linarith [norm_le_insert' (L τ) p]⟩
    have hconst : (F (s - δ) - arg (-R (s - δ)) - π) / (2 * π) =
        (F (s + δ) - arg (-R (s + δ)) - π) / (2 * π) := by
      refine eq_of_forall_int (f := fun τ => (F τ - arg (-R τ) - π) / (2 * π)) (by linarith)
        (fun τ hτ => ContinuousAt.continuousWithinAt ?_) fun τ hτ => ?_
      · obtain ⟨hne, hn, -, hlt⟩ := hcl τ hτ
        have hLc : ContinuousAt L τ :=
          continuousAt_lift_comp (β.continuous.comp Circle.exp.continuous) hlt
        exact ((F.continuous.continuousAt.sub ((continuousAt_arg (neg_mem_slitPlane hn)).comp
          (f := fun t => -R t) (((hLc.sub continuousAt_const).div (hLc.sub continuousAt_const)
            (sub_ne_zero.2 hne)).neg))).sub continuousAt_const).div_const _
      · obtain ⟨-, hn, hc1, -⟩ := hcl τ hτ
        obtain ⟨k, hk⟩ := hFP τ
        have hP : P τ = arg (R τ) := by simp only [P, R, hc1, one_mul]
        rw [hP, div_eq_iff (by positivity)] at hk
        by_cases hi : (R τ).im < 0
        · refine ⟨k - 1, ?_⟩
          have h3 := arg_add_side hn
          rw [if_pos hi] at h3
          push_cast
          field_simp
          linarith
        · refine ⟨k, ?_⟩
          have h3 := arg_add_side hn
          rw [if_neg hi] at h3
          field_simp
          linarith
    obtain ⟨-, hnp, hcp, -⟩ := hcl (s + δ) ⟨by linarith, le_rfl⟩
    obtain ⟨-, hnm, hcm, -⟩ := hcl (s - δ) ⟨le_rfl, by linarith⟩
    have hip := (hclose s hs δ (abs_of_pos hδ).le).2.2.2 (by rw [abs_of_pos hδ]; exact huδ.le)
    have him := (hclose s hs (-δ) (by rw [abs_neg, abs_of_pos hδ])).2.2.2
      (by rw [abs_neg, abs_of_pos hδ]; exact huδ.le)
    rw [← sub_eq_add_neg] at him
    have e1 := arg_add_side hnp
    have e2 := arg_add_side hnm
    have hP1 : P (s + δ) = arg (R (s + δ)) := by simp only [P, R, hcp, one_mul]
    have hP2 : P (s - δ) = arg (R (s - δ)) := by simp only [P, R, hcm, one_mul]
    rw [hP1, hP2]
    have hne := (hw _ (hSmem s hs).2.2.1).2
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · rw [sign_neg hneg]
      rw [if_pos (hip.2 (by nlinarith))] at e1
      rw [if_neg fun h => (him.1 h).not_ge (by nlinarith)] at e2
      simp only [SignType.coe_neg_one, Int.cast_neg, Int.cast_one, neg_neg]
      field_simp at hconst ⊢
      linarith
    · rw [sign_pos hpos]
      rw [if_neg fun h => (hip.1 h).not_ge (by nlinarith)] at e1
      rw [if_pos (him.2 (by nlinarith))] at e2
      simp only [SignType.coe_one, Int.cast_one]
      field_simp at hconst ⊢
      linarith
  have hper : Circle.exp (c + 2 * π) = Circle.exp c := by
    rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
  have key := sub_eq_sum_jumps (q := fun τ => (F τ - P τ) / (2 * π)) hδ S (c + 2 * π)
    (by linarith [Real.pi_pos]) hSin hSsep hq
  rw [Finset.sum_congr rfl hjump, Finset.sum_image fun t _ t' _ h => by
    simpa [exp_rep] using congrArg Circle.exp h] at key
  simp only [exp_rep, Finset.sum_neg_distrib] at key
  have hdeg := Circle.lift_add_two_pi F.continuous hF c
  have hPper : P (c + 2 * π) = P c := by simp only [P, L, hper]
  rw [hdeg, hPper] at key
  have : (Circle.degree (cutLoop hχ hd) : ℝ) =
      ((-∑ t ∈ T, (SignType.sign (det v (w t)) : ℤ) : ℤ) : ℝ) := by
    rw [Int.cast_neg, Int.cast_sum, ← key]
    field_simp
    ring
  exact_mod_cast this

/-- **Signed crossings through windings.**  For loops that meet finitely often, transversally and
inside the cell, the sum of the signs is the symplectic product of the windings. -/
theorem finsum_sign_eq_symplectic_winding {α β : C(Circle, Space g)} {v w : Circle → ℂ}
    (h : ∀ s t, α s = β t → ‖lift (α s)‖ < 1 ∧
      HasDerivAt (fun u => lift (α (s * Circle.exp u))) (v s) 0 ∧
      HasDerivAt (fun u => lift (β (t * Circle.exp u))) (w t) 0 ∧ det (v s) (w t) ≠ 0)
    (hfin : {p : Circle × Circle | α p.1 = β p.2}.Finite) :
    ∑ᶠ p ∈ {p : Circle × Circle | α p.1 = β p.2}, (SignType.sign (det (v p.1) (w p.2)) : ℤ) =
      symplectic g (winding α) (winding β) := by
  classical
  let Pr := hfin.toFinset
  let Sα : Finset Circle := Pr.image Prod.fst
  obtain ⟨c, hθ₀⟩ := exists_exp_notMem Sα
  let A : ℝ → ℂ := fun τ => lift (α (Circle.exp τ))
  have hmemS : ∀ θ, θ ∈ Sα ↔ α θ ∈ range β := fun θ => by
    simp only [Sα, Pr, Finset.mem_image, Set.Finite.mem_toFinset]
    exact ⟨fun ⟨q, hq, e⟩ => ⟨q.2, e ▸ (hq : α q.1 = β q.2).symm⟩,
      fun ⟨t, e⟩ => ⟨(θ, t), e.symm, rfl⟩⟩
  have hover : ∀ τ, A τ ∈ over β ↔ Circle.exp τ ∈ Sα := fun τ => by
    rw [hmemS]
    simp only [A]
    exact (mem_over ⟨_, mem_closedBall_zero_iff.2 (norm_lift_le _)⟩).trans (by rw [mk_lift])
  have hb : A c ∉ over β := fun e => hθ₀ ((hover c).1 e)
  obtain ⟨T, hT⟩ := exists_windingLift α
  let W : ℕ → ℝ := fun l => (winding β l : ℝ)
  let E : ℝ → ℝ := fun τ => symplectic g (fun l => coord g l (A τ)) W - symplectic g (fun l => T l τ) W
  let q : ℝ → ℝ := fun τ => potential β (A c) (A τ) - symplectic g (fun l => T l τ) W
  have hE : ∀ τ, ∃ n : ℤ, E τ = n := fun τ => by
    choose m hm using fun l (hl : l % 4 < 2) (hl' : l + 3 ≤ 4 * g) => (hT l hl hl').2.2 τ
    let M : ℕ → ℤ := fun l => if h : l % 4 < 2 ∧ l + 3 ≤ 4 * g then m l h.1 h.2 else 0
    refine ⟨symplectic g M (winding β), ?_⟩
    rw [← symplectic_intCast]
    refine ((symplectic_sub_left g _ _ W).symm.trans (symplectic_congr (fun l hl hl' => ?_)
      fun _ _ _ => rfl))
    show coord g l (A τ) - T l τ = _
    simp only [M, dif_pos (And.intro hl hl')]
    exact hm l hl hl'
  have hqE : ∀ τ, q τ = cut β (A τ) (A c) + E τ := fun τ => by
    simp only [q, E, potential, W]; ring
  have hq : ∀ τ, ∃ n : ℤ, q τ = n := fun τ => by
    obtain ⟨n, hn⟩ := hE τ
    exact ⟨cut β (A τ) (A c) + n, by rw [hqE, hn]; push_cast; rfl⟩
  have hTc : Continuous fun τ => symplectic g (fun l => T l τ) W :=
    continuous_symplectic (fun l hl hl' => (hT l hl hl').1) fun _ _ _ => continuous_const
  let S : Finset ℝ := Sα.image (rep c)
  have hSmem : ∀ s ∈ S, c < s ∧ s < c + 2 * π ∧ Circle.exp s ∈ Sα := fun s hs => by
    obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.1 hs
    exact ⟨(rep_mem c θ).1.lt_of_ne fun e => hθ₀ (by rw [e, exp_rep]; exact hθ),
      (rep_mem c θ).2, by rwa [exp_rep]⟩
  let Jmp : Circle → ℤ := fun θ =>
    ∑ t ∈ Finset.image Prod.snd (Pr.filter fun q => q.1 = θ),
      (SignType.sign (det (v θ) (w t)) : ℤ)
  have hlocal : ∀ s ∈ S, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      q (s + δ) - q (s - δ) = -((Jmp (Circle.exp s) : ℤ) : ℝ) := by
    intro s hs
    obtain ⟨t₀, ht₀⟩ := (hmemS _).1 (hSmem s hs).2.2
    have hin : ‖A s‖ < 1 := (h _ t₀ ht₀.symm).1
    have hd : HasDerivAt (fun u => A (s + u)) (v (Circle.exp s)) 0 := by
      have := (h _ t₀ ht₀.symm).2.1
      simpa only [A, Circle.exp_add] using this
    have hTs : ∀ t, lift (β t) = A s ↔ t ∈ Finset.image Prod.snd (Pr.filter fun q => q.1 = Circle.exp s) := by
      intro t
      simp only [Finset.mem_image, Finset.mem_filter, Pr, Set.Finite.mem_toFinset]
      constructor
      · intro e
        refine ⟨(Circle.exp s, t), ⟨?_, rfl⟩, rfl⟩
        show α (Circle.exp s) = β t
        rw [← mk_lift (β t), ← mk_lift (α (Circle.exp s))]
        simp only [e, A]
      · rintro ⟨⟨s', t'⟩, ⟨e, rfl⟩, rfl⟩
        show lift (β t') = lift (α (Circle.exp s))
        rw [show α (Circle.exp s) = β t' from e]
    have hjmp := cut_eq_neg_sum_sign β (p := A s) hin (a := fun u => A (s + u)) (by simp) hd _ hTs
      (w := w) (v := v (Circle.exp s)) fun t ht => by
        have e : α (Circle.exp s) = β t := by
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ht
          obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
          exact hq2 ▸ ((hfin.mem_toFinset).1 hq1 : α q.1 = β q.2)
        exact (h _ t e).2.2
    have hev : ∀ᶠ x in 𝓝 s, ContinuousAt A x := by
      filter_upwards [(continuousAt_lift_comp (α.continuous.comp Circle.exp.continuous) hin).norm
        |>.eventually (gt_mem_nhds hin)] with x hx
      exact continuousAt_lift_comp (α.continuous.comp Circle.exp.continuous) hx
    have hev' : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x, |x - s| ≤ δ → ContinuousAt A x := by
      obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 hev
      filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ x hx
      exact hP (by rw [Real.dist_eq]; exact hx.trans_lt hδ.2)
    filter_upwards [hjmp, hev', self_mem_nhdsWithin] with δ hδj hδc hδ0
    obtain ⟨ho1, ho2, hcut⟩ := hδj
    have hδ0' : (0 : ℝ) < δ := hδ0
    have hEeq : E (s - δ) = E (s + δ) := by
      refine eq_of_forall_int (by linarith) (fun x hx => ContinuousAt.continuousWithinAt ?_)
        fun x _ => hE x
      have hx' := hδc x (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      refine ContinuousAt.sub ?_ hTc.continuousAt
      exact (continuous_symplectic (A := ℂ) (b := fun _ => W) (fun l _ hl => continuous_coord hl)
        fun _ _ _ => continuous_const).continuousAt.comp (f := A) hx'
    rw [hqE, hqE, hEeq, ← sub_eq_add_neg] at *
    rw [cut_add ho1 ho2 hb (norm_lift_le _) (norm_lift_le _) (norm_lift_le _), hcut]
    simp only [Jmp]
    push_cast
    ring
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (∀ s ∈ S, c < s - δ ∧ s + δ < c + 2 * π) ∧
      (∀ s ∈ S, ∀ s' ∈ S, s < s' → s + δ < s' - δ) ∧
      ∀ s ∈ S, q (s + δ) - q (s - δ) = -((Jmp (Circle.exp s) : ℤ) : ℝ) := by
    refine (eventually_all_finset S).2 (fun s hs => ?_) |>.and ((eventually_all_finset S).2
      (fun s hs => (eventually_all_finset S).2 fun s' hs' => ?_) |>.and
        ((eventually_all_finset S).2 hlocal))
    · obtain ⟨h1, h2, -⟩ := hSmem s hs
      filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.2 h1) (sub_pos.2 h2))] with δ hδ
      constructor <;> linarith [hδ.2, min_le_left (s - c) (c + 2 * π - s),
        min_le_right (s - c) (c + 2 * π - s)]
    · rcases lt_or_ge s s' with h' | h'
      · filter_upwards [Ioo_mem_nhdsGT (half_pos (sub_pos.2 h'))] with δ hδ _
        linarith [hδ.2]
      · exact Eventually.of_forall fun _ h'' => absurd h'' h'.not_gt
  obtain ⟨δ, ⟨hSin, hSsep, hSj⟩, hδ : 0 < δ⟩ := (hsmall.and self_mem_nhdsWithin).exists
  have hconst : ∀ x y, c ≤ x → x ≤ y → y ≤ c + 2 * π → (∀ s ∈ S, ∀ τ ∈ Icc x y, δ ≤ |τ - s|) →
      q x = q y := by
    intro x y hx hxy hy hav
    refine eq_of_forall_int hxy ?_ fun τ _ => hq τ
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.sub ?_ (hTc.comp continuous_subtype_val)
    refine continuous_potential_lift (γ := β) (f := fun τ : Icc x y => α (Circle.exp (τ : ℝ)))
      (α.continuous.comp (Circle.exp.continuous.comp continuous_subtype_val)) (fun τ hτ => ?_) hb
      (norm_lift_le _)
    have hS := (hmemS _).2 hτ
    rcases (τ.2.2.trans hy).lt_or_eq with h' | h'
    · have hmem : (τ : ℝ) ∈ S := Finset.mem_image.2 ⟨_, hS, rep_exp ⟨hx.trans τ.2.1, h'⟩⟩
      have := hav _ hmem _ τ.2
      simp at this
      linarith
    · rw [h', Circle.exp_add, Circle.exp_two_pi, mul_one] at hS
      exact hθ₀ hS
  have key := sub_eq_sum_jumps hδ S (c + 2 * π) (by linarith [Real.pi_pos]) hSin hSsep hconst
  rw [Finset.sum_congr rfl hSj, Finset.sum_image fun t _ t' _ h' => by
    simpa [exp_rep] using congrArg Circle.exp h'] at key
  simp only [exp_rep, Finset.sum_neg_distrib] at key
  have hper : Circle.exp (c + 2 * π) = Circle.exp c := by
    rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
  have hqper : q (c + 2 * π) - q c = -((symplectic g (winding α) (winding β) : ℤ) : ℝ) := by
    have e : symplectic g (fun l => T l (c + 2 * π)) W = symplectic g (fun l => T l c) W +
        ((symplectic g (winding α) (winding β) : ℤ) : ℝ) := by
      rw [← symplectic_intCast, ← symplectic_add_left]
      exact symplectic_congr (fun l hl hl' => (hT l hl hl').2.1 c) fun _ _ _ => rfl
    simp only [q, A, hper, e]
    ring
  rw [hqper, neg_inj] at key
  have key' : symplectic g (winding α) (winding β) = ∑ θ ∈ Sα, Jmp θ := by exact_mod_cast key
  rw [key', finsum_mem_eq_finite_toFinset_sum _ hfin,
    ← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := Sα) fun q hq =>
      Finset.mem_image_of_mem _ hq]
  refine Finset.sum_congr rfl fun θ _ => ?_
  show _ = ∑ t ∈ Finset.image Prod.snd (Pr.filter fun q => q.1 = θ), _
  rw [Finset.sum_image fun a ha b hb e => by
    simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
    exact Prod.ext (ha.2.trans hb.2.symm) e]
  exact Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.1 hq).2]

end Surface.PolygonIntersection
