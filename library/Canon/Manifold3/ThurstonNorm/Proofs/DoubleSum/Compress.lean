/-
Two sheets compressed along the pieces into which they cut each other.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.CappedSheet
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.Crossings
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.Competitor

/-!
# Two sheets compressed along their pieces

For a small width `w` the first of two crossing sheets is cut by the second into the part where
the real part of the second map is at most `cos (2πw)`. When a component of it with zeros has
positive weight, surgery of the second sheet along it lowers the number of crossings and keeps the
classes and the Euler bounds. So any two crossing sheets can be replaced by reduced ones.

## Main definitions

* `Manifold3.DoubleSum.gap`, `Manifold3.DoubleSum.IsReduced`

## Main results

* `Manifold3.DoubleSum.IsCrossing.exists_reduced`
-/

noncomputable section

open Set Filter Topology Function Real
open scoped Manifold ContDiff

namespace Manifold3.DoubleSum

open Canon Canon.Sutured

variable {N : Type}

/-- The function that is not negative where the map is at least the turn `w` away from one. -/
def gap (ψ : N → ℂ) (w : ℝ) : N → ℝ := fun x => cos (2 * π * w) - (ψ x).re

/-- The gap is non-negative exactly where the turn lies in `[w, 1 - w]`. -/
theorem gap_nonneg_iff {ψ : N → ℂ} (hn : ∀ x, ‖ψ x‖ = 1) {w : ℝ} (h0 : 0 < w) (h1 : w < 1 / 2)
    {x : N} : 0 ≤ gap ψ w x ↔ ψ x ≠ 1 ∧ sheetTurn (ψ x) ∈ Icc w (1 - w) := by
  rw [← turnWidth_le_normSq_sub_one_iff (hn x) h0 h1, normSq_sub_one (hn x), turnWidth, gap]
  constructor <;> intro h <;> linarith

/-- The gap vanishes exactly at the turns `w` and `1 - w`. -/
theorem gap_eq_zero_iff {ψ : N → ℂ} (hn : ∀ x, ‖ψ x‖ = 1) {w : ℝ} (h0 : 0 < w) (h1 : w < 1 / 2)
    {x : N} : gap ψ w x = 0 ↔ ψ x ≠ 1 ∧ (sheetTurn (ψ x) = w ∨ sheetTurn (ψ x) = 1 - w) := by
  have hcos : ∀ t, ψ x ≠ 1 → sheetTurn (ψ x) = t → (ψ x).re = cos (2 * π * t) := fun t h ht => by
    conv_lhs => rw [← exp_sheetTurn (hn x) h, ht]
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  constructor
  · intro h
    obtain ⟨hne, hmem⟩ := (gap_nonneg_iff hn h0 h1).1 h.ge
    refine ⟨hne, ?_⟩
    by_contra! hno
    have hlt : w < sheetTurn (ψ x) ∧ sheetTurn (ψ x) < 1 - w :=
      ⟨lt_of_le_of_ne hmem.1 hno.1.symm, lt_of_le_of_ne hmem.2 hno.2⟩
    set t := sheetTurn (ψ x)
    -- a slightly larger width still leaves the point on the non-negative side
    obtain ⟨w', hw', hw''⟩ := exists_between
      (show w < min t (min (1 - t) (1 / 2)) from lt_min hlt.1 (lt_min (by linarith) h1))
    have := (gap_nonneg_iff hn (h0.trans hw')
      (hw''.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).2
      ⟨hne, (hw''.trans_le (min_le_left _ _)).le,
        by linarith [hw''.trans_le ((min_le_right _ _).trans (min_le_left _ _))]⟩
    have hc : cos (2 * π * w') < cos (2 * π * w) :=
      cos_lt_cos_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [pi_pos, hw''.trans_le ((min_le_right _ _).trans (min_le_right _ _))])
        (by nlinarith [pi_pos])
    simp only [gap] at h this
    linarith
  · rintro ⟨hne, ht | ht⟩
    · rw [gap, hcos _ hne ht, sub_self]
    · rw [gap, hcos _ hne ht, show 2 * π * (1 - w) = 2 * π - 2 * π * w by ring, cos_two_pi_sub,
        sub_self]

variable [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- For all small widths no component with zeros of the first sheet cut by the second has positive
weight. -/
def IsReduced (h : N → ℝ) (φ ψ : N → ℂ) : Prop :=
  ∃ ε > (0 : ℝ), ∀ w ∈ Ioo 0 ε, ∀ x ∈ sheet h φ ∩ {x | 0 ≤ gap ψ w x},
    (connectedComponentIn (sheet h φ ∩ {x | 0 ≤ gap ψ w x}) x ∩ {x | gap ψ w x = 0}).Nonempty →
      ∀ m, HasWeight (gap ψ w) (connectedComponentIn (sheet h φ ∩ {x | 0 ≤ gap ψ w x}) x) m →
        m ≤ 0

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] {h : N → ℝ} {φ ψ : N → ℂ}

/-- For small widths the gap cuts the first sheet transversally, and the second turned by it is
parallel. -/
theorem IsCrossing.exists_width (hc : IsCrossing h φ ψ) :
    ∃ ε > (0 : ℝ), ε ≤ 1 / 40 ∧ ∀ w ∈ Ioo 0 ε,
      IsCut (sheet h φ) {x | 3 / 4 < (φ x).re} h (fun y => nearTurn (φ y)) (gap ψ w) := by
  obtain ⟨ε, hε, hpar⟩ := hc.exists_parallel
  refine ⟨min ε (1 / 40), lt_min hε (by norm_num), min_le_right _ _, fun w hw => ?_⟩
  obtain ⟨hw1, hw2⟩ := lt_min_iff.1 hw.2
  have hd : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hψ := hc.right
  have hre : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => (ψ x).re :=
    Complex.reCLM.contMDiff.comp hψ.contMDiff
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (gap ψ w) := contMDiff_const.sub hre
  -- at a zero the gap changes as the turn
  have key : ∀ x ∈ sheet h φ, gap ψ w x = 0 → ∃ c, |c| < ε ∧
      x ∈ sheet h φ ∩ sheet h (turn ψ fun _ => c) ∧ ∃ k ≠ (0 : ℝ),
        ∀ v, mvfderiv (𝓡 3) (gap ψ w) x v =
          k * mvfderiv (𝓡 3) (fun y => nearTurn (turn ψ (fun _ => c) y)) x v := by
    intro x hx h0
    have hrex : (ψ x).re = cos (2 * π * w) := by simp only [gap] at h0; linarith
    have h78 : 7 / 8 ≤ (ψ x).re := by
      rw [hrex]
      have hb : 2 * π * w ≤ 1 / 5 := by
        nlinarith [mul_le_mul pi_lt_four.le hw2.le hw.1.le (by norm_num : (0 : ℝ) ≤ 4)]
      nlinarith [one_sub_sq_div_two_le_cos (x := 2 * π * w), mul_pos two_pi_pos hw.1,
        mul_le_mul hb hb (mul_pos two_pi_pos hw.1).le (by norm_num)]
    set t := nearTurn (ψ x) with htdef
    have ht4 : |t| < 1 / 4 := by
      rw [htdef, nearTurn_eq (by linarith)]
      exact abs_lt.2 (signedTurn_mem_Ioo _)
    have hcos : cos (2 * π * t) = cos (2 * π * w) := by
      rw [← hrex, htdef, nearTurn_eq (by linarith)]
      conv_rhs => rw [← exp_signedTurn (hψ.norm_eq_one x) (by linarith)]
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    have htw : |t| = w := by
      have h1 : cos (2 * π * |t|) = cos (2 * π * w) := by
        rw [← hcos, ← abs_of_pos two_pi_pos, ← abs_mul, cos_abs, abs_of_pos two_pi_pos]
      have := injOn_cos ⟨by positivity, by nlinarith [pi_pos]⟩
        ⟨(mul_pos two_pi_pos hw.1).le, by nlinarith [pi_pos]⟩ h1
      exact mul_left_cancel₀ two_pi_pos.ne' this
    have hc1 : |(-t)| < 1 / 40 := by rw [abs_neg, htw]; exact hw2
    have hmem : x ∈ sheet h φ ∩ sheet h (turn ψ fun _ => -t) :=
      ⟨hx, (mem_sheet_turn_iff hψ hc1).2 ⟨⟨h78, hx.1⟩, by rw [neg_neg]⟩⟩
    refine ⟨-t, by rw [abs_neg, htw]; exact hw1, hmem, 2 * π * sin (2 * π * t), ?_, fun v => ?_⟩
    · refine mul_ne_zero two_pi_pos.ne' fun h => ?_
      obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 h
      have h2 : ((n : ℝ)) = 2 * t := mul_right_cancel₀ pi_pos.ne' (by linarith)
      have hb := abs_lt.1 ht4
      have hn0 : n = 0 := by
        have h3 : (-1 : ℤ) < n := by exact_mod_cast (show ((-1 : ℤ) : ℝ) < n by push_cast; linarith)
        have h4 : n < (1 : ℤ) := by
          exact_mod_cast (show (n : ℝ) < ((1 : ℤ) : ℝ) by push_cast; linarith)
        omega
      rw [hn0, Int.cast_zero] at h2
      linarith [hw.1, show |t| = 0 by rw [show t = 0 by linarith, abs_zero]]
    · have hev : gap ψ w =ᶠ[𝓝 x] fun y => cos (2 * π * w) - cos (2 * π * nearTurn (ψ y)) :=
        (hre.continuous.continuousAt.eventually_const_lt
          (show 3 / 4 < (ψ x).re by linarith)).mono fun y hy => by
          show cos (2 * π * w) - (ψ y).re = cos (2 * π * w) - cos (2 * π * nearTurn (ψ y))
          conv_lhs => rw [← exp_signedTurn (hψ.norm_eq_one y) (by linarith)]
          rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, nearTurn_eq (by linarith)]
      obtain ⟨-, hsv⟩ := mfderiv_eq_of_shift ((hψ.contMDiff_nearTurn x).mdifferentiableAt hd)
        (nearTurn_turn_eventuallyEq hψ hc1 hmem.2)
      rw [hsv v]
      have h1 : mvfderiv (𝓡 3) (gap ψ w) x v =
          mvfderiv (𝓡 3) (fun y => cos (2 * π * w) - cos (2 * π * nearTurn (ψ y))) x v :=
        DFunLike.congr_fun (hev.mfderiv_eq (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ))) v
      refine h1.trans (mvfderiv_comp_real
        (a := fun s => cos (2 * π * w) - cos (2 * π * s)) ?_
        ((hψ.contMDiff_nearTurn x).mdifferentiableAt hd) v)
      exact ((((hasDerivAt_id' t).const_mul (2 * π)).cos.const_sub (cos (2 * π * w)))).congr_deriv
        (by ring)
  have hh := hc.left.isCompactSide.contMDiff
  refine ⟨hc.left.isLevelPart, hg, fun x hx h0 => ?_, fun x hx h0 he => ?_⟩
  · obtain ⟨c, hcε, hmem, k, hk, hkv⟩ := key x hx h0
    obtain ⟨hcross, -, -⟩ := hpar c hcε
    refine (surjective_mfderiv_pair_iff ((hc.left.contMDiff_nearTurn x).mdifferentiableAt hd)
      ((hg x).mdifferentiableAt hd)).2 fun a b => ?_
    obtain ⟨v, v1, v2⟩ := exists_pair_vector ((hc.left.contMDiff_nearTurn x).mdifferentiableAt hd)
      ((hcross.right.contMDiff_nearTurn x).mdifferentiableAt hd) (hcross.pair x hmem) a (b / k)
    exact ⟨v, v1, by rw [hkv, v2, mul_div_cancel₀ _ hk]⟩
  · obtain ⟨c, hcε, hmem, k, hk, hkv⟩ := key x hx h0
    obtain ⟨hcross, -, -⟩ := hpar c hcε
    refine (surjective_mfderiv_triple_iff ((hc.left.contMDiff_nearTurn x).mdifferentiableAt hd)
      ((hg x).mdifferentiableAt hd) ((hh x).mdifferentiableAt hd)).2 fun a b r => ?_
    obtain ⟨v, v1, v2, v3⟩ := exists_triple_vector
      ((hc.left.contMDiff_nearTurn x).mdifferentiableAt hd)
      ((hcross.right.contMDiff_nearTurn x).mdifferentiableAt hd) ((hh x).mdifferentiableAt hd)
      (hcross.triple x hmem he) a (b / k) r
    exact ⟨v, v1, by rw [hkv, v2, mul_div_cancel₀ _ hk], v3⟩

variable [SigmaCompactSpace N]

/-- A component with zeros and positive weight gives a surgery with fewer crossings. -/
theorem IsCrossing.exists_fewer (hN : IsOrientableManifold 3 N) (hc : IsCrossing h φ ψ)
    (hred : ¬ IsReduced h φ ψ) {b : ℕ} (hb : EulerBound (sheet h ψ) b) :
    ∃ v : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ v ∧ IsCrossing h φ (turn ψ v) ∧
      EulerBound (sheet h (turn ψ v)) b ∧
      crossingCount h φ (turn ψ v) < crossingCount h φ ψ := by
  obtain ⟨ε₀, hε₀, hε₀40, hcutw⟩ := hc.exists_width
  obtain ⟨ε₁, hε₁, hpar⟩ := hc.exists_parallel
  simp only [IsReduced, not_exists, not_and, not_forall, not_le, exists_prop] at hred
  obtain ⟨w, hw, x₀, hx₀, hzero, m, hm, hpos⟩ := hred (min ε₀ ε₁) (lt_min hε₀ hε₁)
  obtain ⟨hwε₀, hwε₁⟩ := lt_min_iff.1 hw.2
  have hcut := hcutw w ⟨hw.1, hwε₀⟩
  have hw12 : w < 1 / 2 := by linarith
  have hψn := hc.right.norm_eq_one
  set D := sheet h φ ∩ {x | 0 ≤ gap ψ w x}
  set P := connectedComponentIn D x₀
  have hgc := hcut.contMDiff.continuous
  have hDc : IsClosed D := hc.left.isClosed_sheet.inter (isClosed_le continuous_const hgc)
  -- the component is closed and relatively open
  have hPc : IsClosed P := TwoSidedLift.isClosed_connectedComponentIn_of_isClosed hDc _
  obtain ⟨V, hV, hPV⟩ := hcut.exists_isOpen_component hN hx₀
  have hPsub : P ⊆ D := connectedComponentIn_subset _ _
  -- all zeros on it are on one side
  set σ : N → ℝ := fun x => smoothTransition ((nearTurn (ψ x) + w) / (2 * w))
  have hσc : Continuous σ := (smoothTransition.contDiff (n := 1)).continuous.comp
    ((hc.right.contMDiff_nearTurn.continuous.add continuous_const).div_const _)
  have hnear : ∀ {x}, ψ x ≠ 1 → sheetTurn (ψ x) = w ∨ sheetTurn (ψ x) = 1 - w →
      (sheetTurn (ψ x) = w → σ x = 1) ∧ (sheetTurn (ψ x) = 1 - w → σ x = 0) := by
    intro x hne hor
    have hb : |2 * π * w| ≤ 1 := by
      rw [abs_of_pos (by have := hw.1; positivity)]
      nlinarith [pi_lt_four, pi_pos, hw.1]
    have hcw : 1 / 4 ≤ cos (2 * π * w) := by
      nlinarith [one_sub_sq_div_two_le_cos (x := 2 * π * w), sq_le_sq' (abs_le.1 hb).1
        (abs_le.1 hb).2]
    have key : ∀ {s}, |s| < 1 / 4 → ψ x = (Circle.exp (2 * π * s) : ℂ) → 1 / 4 ≤ (ψ x).re →
        nearTurn (ψ x) = s := fun {s} hs hz hre => by
      rw [nearTurn_eq hre, hz, signedTurn_exp hs]
    constructor
    · intro ht
      have hz : ψ x = (Circle.exp (2 * π * w) : ℂ) := by rw [← ht, exp_sheetTurn (hψn x) hne]
      have hre : 1 / 4 ≤ (ψ x).re := by
        rw [hz, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]; exact hcw
      show smoothTransition _ = 1
      rw [key (by rw [abs_of_pos hw.1]; linarith) hz hre]
      exact smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith [hw.1])]; linarith)
    · intro ht
      have hz : ψ x = (Circle.exp (2 * π * -w) : ℂ) := by
        rw [← exp_sheetTurn (hψn x) hne, ht]
        refine congrArg Subtype.val (exp_two_pi_eq_iff.2 ⟨1, ?_⟩)
        push_cast; ring
      have hre : 1 / 4 ≤ (ψ x).re := by
        rw [hz, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, mul_neg, cos_neg]; exact hcw
      show smoothTransition _ = 0
      rw [key (by rw [abs_neg, abs_of_pos hw.1]; linarith) hz hre]
      exact smoothTransition.zero_of_nonpos (by rw [neg_add_cancel, zero_div])
  have hPeq : P = sheet h φ ∩ {x | 0 ≤ gap ψ w x} ∩ V := hPV
  have hconst := hcut.constant_of_weight_pos hN hPc hV hPeq isPreconnected_connectedComponentIn
    hzero hm hpos hσc fun x _ h0 => by
      obtain ⟨hne, hor⟩ := (gap_eq_zero_iff hψn hw.1 hw12).1 h0
      exact hor.elim (fun ht => Or.inr ((hnear hne hor).1 ht))
        fun ht => Or.inl ((hnear hne hor).2 ht)
  obtain ⟨z₀, hz₀, hz₀0⟩ := hzero
  obtain ⟨hz₀ne, hz₀or⟩ := (gap_eq_zero_iff hψn hw.1 hw12).1 hz₀0
  -- the sign of the side
  obtain ⟨e, he, hside⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ x ∈ P, gap ψ w x = 0 →
      sheetTurn (ψ x) = (1 - e) / 2 + e * w := by
    have hor₀ := hz₀or
    rcases hz₀or with ht | ht
    · refine ⟨1, Or.inl rfl, fun x hx h0 => ?_⟩
      obtain ⟨hne, hor⟩ := (gap_eq_zero_iff hψn hw.1 hw12).1 h0
      have h1 := hconst x hx h0 z₀ hz₀ hz₀0
      rw [(hnear hz₀ne hor₀).1 ht] at h1
      have hor' := hor
      rcases hor with h2 | h2
      · rw [h2]; ring
      · rw [(hnear hne hor').2 h2] at h1; exact absurd h1 zero_ne_one
    · refine ⟨-1, Or.inr rfl, fun x hx h0 => ?_⟩
      obtain ⟨hne, hor⟩ := (gap_eq_zero_iff hψn hw.1 hw12).1 h0
      have h1 := hconst x hx h0 z₀ hz₀ hz₀0
      rw [(hnear hz₀ne hor₀).2 ht] at h1
      have hor' := hor
      rcases hor with h2 | h2
      · rw [(hnear hne hor').1 h2] at h1; exact absurd h1 one_ne_zero
      · rw [h2]; ring
  have hew : |-(e * w)| < ε₁ := by
    rcases he with rfl | rfl <;> simpa [abs_of_pos hw.1] using hwε₁
  obtain ⟨hc', ⟨eT⟩, ⟨eC⟩⟩ := hpar _ hew
  set ψw := turn ψ fun _ => -(e * w)
  set δ := turnWidth (w / 2)
  have hδ : 0 < δ := turnWidth_pos (half_pos hw.1) (by linarith)
  set H : N → ℝ := fun x => e * farTurn δ (ψ x) + ((1 - e) / 2 - w)
  have hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H :=
    (contMDiff_const.mul ((contDiff_farTurn δ).contMDiff.comp hc.right.contMDiff)).add
      contMDiff_const
  set U : Set N := V ∩ {x | 3 / 4 < (φ x).re} ∩ {x | δ < Complex.normSq (ψ x - 1)} ∩
    {x | H x < 1 - 2 * w}
  have hU : IsOpen U := (((hV.inter (isOpen_lt continuous_const
    (Complex.continuous_re.comp hc.left.contMDiff.continuous))).inter
    (isOpen_lt continuous_const (Complex.continuous_normSq.comp
      (hc.right.contMDiff.continuous.sub continuous_const)))).inter
    (isOpen_lt hH.continuous continuous_const))
  have hval : ∀ {x}, δ < Complex.normSq (ψ x - 1) →
      ψ x ≠ 1 ∧ H x = e * sheetTurn (ψ x) + ((1 - e) / 2 - w) := fun {x} hx =>
    ⟨fun h1 => by rw [h1, sub_self, map_zero] at hx; linarith,
      by
      show e * farTurn δ (ψ x) + _ = _
      rw [farTurn_eq hδ (hψn x) hx.le]⟩
  have hδlt : ∀ {x}, 0 ≤ gap ψ w x → δ < Complex.normSq (ψ x - 1) := fun {x} hx => by
    rw [normSq_sub_one (hψn x)]
    have : cos (2 * π * w) < cos (2 * π * (w / 2)) :=
      cos_lt_cos_of_nonneg_of_le_pi (by have := hw.1; positivity)
        (by nlinarith [pi_pos]) (by nlinarith [pi_pos, hw.1])
    simp only [gap] at hx
    show 2 - 2 * cos (2 * π * (w / 2)) < _
    linarith
  have hPU : P = sheet h φ ∩ U ∩ {x | 0 ≤ H x} := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨hxS, hxg⟩, hxV⟩ := hPV.subset hx
      obtain ⟨hne, hmem⟩ := (gap_nonneg_iff hψn hw.1 hw12).1 hxg
      obtain ⟨-, hHx⟩ := hval (hδlt hxg)
      have hlt : H x < 1 - 2 * w := by
        rw [hHx]
        rcases he with rfl | rfl
        · rcases hmem.2.lt_or_eq with h | h
          · linarith
          · have := hside x hx ((gap_eq_zero_iff hψn hw.1 hw12).2 ⟨hne, Or.inr h⟩)
            linarith
        · rcases hmem.1.lt_or_eq with h | h
          · linarith
          · have := hside x hx ((gap_eq_zero_iff hψn hw.1 hw12).2 ⟨hne, Or.inl h.symm⟩)
            linarith
      refine ⟨⟨hxS, ⟨⟨hxV, ?_⟩, hδlt hxg⟩, hlt⟩, ?_⟩
      · show 3 / 4 < (φ x).re
        rw [hxS.2, Complex.one_re]; norm_num
      · show 0 ≤ H x
        rw [hHx]
        rcases he with rfl | rfl <;> linarith [hmem.1, hmem.2]
    · rintro ⟨⟨hxS, ⟨⟨hxV, -⟩, hxδ⟩, hxlt⟩, hx0 : 0 ≤ H x⟩
      obtain ⟨hne, hHx⟩ := hval hxδ
      change H x < 1 - 2 * w at hxlt
      rw [hHx] at hx0 hxlt
      refine hPV.superset ⟨⟨hxS, (gap_nonneg_iff hψn hw.1 hw12).2 ⟨hne, ?_⟩⟩, hxV⟩
      rcases he with rfl | rfl <;> constructor <;> linarith
  have hzeros : P ∩ {x | H x = 0} = P ∩ {x | gap ψ w x = 0} := by
    ext x
    refine and_congr_right fun hx => ?_
    obtain ⟨⟨-, hxg⟩, -⟩ := hPV.subset hx
    obtain ⟨hne, hHx⟩ := hval (hδlt hxg)
    show H x = 0 ↔ gap ψ w x = 0
    rw [hHx]
    refine ⟨fun h0 => (gap_eq_zero_iff hψn hw.1 hw12).2 ⟨hne, ?_⟩, fun h0 => ?_⟩
    · rcases he with rfl | rfl
      · left; linarith
      · right; linarith
    · rw [hside x hx h0]
      rcases he with rfl | rfl <;> ring
  have fr : IsCapFrame h φ ψw U H e P := by
    refine ⟨hc', hU, fun x hx => hx.1.1.2, hH, he, fun x hx => ?_, fun x hx => ?_,
      hcut.isCompact_nonneg.of_isClosed_subset hPc hPsub, hPU⟩
    · obtain ⟨-, hHx⟩ := hval hx.1.2
      have hmem := sheetTurn_mem_Ioo (ψ x)
      rw [hHx]
      rcases he with rfl | rfl <;> constructor <;> linarith [hw.1, hmem.1, hmem.2]
    · obtain ⟨hne, hHx⟩ := hval hx.1.2
      show turn ψ (fun _ => -(e * w)) x = _
      rw [turn_apply_const]
      conv_lhs => rw [← exp_sheetTurn (hψn x) hne]
      rw [← Circle.coe_mul, ← Circle.exp_add, ← mul_add, hHx]
      refine congrArg Subtype.val (exp_two_pi_eq_iff.2 ?_)
      rcases he with rfl | rfl
      · exact ⟨0, by push_cast; ring⟩
      · exact ⟨1, by push_cast; ring⟩
  obtain ⟨S⟩ := fr.nonempty_surgery
  have hzne : (P ∩ {x | H x = 0}).Nonempty := hzeros ▸ ⟨z₀, hz₀, hz₀0⟩
  have hwt : HasWeight H P m := by
    obtain ⟨a, c, ha, hcc, rfl⟩ := hm
    exact ⟨a, c, ha, hcc.of_homeomorph (Homeomorph.setCongr hzeros.symm), rfl⟩
  refine ⟨fun x => -(e * w) + cappedTurn e S x, contMDiff_const.add (fr.contMDiff_cappedTurn S),
    ?_, ?_, ?_⟩
  · rw [← turn_turn]; exact fr.isCrossing_new S
  · rw [← turn_turn]
    refine fr.eulerBound S hN isPreconnected_connectedComponentIn hzne hwt hpos (fun h1 => ?_)
      (hb.of_homeomorph hc.right.isCompact_sheet eT)
    obtain ⟨x, hx, hx0, hxe⟩ := hcut.exists_edge_zero hN hPc hV hPeq (h1 ▸ hm)
    exact ⟨x, hx, (hzeros.superset ⟨hx, hx0⟩).2, hxe⟩
  · rw [← turn_turn]
    unfold crossingCount
    rw [fr.inter_eq S, ncard_componentSet_eq eC]
    have hfin := hc'.finite_componentSet
    refine ncard_lt_ncard ?_ hfin
    rw [← sdiff_self_inter]
    refine componentSet_ssubset (A := (sheet h φ ∩ sheet h ψw) ∩ U) ?_ hU rfl ?_
    · have : (sheet h φ ∩ sheet h ψw) ∩ U = P ∩ {x | H x = 0} := by
        rw [hPU]
        ext x
        exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨⟨a, c⟩, ((fr.eq_one_iff c).1 b.2).ge⟩, (fr.eq_one_iff c).1 b.2⟩,
          fun ⟨⟨⟨a, c⟩, _⟩, d⟩ => ⟨⟨a, a.1, (fr.eq_one_iff c).2 d⟩, c⟩⟩
      rw [this]
      exact hPc.inter (isClosed_eq hH.continuous continuous_const)
    · obtain ⟨p, hp, hp0⟩ := hzne
      obtain ⟨⟨hpS, hpU⟩, -⟩ := hPU.subset hp
      exact ⟨p, ⟨hpS, hpS.1, (fr.eq_one_iff hpU).2 hp0⟩, hpU⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [SigmaCompactSpace N] in
/-- The number of crossings is symmetric in the two sheets. -/
theorem crossingCount_comm : crossingCount h φ ψ = crossingCount h ψ φ := by
  rw [crossingCount, crossingCount, inter_comm]

/-- Crossing sheets can be replaced by reduced ones in the same classes. -/
theorem IsCrossing.exists_reduced (hN : IsOrientableManifold 3 N) (hc : IsCrossing h φ ψ)
    {a b : ℕ} (ha : EulerBound (sheet h φ) a) (hb : EulerBound (sheet h ψ) b) :
    ∃ u v : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ v ∧
      IsCrossing h (turn φ u) (turn ψ v) ∧ EulerBound (sheet h (turn φ u)) a ∧
      EulerBound (sheet h (turn ψ v)) b ∧ IsReduced h (turn φ u) (turn ψ v) ∧
      IsReduced h (turn ψ v) (turn φ u) := by
  induction hn : crossingCount h φ ψ using Nat.strong_induction_on generalizing φ ψ with
  | _ n ih =>
    subst hn
    have h0 : ∀ f : N → ℂ, turn f (fun _ => (0 : ℝ)) = f := fun f => funext fun x =>
      turn_eq_self rfl
    by_cases h1 : IsReduced h φ ψ
    · by_cases h2 : IsReduced h ψ φ
      · exact ⟨fun _ => 0, fun _ => 0, contMDiff_const, contMDiff_const, by simp only [h0]; exact
          ⟨hc, ha, hb, h1, h2⟩⟩
      · obtain ⟨u₁, hu₁, hc₁, ha₁, hlt⟩ := hc.symm.exists_fewer hN h2 ha
        obtain ⟨u, v, hu, hv, hrest⟩ := ih _ (by
          rw [crossingCount_comm]; exact hlt.trans_eq crossingCount_comm) hc₁.symm ha₁ hb rfl
        refine ⟨fun x => u₁ x + u x, v, hu₁.add hu, hv, ?_⟩
        rw [← turn_turn]
        exact hrest
    · obtain ⟨v₁, hv₁, hc₁, hb₁, hlt⟩ := hc.exists_fewer hN h1 hb
      obtain ⟨u, v, hu, hv, hrest⟩ := ih _ hlt hc₁ ha hb₁ rfl
      refine ⟨u, fun x => v₁ x + v x, hu, hv₁.add hv, ?_⟩
      rw [← turn_turn]
      exact hrest

end Manifold3.DoubleSum

end
