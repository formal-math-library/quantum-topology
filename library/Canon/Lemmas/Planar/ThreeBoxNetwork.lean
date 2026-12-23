import Canon.Lemmas.Planar.CircleArc
import Canon.Lemmas.Planar.SimilarNetwork
import Canon.Skein.Planar.Tangle
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

/-!
# Three boxes on a circle

The network `PlanarAlgebra.ThreeBox.threeBoxNetwork` has three `1`-boxes, centred on the rays of
the angles `0`, `π / 2` and `π`, whose marked points lie on the unit circle, and the three arcs
of that circle between them, run anticlockwise.  The arc from the first marked point of the box
`k` ends at the second marked point of the box `k + 1`.
-/

open Set Metric Filter Topology Complex PlanarCurve
open scoped ContDiff Real

noncomputable section

namespace PlanarAlgebra.ThreeBox

/-- Half the angle under which a box is seen along the circle. -/
def half : ℝ := Real.arcsin (9 / 41)

/-- The angle of the box `k`. -/
def dir : Fin 3 → ℝ := ![0, π / 2, π]

/-- The direction of the box `k`. -/
def unit : Fin 3 → ℂ := ![1, I, -1]

/-- The angle swept by the arc `k`. -/
def sweep : Fin 3 → ℝ := ![π / 2 - 2 * half, π / 2 - 2 * half, π - 2 * half]

/-- The sine of half the angle of a box. -/
theorem sin_half : Real.sin half = 9 / 41 := Real.sin_arcsin (by norm_num) (by norm_num)

/-- The cosine of half the angle of a box. -/
theorem cos_half : Real.cos half = 40 / 41 := by
  rw [half, Real.cos_arcsin, Real.sqrt_eq_iff_eq_sq] <;> norm_num

/-- Half the angle of a box lies strictly between `0` and `π / 4`. -/
theorem half_mem : half ∈ Ioo 0 (π / 4) := by
  refine ⟨Real.arcsin_pos.2 (by norm_num), lt_of_not_ge fun h => ?_⟩
  have h0 : half ≤ π / 2 := Real.arcsin_le_pi_div_two _
  have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (x := π / 4) (y := half)
    (by positivity) (by linarith [Real.pi_pos]) h
  rw [cos_half, Real.cos_pi_div_four] at h1
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

/-- The sweep of an arc is positive and less than a turn. -/
theorem sweep_mem (k : Fin 3) : sweep k ∈ Ioo 0 (2 * π) := by
  have h := half_mem
  rw [mem_Ioo] at h ⊢
  fin_cases k <;> simp [sweep] <;> constructor <;> linarith [Real.pi_pos]

/-- The direction of the box `k` is the point of the circle at its angle. -/
theorem exp_dir (k : Fin 3) : exp ((dir k : ℂ) * I) = unit k := by
  fin_cases k
  · simp [dir, unit]
  · simp [dir, unit, exp_pi_div_two_mul_I]
  · simp [dir, unit, exp_pi_mul_I]

/-- The direction of a box is not zero. -/
theorem unit_ne_zero (k : Fin 3) : unit k ≠ 0 := by
  rw [← exp_dir]
  exact exp_ne_zero _

/-- The point of the circle at the angle `half`. -/
theorem exp_half : exp ((half : ℂ) * I) = ⟨40 / 41, 9 / 41⟩ := by
  apply Complex.ext
  · rw [exp_ofReal_mul_I_re, cos_half]
  · rw [exp_ofReal_mul_I_im, sin_half]

/-- The point of the circle at the angle `-half`. -/
theorem exp_neg_half : exp (((-half : ℝ) : ℂ) * I) = ⟨40 / 41, -(9 / 41)⟩ := by
  apply Complex.ext
  · rw [exp_ofReal_mul_I_re, Real.cos_neg, cos_half]
  · rw [exp_ofReal_mul_I_im, Real.sin_neg, sin_half]

/-- The ratio of the chart of the box `k`. -/
def ratio (k : Fin 3) : ℂ := unit k * (18 / 41 : ℝ)

/-- The ratio of a chart is not zero. -/
theorem ratio_ne_zero (k : Fin 3) : ratio k ≠ 0 :=
  mul_ne_zero (unit_ne_zero k) (ofReal_ne_zero.2 (by norm_num))

/-- The chart of the box `k`. -/
def boxChart (k : Fin 3) : ℂ ≃ₜ ℂ :=
  (Homeomorph.refl ℂ).trans
    (similarity (ratio k) (unit k * ⟨22 / 41, -(9 / 41)⟩) (ratio_ne_zero k))

/-- The identity of the plane is an orientation-preserving diffeomorphism. -/
theorem isOrientedDiffeo_id : IsOrientedDiffeo (Homeomorph.refl ℂ) := by
  refine ⟨contDiff_id, contDiff_id, fun z => ?_⟩
  have h : fderiv ℝ (⇑(Homeomorph.refl ℂ)) z = ContinuousLinearMap.id ℝ ℂ := fderiv_id
  rw [h, ContinuousLinearMap.coe_id, LinearMap.det_id]
  exact zero_lt_one

/-- The charts of the boxes are orientation-preserving diffeomorphisms. -/
theorem isOrientedDiffeo_boxChart (k : Fin 3) : IsOrientedDiffeo (boxChart k) :=
  isOrientedDiffeo_id.trans_similarity

/-- The chart of the box `k`, evaluated. -/
theorem boxChart_apply (k : Fin 3) (z : ℂ) :
    boxChart k z = unit k * ((18 / 41 : ℝ) * z + ⟨22 / 41, -(9 / 41)⟩) := by
  show ratio k * z + unit k * ⟨22 / 41, -(9 / 41)⟩ = _
  rw [ratio]
  ring

/-- The first marked point of the box `k` is on the circle at the angle `dir k + half`. -/
theorem chart_mark_zero (k : Fin 3) (p : Fin (2 * 1)) (hp : (p : ℕ) = 0) :
    boxChart k (standardBoxMark 1 p) = exp (((dir k + half : ℝ) : ℂ) * I) := by
  rw [boxChart_apply, ofReal_add, add_mul, exp_add, exp_dir, exp_half]
  congr 1
  rw [standardBoxMark, if_pos (by omega), hp]
  apply Complex.ext <;> simp <;> norm_num

/-- The second marked point of the box `k` is on the circle at the angle `dir k - half`. -/
theorem chart_mark_one (k : Fin 3) (p : Fin (2 * 1)) (hp : (p : ℕ) = 1) :
    boxChart k (standardBoxMark 1 p) = exp (((dir k + -half : ℝ) : ℂ) * I) := by
  rw [boxChart_apply, ofReal_add, add_mul, exp_add, exp_dir, exp_neg_half]
  congr 1
  rw [standardBoxMark, if_neg (by omega), hp]
  apply Complex.ext <;> simp <;> norm_num

/-- A point is in the box `k` when its coordinates along the direction of the box are in the
sides of the box. -/
theorem mem_box_iff (k : Fin 3) (z : ℂ) :
    z ∈ boxChart k '' standardBox 1 ↔
      (z / unit k).re ∈ Icc (22 / 41 : ℝ) (58 / 41) ∧
        (z / unit k).im ∈ Icc (-(9 / 41) : ℝ) (9 / 41) := by
  constructor
  · rintro ⟨x, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
    rw [Nat.cast_one] at h2
    rw [boxChart_apply, mul_div_cancel_left₀ _ (unit_ne_zero k)]
    simp only [add_re, add_im, re_ofReal_mul, im_ofReal_mul, mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨(41 / 18 : ℝ) * (z / unit k - ⟨22 / 41, -(9 / 41)⟩), ?_, ?_⟩
    · simp only [standardBox, mem_ofPred_eq, mem_Icc, Nat.cast_one, re_ofReal_mul, im_ofReal_mul,
        sub_re, sub_im]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rw [boxChart_apply, ← mul_assoc, ← ofReal_mul,
        show (18 / 41 : ℝ) * (41 / 18) = 1 by norm_num, ofReal_one, one_mul, sub_add_cancel,
        mul_div_cancel₀ _ (unit_ne_zero k)]

/-- Distinct boxes do not meet. -/
theorem disjoint_boxes {i j : Fin 3} (h : i ≠ j) :
    Disjoint (boxChart i '' standardBox 1) (boxChart j '' standardBox 1) := by
  rw [Set.disjoint_left]
  intro z hi hj
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := (mem_box_iff i z).1 hi
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := (mem_box_iff j z).1 hj
  fin_cases i <;> fin_cases j <;> simp [unit, div_neg] at h a1 a2 a3 a4 b1 b2 b3 b4 <;> linarith

/-- The arc `k` of the circle. -/
def arc (k : Fin 3) : ℝ → ℂ := circleArc 0 1 (dir k + half) (sweep k)

/-- The arc `k`, evaluated. -/
theorem arc_apply (k : Fin 3) (t : ℝ) :
    arc k t = exp (((dir k + half + sweep k * t : ℝ) : ℂ) * I) := by
  simp [arc, circleArc]

/-- The angles of the arc `k` stay between its two boxes, inside one turn. -/
theorem arc_angle_mem (k : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dir k + half + sweep k * t ∈
      Icc (dir k + half) (![π / 2 - half, π - half, 2 * π - half] k) := by
  have h := (sweep_mem k).1
  refine ⟨by nlinarith [ht.1], ?_⟩
  have h1 : sweep k * t ≤ sweep k := by nlinarith [ht.2]
  fin_cases k <;> simp [dir, sweep] at h1 ⊢ <;> linarith

/-- The arc `k` starts at the first marked point of the box `k`. -/
theorem arc_zero (k : Fin 3) : arc k 0 = exp (((dir k + half : ℝ) : ℂ) * I) := by
  rw [arc_apply, mul_zero, add_zero]

/-- The arc `k` ends at the second marked point of the box `k + 1`. -/
theorem arc_one (k : Fin 3) : arc k 1 = exp (((dir (k + 1) + -half : ℝ) : ℂ) * I) := by
  rw [arc_apply]
  fin_cases k
  · congr 3
    simp [dir, sweep]
    ring
  · congr 3
    simp [dir, sweep]
    ring
  · rw [show (dir (⟨2, by omega⟩ : Fin 3) + half + sweep ⟨2, by omega⟩ * 1 : ℝ) =
        -half + 2 * π by simp [dir, sweep]; ring,
      show (dir ((⟨2, by omega⟩ : Fin 3) + 1) + -half : ℝ) = -half by simp [dir],
      ofReal_add, add_mul, exp_add]
    push_cast
    rw [exp_two_pi_mul_I, mul_one]

/-- The three arcs as a system of curves. -/
abbrev arcs : CurveSystem where
  m := 3
  l := 0
  curve := Sum.elim arc Fin.elim0
  smooth := by
    rintro (a | a)
    · exact contDiff_circleArc _ _ _ _
    · exact a.elim0
  regular := by
    rintro (a | a) t
    · exact deriv_circleArc_ne_zero _ _ one_ne_zero (sweep_mem a).1.ne' t
    · exact a.elim0
  injOn_arc a := injOn_circleArc_Icc _ _ one_ne_zero (sweep_mem a).1.ne'
    (by rw [abs_of_pos (sweep_mem a).1]; exact (sweep_mem a).2)
  periodic a := a.elim0
  injOn_loop a := a.elim0
  disjoint := by
    rintro (a | a) (b | b) h
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, he⟩
      simp only [Sum.elim_inl, arc_apply, exp_eq_exp_iff_exists_int] at he
      obtain ⟨n, hn⟩ := he
      have hn' : dir b + half + sweep b * t = dir a + half + sweep a * s + n * (2 * π) := by
        have := congrArg Complex.im hn
        simpa using this
      have hsa := arc_angle_mem a hs
      have htb := arc_angle_mem b ht
      have hh := half_mem
      have hab : a ≠ b := fun e => h (by rw [e])
      have hn0 : n = 0 := by
        rw [mem_Icc] at hsa htb
        rw [mem_Ioo] at hh
        have h1 : -1 < (n : ℝ) ∧ (n : ℝ) < 1 := by
          constructor <;>
            fin_cases a <;> fin_cases b <;> simp [dir, sweep] at hsa htb hn' ⊢ <;>
              nlinarith [Real.pi_pos]
        have h2 : -1 < n := by exact_mod_cast h1.1
        have h3 : n < 1 := by exact_mod_cast h1.2
        omega
      subst hn0
      rw [Int.cast_zero, zero_mul, add_zero] at hn'
      rw [mem_Icc, hn'] at htb
      rw [mem_Icc] at hsa
      rw [mem_Ioo] at hh
      fin_cases a <;> fin_cases b <;> simp [dir, sweep] at hab hsa htb <;> linarith
    · exact b.elim0
    · exact a.elim0
    · exact a.elim0

/-- The ends of the arcs are their values at `0` and at `1`. -/
theorem endpoint_arcs (k : Fin 3) :
    arcs.endpoint (k, false) = arc k 0 ∧ arcs.endpoint (k, true) = arc k 1 :=
  ⟨rfl, rfl⟩

/-- An angle between `half` and `2π - half` whose point lies in the box at angle `0` is one of
the two. -/
theorem eq_of_mem_box {ψ : ℝ} (h : ψ ∈ Icc half (2 * π - half))
    (hc : 22 / 41 ≤ Real.cos ψ) (hs : Real.sin ψ ∈ Icc (-(9 / 41) : ℝ) (9 / 41)) :
    ψ = half ∨ ψ = 2 * π - half := by
  obtain ⟨ha0, ha1⟩ := half_mem
  have key : ∀ x : ℝ, half ≤ x → x ≤ π → 22 / 41 ≤ Real.cos x → Real.sin x ≤ 9 / 41 →
      x = half := by
    intro x hx0 hx1 hxc hxs
    have hx2 : x < π / 2 := lt_of_not_ge fun hge => by
      have := Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos])
      linarith
    refine le_antisymm (le_of_not_gt fun hlt => ?_) hx0
    have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hx2.le hlt
    rw [sin_half] at this
    linarith
  rcases le_total ψ π with hle | hge
  · exact Or.inl (key ψ h.1 hle hc hs.2)
  · refine Or.inr ?_
    have := key (2 * π - ψ) (by linarith [h.2]) (by linarith) (by rwa [Real.cos_two_pi_sub])
      (by rw [Real.sin_two_pi_sub]; linarith [hs.1])
    linarith

/-- An arc meets a box only at a marked point of the box. -/
theorem mark_of_arc_mem_box {j k : Fin 3} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : arc j t ∈ boxChart k '' standardBox 1) :
    ∃ p, boxChart k (standardBoxMark 1 p) = arc j t := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, dir j + half + sweep j * t - dir k + m * (2 * π) ∈
      Icc half (2 * π - half) := by
    have hr := arc_angle_mem j ht
    have hh := half_mem
    rw [mem_Icc] at hr
    rw [mem_Ioo] at hh
    by_cases hkj : k ≤ j
    · refine ⟨0, ?_⟩
      rw [mem_Icc]
      fin_cases j <;> fin_cases k <;> simp [dir] at hkj hr ⊢ <;>
        constructor <;> linarith [Real.pi_pos]
    · refine ⟨1, ?_⟩
      rw [mem_Icc]
      fin_cases j <;> fin_cases k <;> simp [dir] at hkj hr ⊢ <;>
        constructor <;> linarith [Real.pi_pos]
  set ψ := dir j + half + sweep j * t - dir k + m * (2 * π) with hψ
  have hv : arc j t = unit k * exp ((ψ : ℂ) * I) := by
    rw [← exp_dir, ← exp_add, arc_apply, exp_eq_exp_iff_exists_int]
    refine ⟨-m, ?_⟩
    rw [hψ]
    push_cast
    ring
  obtain ⟨⟨h1, -⟩, h2⟩ := (mem_box_iff k _).1 h
  rw [hv, mul_div_cancel_left₀ _ (unit_ne_zero k), exp_ofReal_mul_I_re] at h1
  rw [hv, mul_div_cancel_left₀ _ (unit_ne_zero k), exp_ofReal_mul_I_im] at h2
  rcases eq_of_mem_box hm h1 h2 with he | he
  · refine ⟨0, ?_⟩
    rw [chart_mark_zero k 0 rfl, hv, he, ofReal_add, add_mul, exp_add, exp_dir]
  · refine ⟨1, ?_⟩
    rw [chart_mark_one k 1 rfl, hv, he, ofReal_add, add_mul, exp_add, exp_dir]
    congr 1
    rw [exp_eq_exp_iff_exists_int]
    exact ⟨-1, by push_cast; ring⟩

/-- The unit circle is covered by the boxes and the arcs. -/
theorem sphere_subset :
    sphere (0 : ℂ) 1 ⊆ arcs.support ∪ boxUnion (fun _ : Fin 3 => 1) boxChart := by
  intro z hz
  obtain ⟨ha0, ha1⟩ := half_mem
  have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
  obtain ⟨φ, hφ, rfl⟩ : ∃ φ ∈ Ico (-half) (2 * π - half), exp ((φ : ℂ) * I) = z := by
    refine ⟨toIcoMod Real.two_pi_pos (-half) (arg z), ?_, ?_⟩
    · have := toIcoMod_mem_Ico Real.two_pi_pos (-half) (arg z)
      rwa [show -half + 2 * π = 2 * π - half by ring] at this
    · have hm := norm_mul_exp_arg_mul_I z
      rw [hz1, ofReal_one, one_mul] at hm
      conv_rhs => rw [← hm]
      rw [exp_eq_exp_iff_exists_int, toIcoMod]
      refine ⟨-toIcoDiv Real.two_pi_pos (-half) (arg z), ?_⟩
      simp only [zsmul_eq_mul]
      push_cast
      ring
  have box : ∀ k, φ ∈ Icc (dir k - half) (dir k + half) →
      exp ((φ : ℂ) * I) ∈ boxUnion (fun _ : Fin 3 => 1) boxChart := by
    intro k hk
    refine mem_iUnion.2 ⟨k, (mem_box_iff k _).2 ?_⟩
    rw [← exp_dir, ← exp_sub, show (φ : ℂ) * I - (dir k : ℂ) * I = ((φ - dir k : ℝ) : ℂ) * I by
      push_cast; ring, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    have habs : |φ - dir k| ≤ half := abs_le.2 ⟨by linarith [hk.1], by linarith [hk.2]⟩
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (φ - dir k))
      (by linarith [Real.pi_pos] : half ≤ π) habs
    rw [Real.cos_abs, cos_half] at hc
    refine ⟨⟨by linarith, by linarith [Real.cos_le_one (φ - dir k)]⟩, ?_, ?_⟩
    · rw [← sin_half, ← Real.sin_neg]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos, (abs_le.1 habs).2]) (abs_le.1 habs).1
    · rw [← sin_half]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos, (abs_le.1 habs).1]) (by linarith [Real.pi_pos])
        (abs_le.1 habs).2
  have arc' : ∀ k, φ ∈ Icc (dir k + half) (dir k + half + sweep k) →
      exp ((φ : ℂ) * I) ∈ arcs.support := by
    intro k hk
    have hw := (sweep_mem k).1
    refine mem_iUnion.2 ⟨.inl k, (φ - dir k - half) / sweep k,
      ⟨div_nonneg (by linarith [hk.1]) hw.le, (div_le_one hw).2 (by linarith [hk.2])⟩, ?_⟩
    show arc k _ = _
    rw [arc_apply, mul_div_cancel₀ _ hw.ne']
    congr 2
    push_cast
    ring
  by_cases h1 : φ ≤ half
  · exact Or.inr (box 0 ⟨by simp [dir]; linarith [hφ.1], by simp [dir]; linarith⟩)
  by_cases h2 : φ ≤ π / 2 - half
  · exact Or.inl (arc' 0 ⟨by simp [dir]; linarith, by simp [dir, sweep]; linarith⟩)
  by_cases h3 : φ ≤ π / 2 + half
  · exact Or.inr (box 1 ⟨by simp [dir]; linarith, by simp [dir]; linarith⟩)
  by_cases h4 : φ ≤ π - half
  · exact Or.inl (arc' 1 ⟨by simp [dir]; linarith, by simp [dir, sweep]; linarith⟩)
  by_cases h5 : φ ≤ π + half
  · exact Or.inr (box 2 ⟨by simp [dir]; linarith, by simp [dir]; linarith⟩)
  exact Or.inl (arc' 2 ⟨by simp [dir]; linarith, by simp [dir, sweep]; linarith [hφ.2]⟩)

/-- The ends of the arcs are the marked points of the boxes, each taken once. -/
theorem ends_arcs : BijOn arcs.endpoint univ
    {p | ∃ (i : Fin 3) (j : Fin (2 * 1)), boxChart i (standardBoxMark 1 j) = p} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ -
    cases b
    · exact ⟨a, 0, (chart_mark_zero a 0 rfl).trans (arc_zero a).symm⟩
    · exact ⟨a + 1, 1, (chart_mark_one (a + 1) 1 rfl).trans (arc_one a).symm⟩
  · rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
    have hin : ∀ (c : Fin 3) (d : Bool), arcs.endpoint (c, d) ∈ arc c '' Icc 0 1 :=
      fun c d => ⟨bif d then 1 else 0, by cases d <;> simp, rfl⟩
    have hd : a = a' := by
      by_contra hne
      exact Set.disjoint_left.1 (arcs.disjoint (i := Sum.inl a) (j := Sum.inl a')
        fun e => hne (Sum.inl_injective e)) (hin a b) (h ▸ hin a' b')
    subst hd
    have he := arcs.injOn_arc a (x₁ := bif b then 1 else 0) (by cases b <;> simp)
      (x₂ := bif b' then 1 else 0) (by cases b' <;> simp) h
    cases b <;> cases b' <;> simp at he ⊢
  · rintro _ ⟨i, j, rfl⟩
    have hj : (j : ℕ) = 0 ∨ (j : ℕ) = 1 := by omega
    rcases hj with hj | hj
    · exact ⟨(i, false), mem_univ _, (arc_zero i).trans (chart_mark_zero i j hj).symm⟩
    · refine ⟨(i - 1, true), mem_univ _, (arc_one (i - 1)).trans ?_⟩
      rw [sub_add_cancel, chart_mark_one i j hj]

/-- The inside of the circle without the boxes is a coherent positive region. -/
theorem exists_coherent :
    ∃ P, arcs.IsCoherent (boxUnion (fun _ : Fin 3 => 1) boxChart) P ∧ P ⊆ ball 0 1 := by
  have hB : IsClosed (boxUnion (fun _ : Fin 3 => 1) boxChart) :=
    isClosed_iUnion_of_finite fun k => (boxChart k).isClosedMap _
      ((isClosed_Icc (a := (0 : ℝ)) (b := ((1 : ℕ) : ℝ) + 1)).reProdIm
        (isClosed_Icc (a := (0 : ℝ)) (b := 1)))
  have hsupp : arcs.support ⊆ sphere (0 : ℂ) 1 := by
    refine iUnion_subset ?_
    rintro (a | a)
    · rintro _ ⟨t, -, rfl⟩
      simpa [arc] using circleArc_mem_sphere 0 1 (dir a + half) (sweep a) t
    · exact a.elim0
  refine ⟨ball 0 1 \ boxUnion (fun _ : Fin 3 => 1) boxChart, ⟨?_, ?_, ?_⟩, sdiff_subset⟩
  · rintro z ⟨hz, hzB⟩ (h | h)
    · exact (mem_ball.1 hz).ne (mem_sphere.1 (hsupp h))
    · exact hzB h
  · intro x hx y hy
    exact ⟨connectedComponentIn_subset_ball sphere_subset hx.1 hy, fun hyB =>
      connectedComponentIn_subset _ _ hy (Or.inr hyB)⟩
  · rintro (a | a) t ht hne
    · have hnot : arc a t ∉ boxUnion (fun _ : Fin 3 => 1) boxChart := fun h => by
        obtain ⟨k, hk⟩ := mem_iUnion.1 h
        obtain ⟨p, hp⟩ := mark_of_arc_mem_box ht hk
        obtain ⟨x, -, hx⟩ := ends_arcs.surjOn ⟨k, p, hp⟩
        exact hne ⟨x, hx⟩
      filter_upwards [eventually_circleArc_sides 0 (dir a + half) one_pos (sweep_mem a).1 hB
        hnot] with r hr
      refine ⟨hr.1, ?_, fun h => hr.2.1 (ball_subset_closedBall h.1)⟩
      rintro (h | h)
      · exact hr.2.1 (sphere_subset_closedBall (hsupp h))
      · exact hr.2.2 h
    · exact a.elim0

/-- Three `1`-boxes on the unit circle, run anticlockwise: the arc that leaves the box `k`
enters the box `k + 1`. -/
def threeBoxNetwork : PlanarNetwork where
  b := 3
  size _ := 1
  chart := boxChart
  chart_diffeo := isOrientedDiffeo_boxChart
  disjoint := fun _ _ h => disjoint_boxes h
  curves := arcs
  interior := by
    rw [Set.disjoint_left]
    rintro z ⟨hz, hne⟩ hB
    obtain ⟨k, hk⟩ := mem_iUnion.1 hB
    obtain ⟨a | a, t, ht, rfl⟩ := mem_iUnion.1 hz
    · obtain ⟨p, hp⟩ := mark_of_arc_mem_box ht hk
      obtain ⟨x, -, hx⟩ := ends_arcs.surjOn ⟨k, p, hp⟩
      exact hne ⟨x, hx⟩
    · exact a.elim0
  transversal := by
    rintro ⟨a, b⟩ i j h
    rw [h]
    show (fderiv ℝ (⇑(boxChart i).symm) (boxChart i (standardBoxMark 1 j))
      (deriv (arc a) (bif b then 1 else 0))).im ≠ 0
    set u := standardBoxMark 1 j with hu
    have hv : deriv (arc a) (bif b then 1 else 0) = ratio i *
        ((41 / 18 : ℝ) * (sweep a * I) * ((18 / 41 : ℝ) * u + ⟨22 / 41, -(9 / 41)⟩)) := by
      have h' : arc a (bif b then 1 else 0) = boxChart i u := h
      rw [arc_apply, boxChart_apply] at h'
      rw [arc, deriv_circleArc, h', ofReal_one, ratio]
      have hq : ((18 / 41 : ℝ) : ℂ) * ((41 / 18 : ℝ) : ℂ) = 1 := by
        rw [← ofReal_mul]; norm_num
      linear_combination (-(sweep a * I * unit i *
        ((18 / 41 : ℝ) * u + ⟨22 / 41, -(9 / 41)⟩))) * hq
    rw [hv]
    have hd := fderiv_trans_similarity_symm (a := ratio i)
      (v := unit i * ⟨22 / 41, -(9 / 41)⟩) (ha := ratio_ne_zero i) isOrientedDiffeo_id u
      ((41 / 18 : ℝ) * (sweep a * I) * ((18 / 41 : ℝ) * u + ⟨22 / 41, -(9 / 41)⟩))
    erw [hd]
    rw [show fderiv ℝ (⇑(Homeomorph.refl ℂ).symm) u = ContinuousLinearMap.id ℝ ℂ from fderiv_id,
      ContinuousLinearMap.id_apply]
    have hu1 : u.re = 1 := by
      rw [hu, standardBoxMark]
      split_ifs with hj
      · have hj0 : (j : ℕ) = 0 := by omega
        simp [hj0]
      · have hj1 : (j : ℕ) = 1 := by have := j.isLt; omega
        simp [hj1]
    simp [hu1]
    exact ⟨(sweep_mem a).1.ne', by norm_num⟩
  ends := ends_arcs
  exits := by
    rintro a i j hj h
    have hj0 : (j : ℕ) = 0 := by
      obtain ⟨m, hm⟩ := hj
      have := j.isLt
      omega
    have hend : arcs.endpoint (a, true) = boxChart (a + 1) (standardBoxMark 1 1) :=
      (arc_one a).trans (chart_mark_one (a + 1) 1 rfl).symm
    have hbox : ∀ (k : Fin 3) (p : Fin (2 * 1)),
        boxChart k (standardBoxMark 1 p) ∈ boxChart k '' standardBox 1 := fun k p => by
      refine mem_image_of_mem _ ?_
      have hp : (p : ℕ) = 0 ∨ (p : ℕ) = 1 := by omega
      rcases hp with hp | hp <;> simp [standardBox, standardBoxMark, hp]
    have hi : i = a + 1 := by
      by_contra hne
      exact Set.disjoint_left.1 (disjoint_boxes hne) (hbox i j) (h.symm.trans hend ▸ hbox _ 1)
    subst hi
    have he := (boxChart (a + 1)).injective (h.symm.trans hend)
    have := congrArg im he
    simp [standardBoxMark, hj0] at this
  coherent := exists_coherent.imp fun _ h => h.1

/-- The arc that leaves the box `k` at its first marked point enters the box `k + 1` at its
second. -/
theorem threeBoxNetwork_arc (k : Fin 3) (p q : Fin (2 * 1)) (hp : (p : ℕ) = 0)
    (hq : (q : ℕ) = 1) :
    threeBoxNetwork.curves.endpoint (k, false) = boxChart k (standardBoxMark 1 p) ∧
      threeBoxNetwork.curves.endpoint (k, true) = boxChart (k + 1) (standardBoxMark 1 q) :=
  ⟨(arc_zero k).trans (chart_mark_zero k p hp).symm,
    (arc_one k).trans (chart_mark_one (k + 1) q hq).symm⟩

/-- The network of three boxes with the label `a k` on the box `k`. -/
def labelled {L : ℕ → Type*} (a : Fin 3 → L 1) : LabelledPlanarNetwork L :=
  { threeBoxNetwork with label := fun i _ => a i }

/-- The arcs of the network are the only ways out of a first marked point: if an arc starts at
the first marked point of the box `i` and ends at the second one of the box `j`, then
`j = i + 1`. -/
theorem eq_add_one_of_arc {i j a : Fin 3}
    {p q : Fin (2 * 1)} (hp : (p : ℕ) = 0) (hq : (q : ℕ) = 1)
    (h₀ : threeBoxNetwork.curves.endpoint (a, false) = boxChart i (standardBoxMark 1 p))
    (h₁ : threeBoxNetwork.curves.endpoint (a, true) = boxChart j (standardBoxMark 1 q)) :
    j = i + 1 := by
  have ha := threeBoxNetwork.ends.injOn (mem_univ _) (mem_univ _)
    (h₀.trans (threeBoxNetwork_arc i p q hp hq).1.symm)
  obtain rfl : a = i := congrArg Prod.fst ha
  have hbox : ∀ k : Fin 3, boxChart k (standardBoxMark 1 q) ∈ boxChart k '' standardBox 1 :=
    fun k => mem_image_of_mem _ (by simp [standardBox, standardBoxMark, hq])
  by_contra hne
  exact Set.disjoint_left.1 (disjoint_boxes hne) (hbox j)
    ((h₁.symm.trans (threeBoxNetwork_arc a p q hp hq).2) ▸ hbox _)

end PlanarAlgebra.ThreeBox
