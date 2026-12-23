/-
The regions of the diagram of the trefoil.
-/
import Canon.HeegaardFloer.Holomorphic.NearlySymmetricTriple
import Canon.Models.FurtherTheory.TrefoilDiagram.KnotData

/-!
# The regions of the two waves

In centred coordinates put `u = x + 4/3 sin y` and `v = y + 4/3 sin x`.  A point off both waves has
one lift with `u` and `v` in `(0, 2π)`.  There are three regions: the lifts are joined to
`(-π / 5, 2π + π / 5)`, to `(2π + π / 5, -π / 5)` or to the centre `(π, π)`, so the two
basepoints and `(π, π)` lie one in every region.  The complement of a single wave is connected.

## Main results

* `FurtherTheory.TrefoilDiagram.meetsEveryRegion`: every region has one of the three points.
* `FurtherTheory.TrefoilDiagram.mem_component_lower`,
  `FurtherTheory.TrefoilDiagram.mem_component_upper`: the complement of one wave is connected.
-/

noncomputable section

namespace FurtherTheory.TrefoilDiagram

open Set Topology HeegaardFloer
open scoped Real

/-- The lifts of the points off both waves: `u` and `v` in `(0, 2π)`. -/
def liftSet : Set (ℝ × ℝ) :=
  {p | p.1 + 4 / 3 * Real.sin p.2 ∈ Ioo 0 (2 * π) ∧ p.2 + 4 / 3 * Real.sin p.1 ∈ Ioo 0 (2 * π)}

/-- Exchanging the coordinates keeps the lifts. -/
theorem swap_mem {p : ℝ × ℝ} (hp : p ∈ liftSet) : p.swap ∈ liftSet := ⟨hp.2, hp.1⟩

/-- The reflection in `(π, π)`. -/
def reflect (p : ℝ × ℝ) : ℝ × ℝ := (2 * π - p.1, 2 * π - p.2)

/-- The reflection keeps the lifts. -/
theorem reflect_mem {p : ℝ × ℝ} (hp : p ∈ liftSet) : reflect p ∈ liftSet := by
  obtain ⟨h1, h2⟩ := hp
  refine ⟨?_, ?_⟩ <;> simp only [reflect, Real.sin_two_pi_sub] <;>
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- A path inside the lifts joins its ends. -/
theorem component_eq_of_path {γ : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) (hmem : ∀ t ∈ Icc a b, γ t ∈ liftSet) :
    connectedComponentIn liftSet (γ a) = connectedComponentIn liftSet (γ b) :=
  connectedComponentIn_eq ((isPreconnected_Icc.image γ hγ).subset_connectedComponentIn
    (mem_image_of_mem γ (left_mem_Icc.2 hab)) (by rintro _ ⟨t, ht, rfl⟩; exact hmem t ht)
    (mem_image_of_mem γ (right_mem_Icc.2 hab)))

/-- A continuous map of the lifts into themselves carries components into components. -/
theorem map_mem_component {f : ℝ × ℝ → ℝ × ℝ} (hf : Continuous f)
    (hmap : MapsTo f liftSet liftSet) {p q : ℝ × ℝ} (hp : p ∈ liftSet)
    (h : q ∈ connectedComponentIn liftSet p) : f q ∈ connectedComponentIn liftSet (f p) :=
  (isPreconnected_connectedComponentIn.image f hf.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem f (mem_connectedComponentIn hp))
    (by rintro _ ⟨t, ht, rfl⟩; exact hmap (connectedComponentIn_subset _ _ ht))
    (mem_image_of_mem f h)

/-- Over the middle half of the first coordinate a lift is joined to the centre. -/
theorem centre_mem_of_middle {p : ℝ × ℝ} (hp : p ∈ liftSet)
    (hx : p.1 ∈ Icc (π / 2) (3 * π / 2)) :
    (π, π) ∈ connectedComponentIn liftSet p := by
  have hπ := Real.pi_gt_three
  have hb : ∀ t, -(4 / 3 : ℝ) ≤ 4 / 3 * Real.sin t ∧ 4 / 3 * Real.sin t ≤ 4 / 3 := fun t =>
    ⟨by linarith [Real.neg_one_le_sin t], by linarith [Real.sin_le_one t]⟩
  have h1 : (p.1, π) ∈ connectedComponentIn liftSet p := by
    refine ((isPreconnected_uIcc (a := p.2) (b := π)).image (fun t => (p.1, t))
      (by fun_prop)).subset_connectedComponentIn ⟨p.2, left_mem_uIcc, rfl⟩ ?_
      ⟨π, right_mem_uIcc, rfl⟩
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨⟨by linarith [hx.1, (hb t).1], by linarith [hx.2, (hb t).2]⟩, ?_⟩
    obtain ⟨h2, h3⟩ := hp.2
    rcases mem_uIcc.1 ht with ⟨ha, hb'⟩ | ⟨ha, hb'⟩ <;>
      constructor <;> linarith [(hb p.1).1, (hb p.1).2]
  rw [connectedComponentIn_eq h1]
  refine ((isPreconnected_uIcc (a := p.1) (b := π)).image (fun t => (t, π))
    (by fun_prop)).subset_connectedComponentIn ⟨p.1, left_mem_uIcc, rfl⟩ ?_
    ⟨π, right_mem_uIcc, rfl⟩
  rintro _ ⟨t, ht, rfl⟩
  have ht' : t ∈ Icc (π / 2) (3 * π / 2) :=
    uIcc_subset_Icc hx ⟨by linarith, by linarith⟩ ht
  refine ⟨?_, ⟨by linarith [(hb t).1], by linarith [(hb t).2]⟩⟩
  simp only [Real.sin_pi, mul_zero, add_zero]
  constructor <;> linarith [ht'.1, ht'.2]

/-- Between `π / 3` and `π / 2` moving at constant `v` joins a lift to the centre. -/
theorem centre_mem_of_side {p : ℝ × ℝ} (hp : p ∈ liftSet) (hx : p.1 ∈ Icc (π / 3) (π / 2)) :
    (π, π) ∈ connectedComponentIn liftSet p := by
  have hπ := Real.pi_gt_three
  set γ : ℝ → ℝ × ℝ := fun t => (t, p.2 + 4 / 3 * Real.sin p.1 - 4 / 3 * Real.sin t) with hγ
  have hmem : ∀ t ∈ Icc p.1 (π / 2), γ t ∈ liftSet := by
    intro t ht
    refine ⟨⟨?_, ?_⟩, by simpa [hγ] using hp.2⟩
    · simp only [hγ]
      have h1 : |Real.sin p.1 - Real.sin t| ≤ 1 / 2 * |p.1 - t| := by
        rcases ht.1.eq_or_lt with h | h
        · simp [h]
        obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos h
          Real.continuous_sin.continuousOn fun s _ => Real.hasDerivAt_sin s
        have hc0 : 0 ≤ Real.cos c :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [hc.1, hx.1], by linarith [hc.2, ht.2]⟩
        have hc1 : Real.cos c ≤ 1 / 2 := by
          rw [← Real.cos_pi_div_three]
          exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [hc.2, ht.2])
            (by linarith [hc.1, hx.1])
        rw [abs_sub_comm, abs_sub_comm p.1,
          show Real.sin t - Real.sin p.1 = Real.cos c * (t - p.1) by
            rw [he, div_mul_cancel₀ _ (sub_ne_zero.2 h.ne')], abs_mul, abs_of_nonneg hc0]
        exact mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)
      have h2 := Real.abs_sin_sub_sin_le (p.2 + 4 / 3 * Real.sin p.1 - 4 / 3 * Real.sin t) p.2
      rw [show p.2 + 4 / 3 * Real.sin p.1 - 4 / 3 * Real.sin t - p.2 =
        4 / 3 * (Real.sin p.1 - Real.sin t) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)] at h2
      rw [abs_sub_comm p.1, abs_of_nonneg (by linarith [ht.1] : 0 ≤ t - p.1)] at h1
      linarith [hp.1.1, (abs_le.1 h2).1, ht.1]
    · simp only [hγ]
      linarith [ht.2, Real.sin_le_one (p.2 + 4 / 3 * Real.sin p.1 - 4 / 3 * Real.sin t)]
  have h := component_eq_of_path hx.2 (by fun_prop : Continuous γ).continuousOn hmem
  have hstart : γ p.1 = p := Prod.ext rfl (by simp [hγ])
  rw [hstart] at h
  rw [h]
  exact centre_mem_of_middle (hmem _ ⟨hx.2, le_rfl⟩)
    ⟨le_rfl, by simp only [hγ]; linarith⟩

/-- A lift with a coordinate between `π / 3` and `5 π / 3` is joined to the centre. -/
theorem centre_mem_of_fst {p : ℝ × ℝ} (hp : p ∈ liftSet)
    (hx : p.1 ∈ Icc (π / 3) (5 * π / 3)) : (π, π) ∈ connectedComponentIn liftSet p := by
  rcases le_or_gt p.1 (π / 2) with h | h
  · exact centre_mem_of_side hp ⟨hx.1, h⟩
  rcases le_or_gt p.1 (3 * π / 2) with h' | h'
  · exact centre_mem_of_middle hp ⟨h.le, h'⟩
  have hc := centre_mem_of_side (reflect_mem hp)
    ⟨by simp only [reflect]; linarith [hx.2], by simp only [reflect]; linarith⟩
  have h2 := map_mem_component (f := reflect) (by unfold reflect; fun_prop)
    (fun _ => reflect_mem) (reflect_mem hp) hc
  have e : ∀ q : ℝ × ℝ, reflect (reflect q) = q := fun q => by simp [reflect]
  rw [e, show reflect (π, π) = (π, π) from Prod.ext (by simp [reflect]; ring)
    (by simp [reflect]; ring)] at h2
  exact h2

/-- A lift with a coordinate between `π / 3` and `5 π / 3` is joined to the centre. -/
theorem centre_mem_of_snd {p : ℝ × ℝ} (hp : p ∈ liftSet)
    (hy : p.2 ∈ Icc (π / 3) (5 * π / 3)) : (π, π) ∈ connectedComponentIn liftSet p := by
  have h := map_mem_component (f := Prod.swap) continuous_swap (fun _ => swap_mem) (swap_mem hp)
    (centre_mem_of_fst (swap_mem hp) hy)
  simpa using h

/-- A lift with both coordinates below `π / 3` is joined to the centre. -/
theorem centre_mem_of_low {p : ℝ × ℝ} (hp : p ∈ liftSet) (hx : p.1 < π / 3)
    (hy : p.2 < π / 3) : (π, π) ∈ connectedComponentIn liftSet p := by
  have hπ := Real.pi_gt_three
  set T := π / 3 - max p.1 p.2 with hT
  have hT0 : 0 ≤ T := by simp only [hT, sub_nonneg]; exact (max_lt hx hy).le
  have hT1 : p.1 + T ≤ π / 3 ∧ p.2 + T ≤ π / 3 := by
    constructor <;> simp only [hT] <;> linarith [le_max_left p.1 p.2, le_max_right p.1 p.2]
  have hlow : -(4 / 3) < p.1 ∧ -(4 / 3) < p.2 := by
    constructor <;>
      linarith [hp.1.1, hp.2.1, Real.sin_le_one p.1, Real.sin_le_one p.2]
  set γ : ℝ → ℝ × ℝ := fun t => (p.1 + t, p.2 + t) with hγ
  have hmem : ∀ t ∈ Icc (0 : ℝ) T, γ t ∈ liftSet := by
    intro t ht
    have e1 := Real.sin_le_sin_of_le_of_le_pi_div_two (x := p.1) (y := p.1 + t)
      (by linarith) (by linarith [ht.2]) (by linarith [ht.1])
    have e2 := Real.sin_le_sin_of_le_of_le_pi_div_two (x := p.2) (y := p.2 + t)
      (by linarith) (by linarith [ht.2]) (by linarith [ht.1])
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [hγ] <;>
      linarith [hp.1.1, hp.2.1, ht.1, ht.2, Real.sin_le_one (p.1 + t), Real.sin_le_one (p.2 + t)]
  have h := component_eq_of_path hT0 (by fun_prop : Continuous γ).continuousOn hmem
  rw [show γ 0 = p by simp [hγ]] at h
  rw [h]
  rcases max_choice p.1 p.2 with hm | hm
  · refine centre_mem_of_fst (hmem T ⟨hT0, le_rfl⟩) ?_
    simp only [hγ, hT, hm]
    constructor <;> linarith
  · refine centre_mem_of_snd (hmem T ⟨hT0, le_rfl⟩) ?_
    simp only [hγ, hT, hm]
    constructor <;> linarith

/-- The lift `(-π / 5, 2π + π / 5)` of the first basepoint. -/
def wLift : ℝ × ℝ := (-(π / 5), π / 5 + 2 * π)

/-- **A lift with a low first and a high second coordinate is joined to that of the first
basepoint**: it lies in a convex lens. -/
theorem wLift_mem_of_corner {p : ℝ × ℝ} (hp : p ∈ liftSet) (hx : p.1 < π / 3)
    (hy : 5 * π / 3 < p.2) : wLift ∈ connectedComponentIn liftSet p := by
  have hπ := Real.pi_gt_three
  obtain ⟨⟨hu, -⟩, -, hv⟩ := hp
  set y := p.2 - 2 * π with hy'
  have hs : Real.sin p.2 = Real.sin y := by rw [hy', Real.sin_sub_two_pi]
  rw [hs] at hu
  have hσ := sigma_mem
  have hy1 : y < π / 2 := by linarith [Real.neg_one_le_sin p.1]
  have hx1 : -(π / 2) < p.1 := by linarith [Real.sin_le_one y]
  -- the first coordinate is negative, so the second is positive
  have hxneg : p.1 < 0 := by
    by_contra hc
    rcases (not_lt.1 hc).eq_or_lt with h0 | h0
    · rw [← h0, Real.sin_zero] at hv
      rw [← h0] at hu
      linarith [Real.sin_neg_of_neg_of_neg_pi_lt (show y < 0 by linarith) (by linarith)]
    have h1 := lt_four_thirds_sin (x := p.1) ⟨h0, by linarith [hσ.1]⟩
    have h2 := lt_four_thirds_sin (x := -y) ⟨by linarith, by linarith [hσ.1]⟩
    rw [Real.sin_neg] at h2
    linarith
  have hypos : 0 < y := by
    by_contra hc
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 hc) (by linarith)
    linarith
  set C : Set (ℝ × ℝ) := {q | (q.1 ∈ Icc (-(π / 2)) 0 ∧ q.2 ∈ Icc (2 * π) (2 * π + π / 2)) ∧
    -q.1 < 4 / 3 * Real.sin (q.2 - 2 * π) ∧ q.2 - 2 * π < 4 / 3 * Real.sin (-q.1)} with hC
  have hconc := strictConcaveOn_sin_Icc.concaveOn
  have hconv : Convex ℝ C := by
    intro q hq q' hq' a b ha hb hab
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
    obtain ⟨⟨h1', h2'⟩, h3', h4'⟩ := hq'
    refine ⟨⟨convex_Icc _ _ h1 h1' ha hb hab, convex_Icc _ _ h2 h2' ha hb hab⟩, ?_, ?_⟩
    · have h := hconc.2 (show q.2 - 2 * π ∈ Icc 0 π from ⟨by linarith [h2.1], by linarith [h2.2]⟩)
        (show q'.2 - 2 * π ∈ Icc 0 π from ⟨by linarith [h2'.1], by linarith [h2'.2]⟩) ha hb hab
      simp only [smul_eq_mul] at h
      have e : a * (q.2 - 2 * π) + b * (q'.2 - 2 * π) = (a • q + b • q').2 - 2 * π := by
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        linear_combination (-2 * π) * hab
      rw [e] at h
      have h5 : a * -q.1 + b * -q'.1 < a * (4 / 3 * Real.sin (q.2 - 2 * π)) +
          b * (4 / 3 * Real.sin (q'.2 - 2 * π)) := by
        rcases ha.eq_or_lt with rfl | ha'
        · rw [show b = 1 by linarith]
          linarith
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h3 ha')
            (mul_le_mul_of_nonneg_left h3'.le hb)
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h5 ⊢
      linarith
    · have h := hconc.2 (show -q.1 ∈ Icc 0 π from ⟨by linarith [h1.2], by linarith [h1.1]⟩)
        (show -q'.1 ∈ Icc 0 π from ⟨by linarith [h1'.2], by linarith [h1'.1]⟩) ha hb hab
      simp only [smul_eq_mul] at h
      have e : a * -q.1 + b * -q'.1 = -(a • q + b • q').1 := by
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        ring
      rw [e] at h
      have h5 : a * (q.2 - 2 * π) + b * (q'.2 - 2 * π) <
          a * (4 / 3 * Real.sin (-q.1)) + b * (4 / 3 * Real.sin (-q'.1)) := by
        rcases ha.eq_or_lt with rfl | ha'
        · rw [show b = 1 by linarith]
          linarith
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h4 ha')
            (mul_le_mul_of_nonneg_left h4'.le hb)
      have e' : a * (q.2 - 2 * π) + b * (q'.2 - 2 * π) = (a • q + b • q').2 - 2 * π := by
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        linear_combination (-2 * π) * hab
      rw [e'] at h5
      linarith
  have hsub : C ⊆ liftSet := by
    rintro q ⟨⟨h1, h2⟩, h3, h4⟩
    rw [Real.sin_neg] at h4
    rw [Real.sin_sub_two_pi] at h3
    have := Real.sin_le_one q.2
    have := Real.neg_one_le_sin q.1
    refine ⟨⟨by linarith, by linarith [h1.2]⟩, ?_⟩
    constructor <;> linarith [h2.1]
  refine hconv.isPreconnected.subset_connectedComponentIn ?_ hsub ?_
  · refine ⟨⟨⟨hx1.le, hxneg.le⟩, by linarith, by linarith⟩, ?_, ?_⟩
    · rw [Real.sin_sub_two_pi, ← hs] at *
      linarith
    · rw [Real.sin_neg]
      linarith
  · have h := pi_div_five_lt
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;>
      simp only [wLift, neg_neg, add_sub_cancel_right] <;> linarith

/-- **Every lift is joined to one of three points.** -/
theorem three_components {p : ℝ × ℝ} (hp : p ∈ liftSet) :
    (π, π) ∈ connectedComponentIn liftSet p ∨ wLift ∈ connectedComponentIn liftSet p ∨
      wLift.swap ∈ connectedComponentIn liftSet p := by
  by_cases hx : p.1 ∈ Icc (π / 3) (5 * π / 3)
  · exact Or.inl (centre_mem_of_fst hp hx)
  by_cases hy : p.2 ∈ Icc (π / 3) (5 * π / 3)
  · exact Or.inl (centre_mem_of_snd hp hy)
  simp only [mem_Icc, not_and_or, not_le] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact Or.inl (centre_mem_of_low hp hx hy)
  · exact Or.inr (Or.inl (wLift_mem_of_corner hp hx hy))
  · refine Or.inr (Or.inr ?_)
    simpa using map_mem_component (f := Prod.swap) continuous_swap (fun _ => swap_mem)
      (swap_mem hp) (wLift_mem_of_corner (swap_mem hp) hy hx)
  · left
    have h := map_mem_component (f := reflect) (by unfold reflect; fun_prop)
      (fun _ => reflect_mem) (reflect_mem hp)
      (centre_mem_of_low (reflect_mem hp) (by simp only [reflect]; linarith)
        (by simp only [reflect]; linarith))
    rw [show reflect (reflect p) = p by simp [reflect],
      show reflect (π, π) = (π, π) from Prod.ext (by simp [reflect]; ring)
        (by simp [reflect]; ring)] at h
    exact h

/-- The centre `(π, π)` of the outer region. -/
def outerPoint : AngleTorus := pt π π

/-- The three marked points. -/
def markedPoints : Set AngleTorus := {wPoint, zPoint, outerPoint}

/-- A lift gives a point off both waves. -/
theorem pt_mem_compl {p : ℝ × ℝ} (hp : p ∈ liftSet) :
    pt p.1 p.2 ∈ (⋃ k, range (lowerCurve k) ∪ range (upperCurve k))ᶜ := by
  simp only [mem_compl_iff, mem_iUnion, mem_union, not_exists, not_or]
  exact fun k => ⟨pt_notMem_range_lowerCurve 0 (by simpa using hp.2),
    pt_notMem_range_upperCurve 0 (by simpa using hp.1)⟩

/-- A point off both waves has a lift. -/
theorem exists_lift {q : AngleTorus}
    (hq : q ∉ ⋃ k, range (lowerCurve k) ∪ range (upperCurve k)) :
    ∃ p ∈ liftSet, pt p.1 p.2 = q := by
  simp only [mem_iUnion, mem_union, not_exists, not_or] at hq
  obtain ⟨x, -, y, -, rfl⟩ := exists_eq_pt q
  obtain ⟨ha, hb⟩ := hq 0
  set m := toIcoDiv Real.two_pi_pos 0 (x + 4 / 3 * Real.sin y) with hm
  set n := toIcoDiv Real.two_pi_pos 0 (y + 4 / 3 * Real.sin x) with hn
  have hu := toIcoMod_mem_Ico Real.two_pi_pos 0 (x + 4 / 3 * Real.sin y)
  have hv := toIcoMod_mem_Ico Real.two_pi_pos 0 (y + 4 / 3 * Real.sin x)
  rw [← self_sub_toIcoDiv_zsmul, ← hm, zsmul_eq_mul, zero_add] at hu
  rw [← self_sub_toIcoDiv_zsmul, ← hn, zsmul_eq_mul, zero_add] at hv
  refine ⟨(x - m * (2 * π), y - n * (2 * π)), ?_,
    pt_eq_iff.2 ⟨⟨-m, by push_cast; ring⟩, -n, by push_cast; ring⟩⟩
  simp only [liftSet, mem_ofPred_eq, Real.sin_sub_int_mul_two_pi]
  refine ⟨⟨lt_of_le_of_ne (by linarith [hu.1]) fun h => hb ?_, by linarith [hu.2]⟩,
    ⟨lt_of_le_of_ne (by linarith [hv.1]) fun h => ha ?_, by linarith [hv.2]⟩⟩
  · exact pt_mem_range_upperCurve_iff.2 ⟨m, by linarith⟩
  · exact pt_mem_range_lowerCurve_iff.2 ⟨n, by linarith⟩

/-- **Every region holds one of the three marked points.** -/
theorem meetsEveryRegion :
    MeetsEveryRegion (range ∘ lowerCurve) (range ∘ upperCurve) markedPoints := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := exists_lift (by simpa using hq)
  have hmap : ∀ r ∈ connectedComponentIn liftSet p, pt r.1 r.2 ∈
      connectedComponentIn (⋃ k, range (lowerCurve k) ∪ range (upperCurve k))ᶜ (pt p.1 p.2) :=
    fun r hr => ((isPreconnected_connectedComponentIn.image (fun s : ℝ × ℝ => pt s.1 s.2)
      continuous_pt.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hp))
      (by rintro _ ⟨t, ht, rfl⟩; exact pt_mem_compl (connectedComponentIn_subset _ _ ht))
      (mem_image_of_mem _ hr))
  rcases three_components hp with h | h | h
  · exact ⟨_, Or.inr (Or.inr rfl), hmap _ h⟩
  · refine ⟨wPoint, Or.inl rfl, ?_⟩
    rw [show wPoint = pt wLift.1 wLift.2 from
      pt_eq_iff.2 ⟨⟨0, by simp [wLift]⟩, -1, by simp [wLift]⟩]
    exact hmap _ h
  · refine ⟨zPoint, Or.inr (Or.inl rfl), ?_⟩
    rw [show zPoint = pt wLift.swap.1 wLift.swap.2 from
      pt_eq_iff.2 ⟨⟨-1, by simp [wLift]⟩, 0, by simp [wLift]⟩]
    exact hmap _ h

/-- The marked points are off both waves. -/
theorem markedPoints_notMem {q : AngleTorus} (hq : q ∈ markedPoints) (k : Fin 1) :
    q ∉ range (lowerCurve k) ∧ q ∉ range (upperCurve k) := by
  rcases hq with rfl | rfl | rfl
  · exact wPoint_notMem k
  · exact zPoint_notMem k
  · have hπ := Real.pi_pos
    refine ⟨pt_notMem_range_lowerCurve 0 ?_, pt_notMem_range_upperCurve 0 ?_⟩ <;>
      simp only [Real.sin_pi] <;> push_cast <;> constructor <;> linarith

/-- The complement of the lower wave is connected. -/
theorem mem_component_lower {p q : AngleTorus} (hp : p ∉ range (lowerCurve 0))
    (hq : q ∉ range (lowerCurve 0)) :
    p ∈ connectedComponentIn (⋃ i, range (lowerCurve i))ᶜ q := by
  rw [show (⋃ i, range (lowerCurve i)) = range (lowerCurve 0) from by
    ext; simp [Fin.exists_fin_one]]
  set f : ℝ × ℝ → AngleTorus := fun s => pt s.1 (s.2 - 4 / 3 * Real.sin s.1)
  have key : ∀ r, r ∉ range (lowerCurve 0) → r ∈ f '' (univ ×ˢ Ioo 0 (2 * π)) := by
    intro r hr
    obtain ⟨x, -, y, -, rfl⟩ := exists_eq_pt r
    have hv := toIcoMod_mem_Ico Real.two_pi_pos 0 (y + 4 / 3 * Real.sin x)
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, zero_add] at hv
    refine ⟨(x, y + 4 / 3 * Real.sin x -
      toIcoDiv Real.two_pi_pos 0 (y + 4 / 3 * Real.sin x) * (2 * π)),
      ⟨mem_univ _, lt_of_le_of_ne hv.1 fun h => hr ?_, hv.2⟩,
      pt_eq_iff.2 ⟨⟨0, by simp⟩, -toIcoDiv Real.two_pi_pos 0 (y + 4 / 3 * Real.sin x),
        by push_cast; ring⟩⟩
    exact pt_mem_range_lowerCurve_iff.2
      ⟨toIcoDiv Real.two_pi_pos 0 (y + 4 / 3 * Real.sin x), by linarith⟩
  refine (((convex_univ (𝕜 := ℝ)).prod (convex_Ioo 0 (2 * π))).isPreconnected.image f
    (continuous_pt.comp (by fun_prop : Continuous fun s : ℝ × ℝ =>
      (s.1, s.2 - 4 / 3 * Real.sin s.1))).continuousOn).subset_connectedComponentIn
    (key q hq) ?_ (key p hp)
  rintro _ ⟨s, ⟨-, hs⟩, rfl⟩
  exact pt_notMem_range_lowerCurve 0 (by simpa using hs)

/-- The complement of the upper wave is connected. -/
theorem mem_component_upper {p q : AngleTorus} (hp : p ∉ range (upperCurve 0))
    (hq : q ∉ range (upperCurve 0)) :
    p ∈ connectedComponentIn (⋃ i, range (upperCurve i))ᶜ q := by
  rw [show (⋃ i, range (upperCurve i)) = range (upperCurve 0) from by
    ext; simp [Fin.exists_fin_one]]
  set f : ℝ × ℝ → AngleTorus := fun s => pt (s.2 - 4 / 3 * Real.sin s.1) s.1
  have key : ∀ r, r ∉ range (upperCurve 0) → r ∈ f '' (univ ×ˢ Ioo 0 (2 * π)) := by
    intro r hr
    obtain ⟨x, -, y, -, rfl⟩ := exists_eq_pt r
    have hv := toIcoMod_mem_Ico Real.two_pi_pos 0 (x + 4 / 3 * Real.sin y)
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, zero_add] at hv
    refine ⟨(y, x + 4 / 3 * Real.sin y -
      toIcoDiv Real.two_pi_pos 0 (x + 4 / 3 * Real.sin y) * (2 * π)),
      ⟨mem_univ _, lt_of_le_of_ne hv.1 fun h => hr ?_, hv.2⟩,
      pt_eq_iff.2 ⟨⟨-toIcoDiv Real.two_pi_pos 0 (x + 4 / 3 * Real.sin y),
        by push_cast; ring⟩, 0, by simp⟩⟩
    exact pt_mem_range_upperCurve_iff.2
      ⟨toIcoDiv Real.two_pi_pos 0 (x + 4 / 3 * Real.sin y), by linarith⟩
  refine (((convex_univ (𝕜 := ℝ)).prod (convex_Ioo 0 (2 * π))).isPreconnected.image f
    (continuous_pt.comp (by fun_prop : Continuous fun s : ℝ × ℝ =>
      (s.2 - 4 / 3 * Real.sin s.1, s.1))).continuousOn).subset_connectedComponentIn
    (key q hq) ?_ (key p hp)
  rintro _ ⟨s, ⟨-, hs⟩, rfl⟩
  exact pt_notMem_range_upperCurve 0 (by simpa using hs)

end FurtherTheory.TrefoilDiagram
