/-
Counting the crossings of a segment with a staircase.
-/
import Canon.Lemmas.Surface.FlatCover.Parity.Side
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Topology.Order.IntermediateValue

/-!
# Crossings along a segment

Along a horizontal or vertical segment which meets a staircase in finitely many points, none of
them an end of a piece, a side function changes by `-1` to the number of passages met.

* `Parity.eq_prod_mul_of_steps`: a function on an interval with finitely many steps.
* `Surface.FlatCover.IsSideOn.apply_eq_mul`: the crossing rule.
-/

open Complex Filter Topology Set

/-- A function on an interval which is locally constant except at finitely many inner points,
where it changes by given signs, changes from end to end by the product of the signs. -/
theorem Parity.eq_prod_mul_of_steps {a b : ℝ} (hab : a ≤ b) (v : ℝ → ℤˣ) (Z : Finset ℝ)
    (ε : ℝ → ℤˣ) (hZ : ∀ t ∈ Z, t ∈ Ioo a b)
    (hout : ∀ t ∈ Icc a b, t ∉ Z → ∀ᶠ r in 𝓝[Icc a b] t, v r = v t)
    (hin : ∀ t ∈ Z, ∃ σ : ℤˣ, ∀ᶠ r in 𝓝[Icc a b] t, r ≠ t →
      v r = σ * if r < t then ε t else 1) :
    v b = (∏ t ∈ Z, ε t) * v a := by
  classical
  choose! σ hσ using hin
  let P : ℝ → ℤˣ := fun r => ∏ t ∈ Z.filter (· < r), ε t
  let w : ℝ → ℤˣ := fun r => P r * if r ∈ Z then σ r * ε r else v r
  have hw : ∀ {r}, r ∉ Z → w r = P r * v r := fun {r} hr => by simp only [w, if_neg hr]
  have hfin : ∀ t, ∀ᶠ r in 𝓝 t, ∀ u ∈ Z, u ≠ t → r ≠ u ∧ (u < r ↔ u < t) := fun t =>
    (eventually_all_finset Z).2 fun u _ => by
      rcases lt_trichotomy u t with h | rfl | h
      · exact (eventually_gt_nhds h).mono fun r hr _ => ⟨hr.ne', iff_of_true hr h⟩
      · exact Eventually.of_forall fun r hr => absurd rfl hr
      · exact (eventually_lt_nhds h).mono fun r hr _ =>
          ⟨hr.ne, iff_of_false hr.le.not_gt h.le.not_gt⟩
  have hc : ContinuousOn w (Icc a b) := by
    intro t ht
    refine tendsto_nhds_of_eventually_eq ?_
    by_cases htZ : t ∈ Z
    · filter_upwards [hσ t htZ, (hfin t).filter_mono nhdsWithin_le_nhds] with r hr hru
      rcases eq_or_ne r t with rfl | hrt
      · rfl
      have hrZ : r ∉ Z := fun h => (hru r h hrt).1 rfl
      rw [hw hrZ, hr hrt]
      simp only [w, if_pos htZ, P]
      rcases lt_or_gt_of_ne hrt with hlt | hgt
      · have : Z.filter (· < r) = Z.filter (· < t) := Finset.filter_congr fun u hu => by
          rcases eq_or_ne u t with rfl | hut
          · exact iff_of_false hlt.le.not_gt (lt_irrefl u)
          · exact (hru u hu hut).2
        rw [this, if_pos hlt]
      · have : Z.filter (· < r) = insert t (Z.filter (· < t)) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_insert]
          rcases eq_or_ne u t with rfl | hut
          · simp [htZ, hgt]
          · simp only [hut, false_or]
            exact and_congr_right fun hu => (hru u hu hut).2
        rw [this, if_neg hgt.not_gt, Finset.prod_insert (by simp), mul_one,
          mul_comm (σ t) (ε t), ← mul_assoc, mul_comm (ε t)]
    · filter_upwards [hout t ht htZ, (hfin t).filter_mono nhdsWithin_le_nhds] with r hr hru
      have hrZ : r ∉ Z := fun h => (hru r h fun h' => htZ (h' ▸ h)).1 rfl
      rw [hw hrZ, hw htZ, hr]
      simp only [P]
      exact congrArg (· * _) (Finset.prod_congr (Finset.filter_congr fun u hu =>
        (hru u hu fun h' => htZ (h' ▸ hu)).2) fun _ _ => rfl)
  have hconst := isPreconnected_Icc.constant hc (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  have ha : a ∉ Z := fun h => (hZ a h).1.false
  have hb : b ∉ Z := fun h => (hZ b h).2.false
  rw [hw ha, hw hb] at hconst
  have hPa : P a = 1 := by
    simp only [P]
    rw [Finset.filter_false_of_mem fun u hu => (hZ u hu).1.le.not_gt, Finset.prod_empty]
  have hPb : P b = ∏ t ∈ Z, ε t := by
    simp only [P]
    rw [Finset.filter_true_of_mem fun u hu => (hZ u hu).2]
  rw [hPa, hPb, one_mul] at hconst
  rw [hconst, ← mul_assoc, Int.units_mul_self, one_mul]

namespace Surface.FlatCover

variable {G X ι : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {D : FlatCover G X}
  {g : ι → ℝ → X} {a : ι → ℝ} {f : X → ℤˣ} {U : Set X}

/-- A segment which meets a family in finitely many points crosses it, at a point where no piece
ends, across a line. -/
theorem IsPieces.exists_crossing [T2Space X] (hP : D.IsPieces g a) {h : ℝ → X} {p q t : ℝ}
    (hh : D.IsHSeg h (Icc p q) ∨ D.IsVSeg h (Icc p q)) (ht : t ∈ Ioo p q)
    (hfin : {r ∈ Icc p q | h r ∈ pieceSet g a}.Finite) (htL : h t ∈ pieceSet g a)
    (hend : ends g a (h t) = 0) :
    ∃ (e : OpenPartialHomeomorph X ℂ) (d : ℂ → ℝ) (c : ℤˣ),
      D.IsLine (pieceSet g a) e d (h t) ∧
      (∀ᶠ y in 𝓝[≠] h t, y ∈ pieceSet g a → multiplicity g a y = multiplicity g a (h t)) ∧
      ∀ᶠ r in 𝓝[Icc p q] t, d (e (h r)) - d (e (h t)) = ((c : ℤ) : ℝ) * (r - t) := by
  set x := h t
  obtain ⟨e, he, hx⟩ := hP.exists_chart_of_mem htL
  obtain ⟨ρ, m, hρ, htar, -, hcount, hon, hint⟩ := hP.exists_model he hx
  have hint' := hint hend
  obtain ⟨j, hj⟩ := exists_seg_reading hh (Ioo_subset_Icc_self ht) he hx
  have hnhds : Icc p q ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  rw [nhdsWithin_eq_nhds.2 hnhds] at hj ⊢
  -- no passage runs along the segment
  have hmj : m j = 0 := by
    by_contra h0
    have hev : ∀ᶠ r in 𝓝[>] t, r ∈ {r ∈ Icc p q | h r ∈ pieceSet g a} := by
      filter_upwards [hj.filter_mono nhdsWithin_le_nhds, Filter.Eventually.filter_mono
        nhdsWithin_le_nhds (eventually_lt_nhds (show t < t + ρ by linarith)),
        mem_nhdsWithin_of_mem_nhds hnhds, self_mem_nhdsWithin] with r hr hrρ hrI (hrt : t < r)
      refine ⟨hrI, hP.mem_pieceSet_iff.2 ?_⟩
      rw [← e.left_inv hr.1, hr.2, mul_comm, hcount j (r - t) (by linarith) (by linarith)]
      exact h0
    obtain ⟨s, hs, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
    exact (Ioo_infinite hs) (hfin.subset hsub)
  have hfour : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  set k : Fin 4 := j + 1 with hk
  have hall : ∀ i, m i ≠ 0 → axisCoord i = axisCoord k ∧ m i = multiplicity g a x := by
    intro i hi
    have h2 := (hint' j).1
    have h3 := (hint' j).2
    have h4 := (hint' (j + 1)).1
    rw [hmj, zero_add] at h3
    have hcases : i = j ∨ i = j + 1 ∨ i = j + 2 ∨ i = j + 1 + 2 :=
      (by decide : ∀ i j : Fin 4, i = j ∨ i = j + 1 ∨ i = j + 2 ∨ i = j + 1 + 2) i j
    rcases hcases with rfl | rfl | rfl | rfl
    · exact absurd hmj hi
    · exact ⟨rfl, h3⟩
    · exact absurd (h2 ▸ hmj) hi
    · refine ⟨?_, h4 ▸ h3⟩
      rcases hfour j with rfl | rfl | rfl | rfl <;> rfl
  have hmk : m k = multiplicity g a x ∧ m (k + 2) = multiplicity g a x := by
    have h3 := (hint' j).2
    rw [hmj, zero_add] at h3
    exact ⟨h3, (hint' k).1 ▸ h3⟩
  have hm0 : multiplicity g a x ≠ 0 := hP.mem_pieceSet_iff.1 htL
  have hball : ∀ᶠ y in 𝓝 x, y ∈ e.source ∧ e y ∈ Metric.ball (e x) ρ :=
    (e.open_source.eventually_mem hx).and
      ((e.continuousAt hx).eventually (Metric.ball_mem_nhds _ hρ))
  have hfwd : ∀ y ∈ e.source, e y ∈ Metric.ball (e x) ρ → y ≠ x → y ∈ pieceSet g a →
      axisCoord k (e y) = axisCoord k (e x) ∧ multiplicity g a y = multiplicity g a x := by
    intro y hy hyb hne hyL
    obtain ⟨i, r, hr, hey⟩ := hon y hy hyb hyL hne
    have hrρ : r < ρ := by
      rwa [Metric.mem_ball, dist_eq_norm, hey, add_sub_cancel_left, norm_mul_I_pow,
        abs_of_pos hr] at hyb
    have hc := hcount i r hr hrρ
    rw [← hey, e.left_inv hy] at hc
    obtain ⟨h1, h2⟩ := hall i (hc ▸ hP.mem_pieceSet_iff.1 hyL)
    refine ⟨?_, hc.trans h2⟩
    rw [← h1, ← sub_eq_zero, ← axisCoord_sub, hey, add_sub_cancel_left]
    fin_cases i <;> simp [axisCoord, pow_succ]
  have hbwd : ∀ y ∈ e.source, e y ∈ Metric.ball (e x) ρ →
      axisCoord k (e y) = axisCoord k (e x) → y ∈ pieceSet g a := by
    intro y hy hyb heq
    rcases eq_or_ne y x with rfl | hne
    · exact htL
    rw [Metric.mem_ball, dist_eq_norm] at hyb
    obtain ⟨i, r, hr, hik, hey⟩ : ∃ (i : Fin 4) (r : ℝ), 0 < r ∧ (i = k ∨ i = k + 2) ∧
        e y - e x = r * I ^ (i : ℕ) := by
      have h0 : e y - e x ≠ 0 := sub_ne_zero.2 fun h => hne (e.injOn hy hx h)
      have hA : axisCoord k (e y - e x) = 0 := by rw [axisCoord_sub, heq, sub_self]
      have hkc := hfour k
      generalize e y - e x = w at h0 hA
      rcases hkc with hk' | hk' | hk' | hk' <;> rw [hk'] at hA ⊢
      all_goals
        first
          | (rw [show axisCoord _ = Complex.im from rfl] at hA
             rcases lt_or_gt_of_ne (fun h => h0 (Complex.ext h hA) : w.re ≠ 0) with h | h
             · exact ⟨2, -w.re, neg_pos.2 h, by decide,
                 Complex.ext (by simp [pow_succ]) (by simp [pow_succ, hA])⟩
             · exact ⟨0, w.re, h, by decide, Complex.ext (by simp) (by simp [hA])⟩)
          | (rw [show axisCoord _ = Complex.re from rfl] at hA
             rcases lt_or_gt_of_ne (fun h => h0 (Complex.ext hA h) : w.im ≠ 0) with h | h
             · exact ⟨3, -w.im, neg_pos.2 h, by decide,
                 Complex.ext (by simp [pow_succ, hA]) (by simp [pow_succ])⟩
             · exact ⟨1, w.im, h, by decide, Complex.ext (by simp [hA]) (by simp)⟩)
    have hrρ : r < ρ := by rwa [hey, norm_mul_I_pow, abs_of_pos hr] at hyb
    refine hP.mem_pieceSet_iff.2 ?_
    rw [← e.left_inv hy, sub_eq_iff_eq_add'.1 hey, hcount i r hr hrρ]
    rcases hik with rfl | rfl
    exacts [hmk.1 ▸ hm0, hmk.2 ▸ hm0]
  refine ⟨e, axisCoord k, ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : ℤˣ, ∀ u : ℝ,
      axisCoord k (I ^ (j : ℕ) * (u : ℂ)) = ((c : ℤ) : ℝ) * u := by
    have hjc := hfour j
    rcases hjc with rfl | rfl | rfl | rfl
    · exact ⟨1, fun u => by simp [hk, axisCoord]⟩
    · exact ⟨1, fun u => by simp [hk, axisCoord]⟩
    · exact ⟨-1, fun u => by simp [hk, axisCoord, pow_succ]⟩
    · exact ⟨-1, fun u => by simp [hk, axisCoord, pow_succ]⟩
  refine ⟨c, ⟨he, hx, ?_, hball.mono fun y hy => ⟨fun hyL => ?_, hbwd y hy.1 hy.2⟩⟩, ?_, ?_⟩
  · rcases em (k = 0 ∨ k = 2) with h | h <;> simp [axisCoord, h]
  · rcases eq_or_ne y x with rfl | hne
    exacts [rfl, (hfwd y hy.1 hy.2 hne hyL).1]
  · exact eventually_nhdsWithin_iff.2 (hball.mono fun y hy hne hyL =>
      (hfwd y hy.1 hy.2 hne hyL).2)
  · filter_upwards [hj] with r hr
    rw [← axisCoord_sub, hr.2, add_sub_cancel_left, hc]

/-- **The crossing rule for a continued side.** Along a segment which meets the family in
finitely many points, none an end of a piece, and has its ends off the family, a sign which near
each parameter is a local side at the point up to a constant changes by `-1` to the number of
passages met. -/
theorem IsPieces.eq_mul_of_forall_side [T2Space X] (hP : D.IsPieces g a) {h : ℝ → X} {p q : ℝ}
    (hpq : p ≤ q) (hh : D.IsHSeg h (Icc p q) ∨ D.IsVSeg h (Icc p q)) {v : ℝ → ℤˣ}
    (hv : ∀ t ∈ Icc p q, ∃ (U : Set X) (s : X → ℤˣ) (τ : ℤˣ), h t ∈ U ∧ D.IsSideOn g a s U ∧
      ∀ᶠ r in 𝓝[Icc p q] t, h r ∉ pieceSet g a → v r = τ * s (h r))
    (hfin : {r ∈ Icc p q | h r ∈ pieceSet g a}.Finite)
    (hp : h p ∉ pieceSet g a) (hq : h q ∉ pieceSet g a)
    (hend : ∀ r ∈ Icc p q, h r ∈ pieceSet g a → ends g a (h r) = 0) :
    v q = (-1) ^ (∑ r ∈ hfin.toFinset, multiplicity g a (h r)) * v p := by
  rw [← Finset.prod_pow_eq_pow_sum]
  have hcont : ContinuousOn h (Icc p q) := continuousOn_of_seg hh
  have hin : ∀ {t}, t ∈ hfin.toFinset → t ∈ Ioo p q ∧ h t ∈ pieceSet g a := fun {t} ht => by
    obtain ⟨ht, htL⟩ := hfin.mem_toFinset.1 ht
    exact ⟨⟨lt_of_le_of_ne ht.1 fun e => hp (e ▸ htL), lt_of_le_of_ne ht.2 fun e => hq (e ▸ htL)⟩,
      htL⟩
  refine Parity.eq_prod_mul_of_steps hpq v hfin.toFinset
    (fun r => (-1) ^ multiplicity g a (h r)) (fun t ht => (hin ht).1) (fun t ht htZ => ?_)
    fun t ht => ?_
  · have htL : h t ∉ pieceSet g a := fun htL => htZ (hfin.mem_toFinset.2 ⟨ht, htL⟩)
    obtain ⟨U, s, τ, hU, hs, hτ⟩ := hv t ht
    filter_upwards [hτ, (hcont t ht).eventually ((hs.eventually_eq _ hU htL).and
      (hP.isClosed_pieceSet.isOpen_compl.eventually_mem htL))] with r hr ⟨hr1, hr2⟩
    rw [hr hr2, hr1, hτ.self_of_nhdsWithin ht htL]
  · obtain ⟨ht', htL⟩ := hin ht
    have ht := Ioo_subset_Icc_self ht'
    obtain ⟨U, s, τ, hU, hs, hτ⟩ := hv t ht
    obtain ⟨e, d, c, hl, hn, hd⟩ := hP.exists_crossing hh ht' hfin htL (hend t ht htL)
    obtain ⟨σ, hσ⟩ := hs.flipsIn _ hU e d _ hl hn
    have hev := (((hcont t ht).eventually hσ).and hτ).and (hd.and ((hcont t ht).eventually
      hl.eventually_iff))
    rcases Int.units_eq_one_or c with rfl | rfl
    · refine ⟨τ * σ, hev.mono fun r ⟨⟨h1, h0⟩, h2, h3⟩ hrt => ?_⟩
      simp only [Units.val_one, Int.cast_one, one_mul] at h2
      have hL : h r ∉ pieceSet g a := fun hL =>
        hrt (sub_eq_zero.1 (h2 ▸ sub_eq_zero.2 (h3.1 hL)))
      rw [h0 hL, h1 hL, ← mul_assoc]
      refine congrArg (τ * σ * ·) (if_congr ?_ rfl rfl)
      constructor <;> intro <;> linarith
    · refine ⟨τ * σ * (-1) ^ multiplicity g a (h t), hev.mono fun r ⟨⟨h1, h0⟩, h2, h3⟩ hrt => ?_⟩
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at h2
      have hL : h r ∉ pieceSet g a := fun hL =>
        hrt (by have := sub_eq_zero.2 (h3.1 hL); linarith)
      rw [h0 hL, h1 hL, ← mul_assoc]
      rcases lt_or_gt_of_ne hrt with hlt | hgt
      · rw [if_pos hlt, if_neg (by linarith), mul_one,
          mul_assoc (τ * σ) ((-1) ^ multiplicity g a (h t)), Int.units_mul_self, mul_one]
      · rw [if_neg hgt.not_gt, if_pos (by linarith), mul_one]

/-- **The crossing rule.** Along a segment which meets the family in finitely many points, none
an end of a piece, and has its ends off the family, a side function changes by `-1` to the number
of passages met. -/
theorem IsSideOn.apply_eq_mul [T2Space X] (hP : D.IsPieces g a) (hf : D.IsSideOn g a f U)
    {h : ℝ → X} {p q : ℝ} (hpq : p ≤ q) (hh : D.IsHSeg h (Icc p q) ∨ D.IsVSeg h (Icc p q))
    (hU : ∀ r ∈ Icc p q, h r ∈ U) (hfin : {r ∈ Icc p q | h r ∈ pieceSet g a}.Finite)
    (hp : h p ∉ pieceSet g a) (hq : h q ∉ pieceSet g a)
    (hend : ∀ r ∈ Icc p q, h r ∈ pieceSet g a → ends g a (h r) = 0) :
    f (h q) = (-1) ^ (∑ r ∈ hfin.toFinset, multiplicity g a (h r)) * f (h p) :=
  hP.eq_mul_of_forall_side (v := fun r => f (h r)) hpq hh
    (fun t ht => ⟨U, f, 1, hU t ht, hf, Eventually.of_forall fun _ _ => (one_mul _).symm⟩)
    hfin hp hq hend

end Surface.FlatCover
