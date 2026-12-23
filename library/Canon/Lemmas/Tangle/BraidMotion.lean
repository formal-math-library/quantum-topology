/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Tangle.BraidRelation
import Canon.Lemmas.Tangle.LevelMotion

/-!
# Motions of braids

The second and third Reidemeister moves are motions of braids whose strands lie in layers.

## Main results

* `TangleB.movesIn_stairs`: layered strands with the same ends and the same levels.
-/

open Set
open scoped ContDiff

namespace TangleB

/-- Strands through several storeys are vertical near their ends. -/
theorem stairs_hasVerticalEnds {k n : ℕ} {w : ℝ} {a : Fin k → ℝ} {l : Fin k → List (ℝ × ℝ)}
    (h : IsStairs n w a l) : (stairs h).HasVerticalEnds := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 h.pos
  have e : (n : ℝ) * (1 / (3 * n)) = 1 / 3 := by field_simp
  refine fun i => ⟨1 / (4 * n), by positivity, fun t ht => ?_⟩
  have hlt : 1 / (4 * (n : ℝ)) < 1 / (3 * n) := by gcongr; norm_num
  suffices H : deriv ((stairs h).arc i) t = (0, 0, (n : ℝ)) by
    rw [H]
    exact ⟨rfl, rfl⟩
  obtain ht | ht := ht
  · refine Curve.deriv_eq_of_eventually_vertical (x := a i) (y := 0) (z := 0) ?_
    filter_upwards [Iio_mem_nhds (ht.2.trans_lt hlt)] with s hs
    have := mul_lt_mul_of_pos_left hs hn
    rw [stairs_arc, Curve.stairArc_of_le _ _ (by linarith), zero_add]
  · refine Curve.deriv_eq_of_eventually_vertical (x := a i + ((l i).map Prod.fst).sum) (y := 0)
      (z := 0) ?_
    filter_upwards [Ioi_mem_nhds (show 1 - 1 / (3 * (n : ℝ)) < t by linarith [ht.1])] with s hs
    have := mul_lt_mul_of_pos_left hs hn
    rw [stairs_arc, Curve.stairArc_of_ge _ _ (by rw [h.length_eq]; linarith), zero_add]

/-- **Layered strands** move to layered strands with the same feet, heads and levels. -/
theorem movesIn_stairs {k n : ℕ} {w : ℝ} {a : Fin k → ℝ} {l l' : Fin k → List (ℝ × ℝ)}
    (h : IsStairs n w a l) (h' : IsStairs n w a l')
    (hsum : ∀ i, ((l i).map Prod.fst).sum = ((l' i).map Prod.fst).sum) {e : Fin k → ℝ}
    (he : ∀ i, |e i| ≤ 1) (hinj : Function.Injective e)
    (hlay : ∀ i j, i ≠ j → Curve.StairLayered (e i - e j) (a i) (l i) (a j) (l j))
    (hlay' : ∀ i j, i ≠ j → Curve.StairLayered (e i - e j) (a i) (l' i) (a j) (l' j)) :
    MovesIn (openBox w n) (stairs h).orientedCarrier (stairs h').orientedCarrier := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 h.pos
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 h.pos
  let L : Bool → Fin k → List (ℝ × ℝ) := fun b => if b then l' else l
  have hL : ∀ b, IsStairs n w a (L b) := Bool.forall_bool.2 ⟨h, h'⟩
  have hs : ∀ b i, ((L b i).map Prod.fst).sum = ((l i).map Prod.fst).sum :=
    Bool.forall_bool.2 ⟨fun _ => rfl, fun i => (hsum i).symm⟩
  let X : Bool → Fin k → ℝ → ℝ := fun b i t => (Curve.stairArc (a i) (L b i) (n * t)).1
  have hX : ∀ b i, ContDiff ℝ ∞ fun t : ℝ => Curve.stairArc (a i) (L b i) (n * t) := fun b i =>
    (Curve.stairArc_contDiff _ _).comp (contDiff_const.mul contDiff_id)
  have hlow : ∀ b i t, t ≤ 1 / (3 * (n : ℝ)) →
      Curve.stairArc (a i) (L b i) (n * t) = (a i, 0, n * t) := fun b i t ht =>
    Curve.stairArc_of_le _ _ (by
      have := mul_le_mul_of_nonneg_left ht hn.le
      rwa [show (n : ℝ) * (1 / (3 * n)) = 1 / 3 by field_simp] at this)
  have hhigh : ∀ b i t, 1 - 1 / (3 * (n : ℝ)) ≤ t → Curve.stairArc (a i) (L b i) (n * t) =
      (a i + ((l i).map Prod.fst).sum, 0, n * t) := fun b i t ht => by
    rw [← hs b i]
    refine Curve.stairArc_of_ge _ _ ?_
    have := mul_le_mul_of_nonneg_left ht hn.le
    rw [show (n : ℝ) * (1 - 1 / (3 * n)) = n - 1 / 3 by field_simp] at this
    rwa [(hL b).length_eq]
  have hfeet : ∀ i j, i ≠ j → a i ≠ a j := fun i j hij hxa =>
    h.ne i j hij 0 ⟨le_rfl, hn.le⟩ (by rw [Curve.stairArc_zero, Curve.stairArc_zero, hxa])
  have hheads : ∀ i j, i ≠ j →
      a i + ((l i).map Prod.fst).sum ≠ a j + ((l j).map Prod.fst).sum := fun i j hij hxa => by
    have h1 : 1 - 1 / (3 * (n : ℝ)) ≤ 1 := by
      have : 0 < 1 / (3 * (n : ℝ)) := by positivity
      linarith
    have h2 := hhigh false i 1 h1
    have h3 := hhigh false j 1 h1
    rw [mul_one] at h2 h3
    exact h.ne i j hij n ⟨hn.le, le_rfl⟩ (by
      rw [show l = L false from rfl, h2, h3, hxa])
  have hδ : (0 : ℝ) < 1 / (3 * n) := by positivity
  have hδ' : 1 / (3 * (n : ℝ)) < 1 / 2 := by
    rw [div_lt_div_iff_of_pos_left one_pos (by positivity) two_pos]
    linarith
  have hX0 : ∀ b i, ∀ t ≤ 1 / (3 * (n : ℝ)), X b i t = a i := fun b i t ht =>
    congrArg Prod.fst (hlow b i t ht)
  have hX1 : ∀ b i t, 1 - 1 / (3 * (n : ℝ)) ≤ t → X b i t = a i + ((l i).map Prod.fst).sum :=
    fun b i t ht => congrArg Prod.fst (hhigh b i t ht)
  obtain ⟨S, hS, hm⟩ := exists_movesIn_of_levels (w := w) (h := n) (δ := 1 / (3 * n)) h.width_pos hn
    hδ hδ' (p := fun s i t => ((1 - s) * X false i t + s * X true i t, n * t))
    (fun i => (((contDiff_const.sub contDiff_fst).mul ((hX false i).fst.comp contDiff_snd)).add
      (contDiff_fst.mul ((hX true i).fst.comp contDiff_snd))).prodMk
        (contDiff_const.mul contDiff_snd))
    (fun s _ i t _ h0 => by
      have h1 : DifferentiableAt ℝ
          (fun t : ℝ => ((1 - s) * X false i t + s * X true i t, n * t)) t :=
        ((((contDiff_const.mul (hX false i).fst).add (contDiff_const.mul (hX true i).fst)).prodMk
          (contDiff_const.mul contDiff_id)).differentiable (by simp)) t
      have h2 : HasDerivAt (fun t : ℝ => n * t) (deriv
          (fun t : ℝ => ((1 - s) * X false i t + s * X true i t, n * t)) t).2 t := h1.hasDerivAt.snd
      rw [h0] at h2
      have h3 : HasDerivAt (fun t : ℝ => n * t) n t := by
        simpa using (hasDerivAt_id t).const_mul (n : ℝ)
      exact hn.ne (h2.unique h3))
    (fun s _ i t _ t' _ h0 => mul_left_cancel₀ hn.ne' (congrArg Prod.snd h0))
    (fun s hs i t ht => ⟨convex_Ioo 0 w (((hL false).stairIn i).fst_mem _)
      (((hL true).stairIn i).fst_mem _) (sub_nonneg.2 hs.2) hs.1 (by ring),
        mul_pos hn ht.1, mul_lt_of_lt_one_right hn ht.2⟩)
    (x := fun b i => if b then a i + ((l i).map Prod.fst).sum else a i)
    (z := fun b _ => if b then n else 0) (by simp [or_comm])
    (fun s _ i t ht => by simp [hX0 _ i t ht.2]; ring)
    (fun s _ i t ht => by simp [hX1 _ i t ht.1]; ring) (by simp) (by simp)
    (y := fun b i t => (Curve.stairArc (a i) (L b i) (n * t)).2.1) (fun b i => (hX b i).snd.fst)
    (fun b i t => (Curve.abs_stairArc_snd_le (a i) ((hL b).abs_le i) _).trans_lt (by norm_num))
    (fun b i t _ ht => by
      rcases le_or_gt t (1 / (3 * n)) with h1 | h1
      · rw [hlow b i t h1]
      · rw [hhigh b i t (not_lt.1 fun h2 => ht ⟨h1, h2⟩)])
    (e := fun i => e i / 2) (fun i => by rw [abs_div, abs_two]; linarith [he i])
    (fun s _ i j hij t _ t' _ h0 => by
      obtain rfl : t = t' := mul_left_cancel₀ hn.ne' (congrArg Prod.snd h0)
      have h1 := congrArg Prod.fst h0
      refine ⟨fun h2 => hij (hinj (by linarith)), not_lt.1 fun h2 => hfeet i j hij ?_,
        not_lt.1 fun h2 => hheads i j hij ?_⟩
      · simp only [hX0 _ _ t h2.le] at h1
        linarith
      · simp only [hX1 _ _ t h2.le] at h1
        linarith)
    (fun b i j hij t _ t' _ h0 => by
      obtain rfl : t = t' := mul_left_cancel₀ hn.ne' (congrArg Prod.snd h0)
      have h1 : X b i t = X b j t := by
        have := congrArg Prod.fst h0
        cases b <;> simpa using this
      have h2 : Curve.StairLayered (e i - e j) (a i) (L b i) (a j) (L b j) := by
        cases b
        · exact hlay i j hij
        · exact hlay' i j hij
      linarith [h2.depth _ h1])
  have key : ∀ b, (S b).orientedCarrier = (stairs (hL b)).orientedCarrier := fun b => by
    rw [orientedCarrier_eq_iUnion_arc, orientedCarrier_eq_iUnion_arc]
    refine iUnion_congr fun i => congrArg (curveRays · _) (funext fun t => ?_)
    rw [(hS b).2.2.2, stairs_arc]
    refine Prod.ext ?_ (Prod.ext rfl (Curve.stairArc_height _ _ _).symm)
    cases b <;> simp [X]
  exact key false ▸ key true ▸ hm

end TangleB
