/-
Polygons near a set.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.AxisPeriod

/-!
# Polygons near a set

A segment near a set is covered by the neighbourhoods, of radius linear in the number of sides, of
the sides of a polygon with the same ends.  If each side lies on a line whose part near the set is
short, the segment is short.

## Main results

* `LowDimensionalTopology.Lerf.exists_side_product_le`: some side has a small product with a point.
* `LowDimensionalTopology.Lerf.dist_le_of_sides`: the segment is short.
-/

open Set Metric.FourPoint

namespace LowDimensionalTopology.Lerf

variable {Y : Type*} [PseudoMetricSpace Y] {δ : ℝ}

/-- Along a polygon some side has a small product with a point. -/
theorem exists_side_product_le
    (hδ : ∀ x y z w : Y, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ) (hδ0 : 0 ≤ δ) (z : Y) (v : ℕ → Y)
    (n : ℕ) : ∃ i ≤ n, product z (v i) (v (i + 1)) ≤ product z (v 0) (v (n + 1)) + n * δ / 2 := by
  induction n with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ n ih =>
    obtain ⟨i, hi, hle⟩ := ih
    push_cast
    rcases min_le_iff.1 (min_product_le hδ z (v 0) (v (n + 1)) (v (n + 1 + 1))) with h | h
    · exact ⟨i, by omega, by linarith⟩
    · exact ⟨n + 1, le_rfl, by linarith [mul_nonneg n.cast_nonneg hδ0]⟩

/-- A segment whose polygon has sides with short parts near `Z` is short, if the segment is near
`Z`. -/
theorem dist_le_of_sides
    (hδ : ∀ x y z w : Y, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ) (hδ0 : 0 ≤ δ) {Z : Set Y} {R₀ E Δ : ℝ}
    (hΔ : 0 ≤ Δ) {a b : Y} {f : ℝ → Y} (hf0 : f 0 = a) (hf1 : f (dist a b) = b)
    (hf : ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (f s) (f t) = |s - t|)
    (hZ : ∀ t ∈ Icc 0 (dist a b), ∃ c ∈ Z, dist (f t) c ≤ R₀) {n : ℕ} {v : ℕ → Y}
    (ha : dist a (v 0) ≤ E) (hb : dist b (v (n + 1)) ≤ E)
    (hside : ∀ i ≤ n, ∃ (γ : ℝ → Y) (t t' : ℝ), (∀ s s', dist (γ s) (γ s') = |s - s'|) ∧
      dist (v i) (γ t) ≤ E ∧ dist (v (i + 1)) (γ t') ≤ E ∧ ∀ u ∈ uIcc t t', ∀ u' ∈ uIcc t t',
        (∃ c ∈ Z, dist (γ u) c ≤ R₀ + 2 * δ) → (∃ c ∈ Z, dist (γ u') c ≤ R₀ + 2 * δ) →
          |u - u'| ≤ Δ) :
    dist a b ≤ (n + 1) * (Δ + (24 * E + 14 * δ + 6) * (n + 1)) := by
  classical
  have hE : 0 ≤ E := dist_nonneg.trans ha
  set H := 4 * E + n * δ / 2 + δ with hH
  have hH0 : 0 ≤ H := by positivity
  set L := dist a b with hL
  have hmem : ∀ j ∈ Finset.range (⌊L⌋₊ + 1), (j : ℝ) ∈ Icc 0 L := fun j hj =>
    ⟨j.cast_nonneg, (Nat.le_floor_iff dist_nonneg).1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))⟩
  have : Nonempty Y := ⟨a⟩
  choose! γ t t' hγ ht ht' hsmall using hside
  have hassign : ∀ j ∈ Finset.range (⌊L⌋₊ + 1), ∃ i ≤ n, ∃ u ∈ uIcc (t i) (t' i),
      dist (f j) (γ i u) ≤ H := by
    intro j hj
    obtain ⟨h0, h1⟩ := hmem j hj
    obtain ⟨i, hi, hle⟩ := exists_side_product_le hδ hδ0 (f j) v n
    have h2 := product_le_add_of_dist_le (p := f j) ha hb
    have h3 : product (f j) a b = 0 := by
      have e1 := hf _ (hmem j hj) 0 ⟨le_rfl, dist_nonneg⟩
      have e2 := hf _ (hmem j hj) L ⟨dist_nonneg, le_rfl⟩
      rw [hf0, sub_zero, abs_of_nonneg h0] at e1
      rw [hf1, abs_sub_comm, abs_of_nonneg (by linarith)] at e2
      simp only [product, e1, e2, hL]
      ring
    have h4 := product_le_add_of_dist_le (p := f j) (ht i hi) (ht' i hi)
    refine ⟨i, hi, ?_⟩
    obtain ⟨σ, hσ, hσt⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ t' i = t i + σ * |t' i - t i| := by
      rcases le_total (t i) (t' i) with h | h
      · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg (by linarith)]; ring⟩
      · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos (by linarith)]; ring⟩
    have hσ1 : ∀ x : ℝ, |σ * x| = |x| := fun x => by rcases hσ with rfl | rfl <;> simp
    have hd : dist (γ i (t i)) (γ i (t' i)) = |t' i - t i| := by rw [hγ i hi, abs_sub_comm]
    obtain ⟨r, hr, hrd⟩ := exists_dist_le_product hδ (f j) (γ i (t i)) (γ i (t' i))
      (f := fun r => γ i (t i + σ * r)) (by simp) (by simp only [hd, ← hσt])
      (fun x _ y _ => by
        rw [hγ i hi, show t i + σ * x - (t i + σ * y) = σ * (x - y) by ring, hσ1])
    rw [hd] at hr
    refine ⟨t i + σ * r, ?_, hrd.trans (by linarith)⟩
    rw [mem_uIcc]
    rcases hσ with rfl | rfl
    · exact Or.inl ⟨by linarith [hr.1], by linarith [hr.2]⟩
    · exact Or.inr ⟨by linarith [hr.2], by linarith [hr.1]⟩
  choose! side hsn pt hpt hdist using hassign
  set Δ' := Δ + 6 * H + 4 * δ + 4 with hΔ'
  have hdiam : ∀ j ∈ Finset.range (⌊L⌋₊ + 1), ∀ j' ∈ Finset.range (⌊L⌋₊ + 1),
      side j = side j' → j ≤ j' → (j' : ℝ) - j ≤ Δ' := by
    intro j hj j' hj' hss hjj
    have hi := hsn j hj
    set g := γ (side j) with hg
    set u := pt j with hu
    set u' := pt j' with hu'
    have h1 : dist (f j) (g u) ≤ H := hdist j hj
    have h2 : dist (f j') (g u') ≤ H := by rw [hg, hss]; exact hdist j' hj'
    have hum : u ∈ uIcc (t (side j)) (t' (side j)) := hpt j hj
    have hum' : u' ∈ uIcc (t (side j)) (t' (side j)) := by rw [hss]; exact hpt j' hj'
    have hjj' : (j : ℝ) ≤ j' := Nat.cast_le.2 hjj
    -- the middle of the part between the two points is near `Z`
    have hnear : ∀ s, H + δ + 1 ≤ |s - u| → H + δ + 1 ≤ |s - u'| → s ∈ uIcc u u' →
        ∃ c ∈ Z, dist (g s) c ≤ R₀ + 2 * δ := by
      intro s hs hs' hsm
      have hp : product (g s) (g u) (g u') = 0 := by
        simp only [product, hg, hγ (side j) hi]
        rcases mem_uIcc.1 hsm with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ s - u),
            abs_of_nonpos (by linarith : s - u' ≤ 0), abs_of_nonpos (by linarith : u - u' ≤ 0)]
          ring
        · rw [abs_of_nonpos (by linarith : s - u ≤ 0),
            abs_of_nonneg (by linarith : (0 : ℝ) ≤ s - u'),
            abs_of_nonneg (by linarith : 0 ≤ u - u')]
          ring
      have hp' := product_le_of_far_dist_le hδ hδ0 (R := 0) (d := H) hp.le
        ((dist_comm _ _).trans_le h1) ((dist_comm _ _).trans_le h2)
        (by rw [hg, hγ (side j) hi]; linarith) (by rw [hg, hγ (side j) hi]; linarith)
      have hp'' : product (g s) a b ≤ δ := by
        have e0 := hmem j hj
        have e0' := hmem j' hj'
        have e1 := hf 0 ⟨le_rfl, dist_nonneg⟩ _ e0
        have e2 := hf _ e0' L ⟨dist_nonneg, le_rfl⟩
        have e3 := hf _ e0 _ e0'
        rw [hf0, abs_sub_comm, sub_zero, abs_of_nonneg e0.1] at e1
        rw [hf1, abs_sub_comm, abs_of_nonneg (by linarith [e0'.2])] at e2
        rw [abs_sub_comm, abs_of_nonneg (by linarith)] at e3
        simp only [product, e3] at hp'
        simp only [product, ← hL]
        linarith [dist_triangle (g s) (f j) a, dist_triangle (g s) (f j') b, dist_comm (f j) a]
      obtain ⟨r, hr, hrd⟩ := exists_dist_le_product hδ (g s) a b hf0 hf1 hf
      obtain ⟨c, hc, hcd⟩ := hZ r hr
      exact ⟨c, hc, by linarith [dist_triangle (g s) (f r) c]⟩
    have huu : |u - u'| ≤ Δ + 2 * (H + δ + 1) := by
      by_contra hlong
      set m := H + δ + 1 with hm
      have hm0 : 0 ≤ m := by positivity
      obtain ⟨s, s', hs, hs', hsu, hsu', hsu2, hsu2', hlen⟩ : ∃ s s', s ∈ uIcc u u' ∧
          s' ∈ uIcc u u' ∧ m ≤ |s - u| ∧ m ≤ |s - u'| ∧ m ≤ |s' - u| ∧ m ≤ |s' - u'| ∧
          Δ < |s - s'| := by
        rcases le_total u u' with h | h
        · rw [abs_of_nonpos (by linarith : u - u' ≤ 0)] at hlong
          refine ⟨u + m, u' - m, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            first
              | (rw [mem_uIcc]; left; constructor <;> linarith)
              | (rw [le_abs]; left; linarith)
              | (rw [le_abs]; right; linarith)
              | (rw [lt_abs]; right; linarith)
        · rw [abs_of_nonneg (by linarith : 0 ≤ u - u')] at hlong
          refine ⟨u - m, u' + m, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            first
              | (rw [mem_uIcc]; right; constructor <;> linarith)
              | (rw [le_abs]; left; linarith)
              | (rw [le_abs]; right; linarith)
              | (rw [lt_abs]; left; linarith)
      exact hlen.not_ge (hsmall _ hi s (uIcc_subset_uIcc hum hum' hs) s'
        (uIcc_subset_uIcc hum hum' hs') (hnear s hsu hsu' hs) (hnear s' hsu2 hsu2' hs'))
    have h3 := hf _ (hmem j hj) _ (hmem j' hj')
    rw [abs_sub_comm, abs_of_nonneg (by linarith)] at h3
    have h4 := dist_triangle4 (f j) (g u) (g u') (f j')
    rw [h3, hg, hγ (side j) hi, ← hg] at h4
    linarith [dist_comm (g u') (f j')]
  -- count the integer points side by side
  have hfib : ∀ i ∈ Finset.range (n + 1),
      ({j ∈ Finset.range (⌊L⌋₊ + 1) | side j = i}).card ≤ ⌊Δ'⌋₊ + 1 := by
    intro i _
    set P := {j ∈ Finset.range (⌊L⌋₊ + 1) | side j = i} with hP
    rcases P.eq_empty_or_nonempty with h | h
    · simp [h]
    · refine (Finset.card_le_card (t := Finset.Icc (P.min' h) (P.min' h + ⌊Δ'⌋₊))
        fun j hj => ?_).trans
        (by simp; omega)
      have hle := P.min'_le j hj
      have h0 := Finset.mem_filter.1 (P.min'_mem h)
      have h1 := Finset.mem_filter.1 hj
      have h2 := hdiam _ h0.1 _ h1.1 (h0.2.trans h1.2.symm) hle
      rw [← Nat.cast_sub hle] at h2
      have h3 := Nat.le_floor h2
      simp only [Finset.mem_Icc]
      omega
  have hcard := Finset.card_le_mul_card_image_of_maps_to (f := side)
    (s := Finset.range (⌊L⌋₊ + 1)) (t := Finset.range (n + 1))
    (fun j hj => Finset.mem_range.2 (Nat.lt_succ_iff.2 (hsn j hj))) (⌊Δ'⌋₊ + 1) hfib
  rw [Finset.card_range, Finset.card_range] at hcard
  have hcast : ((⌊L⌋₊ : ℝ) + 1) ≤ ((⌊Δ'⌋₊ : ℝ) + 1) * (n + 1) := by exact_mod_cast hcard
  have hfl := Nat.floor_le (show 0 ≤ Δ' by positivity)
  have hn1 : (1 : ℝ) ≤ n + 1 := by simp
  calc L ≤ (⌊L⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one L).le
    _ ≤ (Δ' + 1) * (n + 1) := hcast.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    _ ≤ (Δ + (24 * E + 14 * δ + 6) * (n + 1)) * (n + 1) :=
        mul_le_mul_of_nonneg_right (by
          have := mul_nonneg (show (0 : ℝ) ≤ 24 * E + 11 * δ + 6 by positivity) n.cast_nonneg
          simp only [hΔ', hH]
          linarith) (by linarith)
    _ = (n + 1) * (Δ + (24 * E + 14 * δ + 6) * (n + 1)) := mul_comm _ _

end LowDimensionalTopology.Lerf
