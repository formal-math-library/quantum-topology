/-
Hinges in non-negatively curved spaces, and what they say about ends.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LocalModels.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences

/-!
# Hinges in non-negatively curved spaces

* `LocalModels.IsNonnegCurved.le_sq_dist_hinge`: the monotonicity of comparison angles, as a lower
  bound for the distance of two points on two segments with a common end.
* `LocalModels.IsNonnegCurved.exists_straight_pair`: far out along any sequence tending to infinity
  there are hinges, one end at the base point, whose comparison angle is nearly `π`.  After any
  rescaling this is where a line appears (`LocalModels.IsNonnegCurved.le_sq_dist_of_straight`).
* `LocalModels.IsNonnegCurved.dist_le_diam_of_separated` and
  `LocalModels.IsNonnegCurved.le_diam_of_separated`: a bounded set met by all segments from a
  connected set `T` to points tending to infinity is at least as wide as `T` is under an involution.
  So necks which separate a fixed neck from infinity are not much smaller than it.
-/

open Filter Metric Set
open scoped Topology

namespace LocalModels

variable {X : Type*} [MetricSpace X] {x a b : X} {γ η : ℝ → X} {t u : ℝ}

/-- **Monotonicity of comparison angles.** Two points on segments issuing from `x` are at least
as far apart as in the Euclidean triangle with the same sides. -/
theorem IsNonnegCurved.le_sq_dist_hinge (hX : IsNonnegCurved X) (hγ : IsSeg γ x a)
    (hη : IsSeg η x b) (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    (t * dist x a - u * dist x b) ^ 2 + t * u * (dist a b ^ 2 - (dist x a - dist x b) ^ 2) ≤
      dist (γ t) (η u) ^ 2 := by
  have h1 := hX.comparison hη a u hu
  have h2 := hX.comparison hγ (η u) t ht
  rw [dist_comm (η u) x, hη.dist_left hu, dist_comm (η u) a, dist_comm (η u) (γ t)] at h2
  rw [dist_comm a x] at h1
  linear_combination h2 + mul_le_mul_of_nonneg_left h1 ht.1

/-- Contracting towards a point by the factor `t` contracts distances by no more than `t`. -/
theorem IsNonnegCurved.mul_dist_le (hX : IsNonnegCurved X) (hγ : IsSeg γ x a) (hη : IsSeg η x b)
    (ht : t ∈ Icc (0 : ℝ) 1) : t * dist a b ≤ dist (γ t) (η t) :=
  le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg (by
    linear_combination hX.le_sq_dist_hinge hγ hη ht ht)

/-- Along a hinge whose comparison angle is nearly `π` the two segments form nearly a segment. -/
theorem IsNonnegCurved.le_sq_dist_of_straight (hX : IsNonnegCurved X) (hγ : IsSeg γ x a)
    (hη : IsSeg η x b) (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : dist x a ^ 2 + dist x b ^ 2 - dist a b ^ 2 ≤ (-2 + δ) * (dist x a * dist x b)) :
    (1 - δ / 4) * (t * dist x a + u * dist x b) ^ 2 ≤ dist (γ t) (η u) ^ 2 := by
  have h1 := mul_le_mul_of_nonneg_left h (mul_nonneg ht.1 hu.1)
  have h2 := mul_nonneg hδ (sq_nonneg (t * dist x a - u * dist x b))
  linear_combination hX.le_sq_dist_hinge hγ hη ht hu + h1 + h2 / 4

/-- Out along a sequence tending to infinity there are hinges with one end at the base point and
comparison angle as close to `π` as desired. -/
theorem IsNonnegCurved.exists_straight_pair [ProperSpace X] (hX : IsNonnegCurved X) (o : X)
    {y : ℕ → X} (hy : Tendsto (fun n => dist o (y n)) atTop atTop) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∃ k l, N ≤ k ∧ k < l ∧ 2 * dist o (y k) ≤ dist o (y l) ∧
      dist (y k) o ^ 2 + dist (y k) (y l) ^ 2 - dist o (y l) ^ 2 ≤
        (-2 + δ) * (dist (y k) o * dist (y k) (y l)) := by
  choose γ hγ using fun n => hX.exists_seg o (y n)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hy.eventually_ge_atTop 1)
  -- the points at distance `1` from `o`
  set p : ℕ → X := fun n => γ n (1 / dist o (y n))
  have hmem : ∀ n ≥ n₀, 1 / dist o (y n) ∈ Icc (0 : ℝ) 1 := fun n hn =>
    ⟨one_div_nonneg.2 dist_nonneg, by
      rw [div_le_one (lt_of_lt_of_le one_pos (hn₀ n hn))]; exact hn₀ n hn⟩
  have hp : ∀ n, p (n + n₀) ∈ closedBall o 1 := fun n => by
    have h1 : 0 < dist o (y (n + n₀)) := lt_of_lt_of_le one_pos (hn₀ _ (Nat.le_add_left _ _))
    rw [mem_closedBall, dist_comm, (hγ _).dist_left (hmem _ (Nat.le_add_left _ _))]
    rw [one_div, inv_mul_cancel₀ h1.ne']
  obtain ⟨q, -, φ, hφ, hlim⟩ := (isCompact_closedBall o 1).tendsto_subseq hp
  set e := min δ 1
  have he : 0 < e := lt_min hδ one_pos
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1
    (hlim.eventually (ball_mem_nhds q (show 0 < e / 8 by linarith)))
  set i := max i₀ N
  have hsub : Tendsto (fun j => dist o (y (φ j + n₀))) atTop atTop :=
    hy.comp ((tendsto_add_atTop_nat n₀).comp hφ.tendsto_atTop)
  obtain ⟨j, hj, hij⟩ := ((hsub.eventually_ge_atTop (2 * dist o (y (φ i + n₀)))).and
    (eventually_gt_atTop i)).exists
  have hlt : φ i < φ j := hφ hij
  refine ⟨φ i + n₀, φ j + n₀, le_trans (le_max_right i₀ N) (le_trans (hφ.id_le i)
    (Nat.le_add_right _ _)), Nat.add_lt_add_right hlt _, hj, ?_⟩
  have hA : 1 ≤ dist o (y (φ i + n₀)) := hn₀ _ (Nat.le_add_left _ _)
  have hd : dist (p (φ i + n₀)) (p (φ j + n₀)) ≤ e / 4 := by
    have h1 := hi₀ i (le_max_left _ _)
    have h2 := hi₀ j ((le_max_left _ _).trans hij.le)
    simp only [Function.comp_apply] at h1 h2
    linarith [dist_triangle_right (p (φ i + n₀)) (p (φ j + n₀)) q]
  have hh := hX.le_sq_dist_hinge (hγ (φ i + n₀)) (hγ (φ j + n₀))
    (hmem (φ i + n₀) (Nat.le_add_left _ _)) (hmem (φ j + n₀) (Nat.le_add_left _ _))
  replace hh := hh.trans (pow_le_pow_left₀ dist_nonneg hd 2)
  rw [dist_comm (y (φ i + n₀)) o]
  generalize dist o (y (φ i + n₀)) = A at hA hj hh ⊢
  generalize dist o (y (φ j + n₀)) = L at hj hh ⊢
  have hC : 0 ≤ dist (y (φ i + n₀)) (y (φ j + n₀)) := dist_nonneg
  generalize dist (y (φ i + n₀)) (y (φ j + n₀)) = C at hh hC ⊢
  have hL : 0 < L := by linarith
  have he1 : e ≤ 1 := min_le_right _ _
  -- the distance of the two points exceeds the difference of their distances from `o` little
  have h1 : C ^ 2 - (L - A) ^ 2 ≤ e / 16 * (A * L) := by
    have h : 1 / A * (1 / L) * (C ^ 2 - (A - L) ^ 2) ≤ e / 16 := by
      rw [one_div_mul_cancel (by linarith : A ≠ 0), one_div_mul_cancel hL.ne'] at hh
      nlinarith
    rw [show 1 / A * (1 / L) * (C ^ 2 - (A - L) ^ 2) = (C ^ 2 - (L - A) ^ 2) / (A * L) by ring,
      div_le_iff₀ (mul_pos (by linarith) hL)] at h
    exact h
  have h2 : A * L ≤ 2 * A * (L - A) := by nlinarith
  have h3 : C ≤ (L - A) * (1 + e / 16) := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by linarith) (by linarith)) ?_
    nlinarith [sq_nonneg (e * (L - A)), mul_le_mul_of_nonneg_left h2 he.le]
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (show 0 ≤ 2 - e by linarith)
    (show 0 ≤ A by linarith))
  have h5 := mul_le_mul_of_nonneg_left h2 he.le
  have h6 : A * C * e ≤ A * C * δ :=
    mul_le_mul_of_nonneg_left (min_le_left δ 1) (mul_nonneg (show 0 ≤ A by linarith) hC)
  have hAL : 0 ≤ A * (L - A) := mul_nonneg (by linarith) (by linarith)
  have h7 := mul_nonneg he.le hAL
  have h8 := mul_nonneg he.le h7
  linarith

/-- If all segments from `a n` and from `b n` to equidistant points tending to infinity meet a
bounded set `S`, then `S` is at least as wide as the pairs. -/
theorem IsNonnegCurved.dist_le_diam_of_separated (hX : IsNonnegCurved X) {S : Set X}
    (hS : Bornology.IsBounded S) {o : X} {z a b : ℕ → X} {R s : ℝ}
    (hz : Tendsto (fun n => dist o (z n)) atTop atTop) (ha : ∀ n, dist o (a n) ≤ R)
    (heq : ∀ n, dist (z n) (a n) = dist (z n) (b n))
    (hsa : ∀ n γ, IsSeg γ (z n) (a n) → ∃ t ∈ Icc (0 : ℝ) 1, γ t ∈ S)
    (hsb : ∀ n γ, IsSeg γ (z n) (b n) → ∃ t ∈ Icc (0 : ℝ) 1, γ t ∈ S)
    (hs : ∀ n, s ≤ dist (a n) (b n)) : s ≤ diam S := by
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hr⟩ := (isBounded_iff_subset_closedBall o).1 hS
  obtain ⟨n, hn₁, hn⟩ := ((hz.eventually_gt_atTop r).and
    (hz.eventually_gt_atTop ((r * s + R * diam S) / (s - diam S)))).exists
  rw [div_lt_iff₀ (sub_pos.2 hlt)] at hn
  obtain ⟨γ, hγ⟩ := hX.exists_seg (z n) (a n)
  obtain ⟨η, hη⟩ := hX.exists_seg (z n) (b n)
  obtain ⟨t, ht, hts⟩ := hsa n γ hγ
  obtain ⟨u, hu, hus⟩ := hsb n η hη
  have hd : dist (γ t) (η u) ≤ diam S := dist_le_diam_of_mem hS hts hus
  have h := hX.le_sq_dist_hinge hγ hη ht hu
  rw [← heq n, sub_self] at h
  -- both parameters are nearly `1`
  have key : ∀ (ζ : ℝ → X) (c : X) (v : ℝ), IsSeg ζ (z n) c → v ∈ Icc (0 : ℝ) 1 → ζ v ∈ S →
      dist (z n) c = dist (z n) (a n) →
      dist o (z n) - r ≤ v * (dist o (z n) + R) := by
    intro ζ c v hζ hv hvs hc
    have h1 := mem_closedBall.1 (hr hvs)
    have h2 := dist_triangle o (ζ v) (z n)
    rw [dist_comm (ζ v) (z n), hζ.dist_left hv, dist_comm o (ζ v), hc] at h2
    have h3 : dist (z n) (a n) ≤ dist o (z n) + R := by
      have := dist_triangle (z n) o (a n)
      rw [dist_comm (z n) o] at this
      linarith [ha n]
    linarith [mul_le_mul_of_nonneg_left h3 hv.1]
  have hT := key γ (a n) t hγ ht hts rfl
  have hU := key η (b n) u hη hu hus (heq n).symm
  set D := dist o (z n)
  set C := dist (a n) (b n)
  have hC : s ≤ C := hs n
  have h4 : t * u * C ^ 2 ≤ diam S ^ 2 := by
    nlinarith [sq_nonneg (t * dist (z n) (a n) - u * dist (z n) (a n)),
      pow_le_pow_left₀ dist_nonneg hd 2]
  have hs0 : 0 ≤ s := diam_nonneg.trans hlt.le
  have hDR : 0 ≤ D + R := by
    have := dist_nonneg (x := o) (y := a n)
    linarith [ha n, dist_nonneg (x := o) (y := z n)]
  have h5 : ((D - r) * s) ^ 2 ≤ (diam S * (D + R)) ^ 2 := by
    have h6 : (D - r) * (D - r) ≤ t * (D + R) * (u * (D + R)) :=
      mul_le_mul hT hU (by linarith) (mul_nonneg ht.1 hDR)
    have h7 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hC 2)
      (mul_nonneg ht.1 hu.1)
    have h8 := mul_le_mul_of_nonneg_right h6 (sq_nonneg s)
    have h9 := mul_le_mul_of_nonneg_right (h7.trans h4) (sq_nonneg (D + R))
    linarith
  have := le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg diam_nonneg hDR) h5
  linarith

/-- **No small necks.** Let `T` be connected and bounded with a continuous involution moving each
point by at least `s`, and let `S` be bounded and meet every segment from `T` to a sequence of
points tending to infinity.  Then `S` has diameter at least `s`. -/
theorem IsNonnegCurved.le_diam_of_separated (hX : IsNonnegCurved X) {S T : Set X}
    (hS : Bornology.IsBounded S) (hT : IsConnected T) (hTb : Bornology.IsBounded T) {ι : X → X}
    (hι : ContinuousOn ι T) (hmaps : MapsTo ι T T) (hinv : ∀ p ∈ T, ι (ι p) = p) {o : X} {s : ℝ}
    (hs : ∀ p ∈ T, s ≤ dist p (ι p)) {z : ℕ → X}
    (hz : Tendsto (fun n => dist o (z n)) atTop atTop)
    (hsep : ∀ n, ∀ p ∈ T, ∀ γ, IsSeg γ (z n) p → ∃ t ∈ Icc (0 : ℝ) 1, γ t ∈ S) :
    s ≤ diam S := by
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall o).1 hTb
  have heq : ∀ n, ∃ p ∈ T, dist (z n) p = dist (z n) (ι p) := fun n => by
    obtain ⟨p, hp⟩ := hT.nonempty
    have hc : ContinuousOn (fun q => dist (z n) q) T := continuous_dist.comp_continuousOn (continuousOn_const.prodMk continuousOn_id)
    have hc' : ContinuousOn (fun q => dist (z n) (ι q)) T := continuous_dist.comp_continuousOn (continuousOn_const.prodMk hι)
    rcases le_total (dist (z n) p) (dist (z n) (ι p)) with h | h
    · exact hT.isPreconnected.intermediate_value₂ hp (hmaps hp) hc hc' h (by rwa [hinv p hp])
    · exact hT.isPreconnected.intermediate_value₂ (hmaps hp) hp hc hc' (by rwa [hinv p hp]) h
  choose a haT haeq using heq
  exact hX.dist_le_diam_of_separated hS hz
    (fun n => (dist_comm _ _).trans_le (mem_closedBall.1 (hR (haT n)))) haeq
    (fun n => hsep n _ (haT n)) (fun n => hsep n _ (hmaps (haT n))) fun n => hs _ (haT n)

end LocalModels
