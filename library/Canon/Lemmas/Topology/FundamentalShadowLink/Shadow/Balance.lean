/-
The projection of a truncated tetrahedron to the polyhedron in its middle.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.Thickening

/-!
# Balancing the two least coordinates

A truncated tetrahedron is projected to the polyhedron of the points whose least coordinate is
attained twice.  Where the `j`th coordinate is the least one, the point moves on a line through the
point whose other coordinates are `2 / 3`; so the truncation triangles are kept.

## Main definitions

* `FundamentalShadowLink.balance`: the projection.

## Main results

* `FundamentalShadowLink.balance_eq_of_ray`: the points of a line have the same projection.
-/

noncomputable section

open Set Topology
open Checks.ShadowLinkBlocks

namespace FundamentalShadowLink

/-- The second least coordinate. -/
def second (p : Fin 4 → ℝ) : ℝ :=
  (Finset.univ.offDiag : Finset (Fin 4 × Fin 4)).inf' ⟨(0, 1), by simp⟩
    fun e => max (p e.1) (p e.2)

/-- The second least coordinate of a point in terms of the order of its coordinates. -/
theorem second_eq {p : Fin 4 → ℝ} {j k : Fin 4} (hjk : j ≠ k) (hj : p j ≤ p k)
    (hk : ∀ l, l ≠ j → p k ≤ p l) : second p = p k := by
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun e he => ?_)
  · exact (Finset.inf'_le _ (b := (j, k)) (by simpa using hjk)).trans_eq (max_eq_right hj)
  · by_cases h : e.1 = j
    · exact (hk e.2 fun h' => (Finset.mem_offDiag.1 he).2.2 (h.trans h'.symm)).trans
        (le_max_right _ _)
    · exact (hk e.1 h).trans (le_max_left _ _)

/-- The second least coordinate is continuous. -/
theorem continuous_second : Continuous second :=
  Continuous.finset_inf'_apply _ fun e _ => (continuous_apply e.1).max (continuous_apply e.2)

/-- A least coordinate and a least one of the others. -/
theorem exists_order (p : Fin 4 → ℝ) :
    ∃ j k, j ≠ k ∧ (∀ l, p j ≤ p l) ∧ ∀ l, l ≠ j → p k ≤ p l := by
  obtain ⟨j, hj⟩ := exists_low_eq p
  obtain ⟨k, hk, hk'⟩ := Finset.exists_min_image (Finset.univ.erase j) p
    (by rw [← Finset.card_pos]; simp)
  exact ⟨j, k, (Finset.ne_of_mem_erase hk).symm, fun l => hj ▸ low_le p l,
    fun l hl => hk' l (by simpa using hl)⟩

/-- The distance of the coordinates from `2 / 3`, where the least coordinate is raised to the second
least one. -/
def cut (p : Fin 4 → ℝ) (l : Fin 4) : ℝ := 2 / 3 - max (p l) (second p)

/-- The distances are continuous. -/
theorem continuous_cut : Continuous cut :=
  continuous_pi fun l => continuous_const.sub ((continuous_apply l).max continuous_second)

/-- The distances of the coordinates that are not the least one. -/
theorem cut_of_ne {p : Fin 4 → ℝ} {j k l : Fin 4} (hjk : j ≠ k) (hj : p j ≤ p k)
    (hk : ∀ l, l ≠ j → p k ≤ p l) (hl : l ≠ j) : cut p l = 2 / 3 - p l := by
  rw [cut, second_eq hjk hj hk, max_eq_left (hk l hl)]

/-- The distance of the least coordinate after it is raised. -/
theorem cut_same {p : Fin 4 → ℝ} {j k : Fin 4} (hjk : j ≠ k) (hj : p j ≤ p k)
    (hk : ∀ l, l ≠ j → p k ≤ p l) : cut p j = 2 / 3 - p k := by
  rw [cut, second_eq hjk hj hk, max_eq_right hj]

/-- The sum of the distances. -/
theorem sum_cut {p : Fin 4 → ℝ} (hp : ∑ l, p l = 1) {j k : Fin 4} (hjk : j ≠ k) (hj : p j ≤ p k)
    (hk : ∀ l, l ≠ j → p k ≤ p l) : ∑ l, cut p l = 5 / 3 - (p k - p j) := by
  have h : ∑ l, (cut p l - (2 / 3 - p l)) = p j - p k := by
    rw [Finset.sum_eq_single j (fun l _ hl => by rw [cut_of_ne hjk hj hk hl, sub_self])
      (by simp), cut_same hjk hj hk]
    ring
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hp] at h
  simp at h
  linarith

/-- The sum of the distances is positive. -/
theorem sum_cut_pos (q : Block) : 0 < ∑ l, cut q.1 l := by
  obtain ⟨j, k, hjk, hj, hk⟩ := exists_order q.1
  rw [sum_cut q.2.2 hjk (hj k) hk]
  linarith [(q.2.1 j).1, (q.2.1 k).2]

/-- The projection of a point of a block to the polyhedron: its distances from `2 / 3` with the
least coordinate raised, brought to the right sum. -/
def balance (q : Block) : Block :=
  ⟨fun l => 2 / 3 - 5 / 3 * cut q.1 l / ∑ m, cut q.1 m, by
    have h0 := sum_cut_pos q
    obtain ⟨j, k, hjk, hj, hk⟩ := exists_order q.1
    have hle (l : Fin 4) : cut q.1 l ≤ 2 / 3 - q.1 k := by
      rcases eq_or_ne l j with rfl | hl
      · exact (cut_same hjk (hj k) hk).le
      · rw [cut_of_ne hjk (hj k) hk hl]
        linarith [hk l hl]
    refine ⟨fun l => ⟨?_, ?_⟩, ?_⟩
    · rw [sub_nonneg, div_le_iff₀ h0, sum_cut q.2.2 hjk (hj k) hk]
      linarith [hle l, (q.2.1 j).1, (q.2.1 k).1]
    · have h1 : 0 ≤ cut q.1 l := by
        rcases eq_or_ne l j with rfl | hl
        · rw [cut_same hjk (hj k) hk]
          linarith [(q.2.1 k).2]
        · rw [cut_of_ne hjk (hj k) hk hl]
          linarith [(q.2.1 l).2]
      have : 0 ≤ 5 / 3 * cut q.1 l / ∑ m, cut q.1 m := by positivity
      linarith
    · have h2 : ∑ l, 5 / 3 * cut q.1 l / ∑ m, cut q.1 m = 5 / 3 := by
        rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc, div_self h0.ne', mul_one]
      rw [Finset.sum_sub_distrib, h2]
      norm_num⟩

/-- The projection is continuous. -/
theorem continuous_balance : Continuous balance := by
  have h : Continuous fun q : Block => cut q.1 := continuous_cut.comp continuous_subtype_val
  exact Continuous.subtype_mk (continuous_pi fun l => continuous_const.sub
    ((continuous_const.mul ((continuous_apply l).comp h)).div
      (continuous_finsetSum _ fun m _ => (continuous_apply m).comp h)
        fun q => (sum_cut_pos q).ne')) _

/-- **The projection in terms of the order of the coordinates**: the distances from `2 / 3` of the
coordinates other than the least one are multiplied by a number, and the least coordinate becomes
equal to the second least one. -/
theorem exists_balance {q : Block} {j k : Fin 4} (hjk : j ≠ k) (hj : ∀ l, q.1 j ≤ q.1 l)
    (hk : ∀ l, l ≠ j → q.1 k ≤ q.1 l) : ∃ c : ℝ, 0 < c ∧ c * (5 / 3 - (q.1 k - q.1 j)) = 5 / 3 ∧
      (∀ l, l ≠ j → 2 / 3 - (balance q).1 l = c * (2 / 3 - q.1 l)) ∧
      (balance q).1 j = (balance q).1 k := by
  have h0 := sum_cut_pos q
  refine ⟨5 / 3 / ∑ m, cut q.1 m, by positivity, ?_, fun l hl => ?_, ?_⟩
  · rw [← sum_cut q.2.2 hjk (hj k) hk, div_mul_cancel₀ _ h0.ne']
  · show 2 / 3 - (2 / 3 - 5 / 3 * cut q.1 l / ∑ m, cut q.1 m) = _
    rw [cut_of_ne hjk (hj k) hk hl]
    ring
  · show 2 / 3 - 5 / 3 * cut q.1 j / ∑ m, cut q.1 m = 2 / 3 - 5 / 3 * cut q.1 k / ∑ m, cut q.1 m
    rw [cut_same hjk (hj k) hk, cut_of_ne hjk (hj k) hk hjk.symm]

/-- **The points of a line have the same projection.** -/
theorem balance_eq_of_ray {q r : Block} {j : Fin 4} (hq : ∀ l, q.1 j ≤ q.1 l)
    (hr : ∀ l, r.1 j ≤ r.1 l) {c : ℝ} (hc : 0 < c)
    (h : ∀ l, l ≠ j → 2 / 3 - r.1 l = c * (2 / 3 - q.1 l)) : balance r = balance q := by
  obtain ⟨k, hk, hk'⟩ := Finset.exists_min_image (Finset.univ.erase j) q.1
    (by rw [← Finset.card_pos]; simp)
  have hjk : j ≠ k := (Finset.ne_of_mem_erase hk).symm
  replace hk' (l : Fin 4) (hl : l ≠ j) : q.1 k ≤ q.1 l := hk' l (by simpa using hl)
  have hr' (l : Fin 4) (hl : l ≠ j) : r.1 k ≤ r.1 l := by
    have h1 := h l hl
    have h2 := h k hjk.symm
    have := mul_le_mul_of_nonneg_left (hk' l hl) hc.le
    linarith
  have hcut (l : Fin 4) : cut r.1 l = c * cut q.1 l := by
    rcases eq_or_ne l j with rfl | hl
    · rw [cut_same hjk (hr k) hr', cut_same hjk (hq k) hk', h k hjk.symm]
    · rw [cut_of_ne hjk (hr k) hr' hl, cut_of_ne hjk (hq k) hk' hl, h l hl]
  refine Subtype.ext (funext fun l => ?_)
  show 2 / 3 - 5 / 3 * cut r.1 l / ∑ m, cut r.1 m = 2 / 3 - 5 / 3 * cut q.1 l / ∑ m, cut q.1 m
  simp only [hcut, ← Finset.mul_sum]
  rw [mul_left_comm, mul_div_mul_left _ _ hc.ne']

/-- The least coordinate is attained twice. -/
def IsTwiceLeast {ι : Type*} (p : ι → ℝ) : Prop := ∃ i j, i ≠ j ∧ p i = p j ∧ ∀ k, p i ≤ p k

/-- After the projection the least coordinate is where it was, and not less than before. -/
theorem balance_order {q : Block} {j : Fin 4} (hj : ∀ l, q.1 j ≤ q.1 l) :
    q.1 j ≤ (balance q).1 j ∧ ∀ l, (balance q).1 j ≤ (balance q).1 l := by
  obtain ⟨k, hk, hk'⟩ := Finset.exists_min_image (Finset.univ.erase j) q.1
    (by rw [← Finset.card_pos]; simp)
  have hjk : j ≠ k := (Finset.ne_of_mem_erase hk).symm
  obtain ⟨c, hc, hc', h1, h2⟩ := exists_balance hjk hj fun l hl => hk' l (by simpa using hl)
  have hle (l : Fin 4) (hl : l ≠ j) : (balance q).1 k ≤ (balance q).1 l := by
    have h3 := h1 l hl
    have h4 := h1 k hjk.symm
    have := mul_le_mul_of_nonneg_left (hk' l (by simpa using hl)) hc.le
    linarith
  refine ⟨?_, fun l => ?_⟩
  · have h4 := h1 k hjk.symm
    rw [h2]
    nlinarith [hj k, (q.2.1 j).1, (q.2.1 k).2]
  · rcases eq_or_ne l j with rfl | hl
    exacts [le_rfl, h2 ▸ hle l hl]

/-- The projection goes to the polyhedron. -/
theorem isTwiceLeast_balance (q : Block) : IsTwiceLeast (balance q).1 := by
  obtain ⟨j, k, hjk, hj, hk⟩ := exists_order q.1
  obtain ⟨c, -, -, -, h⟩ := exists_balance hjk hj hk
  exact ⟨j, k, hjk, h, (balance_order hj).2⟩

/-- The projection fixes the polyhedron. -/
theorem balance_eq_self {q : Block} (hq : IsTwiceLeast q.1) : balance q = q := by
  obtain ⟨j, k, hjk, h, hj⟩ := hq
  obtain ⟨c, -, hc, h1, h2⟩ := exists_balance hjk hj fun l _ => h ▸ hj l
  rw [h, sub_self, sub_zero] at hc
  obtain rfl : c = 1 := by linarith
  have h3 (l : Fin 4) (hl : l ≠ j) : (balance q).1 l = q.1 l := by linarith [h1 l hl]
  refine Subtype.ext (funext fun l => ?_)
  rcases eq_or_ne l j with rfl | hl
  exacts [(h2.trans (h3 k hjk.symm)).trans h.symm, h3 l hl]

/-- The projection does not depend on the order of the coordinates. -/
theorem balance_permBlock (σ : Equiv.Perm (Fin 4)) (q : Block) :
    balance (permBlock σ q) = permBlock σ (balance q) := by
  obtain ⟨j, k, hjk, hj, hk⟩ := exists_order q.1
  have hs : second (permBlock σ q).1 = second q.1 := by
    rw [second_eq hjk (hj k) hk, second_eq (p := (permBlock σ q).1) (σ.injective.ne hjk)]
    · simp [permBlock]
    · simpa [permBlock] using hj k
    · intro l hl
      have := hk (σ.symm l) fun h => hl (by rw [← h, Equiv.apply_symm_apply])
      simpa [permBlock] using this
  have hc (l : Fin 4) : cut (permBlock σ q).1 l = cut q.1 (σ.symm l) := by
    simp only [cut, hs]
    rfl
  refine Subtype.ext (funext fun l => ?_)
  show 2 / 3 - 5 / 3 * cut (permBlock σ q).1 l / ∑ m, cut (permBlock σ q).1 m =
    2 / 3 - 5 / 3 * cut q.1 (σ.symm l) / ∑ m, cut q.1 m
  simp only [hc, Equiv.sum_comp σ.symm (cut q.1)]

/-- The projection keeps the truncation triangles. -/
theorem balance_apply_eq {q : Block} {i : Fin 4} (hi : q.1 i = 2 / 3) :
    (balance q).1 i = 2 / 3 := by
  obtain ⟨j, k, hjk, hj, hk⟩ := exists_order q.1
  obtain ⟨c, -, -, h1, -⟩ := exists_balance hjk hj hk
  have hij : i ≠ j := by
    rintro rfl
    have := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hj l
    rw [q.2.2, hi] at this
    norm_num at this
  have := h1 i hij
  rw [hi, sub_self, mul_zero] at this
  linarith

/-- The projection reaches the edges of the tetrahedron only from themselves. -/
theorem low_balance_eq_zero_iff (q : Block) :
    low (balance q).1 = 0 ↔ ∃ i j, i ≠ j ∧ q.1 i = 0 ∧ q.1 j = 0 := by
  obtain ⟨j, k, hjk, hj, hk⟩ := exists_order q.1
  obtain ⟨c, -, hc, h1, h2⟩ := exists_balance hjk hj hk
  have h3 : low (balance q).1 = (balance q).1 k := by
    rw [← h2]
    exact le_antisymm (low_le _ j) (le_low_iff.2 (balance_order hj).2)
  have h4 := h1 k hjk.symm
  rw [h3]
  constructor
  · intro h
    rw [h, sub_zero] at h4
    have h5 := (q.2.1 j).1
    have h6 := (q.2.1 k).1
    have hc0 : c ≠ 0 := by rintro rfl; norm_num at h4
    have h7 : c * (q.1 k + 2 / 3 * q.1 j) = 0 := by linarith
    have h8 := (mul_eq_zero.1 h7).resolve_left hc0
    exact ⟨j, k, hjk, by linarith, by linarith⟩
  · rintro ⟨a, b, hab, ha, hb⟩
    have h5 : q.1 j = 0 := le_antisymm ((hj a).trans_eq ha) (q.2.1 j).1
    have h6 : q.1 k = 0 := by
      refine le_antisymm ?_ (q.2.1 k).1
      rcases eq_or_ne a j with rfl | haj
      exacts [(hk b hab.symm).trans_eq hb, (hk a haj).trans_eq ha]
    rw [h5, h6, sub_self, sub_zero] at hc
    rw [h6, sub_zero] at h4
    linarith

end FundamentalShadowLink
