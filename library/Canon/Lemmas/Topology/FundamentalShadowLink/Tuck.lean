/-
A truncated tetrahedron turned over into the slab along one of its triangles.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Squeeze

/-!
# A block in the slab at a corner

A second copy of a block is put into the slab that the squeezing at a corner leaves free, turned
over so that the triangles at the corner fit together.  The rest of the boundary of the copy covers
the triangle of the first block and the rim of the slab.

## Main definitions

* `FundamentalShadowLink.tuck`: the copy in the slab.
-/

noncomputable section

open Set

namespace FundamentalShadowLink

variable {i k : Fin 4} {s t : ℝ} {p q : Fin 4 → ℝ}

/-- The coordinate of the corner `i` becomes `s`, the others change in proportion. -/
def reset (i : Fin 4) (s : ℝ) (p : Fin 4 → ℝ) (k : Fin 4) : ℝ :=
  if k = i then s else (1 - s) / (1 - p i) * p k

theorem reset_same : reset i s p i = s := if_pos rfl

theorem reset_of_ne (hk : k ≠ i) : reset i s p k = (1 - s) / (1 - p i) * p k := if_neg hk

theorem reset_reset (hp : p i < 1) (hs : s < 1) : reset i t (reset i s p) = reset i t p := by
  funext k
  by_cases hk : k = i
  · rw [hk, reset_same, reset_same]
  · rw [reset_of_ne hk, reset_of_ne hk, reset_of_ne hk, reset_same]
    have h1 : 1 - p i ≠ 0 := by linarith
    have h2 : 1 - s ≠ 0 := by linarith
    field_simp

theorem reset_self (hp : p i < 1) : reset i (p i) p = p := by
  funext k
  by_cases hk : k = i
  · rw [hk, reset_same]
  · rw [reset_of_ne hk, div_self (by linarith), one_mul]

theorem sum_reset (hp : p i < 1) (h : ∑ k, p k = 1) : ∑ k, reset i s p k = 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), reset_same,
    Finset.sum_congr rfl fun k hk => reset_of_ne (Finset.ne_of_mem_erase hk), ← Finset.mul_sum,
    show ∑ k ∈ Finset.univ.erase i, p k = 1 - p i by
      linarith [Finset.add_sum_erase _ p (Finset.mem_univ i)], div_mul_cancel₀ _ (by linarith)]
  ring

/-- How steep the way from the triangle at the corner `i` to the wall `k` is. -/
def wallSlope (i : Fin 4) (p : Fin 4 → ℝ) (k : Fin 4) : ℝ :=
  if k = i then 1 / 2 else p k / (2 * (1 - p i) - p k)

/-- How steep the way from the triangle at the corner `i` to the rest of the boundary is. -/
def slope (i : Fin 4) (p : Fin 4 → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty (wallSlope i p)

theorem wallSlope_reset (hp : p i < 1) (hs : s < 1) :
    wallSlope i (reset i s p) = wallSlope i p := by
  funext k
  by_cases hk : k = i
  · rw [wallSlope, wallSlope, if_pos hk, if_pos hk]
  · rw [wallSlope, wallSlope, if_neg hk, if_neg hk, reset_of_ne hk, reset_same]
    have h1 : 1 - p i ≠ 0 := by linarith
    have h2 : 1 - s ≠ 0 := by linarith
    rw [show 2 * (1 - s) - (1 - s) / (1 - p i) * p k =
      (1 - s) / (1 - p i) * (2 * (1 - p i) - p k) by field_simp]
    exact mul_div_mul_left _ _ (div_ne_zero h2 h1)

theorem slope_reset (hp : p i < 1) (hs : s < 1) : slope i (reset i s p) = slope i p := by
  rw [slope, slope, wallSlope_reset hp hs]

theorem half_le_slope : 1 / 2 ≤ slope i p := by
  have h : wallSlope i p i = 1 / 2 := if_pos rfl
  exact h ▸ Finset.le_sup' (wallSlope i p) (Finset.mem_univ i)

/-- The walls are the places where the way ends. -/
theorem mul_wallSlope (p : Block) : (2 - 3 * p.1 i) * wallSlope i p.1 k ≤ 1 ∧
    ((2 - 3 * p.1 i) * wallSlope i p.1 k = 1 ↔ if k = i then p.1 i = 0 else p.1 k = 2 / 3) := by
  have h1 := p.2.1 i
  by_cases hk : k = i
  · rw [wallSlope, if_pos hk, if_pos hk]
    exact ⟨by linarith [h1.1], by constructor <;> intro <;> linarith⟩
  · have h2 := apply_le_of_ne p hk
    have h3 := p.2.1 k
    have h4 : 0 < 2 * (1 - p.1 i) - p.1 k := by linarith [h1.2]
    rw [wallSlope, if_neg hk, if_neg hk, ← mul_div_assoc, div_le_one h4, div_eq_one_iff_eq h4.ne']
    refine ⟨by nlinarith [h3.2, h1.2], fun h => ?_, fun h => ?_⟩
    · have h5 : (1 - p.1 i) * (p.1 k - 2 / 3) = 0 := by linarith
      linarith [(mul_eq_zero.1 h5).resolve_left (by linarith [h1.2])]
    · rw [h]
      ring

/-- The way ends on the boundary. -/
theorem mul_slope (p : Block) : (2 - 3 * p.1 i) * slope i p.1 ≤ 1 ∧
    ((2 - 3 * p.1 i) * slope i p.1 = 1 ↔ p.1 i = 0 ∨ ∃ k, k ≠ i ∧ p.1 k = 2 / 3) := by
  have h1 := (p.2.1 i).2
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (wallSlope i p.1)
  have h2 : (2 - 3 * p.1 i) * slope i p.1 ≤ 1 := by
    rw [slope, hk]
    exact (mul_wallSlope p).1
  refine ⟨h2, fun h => ?_, fun h => le_antisymm h2 ?_⟩
  · rw [slope, hk, (mul_wallSlope p).2] at h
    split_ifs at h with hki
    · exact .inl h
    · exact .inr ⟨k, hki, h⟩
  · obtain ⟨l, hl⟩ : ∃ l, if l = i then p.1 i = 0 else p.1 l = 2 / 3 := by
      rcases h with h | ⟨l, hl, h⟩
      · exact ⟨i, by rwa [if_pos rfl]⟩
      · exact ⟨l, by rwa [if_neg hl]⟩
    rw [← (mul_wallSlope p).2] at hl
    exact hl.ge.trans (mul_le_mul_of_nonneg_left (Finset.le_sup' _ (Finset.mem_univ l))
      (by linarith))

theorem reset_mem (p : Block) (h : 1 / 3 ≤ s) (h' : s ≤ 2 / 3) :
    (∀ k, 0 ≤ reset i s p.1 k ∧ reset i s p.1 k ≤ 2 / 3) ∧ ∑ k, reset i s p.1 k = 1 := by
  have h1 := (p.2.1 i).2
  refine ⟨fun k => ?_, sum_reset (by linarith) p.2.2⟩
  by_cases hk : k = i
  · rw [hk, reset_same]
    exact ⟨by linarith, h'⟩
  · rw [reset_of_ne hk, div_mul_eq_mul_div, mul_div_assoc]
    have h2 : p.1 k / (1 - p.1 i) ≤ 1 := (div_le_one (by linarith)).2 (apply_le_of_ne p hk)
    have h3 : 0 ≤ p.1 k / (1 - p.1 i) := div_nonneg (p.2.1 k).1 (by linarith)
    exact ⟨mul_nonneg (by linarith) h3, by nlinarith⟩

theorem continuous_slope (i : Fin 4) : Continuous fun p : Block => slope i p.1 := by
  have hp : ∀ k, Continuous fun p : Block => p.1 k := fun k =>
    (continuous_apply k).comp continuous_subtype_val
  refine Continuous.finset_sup'_apply _ fun k _ => ?_
  by_cases hk : k = i
  · simp only [wallSlope, if_pos hk]
    exact continuous_const
  · simp only [wallSlope, if_neg hk]
    exact (hp k).div ((continuous_const.mul (continuous_const.sub (hp i))).sub (hp k)) fun p => by
      linarith [(p.2.1 i).2, apply_le_of_ne p hk]

/-- The copy of a block in the slab `7/12 ≤ p i` at the corner `i`, turned over. -/
def tuck (i : Fin 4) : C(Block, Block) where
  toFun p := ⟨reset i ((7 + (2 - 3 * p.1 i) * slope i p.1) / 12) p.1, by
    have h := mul_nonneg (by linarith [(p.2.1 i).2] : 0 ≤ 2 - 3 * p.1 i)
      (by linarith [half_le_slope (i := i) (p := p.1)] : 0 ≤ slope i p.1)
    exact reset_mem p (by linarith) (by linarith [(mul_slope (i := i) p).1])⟩
  continuous_toFun := by
    have hp : ∀ k, Continuous fun p : Block => p.1 k := fun k =>
      (continuous_apply k).comp continuous_subtype_val
    have hs := continuous_slope i
    refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
    by_cases hk : k = i
    · simp only [reset, if_pos hk]
      exact (continuous_const.add ((continuous_const.sub (continuous_const.mul (hp i))).mul
        hs)).div_const _
    · simp only [reset, if_neg hk]
      exact ((continuous_const.sub ((continuous_const.add ((continuous_const.sub
        (continuous_const.mul (hp i))).mul hs)).div_const _)).div (continuous_const.sub (hp i))
          fun p => show 1 - p.1 i ≠ 0 by linarith [(p.2.1 i).2]).mul (hp k)

theorem tuck_apply_self (p : Block) :
    (tuck i p).1 i = (7 + (2 - 3 * p.1 i) * slope i p.1) / 12 := reset_same

theorem reset_tuck (p : Block) : reset i (p.1 i) (tuck i p).1 = p.1 := by
  have h := (p.2.1 i).2
  have h1 := ((tuck i p).2.1 i).2
  rw [tuck_apply_self] at h1
  exact (reset_reset (by linarith) (by linarith)).trans (reset_self (by linarith))

theorem slope_tuck (p : Block) : slope i (tuck i p).1 = slope i p.1 := by
  have h := (p.2.1 i).2
  have h1 := ((tuck i p).2.1 i).2
  rw [tuck_apply_self] at h1
  exact slope_reset (by linarith) (by linarith)

/-- The copy lies in the slab. -/
theorem le_tuck (p : Block) : 7 / 12 ≤ (tuck i p).1 i := by
  have h := mul_nonneg (by linarith [(p.2.1 i).2] : 0 ≤ 2 - 3 * p.1 i)
    (by linarith [half_le_slope (i := i) (p := p.1)] : 0 ≤ slope i p.1)
  rw [tuck_apply_self]
  linarith

theorem injective_tuck (i : Fin 4) : Function.Injective (tuck i) := by
  intro p q h
  have h1 := slope_tuck (i := i) p
  rw [h, slope_tuck] at h1
  have h2 := tuck_apply_self (i := i) p
  rw [h, tuck_apply_self, h1] at h2
  have h3 : p.1 i = q.1 i := by
    have h4 : (q.1 i - p.1 i) * slope i p.1 = 0 := by linarith
    linarith [(mul_eq_zero.1 h4).resolve_right
      (by linarith [half_le_slope (i := i) (p := p.1)])]
  exact Subtype.ext (by rw [← reset_tuck (i := i) p, h, h3, reset_tuck])

/-- The copy fills the slab. -/
theorem exists_tuck_eq {q : Block} (h : 7 / 12 ≤ q.1 i) : ∃ p, tuck i p = q := by
  have h1 := (q.2.1 i).2
  have hS := half_le_slope (i := i) (p := q.1)
  obtain ⟨a, ha⟩ : ∃ a, a * slope i q.1 = 12 * q.1 i - 7 := ⟨_, div_mul_cancel₀ _ (by linarith)⟩
  have ha0 : 0 ≤ a := by
    by_contra! h2
    nlinarith
  have hq : q.1 i < 1 := by linarith
  have hs : (2 - a) / 3 < 1 := by linarith
  have hm : (∀ k, 0 ≤ reset i ((2 - a) / 3) q.1 k ∧ reset i ((2 - a) / 3) q.1 k ≤ 2 / 3) ∧
      ∑ k, reset i ((2 - a) / 3) q.1 k = 1 := by
    refine ⟨fun k => ?_, sum_reset hq q.2.2⟩
    by_cases hk : k = i
    · rw [hk, reset_same]
      constructor
      · nlinarith
      · linarith
    · have h2 := apply_le_of_ne q hk
      have h3 := (q.2.1 k).1
      have h4 : wallSlope i q.1 k ≤ slope i q.1 := Finset.le_sup' _ (Finset.mem_univ k)
      rw [wallSlope, if_neg hk, div_le_iff₀ (by linarith)] at h4
      rw [reset_of_ne hk, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      refine ⟨div_nonneg (mul_nonneg (by linarith) h3) (by linarith), ?_⟩
      have h5 := mul_le_mul_of_nonneg_left h4 ha0
      rw [← mul_assoc, ha] at h5
      nlinarith
  refine ⟨⟨_, hm⟩, Subtype.ext ((reset_reset hq hs).trans ?_)⟩
  show reset i ((7 + (2 - 3 * reset i ((2 - a) / 3) q.1 i) *
    slope i (reset i ((2 - a) / 3) q.1)) / 12) q.1 = q.1
  rw [reset_same, slope_reset hq hs, show 2 - 3 * ((2 - a) / 3) = a by ring, ha,
    show (7 + (12 * q.1 i - 7)) / 12 = q.1 i by ring, reset_self hq]

/-- The triangles at the corner fit together. -/
theorem tuck_eq_squeeze {p : Block} (h : p.1 i = 2 / 3) : tuck i p = squeeze {i} p := by
  have h1 : (tuck i p).1 = reset i (7 / 12) p.1 := by
    show reset i _ p.1 = _
    rw [h]
    norm_num
  refine Subtype.ext (h1.trans (funext fun k => ?_))
  by_cases hk : k = i
  · rw [hk, reset_same]
    refine Eq.trans ?_ (squeezeFun_same p (mem_singleton i) (by linarith)).symm
    rw [h]
    norm_num
  · rw [reset_of_ne hk]
    refine Eq.trans ?_ (squeezeFun_of_ne p (mem_singleton i) (by linarith) hk).symm
    rw [h]
    norm_num

/-- Only the triangle at the corner comes to the squeezed block. -/
theorem tuck_apply_self_eq_iff (p : Block) : (tuck i p).1 i = 7 / 12 ↔ p.1 i = 2 / 3 := by
  rw [tuck_apply_self]
  constructor
  · intro h
    have h1 : (2 - 3 * p.1 i) * slope i p.1 = 0 := by linarith
    linarith [(mul_eq_zero.1 h1).resolve_right
      (by linarith [half_le_slope (i := i) (p := p.1)])]
  · intro h
    rw [h]
    norm_num

/-- The copy meets the squeezed block in the triangle at the corner. -/
theorem tuck_eq_squeeze_iff {p q : Block} : tuck i q = squeeze {i} p ↔ p.1 i = 2 / 3 ∧ q = p := by
  constructor
  · intro h
    have h1 := squeeze_le p (mem_singleton i)
    rw [← h] at h1
    have h2 := (tuck_apply_self_eq_iff q).1 (le_antisymm h1 (le_tuck q))
    obtain rfl := injective_squeeze _ ((tuck_eq_squeeze h2).symm.trans h)
    exact ⟨h2, rfl⟩
  · rintro ⟨h, rfl⟩
    exact tuck_eq_squeeze h

/-- The rest of the boundary of the copy. -/
theorem tuck_boundary_iff (p : Block) : ((∃ k, (tuck i p).1 k = 0) ∨ (tuck i p).1 i = 2 / 3) ↔
    (∃ k, p.1 k = 0) ∨ ∃ k, k ≠ i ∧ p.1 k = 2 / 3 := by
  have h1 := le_tuck (i := i) p
  have h2 := ((tuck i p).2.1 i).2
  have h3 := (p.2.1 i).2
  have h4 : ∀ k, k ≠ i → ((tuck i p).1 k = 0 ↔ p.1 k = 0) := fun k hk => by
    have h5 : (tuck i p).1 k = (1 - (tuck i p).1 i) / (1 - p.1 i) * p.1 k := by
      rw [tuck_apply_self]
      exact reset_of_ne hk
    rw [h5, mul_eq_zero, or_iff_right (div_ne_zero (by linarith) (by linarith))]
  have h6 : (tuck i p).1 i = 2 / 3 ↔ p.1 i = 0 ∨ ∃ k, k ≠ i ∧ p.1 k = 2 / 3 := by
    rw [← (mul_slope p).2, tuck_apply_self]
    constructor <;> intro <;> linarith
  rw [h6]
  constructor
  · rintro (⟨k, hk⟩ | h | h)
    · exact .inl ⟨k, (h4 k (by rintro rfl; linarith)).1 hk⟩
    · exact .inl ⟨i, h⟩
    · exact .inr h
  · rintro (⟨k, hk⟩ | h)
    · by_cases hki : k = i
      · exact .inr (.inl (hki ▸ hk))
      · exact .inl ⟨k, (h4 k hki).2 hk⟩
    · exact .inr (.inr h)

end FundamentalShadowLink
