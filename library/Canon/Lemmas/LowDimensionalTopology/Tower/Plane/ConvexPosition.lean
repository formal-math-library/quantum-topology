/-
Polygons in convex position.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Plane.Triangle
import Canon.Lemmas.Jordan.ChordStraightening
import Mathlib.Analysis.Convex.Join

/-!
# Polygons in convex position

A polygon is in convex position if any three of its vertices, in their order, turn to the left.
A chord from a vertex divides the convex hull of such a polygon into the hulls of the two parts,
which meet in the chord.

## Main definitions

* `LowDimensionalTopology.Tower.Plane.IsConvexPosition`, `hullOf`.

## Main results

* `LowDimensionalTopology.Tower.Plane.exists_isConvexPosition`.
* `LowDimensionalTopology.Tower.Plane.IsConvexPosition.hullOf_union`, `hullOf_inter`.
-/

open Set Jordan

noncomputable section

namespace LowDimensionalTopology.Tower.Plane

/-- The convex hull of the first `m` vertices. -/
def hullOf (m : ℕ) (p : ℕ → ℂ) : Set ℂ :=
  convexHull ℝ (p '' Iio m)

/-- Any three vertices in the order of the polygon turn to the left. -/
structure IsConvexPosition (m : ℕ) (p : ℕ → ℂ) : Prop where
  /-- The numbering has period `m`. -/
  periodic : ∀ j, p (j + m) = p j
  /-- Three vertices within a period turn to the left. -/
  turn_pos : ∀ a b c, a < b → b < c → c < a + m → 0 < chordSide (p a) (p b) (p c)

/-- A triple may be read from any of its points. -/
theorem chordSide_rotate (a b c : ℂ) : chordSide b c a = chordSide a b c := by
  simp only [chordSide, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
    Complex.conj_im]
  ring

/-- A number within a period after another has its remainder after that of the other, or before. -/
theorem mod_eq_ite {m a d : ℕ} (h₁ : a ≤ d) (h₂ : d < a + m) :
    d % m = if a % m + (d - a) < m then a % m + (d - a) else a % m + (d - a) - m := by
  have ha := Nat.mod_lt a (show 0 < m by omega)
  conv_lhs => rw [show d = a + (d - a) by omega, ← Nat.mod_add_mod]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The points to the left of a line form a convex set. -/
theorem convex_nonneg_chordSide (a b : ℂ) : Convex ℝ {x | 0 ≤ chordSide a b x} := by
  intro x hx y hy u v hu hv huv
  rw [mem_ofPred_eq, chordSide_combination _ _ x y huv]
  exact add_nonneg (mul_nonneg hu hx) (mul_nonneg hv hy)

/-- A point of a segment divides it. -/
theorem segment_subset_segment_union {y z w : ℂ} (hw : w ∈ segment ℝ y z) :
    segment ℝ y z ⊆ segment ℝ y w ∪ segment ℝ w z := by
  rw [segment_eq_image'] at hw ⊢
  obtain ⟨s, hs, rfl⟩ := hw
  rintro _ ⟨t, ht, rfl⟩
  rcases le_total t s with h | h
  · rcases eq_or_ne s 0 with rfl | hs0
    · obtain rfl : t = 0 := le_antisymm h ht.1
      exact .inl (by simp)
    refine .inl ?_
    rw [segment_eq_image']
    refine ⟨t / s, ⟨div_nonneg ht.1 hs.1, div_le_one_of_le₀ h hs.1⟩, ?_⟩
    dsimp only
    rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hs0]
  · rcases eq_or_ne s 1 with rfl | hs1
    · obtain rfl : t = 1 := le_antisymm ht.2 h
      exact .inr (by simp)
    have h1 : 0 < 1 - s := sub_pos.2 (hs.2.lt_of_ne hs1)
    refine .inr ?_
    rw [segment_eq_image']
    refine ⟨(t - s) / (1 - s), ⟨div_nonneg (by linarith) h1.le,
      div_le_one_of_le₀ (by linarith [ht.2]) h1.le⟩, ?_⟩
    dsimp only
    match_scalars <;> field_simp <;> ring

/-- **Polygons in convex position exist**: points on a parabola. -/
theorem exists_isConvexPosition (m : ℕ) : ∃ p, IsConvexPosition m p := by
  refine ⟨fun j => ⟨((j % m : ℕ) : ℝ), ((j % m : ℕ) : ℝ) ^ 2⟩, fun j => by simp,
    fun a b c hab hbc hca => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · omega
  have key : ∀ x y z : ℕ, x < y → y < z →
      0 < chordSide (⟨x, (x : ℝ) ^ 2⟩ : ℂ) ⟨y, (y : ℝ) ^ 2⟩ ⟨z, (z : ℝ) ^ 2⟩ :=
    fun x y z hxy hyz => by
      have h1 : (x : ℝ) < y := by exact_mod_cast hxy
      have h2 : (y : ℝ) < z := by exact_mod_cast hyz
      have := mul_pos (mul_pos (sub_pos.2 h1) (sub_pos.2 (h1.trans h2))) (sub_pos.2 h2)
      simp only [chordSide, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
        Complex.conj_im]
      nlinarith
  have ha := Nat.mod_lt a hm
  have eb := mod_eq_ite hab.le (show b < a + m by omega)
  have ec := mod_eq_ite (show a ≤ c by omega) hca
  split_ifs at eb ec
  · exact key _ _ _ (by omega) (by omega)
  · rw [← chordSide_rotate, ← chordSide_rotate]
    exact key _ _ _ (by omega) (by omega)
  · omega
  · rw [← chordSide_rotate]
    exact key _ _ _ (by omega) (by omega)

namespace IsConvexPosition

variable {m k : ℕ} {p : ℕ → ℂ} (hp : IsConvexPosition m p)

include hp

/-- Another first vertex. -/
theorem shift (i : ℕ) : IsConvexPosition m fun l => p (i + l) where
  periodic l := by simp only [← add_assoc, hp.periodic]
  turn_pos a b c h₁ h₂ h₃ := hp.turn_pos (i + a) (i + b) (i + c) (by omega) (by omega) (by omega)

/-- The part cut off by a chord. -/
theorem cutOff (hk : k < m) : IsConvexPosition (k + 1) (Plane.cutOff p k) where
  periodic l := by simp [Plane.cutOff]
  turn_pos a b c h₁ h₂ h₃ := by
    have ha := Nat.mod_lt a (show 0 < k + 1 by omega)
    have eb := mod_eq_ite h₁.le (show b < a + (k + 1) by omega)
    have ec := mod_eq_ite (show a ≤ c by omega) h₃
    simp only [Plane.cutOff]
    split_ifs at eb ec
    · exact hp.turn_pos _ _ _ (by omega) (by omega) (by omega)
    · rw [← chordSide_rotate, ← chordSide_rotate]
      exact hp.turn_pos _ _ _ (by omega) (by omega) (by omega)
    · omega
    · rw [← chordSide_rotate]
      exact hp.turn_pos _ _ _ (by omega) (by omega) (by omega)

/-- The hull lies to the left of its sides. -/
theorem chordSide_nonneg (hm : 2 ≤ m) (a : ℕ) {x : ℂ} (hx : x ∈ hullOf m p) :
    0 ≤ chordSide (p a) (p (a + 1)) x := by
  refine convexHull_min ?_ (convex_nonneg_chordSide _ _) hx
  rintro _ ⟨l, hl, rfl⟩
  obtain ⟨c, hc₁, hc₂, hc⟩ : ∃ c, a ≤ c ∧ c < a + m ∧ p c = p l := by
    refine ⟨l + (a / m + if l < a % m then 1 else 0) * m, ?_, ?_, ?_⟩
    · have := Nat.div_add_mod' a m
      have := Nat.mod_lt a (show 0 < m by omega)
      split_ifs <;> simp only [Nat.add_mul, one_mul, Nat.add_zero] <;> omega
    · have := Nat.div_add_mod' a m
      have := Nat.mod_lt a (show 0 < m by omega)
      have hl' : l < m := hl
      split_ifs <;> simp only [Nat.add_mul, one_mul, Nat.add_zero] <;> omega
    · have key : ∀ q r, p (r + q * m) = p r := fun q => by
        induction q with
        | zero => simp
        | succ q ih => intro r; rw [Nat.succ_mul, ← add_assoc, hp.periodic, ih]
      exact key _ _
  rw [← hc]
  rcases eq_or_lt_of_le hc₁ with rfl | h
  · exact (chordSide_left _ _).ge
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with rfl | h'
  · exact (chordSide_right _ _).ge
  · exact (hp.turn_pos _ _ _ (Nat.lt_succ_self a) h' hc₂).le

/-- The chord between the first vertex and another one meets the hull in its segment. -/
theorem mem_segment_of_chordSide_eq_zero (hk : 2 ≤ k) (hkm : k + 2 ≤ m) {x : ℂ}
    (hx : x ∈ hullOf m p) (h : chordSide (p 0) (p k) x = 0) : x ∈ segment ℝ (p 0) (p k) := by
  have h1 := hp.turn_pos 0 1 k (by omega) (by omega) (by omega)
  have h2 : 0 < chordSide (p k) (p (k + 1)) (p 0) := by
    have := hp.turn_pos k (k + 1) m (by omega) (by omega) (by omega)
    rwa [show p m = p 0 by simpa using hp.periodic 0] at this
  have hne : p 0 ≠ p k := fun e => by simp [← e, chordSide_left] at h1
  obtain ⟨t, rfl⟩ := exists_combination_of_chordSide_eq_zero hne h
  have hlow := hp.chordSide_nonneg (by omega) 0 hx
  have hhigh := hp.chordSide_nonneg (by omega) k hx
  rw [chordSide_combination _ _ _ _ (sub_add_cancel 1 t), chordSide_left, mul_zero, zero_add]
    at hlow
  rw [chordSide_combination _ _ _ _ (sub_add_cancel 1 t), chordSide_left, mul_zero, add_zero]
    at hhigh
  exact ⟨1 - t, t, nonneg_of_mul_nonneg_left hhigh h2, nonneg_of_mul_nonneg_left hlow h1,
    sub_add_cancel 1 t, rfl⟩

omit hp in
/-- The vertices of the first part. -/
theorem image_cutOff : Plane.cutOff p k '' Iio (k + 1) = p '' Iic k := by
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l, Nat.lt_succ_iff.1 hl, by simp [Plane.cutOff, Nat.mod_eq_of_lt hl]⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l, Nat.lt_succ_iff.2 hl, by
      simp [Plane.cutOff, Nat.mod_eq_of_lt (Nat.lt_succ_iff.2 hl)]⟩

/-- The vertices of the second part. -/
theorem image_cutOff_shift (hk : k < m) :
    Plane.cutOff (fun l => p (k + l)) (m - k) '' Iio (m - k + 1) =
      p '' Icc k (m - 1) ∪ {p 0} := by
  have h0 : p m = p 0 := by simpa using hp.periodic 0
  rw [image_cutOff]
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    rcases eq_or_lt_of_le (show l ≤ m - k from hl) with rfl | h
    · exact .inr (by show p (k + (m - k)) = p 0; rw [Nat.add_sub_cancel' hk.le, h0])
    · exact .inl ⟨k + l, ⟨by omega, by omega⟩, rfl⟩
  · rintro (⟨l, ⟨h₁, h₂⟩, rfl⟩ | rfl)
    · exact ⟨l - k, show l - k ≤ m - k by omega, by
        show p (k + (l - k)) = p l; rw [Nat.add_sub_cancel' h₁]⟩
    · exact ⟨m - k, show m - k ≤ m - k from le_rfl, by
        show p (k + (m - k)) = p 0; rw [Nat.add_sub_cancel' hk.le, h0]⟩

/-- The first part is to the right of the chord, the second to the left. -/
theorem chordSide_parts (hk : 2 ≤ k) (hkm : k + 2 ≤ m) :
    (∀ x ∈ hullOf (k + 1) (Plane.cutOff p k), chordSide (p 0) (p k) x ≤ 0) ∧
      ∀ x ∈ hullOf (m - k + 1) (Plane.cutOff (fun l => p (k + l)) (m - k)),
        0 ≤ chordSide (p 0) (p k) x := by
  refine ⟨fun x hx => ?_, fun x hx => convexHull_min ?_ (convex_nonneg_chordSide _ _) hx⟩
  · suffices 0 ≤ chordSide (p k) (p 0) x by rw [chordSide_swap] at this; linarith
    refine convexHull_min ?_ (convex_nonneg_chordSide _ _) hx
    rw [image_cutOff]
    rintro _ ⟨l, hl, rfl⟩
    rcases eq_or_ne l 0 with rfl | hl0
    · exact (chordSide_right _ _).ge
    rcases eq_or_lt_of_le (show l ≤ k from hl) with rfl | hlk
    · exact (chordSide_left _ _).ge
    · show 0 ≤ chordSide (p k) (p 0) (p l)
      rw [← chordSide_rotate]
      exact (hp.turn_pos 0 l k (by omega) hlk (by omega)).le
  · rw [hp.image_cutOff_shift (by omega)]
    rintro _ (⟨l, ⟨h₁, h₂⟩, rfl⟩ | rfl)
    · rcases eq_or_lt_of_le h₁ with rfl | h
      · exact (chordSide_right _ _).ge
      · exact (hp.turn_pos 0 k l (by omega) h (by omega)).le
    · exact (chordSide_left _ _).ge

/-- **A chord divides the hull.** -/
theorem hullOf_union (hk : 2 ≤ k) (hkm : k + 2 ≤ m) :
    hullOf (k + 1) (Plane.cutOff p k) ∪
      hullOf (m - k + 1) (Plane.cutOff (fun l => p (k + l)) (m - k)) = hullOf m p := by
  set A := hullOf (k + 1) (Plane.cutOff p k) with hA
  set B := hullOf (m - k + 1) (Plane.cutOff (fun l => p (k + l)) (m - k)) with hB
  have hsub : Plane.cutOff p k '' Iio (k + 1) ∪
      Plane.cutOff (fun l => p (k + l)) (m - k) '' Iio (m - k + 1) = p '' Iio m := by
    rw [image_cutOff, hp.image_cutOff_shift (by omega), ← union_assoc, ← image_union]
    have : Iic k ∪ Icc k (m - 1) = Iio m := by ext l; simp; omega
    have h0 : 0 ∈ Iio m := show 0 < m by omega
    rw [this, union_eq_left.2 (singleton_subset_iff.2 (mem_image_of_mem p h0))]
  refine Subset.antisymm (union_subset (convexHull_mono (hsub ▸ subset_union_left))
    (convexHull_mono (hsub ▸ subset_union_right))) fun x hx => ?_
  have hx' : x ∈ convexJoin ℝ A B := by
    rw [hA, hB, hullOf, hullOf, ← convexHull_union, hsub]
    · exact hx
    · exact ⟨_, mem_image_of_mem _ (show 0 ∈ Iio (k + 1) by simp)⟩
    · exact ⟨_, mem_image_of_mem _ (show 0 ∈ Iio (m - k + 1) by simp)⟩
  obtain ⟨y, hy, z, hz, hxyz⟩ := mem_convexJoin.1 hx'
  obtain ⟨hAle, hBle⟩ := hp.chordSide_parts hk hkm
  have hys := hAle y hy
  have hzs := hBle z hz
  set d := chordSide (p 0) (p k) with hd
  rcases eq_or_lt_of_le hys with hy0 | hy0
  · have hyB : y ∈ B := by
      have hseg : segment ℝ (p 0) (p k) ⊆ B := by
        refine segment_subset_convexHull ?_ ?_ <;> rw [hp.image_cutOff_shift (by omega)]
        · exact .inr rfl
        · exact .inl ⟨k, ⟨le_rfl, by omega⟩, rfl⟩
      exact hseg (hp.mem_segment_of_chordSide_eq_zero hk hkm
        (convexHull_mono (hsub ▸ subset_union_left) hy) hy0)
    exact .inr ((convex_convexHull ℝ _).segment_subset hyB hz hxyz)
  -- the point where the segment crosses the chord
  set w := (d z / (d z - d y)) • y + (-d y / (d z - d y)) • z with hw
  have hne : d z - d y ≠ 0 := by linarith
  have hsum : d z / (d z - d y) + -d y / (d z - d y) = 1 := by field_simp; ring
  have hw0 : d w = 0 := by
    rw [hw, hd, chordSide_combination _ _ _ _ hsum]
    ring
  have hwyz : w ∈ segment ℝ y z :=
    ⟨_, _, div_nonneg hzs (by linarith), div_nonneg (by linarith) (by linarith), hsum, rfl⟩
  have hwseg : w ∈ segment ℝ (p 0) (p k) := hp.mem_segment_of_chordSide_eq_zero hk hkm
    ((convex_convexHull ℝ _).segment_subset (convexHull_mono (hsub ▸ subset_union_left) hy)
      (convexHull_mono (hsub ▸ subset_union_right) hz) hwyz) hw0
  have hwA : w ∈ A := by
    refine segment_subset_convexHull ?_ ?_ hwseg <;> rw [image_cutOff]
    · exact ⟨0, Nat.zero_le k, rfl⟩
    · exact ⟨k, le_refl k, rfl⟩
  have hwB : w ∈ B := by
    refine segment_subset_convexHull ?_ ?_ hwseg <;> rw [hp.image_cutOff_shift (by omega)]
    · exact .inr rfl
    · exact .inl ⟨k, ⟨le_rfl, by omega⟩, rfl⟩
  rcases segment_subset_segment_union hwyz hxyz with h | h
  · exact .inl ((convex_convexHull ℝ _).segment_subset hy hwA h)
  · exact .inr ((convex_convexHull ℝ _).segment_subset hwB hz h)

/-- **The parts meet in the chord.** -/
theorem hullOf_inter (hk : 2 ≤ k) (hkm : k + 2 ≤ m) :
    hullOf (k + 1) (Plane.cutOff p k) ∩
        hullOf (m - k + 1) (Plane.cutOff (fun l => p (k + l)) (m - k)) =
      segment ℝ (p 0) (p k) := by
  refine Subset.antisymm (fun x hx => ?_) (subset_inter ?_ ?_)
  · exact hp.mem_segment_of_chordSide_eq_zero hk hkm
      (hp.hullOf_union hk hkm ▸ .inl hx.1)
      (le_antisymm ((hp.chordSide_parts hk hkm).1 x hx.1) ((hp.chordSide_parts hk hkm).2 x hx.2))
  · refine segment_subset_convexHull ?_ ?_ <;> rw [image_cutOff]
    · exact ⟨0, Nat.zero_le k, rfl⟩
    · exact ⟨k, le_refl k, rfl⟩
  · refine segment_subset_convexHull ?_ ?_ <;> rw [hp.image_cutOff_shift (by omega)]
    · exact .inr rfl
    · exact .inl ⟨k, ⟨le_rfl, by omega⟩, rfl⟩

end IsConvexPosition

end LowDimensionalTopology.Tower.Plane
