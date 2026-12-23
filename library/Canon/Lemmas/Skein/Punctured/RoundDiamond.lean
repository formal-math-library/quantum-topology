/-
The rounded diamond round the puncture.
-/
import Canon.Lemmas.Skein.Punctured.Round
import Canon.Lemmas.Skein.Punctured.Transverse
import Canon.Lemmas.Skein.Punctured.Diamond
import Canon.Lemmas.Skein.Punctured.CornerArc

/-!
# The rounded diamond

The rounded diamond is the diamond with corners `(± 1/2, 0)`, `(0, ± 1/2)` of the plane with its
sides trimmed at the corners and arcs in the corners in place of the trimmed parts.  It is compact
and connected, it lies in the open square `|x|, |y| < 1/2` off the lattice, and it is the union
of four connected pieces in the four open half planes, consecutive pieces having a side in
common.  Hence a lifted simple closed curve of the once-punctured torus which traces it has the
class of the loop round the puncture.

## Main results

* `Skein.Punctured.pClass_eq_punctureClass_of_four`: a lifted curve which traces a union of four
  connected pieces of the open square in the four open half planes, consecutive pieces meeting,
  has the class of the loop round the puncture.
* `Skein.Punctured.roundSet_facts`: the facts above on the rounded diamond.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein.Punctured

/-! ### Segments -/

/-- A segment is compact. -/
theorem isCompact_side (X ν : ℝ × ℝ) (a b : ℝ) : IsCompact (side X ν a b) :=
  isCompact_Icc.image (by fun_prop)

/-- A segment is connected. -/
theorem isConnected_side (X ν : ℝ × ℝ) {a b : ℝ} (hab : a ≤ b) : IsConnected (side X ν a b) :=
  (isConnected_Icc hab).image _ (Continuous.continuousOn (by fun_prop))

/-- The first end of a segment. -/
theorem left_mem_side (X ν : ℝ × ℝ) {a b : ℝ} (hab : a ≤ b) : X + a • ν ∈ side X ν a b :=
  ⟨a, left_mem_Icc.2 hab, rfl⟩

/-- A point with the coordinates of a point of a segment lies in the segment. -/
theorem mem_side_of_eq {X ν : ℝ × ℝ} {a b : ℝ} (r : ℝ) (hr : a ≤ r) (hr' : r ≤ b) {z : ℝ × ℝ}
    (h1 : z.1 = X.1 + r * ν.1) (h2 : z.2 = X.2 + r * ν.2) : z ∈ side X ν a b :=
  ⟨r, ⟨hr, hr'⟩, Prod.ext (by simp [h1]) (by simp [h2])⟩

/-- The coordinates of a point of a segment. -/
theorem exists_coord_of_mem_side {X ν : ℝ × ℝ} {a b : ℝ} {z : ℝ × ℝ} (hz : z ∈ side X ν a b) :
    ∃ r : ℝ, a ≤ r ∧ r ≤ b ∧ z.1 = X.1 + r * ν.1 ∧ z.2 = X.2 + r * ν.2 := by
  obtain ⟨r, ⟨hr, hr'⟩, rfl⟩ := hz
  exact ⟨r, hr, hr', by simp, by simp⟩

/-! ### Corner arcs -/

/-- The coordinates of a point of a corner arc: the point lies in the ball, and it is the apex
plus a combination of the directions of the rays with nonnegative coefficients of positive
sum. -/
theorem IsCornerArc.exists_coord {X ν ν' : ℝ × ℝ} {ρ : ℝ} {G Y : Set (ℝ × ℝ)} {t t' : ℝ}
    (h : IsCornerArc X ν ν' ρ G Y t t') {z : ℝ × ℝ} (hz : z ∈ Y) :
    |z.1 - X.1| < ρ ∧ |z.2 - X.2| < ρ ∧ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 < a + b ∧
      z.1 = X.1 + a * ν.1 + b * ν'.1 ∧ z.2 = X.2 + a * ν.2 + b * ν'.2 := by
  have h1 := h.subset_ball hz
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at h1
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h.cone z hz
  refine ⟨h1.1, h1.2, a, b, ha, hb, ?_, by simp, by simp⟩
  by_contra hneg
  exact hab ⟨by linarith, by linarith⟩

/-! ### Four pieces round the origin -/

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- A union of four connected sets of the open square `|x|, |y| < 1/2` which lie in the open half
planes `x > 0`, `y > 0`, `x < 0`, `y < 0`, each meeting the next and the last meeting the first,
is connected and misses the lattice, and a lifted simple closed curve of the punctured torus
which traces it has the class of the loop round the puncture. -/
theorem pClass_eq_punctureClass_of_four {S X₁ X₂ X₃ X₄ : Set (ℝ × ℝ)}
    (hS : S = X₁ ∪ X₂ ∪ X₃ ∪ X₄) (h₁ : IsConnected X₁) (h₂ : IsConnected X₂)
    (h₃ : IsConnected X₃) (h₄ : IsConnected X₄)
    (hX₁ : ∀ z ∈ X₁, 0 < z.1 ∧ |z.1| < 1 / 2 ∧ |z.2| < 1 / 2)
    (hX₂ : ∀ z ∈ X₂, 0 < z.2 ∧ |z.1| < 1 / 2 ∧ |z.2| < 1 / 2)
    (hX₃ : ∀ z ∈ X₃, z.1 < 0 ∧ |z.1| < 1 / 2 ∧ |z.2| < 1 / 2)
    (hX₄ : ∀ z ∈ X₄, z.2 < 0 ∧ |z.1| < 1 / 2 ∧ |z.2| < 1 / 2)
    (h₁₂ : (X₁ ∩ X₂).Nonempty) (h₂₃ : (X₂ ∩ X₃).Nonempty) (h₃₄ : (X₃ ∩ X₄).Nonempty)
    (h₄₁ : (X₄ ∩ X₁).Nonempty) :
    IsConnected S ∧ (∀ z ∈ S, |z.1| < 1 / 2 ∧ |z.2| < 1 / 2) ∧ (∀ z ∈ S, z ∉ lattice) ∧
      ∀ (c : ℝ → ℝ × ℝ) (w : ℤ × ℤ), IsPLoop c w → Set.range c = S →
        pClass o' R A ![c] = punctureClass o' R A := by
  have hsq : ∀ z ∈ S, |z.1| < 1 / 2 ∧ |z.2| < 1 / 2 := by
    intro z hz
    rw [hS] at hz
    rcases hz with ((hz | hz) | hz) | hz
    · exact (hX₁ z hz).2
    · exact (hX₂ z hz).2
    · exact (hX₃ z hz).2
    · exact (hX₄ z hz).2
  refine ⟨?_, hsq, ?_, ?_⟩
  · rw [hS]
    exact ((h₁.union h₁₂ h₂).union (h₂₃.mono (inter_subset_inter_left _ subset_union_right))
      h₃).union (h₃₄.mono (inter_subset_inter_left _ subset_union_right)) h₄
  · -- a lattice point of the open square is the origin
    intro z hz hl
    obtain ⟨⟨m, hm⟩, ⟨k, hk⟩⟩ := mem_lattice_iff_exists_int.1 hl
    obtain ⟨h1, h2⟩ := hsq z hz
    rw [hm, abs_lt] at h1
    rw [hk, abs_lt] at h2
    have hm0 : m = 0 := by
      have ha : (-1 : ℝ) < m := by linarith
      have hb : (m : ℝ) < 1 := by linarith
      have ha' : (-1 : ℤ) < m := by exact_mod_cast ha
      have hb' : m < 1 := by exact_mod_cast hb
      omega
    have hk0 : k = 0 := by
      have ha : (-1 : ℝ) < k := by linarith
      have hb : (k : ℝ) < 1 := by linarith
      have ha' : (-1 : ℤ) < k := by exact_mod_cast ha
      have hb' : k < 1 := by exact_mod_cast hb
      omega
    rw [hm0, Int.cast_zero] at hm
    rw [hk0, Int.cast_zero] at hk
    rw [hS] at hz
    rcases hz with ((hz | hz) | hz) | hz
    · exact absurd (hX₁ z hz).1 (by rw [hm]; exact lt_irrefl 0)
    · exact absurd (hX₂ z hz).1 (by rw [hk]; exact lt_irrefl 0)
    · exact absurd (hX₃ z hz).1 (by rw [hm]; exact lt_irrefl 0)
    · exact absurd (hX₄ z hz).1 (by rw [hk]; exact lt_irrefl 0)
  · intro c w hc hrange
    have s₁ : X₁ ⊆ S := hS ▸ fun z hz => Or.inl (Or.inl (Or.inl hz))
    have s₂ : X₂ ⊆ S := hS ▸ fun z hz => Or.inl (Or.inl (Or.inr hz))
    have s₃ : X₃ ⊆ S := hS ▸ fun z hz => Or.inl (Or.inr hz)
    have s₄ : X₄ ⊆ S := hS ▸ fun z hz => Or.inr hz
    exact hc.pClass_eq_punctureClass_of_round o' R A (fun s => hsq _ (hrange ▸ mem_range_self s))
      h₁.isPreconnected h₂.isPreconnected h₃.isPreconnected h₄.isPreconnected
      (fun z hz => ⟨hrange ▸ s₁ hz, (hX₁ z hz).1⟩) (fun z hz => ⟨hrange ▸ s₂ hz, (hX₂ z hz).1⟩)
      (fun z hz => ⟨hrange ▸ s₃ hz, (hX₃ z hz).1⟩) (fun z hz => ⟨hrange ▸ s₄ hz, (hX₄ z hz).1⟩)
      h₁₂ h₂₃ h₃₄ h₄₁

/-! ### The four pieces of the rounded diamond -/

/-- The right piece of the rounded diamond: the arc in the corner `(1/2, 0)` and the two trimmed
sides which end on it. -/
theorem roundSet_right {G Y : Set (ℝ × ℝ)} {t t' a b : ℝ}
    (hY : IsCornerArc (1 / 2, 0) (-1, 1) (-1, -1) (1 / 8) G Y t t')
    (ha : 0 < a) (ha' : a < 1 / 8) (hb : 0 < b) (hb' : b < 1 / 8) :
    IsConnected (Y ∪ side (1 / 2, 0) (-1, 1) t (1 / 2 - a) ∪
        side (0, -1 / 2) (1, 1) b (1 / 2 - t')) ∧
      ∀ z ∈ Y ∪ side (1 / 2, 0) (-1, 1) t (1 / 2 - a) ∪ side (0, -1 / 2) (1, 1) b (1 / 2 - t'),
        0 < z.1 ∧ |z.1| < 1 / 2 ∧ |z.2| < 1 / 2 := by
  have p := hY.pos
  have p' := hY.pos'
  have l : t < 1 / 8 := hY.lt (by norm_num)
  have l' : t' < 1 / 8 := hY.lt' (by norm_num)
  have e : t ≤ 1 / 2 - a := by linarith
  have e' : b ≤ 1 / 2 - t' := by linarith
  have m : (Y ∩ side (1 / 2, 0) (-1, 1) t (1 / 2 - a)).Nonempty :=
    ⟨_, hY.mem, left_mem_side _ _ e⟩
  have m' : ((Y ∪ side (1 / 2, 0) (-1, 1) t (1 / 2 - a)) ∩
      side (0, -1 / 2) (1, 1) b (1 / 2 - t')).Nonempty :=
    ⟨_, Or.inl hY.mem', mem_side_of_eq (1 / 2 - t') e' le_rfl
      (by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring)
      (by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring)⟩
  refine ⟨(hY.isConnected.union m (isConnected_side _ _ e)).union m' (isConnected_side _ _ e'),
    ?_⟩
  · rintro z ((hz | hz) | hz)
    · obtain ⟨h1, h2, u, v, hu, hv, huv, e1, e2⟩ := hY.exists_coord hz
      have h1' := abs_lt.1 h1
      have h2' := abs_lt.1 h2
      simp only at h1' h2' e1 e2
      rw [abs_lt, abs_lt]
      refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · obtain ⟨r, hr, hr', e1, e2⟩ := exists_coord_of_mem_side hz
      simp only at e1 e2
      rw [abs_lt, abs_lt]
      refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · obtain ⟨r, hr, hr', e1, e2⟩ := exists_coord_of_mem_side hz
      simp only at e1 e2
      rw [abs_lt, abs_lt]
      refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The upper piece of the rounded diamond: the arc in the corner `(0, 1/2)` and the two trimmed
sides which end on it. -/
theorem roundSet_top {G Y : Set (ℝ × ℝ)} {t t' a b : ℝ}
    (hY : IsCornerArc (0, 1 / 2) (1, -1) (-1, -1) (1 / 8) G Y t t')
    (ha : 0 < a) (ha' : a < 1 / 8) (hb : 0 < b) (hb' : b < 1 / 8) :
    IsConnected (Y ∪ side (1 / 2, 0) (-1, 1) a (1 / 2 - t) ∪
        side (0, 1 / 2) (-1, -1) t' (1 / 2 - b)) ∧
      ∀ z ∈ Y ∪ side (1 / 2, 0) (-1, 1) a (1 / 2 - t) ∪ side (0, 1 / 2) (-1, -1) t' (1 / 2 - b),
        0 < z.2 ∧ |z.1| < 1 / 2 ∧ |z.2| < 1 / 2 := by
  have p := hY.pos
  have p' := hY.pos'
  have l : t < 1 / 8 := hY.lt (by norm_num)
  have l' : t' < 1 / 8 := hY.lt' (by norm_num)
  have e : a ≤ 1 / 2 - t := by linarith
  have e' : t' ≤ 1 / 2 - b := by linarith
  have m : (Y ∩ side (1 / 2, 0) (-1, 1) a (1 / 2 - t)).Nonempty :=
    ⟨_, hY.mem, mem_side_of_eq (1 / 2 - t) e le_rfl
      (by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring)
      (by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring)⟩
  have m' : ((Y ∪ side (1 / 2, 0) (-1, 1) a (1 / 2 - t)) ∩
      side (0, 1 / 2) (-1, -1) t' (1 / 2 - b)).Nonempty :=
    ⟨_, Or.inl hY.mem', left_mem_side _ _ e'⟩
  refine ⟨(hY.isConnected.union m (isConnected_side _ _ e)).union m' (isConnected_side _ _ e'),
    ?_⟩
  · rintro z ((hz | hz) | hz)
    · obtain ⟨h1, h2, u, v, hu, hv, huv, e1, e2⟩ := hY.exists_coord hz
      have h1' := abs_lt.1 h1
      have h2' := abs_lt.1 h2
      simp only at h1' h2' e1 e2
      rw [abs_lt, abs_lt]
      refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · obtain ⟨r, hr, hr', e1, e2⟩ := exists_coord_of_mem_side hz
      simp only at e1 e2
      rw [abs_lt, abs_lt]
      refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · obtain ⟨r, hr, hr', e1, e2⟩ := exists_coord_of_mem_side hz
      simp only at e1 e2
      rw [abs_lt, abs_lt]
      refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The left piece of the rounded diamond: the translate to the corner `(-1/2, 0)` of the arc
in the corner `(1/2, 0)`, and the two trimmed sides which end on it. -/
theorem roundSet_left {G Y : Set (ℝ × ℝ)} {t t' a b : ℝ}
    (hY : IsCornerArc (1 / 2, 0) (1, -1) (1, 1) (1 / 8) G Y t t')
    (ha : 0 < a) (ha' : a < 1 / 8) (hb : 0 < b) (hb' : b < 1 / 8) :
    IsConnected ((fun z : ℝ × ℝ => z - (1, 0)) '' Y ∪ side (0, 1 / 2) (-1, -1) a (1 / 2 - t') ∪
        side (-1 / 2, 0) (1, -1) t (1 / 2 - b)) ∧
      ∀ z ∈ (fun z : ℝ × ℝ => z - (1, 0)) '' Y ∪ side (0, 1 / 2) (-1, -1) a (1 / 2 - t') ∪
          side (-1 / 2, 0) (1, -1) t (1 / 2 - b),
        z.1 < 0 ∧ |z.1| < 1 / 2 ∧ |z.2| < 1 / 2 := by
  have p := hY.pos
  have p' := hY.pos'
  have l : t < 1 / 8 := hY.lt (by norm_num)
  have l' : t' < 1 / 8 := hY.lt' (by norm_num)
  have e : a ≤ 1 / 2 - t' := by linarith
  have e' : t ≤ 1 / 2 - b := by linarith
  have hc : IsConnected ((fun z : ℝ × ℝ => z - (1, 0)) '' Y) :=
    hY.isConnected.image _ (Continuous.continuousOn (by fun_prop))
  have m : ((fun z : ℝ × ℝ => z - (1, 0)) '' Y ∩
      side (0, 1 / 2) (-1, -1) a (1 / 2 - t')).Nonempty :=
    ⟨_, mem_image_of_mem _ hY.mem', mem_side_of_eq (1 / 2 - t') e le_rfl
      (by simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring)
      (by simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring)⟩
  have m' : (((fun z : ℝ × ℝ => z - (1, 0)) '' Y ∪ side (0, 1 / 2) (-1, -1) a (1 / 2 - t')) ∩
      side (-1 / 2, 0) (1, -1) t (1 / 2 - b)).Nonempty :=
    ⟨_, Or.inl (mem_image_of_mem _ hY.mem), mem_side_of_eq t le_rfl e'
      (by simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring)
      (by simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring)⟩
  refine ⟨(hc.union m (isConnected_side _ _ e)).union m' (isConnected_side _ _ e'), ?_⟩
  · rintro z ((⟨z, hz, rfl⟩ | hz) | hz)
    · obtain ⟨h1, h2, u, v, hu, hv, huv, e1, e2⟩ := hY.exists_coord hz
      have h1' := abs_lt.1 h1
      have h2' := abs_lt.1 h2
      simp only [Prod.fst_sub, Prod.snd_sub] at h1' h2' e1 e2 ⊢
      rw [abs_lt, abs_lt]
      refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · obtain ⟨r, hr, hr', e1, e2⟩ := exists_coord_of_mem_side hz
      simp only at e1 e2
      rw [abs_lt, abs_lt]
      refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · obtain ⟨r, hr, hr', e1, e2⟩ := exists_coord_of_mem_side hz
      simp only at e1 e2
      rw [abs_lt, abs_lt]
      refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The lower piece of the rounded diamond: the translate to the corner `(0, -1/2)` of the arc
in the corner `(0, 1/2)`, and the two trimmed sides which end on it. -/
theorem roundSet_bottom {G Y : Set (ℝ × ℝ)} {t t' a b : ℝ}
    (hY : IsCornerArc (0, 1 / 2) (-1, 1) (1, 1) (1 / 8) G Y t t')
    (ha : 0 < a) (ha' : a < 1 / 8) (hb : 0 < b) (hb' : b < 1 / 8) :
    IsConnected ((fun z : ℝ × ℝ => z - (0, 1)) '' Y ∪ side (-1 / 2, 0) (1, -1) a (1 / 2 - t) ∪
        side (0, -1 / 2) (1, 1) t' (1 / 2 - b)) ∧
      ∀ z ∈ (fun z : ℝ × ℝ => z - (0, 1)) '' Y ∪ side (-1 / 2, 0) (1, -1) a (1 / 2 - t) ∪
          side (0, -1 / 2) (1, 1) t' (1 / 2 - b),
        z.2 < 0 ∧ |z.1| < 1 / 2 ∧ |z.2| < 1 / 2 := by
  have p := hY.pos
  have p' := hY.pos'
  have l : t < 1 / 8 := hY.lt (by norm_num)
  have l' : t' < 1 / 8 := hY.lt' (by norm_num)
  have e : a ≤ 1 / 2 - t := by linarith
  have e' : t' ≤ 1 / 2 - b := by linarith
  have hc : IsConnected ((fun z : ℝ × ℝ => z - (0, 1)) '' Y) :=
    hY.isConnected.image _ (Continuous.continuousOn (by fun_prop))
  have m : ((fun z : ℝ × ℝ => z - (0, 1)) '' Y ∩
      side (-1 / 2, 0) (1, -1) a (1 / 2 - t)).Nonempty :=
    ⟨_, mem_image_of_mem _ hY.mem, mem_side_of_eq (1 / 2 - t) e le_rfl
      (by simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring)
      (by simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring)⟩
  have m' : (((fun z : ℝ × ℝ => z - (0, 1)) '' Y ∪ side (-1 / 2, 0) (1, -1) a (1 / 2 - t)) ∩
      side (0, -1 / 2) (1, 1) t' (1 / 2 - b)).Nonempty :=
    ⟨_, Or.inl (mem_image_of_mem _ hY.mem'), mem_side_of_eq t' le_rfl e'
      (by simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring)
      (by simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring)⟩
  refine ⟨(hc.union m (isConnected_side _ _ e)).union m' (isConnected_side _ _ e'), ?_⟩
  · rintro z ((⟨z, hz, rfl⟩ | hz) | hz)
    · obtain ⟨h1, h2, u, v, hu, hv, huv, e1, e2⟩ := hY.exists_coord hz
      have h1' := abs_lt.1 h1
      have h2' := abs_lt.1 h2
      simp only [Prod.fst_sub, Prod.snd_sub] at h1' h2' e1 e2 ⊢
      rw [abs_lt, abs_lt]
      refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · obtain ⟨r, hr, hr', e1, e2⟩ := exists_coord_of_mem_side hz
      simp only at e1 e2
      rw [abs_lt, abs_lt]
      refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · obtain ⟨r, hr, hr', e1, e2⟩ := exists_coord_of_mem_side hz
      simp only at e1 e2
      rw [abs_lt, abs_lt]
      refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-! ### The rounded diamond -/

/-- The rounded diamond is compact and connected, lies in the open square off the
lattice, and a lifted curve which traces it covers the loop round the puncture. -/
theorem roundSet_facts {G₁ G₃ Y₁ Y₂ Y₃ Y₄ : Set (ℝ × ℝ)} {t₁ t₁' t₂ t₂' t₃ t₃' t₄ t₄' : ℝ}
    (hY₁ : IsCornerArc (1 / 2, 0) (1, -1) (1, 1) (1 / 8) G₁ Y₁ t₁ t₁')
    (hY₂ : IsCornerArc (1 / 2, 0) (-1, 1) (-1, -1) (1 / 8) G₁ Y₂ t₂ t₂')
    (hY₃ : IsCornerArc (0, 1 / 2) (1, -1) (-1, -1) (1 / 8) G₃ Y₃ t₃ t₃')
    (hY₄ : IsCornerArc (0, 1 / 2) (-1, 1) (1, 1) (1 / 8) G₃ Y₄ t₄ t₄') :
    IsCompact (roundSet Y₁ Y₂ Y₃ Y₄ t₁ t₁' t₂ t₂' t₃ t₃' t₄ t₄') ∧
      IsConnected (roundSet Y₁ Y₂ Y₃ Y₄ t₁ t₁' t₂ t₂' t₃ t₃' t₄ t₄') ∧
      (∀ z ∈ roundSet Y₁ Y₂ Y₃ Y₄ t₁ t₁' t₂ t₂' t₃ t₃' t₄ t₄', |z.1| < 1 / 2 ∧ |z.2| < 1 / 2) ∧
      (∀ z ∈ roundSet Y₁ Y₂ Y₃ Y₄ t₁ t₁' t₂ t₂' t₃ t₃' t₄ t₄', z ∉ lattice) ∧
      ∀ (c : ℝ → ℝ × ℝ) (w : ℤ × ℤ), IsPLoop c w →
        Set.range c = roundSet Y₁ Y₂ Y₃ Y₄ t₁ t₁' t₂ t₂' t₃ t₃' t₄ t₄' →
        pClass o' R A ![c] = punctureClass o' R A := by
  have l₁ : t₁ < 1 / 8 := hY₁.lt (by norm_num)
  have l₁' : t₁' < 1 / 8 := hY₁.lt' (by norm_num)
  have l₂' : t₂' < 1 / 8 := hY₂.lt' (by norm_num)
  have l₂ : t₂ < 1 / 8 := hY₂.lt (by norm_num)
  have l₃ : t₃ < 1 / 8 := hY₃.lt (by norm_num)
  have l₃' : t₃' < 1 / 8 := hY₃.lt' (by norm_num)
  have l₄ : t₄ < 1 / 8 := hY₄.lt (by norm_num)
  have l₄' : t₄' < 1 / 8 := hY₄.lt' (by norm_num)
  obtain ⟨c₁, b₁⟩ := roundSet_right hY₂ hY₃.pos l₃ hY₄.pos' l₄'
  obtain ⟨c₂, b₂⟩ := roundSet_top hY₃ hY₂.pos l₂ hY₁.pos' l₁'
  obtain ⟨c₃, b₃⟩ := roundSet_left hY₁ hY₃.pos' l₃' hY₄.pos l₄
  obtain ⟨c₄, b₄⟩ := roundSet_bottom hY₄ hY₁.pos l₁ hY₂.pos' l₂'
  have hS₁ : (side (1 / 2, 0) (-1, 1) t₂ (1 / 2 - t₃)).Nonempty :=
    (isConnected_side _ _ (by linarith [hY₂.pos, hY₃.pos])).nonempty
  have hS₂ : (side (0, 1 / 2) (-1, -1) t₃' (1 / 2 - t₁')).Nonempty :=
    (isConnected_side _ _ (by linarith [hY₃.pos', hY₁.pos'])).nonempty
  have hS₃ : (side (-1 / 2, 0) (1, -1) t₁ (1 / 2 - t₄)).Nonempty :=
    (isConnected_side _ _ (by linarith [hY₁.pos, hY₄.pos])).nonempty
  have hS₄ : (side (0, -1 / 2) (1, 1) t₄' (1 / 2 - t₂')).Nonempty :=
    (isConnected_side _ _ (by linarith [hY₄.pos', hY₂.pos'])).nonempty
  have hunion : roundSet Y₁ Y₂ Y₃ Y₄ t₁ t₁' t₂ t₂' t₃ t₃' t₄ t₄' =
      (Y₂ ∪ side (1 / 2, 0) (-1, 1) t₂ (1 / 2 - t₃) ∪ side (0, -1 / 2) (1, 1) t₄' (1 / 2 - t₂')) ∪
        (Y₃ ∪ side (1 / 2, 0) (-1, 1) t₂ (1 / 2 - t₃) ∪
          side (0, 1 / 2) (-1, -1) t₃' (1 / 2 - t₁')) ∪
        ((fun z : ℝ × ℝ => z - (1, 0)) '' Y₁ ∪ side (0, 1 / 2) (-1, -1) t₃' (1 / 2 - t₁') ∪
          side (-1 / 2, 0) (1, -1) t₁ (1 / 2 - t₄)) ∪
        ((fun z : ℝ × ℝ => z - (0, 1)) '' Y₄ ∪ side (-1 / 2, 0) (1, -1) t₁ (1 / 2 - t₄) ∪
          side (0, -1 / 2) (1, 1) t₄' (1 / 2 - t₂')) := by
    ext z
    simp only [roundSet, mem_union]
    tauto
  refine ⟨?_, pClass_eq_punctureClass_of_four o' R A hunion c₁ c₂ c₃ c₄ b₁ b₂ b₃ b₄
    (hS₁.mono fun z hz => ⟨Or.inl (Or.inr hz), Or.inl (Or.inr hz)⟩)
    (hS₂.mono fun z hz => ⟨Or.inr hz, Or.inl (Or.inr hz)⟩)
    (hS₃.mono fun z hz => ⟨Or.inr hz, Or.inl (Or.inr hz)⟩)
    (hS₄.mono fun z hz => ⟨Or.inr hz, Or.inr hz⟩)⟩
  exact (((((((isCompact_side _ _ _ _).union (isCompact_side _ _ _ _)).union
    (isCompact_side _ _ _ _)).union (isCompact_side _ _ _ _)).union hY₂.isCompact).union
    (hY₁.isCompact.image (by fun_prop))).union hY₃.isCompact).union
    (hY₄.isCompact.image (by fun_prop))

end Skein.Punctured
