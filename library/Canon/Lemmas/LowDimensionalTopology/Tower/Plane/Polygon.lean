/-
Simple closed polygons in the plane.
-/
import Canon.Lemmas.Jordan.ArcChain
import Canon.Lemmas.Jordan.Theta

/-!
# Simple closed polygons in the plane

The vertices of a polygon with `m` vertices are numbered by all natural numbers with period `m`.
A simple polygon is a Jordan curve; a segment inside it between two vertices cuts off a simple
polygon with fewer vertices, whose inside is inside the first.

## Main definitions

* `LowDimensionalTopology.Tower.Plane.IsSimple`, `chain`, `cutOff`.

## Main results

* `LowDimensionalTopology.Tower.Plane.IsSimple.isJordanCurve`.
* `LowDimensionalTopology.Tower.Plane.IsSimple.cutOff`, `inside_cutOff_subset`.
-/

open Set Jordan

noncomputable section

namespace LowDimensionalTopology.Tower.Plane

/-- The point at a parameter of an edge of a polygon. -/
def edgeAt (v : ℕ → ℂ) (j : ℕ) (s : ℝ) : ℂ :=
  (1 - s) • v j + s • v (j + 1)

/-- A simple closed polygon with `m` vertices. -/
structure IsSimple (m : ℕ) (v : ℕ → ℂ) : Prop where
  /-- There are at least three vertices. -/
  three_le : 3 ≤ m
  /-- The numbering has period `m`. -/
  periodic : ∀ j, v (j + m) = v j
  /-- The half open edges meet nowhere. -/
  eq_of_edgeAt : ∀ a < m, ∀ b < m, ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1,
    edgeAt v a s = edgeAt v b t → a = b ∧ s = t

/-- The edges with numbers in `[i, j)`. -/
def chain (v : ℕ → ℂ) (i j : ℕ) : Set ℂ :=
  ⋃ l ∈ Ico i j, segment ℝ (v l) (v (l + 1))

/-- The polygon cut off by a segment from the vertex `0` to the vertex `k`. -/
def cutOff (v : ℕ → ℂ) (k : ℕ) : ℕ → ℂ :=
  fun j => v (j % (k + 1))

variable {v : ℕ → ℂ} {m i j k : ℕ}

/-- The points of a chain of edges. -/
theorem mem_chain {x : ℂ} :
    x ∈ chain v i j ↔ ∃ l, i ≤ l ∧ l < j ∧ x ∈ segment ℝ (v l) (v (l + 1)) := by
  simp [chain, and_assoc]

/-- A chain with one more edge. -/
theorem chain_succ (h : i ≤ j) :
    chain v i (j + 1) = chain v i j ∪ segment ℝ (v j) (v (j + 1)) := by
  ext x
  simp only [mem_union, mem_chain]
  constructor
  · rintro ⟨l, h₁, h₂, hx⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 h₂ with h₂ | rfl
    exacts [.inl ⟨l, h₁, h₂, hx⟩, .inr hx]
  · rintro (⟨l, h₁, h₂, hx⟩ | hx)
    exacts [⟨l, h₁, h₂.trans j.lt_succ_self, hx⟩, ⟨j, h, j.lt_succ_self, hx⟩]

/-- Two chains one after the other. -/
theorem chain_union (h₁ : i ≤ j) (h₂ : j ≤ k) : chain v i j ∪ chain v j k = chain v i k := by
  ext x
  simp only [mem_union, mem_chain]
  constructor
  · rintro (⟨l, a, b, hx⟩ | ⟨l, a, b, hx⟩)
    exacts [⟨l, a, b.trans_le h₂, hx⟩, ⟨l, h₁.trans a, b, hx⟩]
  · rintro ⟨l, a, b, hx⟩
    rcases lt_or_ge l j with h | h
    exacts [.inl ⟨l, a, h, hx⟩, .inr ⟨l, h, b, hx⟩]

/-- The chains of the renumbered vertices. -/
theorem chain_shift (a b : ℕ) : chain (fun l => v (i + l)) a b = chain v (i + a) (i + b) := by
  ext x
  simp only [mem_chain]
  constructor
  · rintro ⟨l, h₁, h₂, hx⟩
    exact ⟨i + l, by omega, by omega, hx⟩
  · rintro ⟨l, h₁, h₂, hx⟩
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ l by omega)
    exact ⟨l, by omega, by omega, hx⟩

/-- The vertices of a chain. -/
theorem vertex_mem_chain {l : ℕ} (h₁ : i ≤ l) (h₂ : l < j) : v l ∈ chain v i j :=
  mem_chain.2 ⟨l, h₁, h₂, left_mem_segment ℝ _ _⟩

/-- A chain is compact. -/
theorem isCompact_chain : IsCompact (chain v i j) :=
  (finite_Ico i j).isCompact_biUnion fun l _ => by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous

namespace IsSimple

variable (hv : IsSimple m v)

include hv

/-- The numbering modulo the period. -/
theorem apply_mod (j : ℕ) : v (j % m) = v j := by
  have key : ∀ q r, v (r + q * m) = v r := fun q => by
    induction q with
    | zero => simp
    | succ q ih => intro r; rw [Nat.succ_mul, ← add_assoc, hv.periodic, ih]
  conv_rhs => rw [← Nat.mod_add_div j m, mul_comm, key]

/-- The numbering only matters modulo the period. -/
theorem apply_congr {a b : ℕ} (h : a % m = b % m) : v a = v b := by
  rw [← hv.apply_mod a, h, hv.apply_mod]

/-- Half open edges with any numbers. -/
theorem eq_of_edgeAt' {a b : ℕ} {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
    (h : edgeAt v a s = edgeAt v b t) : a % m = b % m ∧ s = t := by
  have hm : 0 < m := by have := hv.three_le; omega
  refine hv.eq_of_edgeAt _ (Nat.mod_lt _ hm) _ (Nat.mod_lt _ hm) s hs t ht ?_
  have key : ∀ a r, edgeAt v (a % m) r = edgeAt v a r := fun a r => by
    rw [edgeAt, edgeAt, hv.apply_mod, hv.apply_congr (Nat.mod_add_mod a m 1)]
  rw [key, key, h]

/-- Different vertices lie at different points. -/
theorem mod_eq_of_apply_eq {a b : ℕ} (h : v a = v b) : a % m = b % m :=
  (hv.eq_of_edgeAt' (a := a) (b := b) ⟨le_rfl, one_pos⟩ ⟨le_rfl, one_pos⟩
    (by simpa [edgeAt] using h)).1

/-- An edge has two ends. -/
theorem apply_ne_succ (a : ℕ) : v a ≠ v (a + 1) := fun h => by
  have h' : edgeAt v a (1 / 2) = edgeAt v a 0 := by
    simp only [edgeAt, ← h, ← add_smul, sub_add_cancel]
  have := (hv.eq_of_edgeAt' ⟨by norm_num, by norm_num⟩ ⟨le_rfl, one_pos⟩ h').2
  norm_num at this

/-- Two edges meet only at a common end. -/
theorem eq_vertex_of_mem {a b : ℕ} {x : ℂ} (hab : a % m ≠ b % m)
    (ha : x ∈ segment ℝ (v a) (v (a + 1))) (hb : x ∈ segment ℝ (v b) (v (b + 1))) :
    x = v b ∧ (a + 1) % m = b % m ∨ x = v a ∧ (b + 1) % m = a % m := by
  obtain ⟨p, s, hp, hs, hps, rfl⟩ := ha
  obtain rfl : p = 1 - s := by linarith
  obtain ⟨q, t, hq, ht, hqt, e⟩ := hb
  obtain rfl : q = 1 - t := by linarith
  rcases lt_or_eq_of_le (show s ≤ 1 by linarith) with hs1 | rfl
  · rcases lt_or_eq_of_le (show t ≤ 1 by linarith) with ht1 | rfl
    · exact absurd (hv.eq_of_edgeAt' ⟨hs, hs1⟩ ⟨ht, ht1⟩ e.symm).1 hab
    · obtain ⟨h₁, rfl⟩ := hv.eq_of_edgeAt' (a := b + 1) (b := a) ⟨le_rfl, one_pos⟩ ⟨hs, hs1⟩
        (by simpa [edgeAt] using e)
      exact .inr ⟨by simp, h₁⟩
  · rcases lt_or_eq_of_le (show t ≤ 1 by linarith) with ht1 | rfl
    · obtain ⟨h₁, rfl⟩ := hv.eq_of_edgeAt' (a := a + 1) (b := b) ⟨le_rfl, one_pos⟩ ⟨ht, ht1⟩
        (by simpa [edgeAt] using e.symm)
      exact .inl ⟨by simpa using e.symm, h₁⟩
    · exact absurd (Nat.ModEq.add_right_cancel' 1
        (hv.mod_eq_of_apply_eq (a := a + 1) (b := b + 1) (by simpa using e.symm))) hab

/-- The vertices may be numbered from any of them. -/
theorem shift (i : ℕ) : IsSimple m fun l => v (i + l) where
  three_le := hv.three_le
  periodic l := by simp only [← add_assoc, hv.periodic]
  eq_of_edgeAt a ha b hb s hs t ht e := by
    obtain ⟨h₁, h₂⟩ := hv.eq_of_edgeAt' (a := i + a) (b := i + b) hs ht
      (by simpa [edgeAt, add_assoc] using e)
    refine ⟨?_, h₂⟩
    have := Nat.ModEq.add_left_cancel' i h₁
    rwa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-- Any `m` successive edges are all of them. -/
theorem chain_period (i : ℕ) : chain v i (i + m) = chain v 0 m := by
  have hm : 0 < m := by have := hv.three_le; omega
  have hedge : ∀ a b, a % m = b % m →
      segment ℝ (v a) (v (a + 1)) = segment ℝ (v b) (v (b + 1)) := fun a b h => by
    rw [hv.apply_congr h, hv.apply_congr (Nat.ModEq.add_right 1 h)]
  ext x
  simp only [mem_chain]
  constructor
  · rintro ⟨l, -, -, hx⟩
    exact ⟨l % m, Nat.zero_le _, Nat.mod_lt _ hm, by rwa [hedge (l % m) l (Nat.mod_mod _ _)]⟩
  · rintro ⟨l, -, hl, hx⟩
    refine ⟨i + (l + m - i % m) % m, by omega, by have := Nat.mod_lt (l + m - i % m) hm; omega, ?_⟩
    rwa [hedge _ l]
    have := Nat.mod_lt i hm
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod, show i % m + (l + m - i % m) = l + m by omega,
      Nat.add_mod_right]

/-- Fewer than `m` successive edges form an arc. -/
theorem isArc_chain (hij : i < j) (hj : j < i + m) : IsArc (chain v i j) (v i) (v j) := by
  induction j, hij using Nat.le_induction with
  | base =>
    rw [show chain v i (i + 1) = segment ℝ (v i) (v (i + 1)) by
      rw [chain_succ le_rfl]; simp [chain]]
    exact isArc_segment (hv.apply_ne_succ i)
  | succ j hij ih =>
    rw [chain_succ (by omega)]
    refine (ih (by omega)).union (isArc_segment (hv.apply_ne_succ j)) ?_
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨(ih (by omega)).right_mem,
      left_mem_segment ℝ _ _⟩)
    rintro x ⟨hx, hx'⟩
    obtain ⟨l, hil, hlj, hl⟩ := mem_chain.1 hx
    have hne : ∀ a b, i ≤ a → a < b → b < i + m → a % m ≠ b % m := fun a b ha hab hb h => by
      have h' : (a : ℕ) ≡ b [MOD m] := h
      have := (Nat.modEq_iff_dvd' hab.le).1 h'
      exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
    rcases hv.eq_vertex_of_mem (hne l j hil hlj (by omega)) hl hx' with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · exact absurd h.symm (hne l (j + 1) hil (by omega) (by omega))

/-- The two chains between two vertices meet in these only. -/
theorem chain_inter_chain (hk : 0 < k) (hkm : k < m) :
    chain v 0 k ∩ chain v k m = {v 0, v k} := by
  have h0 : v m = v 0 := by simpa using hv.periodic 0
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨hx, hx'⟩
    obtain ⟨l, -, hl, hxl⟩ := mem_chain.1 hx
    obtain ⟨l', hl₁, hl₂, hxl'⟩ := mem_chain.1 hx'
    have hlm : l % m = l := Nat.mod_eq_of_lt (by omega)
    rcases hv.eq_vertex_of_mem (by rw [hlm, Nat.mod_eq_of_lt hl₂]; omega) hxl hxl' with
      ⟨rfl, h⟩ | ⟨rfl, h⟩
    · rw [Nat.mod_eq_of_lt (show l + 1 < m by omega), Nat.mod_eq_of_lt hl₂] at h
      exact .inr (congrArg v (show l' = k by omega))
    · rcases Nat.lt_or_ge (l' + 1) m with h' | h'
      · rw [Nat.mod_eq_of_lt h', hlm] at h; omega
      · rw [show l' + 1 = m by omega, Nat.mod_self, hlm] at h
        exact .inl (congrArg v h.symm)
  · rintro x (rfl | rfl)
    · refine ⟨vertex_mem_chain le_rfl hk, mem_chain.2 ⟨m - 1, by omega, by omega, ?_⟩⟩
      rw [show m - 1 + 1 = m by omega, h0]
      exact right_mem_segment ℝ _ _
    · refine ⟨mem_chain.2 ⟨k - 1, Nat.zero_le _, by omega, ?_⟩, vertex_mem_chain le_rfl hkm⟩
      rw [show k - 1 + 1 = k by omega]
      exact right_mem_segment ℝ _ _

/-- A simple polygon is a Jordan curve. -/
theorem isJordanCurve : IsJordanCurve (chain v 0 m) := by
  have h3 := hv.three_le
  have h0 : v m = v 0 := by simpa using hv.periodic 0
  rw [← chain_union (Nat.zero_le 1) (show 1 ≤ m by omega)]
  exact (hv.isArc_chain Nat.zero_lt_one (by omega)).isJordanCurve_union
    (h0 ▸ hv.isArc_chain (show 1 < m by omega) (by omega))
    (hv.chain_inter_chain Nat.zero_lt_one (by omega))

/-- The period may start anywhere. -/
theorem vertex_mem (l : ℕ) : v l ∈ chain v 0 m :=
  hv.chain_period l ▸ vertex_mem_chain le_rfl (by have := hv.three_le; omega)

section CutOff

variable (hk : 2 ≤ k) (hkm : k + 2 ≤ m)
  (hd : Disjoint (openSegment ℝ (v 0) (v k)) (chain v 0 m))

include hk hkm hd

/-- **The part cut off is a simple polygon.** -/
theorem cutOff : IsSimple (k + 1) (cutOff v k) where
  three_le := by omega
  periodic l := by simp [Plane.cutOff]
  eq_of_edgeAt a ha b hb s hs t ht e := by
    have hlow : ∀ a < k, ∀ r, edgeAt (Plane.cutOff v k) a r = edgeAt v a r := fun a ha r => by
      simp [edgeAt, Plane.cutOff, Nat.mod_eq_of_lt (show a < k + 1 by omega),
        Nat.mod_eq_of_lt (show a + 1 < k + 1 by omega)]
    have hlast : ∀ r : ℝ, edgeAt (Plane.cutOff v k) k r = (1 - r) • v k + r • v 0 := fun r => by
      simp [edgeAt, Plane.cutOff]
    have hmix : ∀ a < k, ∀ r ∈ Ico (0 : ℝ) 1, ∀ q ∈ Ico (0 : ℝ) 1,
        edgeAt v a r ≠ (1 - q) • v k + q • v 0 := fun a ha r hr q hq h => by
      rcases eq_or_lt_of_le hq.1 with rfl | hq0
      · have := (hv.eq_of_edgeAt a (by omega) k (by omega) r hr 0 ⟨le_rfl, one_pos⟩
          (by simpa [edgeAt] using h)).1
        omega
      · have h₁ : edgeAt v a r ∈ openSegment ℝ (v 0) (v k) := by
          rw [openSegment_symm, h]
          exact ⟨1 - q, q, by linarith [hq.2], hq0, by ring, rfl⟩
        exact hd.le_bot ⟨h₁, mem_chain.2 ⟨a, Nat.zero_le _, by omega,
          1 - r, r, by linarith [hr.2], hr.1, by ring, rfl⟩⟩
    rcases Nat.lt_or_ge a k with ha' | ha' <;> rcases Nat.lt_or_ge b k with hb' | hb'
    · rw [hlow a ha', hlow b hb'] at e
      exact hv.eq_of_edgeAt a (by omega) b (by omega) s hs t ht e
    · obtain rfl : b = k := by omega
      rw [hlow a ha', hlast] at e
      exact absurd e (hmix a ha' s hs t ht)
    · obtain rfl : a = k := by omega
      rw [hlow b hb', hlast] at e
      exact absurd e.symm (hmix b hb' t ht s hs)
    · obtain rfl : a = k := by omega
      have hb_eq : b = a := by omega
      subst hb_eq
      rw [hlast, hlast, ← sub_eq_zero] at e
      refine ⟨rfl, ?_⟩
      have hne : v 0 - v b ≠ 0 := sub_ne_zero.2 fun h => by
        have := hv.mod_eq_of_apply_eq h
        rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at this
        omega
      have h' : (s - t) • (v 0 - v b) = 0 := by
        rw [← e]
        simp only [smul_sub, sub_smul, one_smul]
        abel
      exact sub_eq_zero.1 ((smul_eq_zero.1 h').resolve_right hne)

omit hv hd hkm hk in
/-- The edges of the part cut off. -/
theorem chain_cutOff :
    chain (Plane.cutOff v k) 0 (k + 1) = chain v 0 k ∪ segment ℝ (v 0) (v k) := by
  rw [chain_succ (Nat.zero_le k)]
  congr 1
  · ext x
    simp only [mem_chain]
    refine exists_congr fun l => and_congr_right fun _ => and_congr_right fun hl => ?_
    simp [Plane.cutOff, Nat.mod_eq_of_lt (show l < k + 1 by omega),
      Nat.mod_eq_of_lt (show l + 1 < k + 1 by omega)]
  · simp [Plane.cutOff, segment_symm]

end CutOff

/-- **The inside of a part cut off from inside is inside.** -/
theorem inside_cutOff_subset (hk : 2 ≤ k) (hkm : k + 2 ≤ m)
    (hd : openSegment ℝ (v 0) (v k) ⊆ inside (chain v 0 m)) :
    inside (chain (Plane.cutOff v k) 0 (k + 1)) ⊆ inside (chain v 0 m) := by
  rw [chain_cutOff]
  have h0 : v m = v 0 := by simpa using hv.periodic 0
  have hne : v 0 ≠ v k := fun h => by
    have := hv.mod_eq_of_apply_eq h
    rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at this
    omega
  have hL : segment ℝ (v 0) (v k) ⊆ inside (chain v 0 m) ∪ {v 0, v k} := by
    rw [← insert_endpoints_openSegment]
    rintro x (rfl | rfl | hx)
    exacts [.inr (.inl rfl), .inr (.inr rfl), .inl (hd hx)]
  obtain ⟨-, -, -, h⟩ := inside_eq_union_of_crosscut hv.isJordanCurve
    (hv.isArc_chain (show 0 < k by omega) (by omega))
    ((h0 ▸ hv.isArc_chain (show k < m by omega) (by omega)).symm)
    (chain_union (Nat.zero_le k) (by omega)) (hv.chain_inter_chain (by omega) (by omega))
    (isArc_segment hne) hL
  exact h ▸ (subset_union_left.trans subset_union_left)

end IsSimple

end LowDimensionalTopology.Tower.Plane
