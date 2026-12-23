import Canon.Lemmas.Port.Manifold.PlaneCurves.Triangle

/-!
# Simple closed polygons and their cuts

A simple closed polygon is cut by a chord into two polygons; the windings add up.
-/

noncomputable section

open Complex Set Filter
open scoped Real Topology

namespace Port.PlanePolygon

/-- The sequence `P` is periodic of period `n` and its edges from `0` to `n - 1` meet only at
common vertices, so that the closed polygon is simple. -/
structure IsSimple (n : ℕ) (P : ℤ → ℂ) : Prop where
  three_le : 3 ≤ n
  periodic : ∀ i, P (i + n) = P i
  inj : ∀ i j : ℤ, 0 ≤ i → i < n → 0 ≤ j → j < n → ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1,
    pt P i s = pt P j t → i = j ∧ s = t

/-- The sum of the angles of `k` successive edges from the vertex `a`. -/
def arcSum (P : ℤ → ℂ) (a : ℤ) (k : ℕ) (q : ℂ) : ℝ :=
  ∑ i ∈ Finset.range k, angle (P (a + i)) (P (a + i + 1)) q

/-- The union of `k` successive edges from the vertex `a`. -/
def arc (P : ℤ → ℂ) (a : ℤ) (k : ℕ) : Set ℂ := ⋃ j ∈ Finset.range k, edge P (a + j)

/-- The polygon made of `k` successive edges from the vertex `a` and the chord that closes them. -/
def cut (P : ℤ → ℂ) (a : ℤ) (k : ℕ) (i : ℤ) : ℂ := P (a + i % ((k : ℤ) + 1))

/-- Membership of an arc of the polygon in terms of its edges. -/
lemma mem_arc {P : ℤ → ℂ} {a : ℤ} {k : ℕ} {q : ℂ} :
    q ∈ arc P a k ↔ ∃ j : ℤ, (0 ≤ j ∧ j < k) ∧ q ∈ edge P (a + j) := by
  simp only [arc, mem_iUnion, Finset.mem_range, exists_prop]
  refine ⟨fun ⟨j, hj, h⟩ => ⟨j, ⟨by positivity, by exact_mod_cast hj⟩, h⟩, ?_⟩
  rintro ⟨j, ⟨hj0, hjk⟩, h⟩
  lift j to ℕ using hj0
  exact ⟨j, by exact_mod_cast hjk, h⟩

namespace IsSimple

variable {n : ℕ} {P : ℤ → ℂ} (h : IsSimple n P)
include h

/-- The vertices repeat with the period of the polygon. -/
lemma apply_add_mul (i k : ℤ) : P (i + k * n) = P i := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [add_mul, one_mul, ← add_assoc, h.periodic, ih]
  | pred k ih =>
    have := h.periodic (i + (-(k : ℤ) - 1) * n)
    rw [show i + (-(k : ℤ) - 1) * n + n = i + -(k : ℤ) * n by ring, ih] at this
    exact this.symm

/-- A vertex depends only on its index modulo the period. -/
lemma apply_emod (i : ℤ) : P (i % (n : ℤ)) = P i := by
  rw [Int.emod_def, sub_eq_add_neg, mul_comm, ← neg_mul, h.apply_add_mul]

/-- A point of an edge depends only on the index modulo the period. -/
lemma pt_emod (i : ℤ) (s : ℝ) : pt P (i % (n : ℤ)) s = pt P i s := by
  rw [pt, pt, h.apply_emod, show i % (n : ℤ) + 1 = i + 1 + -(i / n) * n by
    rw [Int.emod_def]; ring, h.apply_add_mul]

/-- An edge depends only on its index modulo the period. -/
lemma edge_emod (i : ℤ) : edge P (i % (n : ℤ)) = edge P i :=
  image_congr fun s _ => h.pt_emod i s

/-- Indices congruent modulo the period give one vertex. -/
lemma apply_eq_apply_of_dvd {i j : ℤ} (hd : (n : ℤ) ∣ j - i) : P j = P i := by
  obtain ⟨c, hc⟩ := hd
  rw [show j = i + c * n by linarith, h.apply_add_mul]

/-- Indices congruent modulo the period give one edge. -/
lemma edge_eq_of_dvd {i j : ℤ} (hd : (n : ℤ) ∣ j - i) : edge P j = edge P i := by
  rw [← h.edge_emod j, ← h.edge_emod i]
  congr 1
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd hd)

/-- The boundary is the union of all edges. -/
lemma mem_boundary_iff {q : ℂ} : q ∈ boundary n P ↔ ∃ i : ℤ, q ∈ edge P i := by
  refine ⟨fun hq => ?_, fun ⟨i, hi⟩ => ?_⟩
  · obtain ⟨i, -, hi⟩ := mem_boundary.1 hq
    exact ⟨i, hi⟩
  · have hn : (n : ℤ) ≠ 0 := by have := h.three_le; omega
    exact mem_boundary.2 ⟨i % n, ⟨Int.emod_nonneg _ hn,
      Int.emod_lt_of_pos _ (by have := h.three_le; omega)⟩, by rwa [h.edge_emod]⟩

/-- Each edge lies in the boundary. -/
lemma edge_subset_boundary (i : ℤ) : edge P i ⊆ boundary n P :=
  fun _ hq => h.mem_boundary_iff.2 ⟨i, hq⟩

/-- In a simple polygon an edge parameter determines its point. -/
lemma pt_inj {i j : ℤ} {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
    (he : pt P i s = pt P j t) : (n : ℤ) ∣ j - i ∧ s = t := by
  have hpos : (0 : ℤ) < n := by have := h.three_le; omega
  rw [← h.pt_emod i, ← h.pt_emod j] at he
  obtain ⟨e, est⟩ := h.inj _ _ (Int.emod_nonneg _ hpos.ne') (Int.emod_lt_of_pos _ hpos)
    (Int.emod_nonneg _ hpos.ne') (Int.emod_lt_of_pos _ hpos) s hs t ht he
  exact ⟨Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 e.symm), est⟩

/-- In a simple polygon a vertex determines its index modulo the period. -/
lemma dvd_of_apply_eq {i j : ℤ} (he : P i = P j) : (n : ℤ) ∣ j - i :=
  (h.pt_inj (s := 0) (t := 0) (by simp) (by simp) (by simpa [pt] using he)).1

/-- Two edges meet only when they are equal or adjacent, and then at the common vertex. -/
lemma edge_inter {i j : ℤ} {q : ℂ} (hi : q ∈ edge P i) (hj : q ∈ edge P j) :
    (n : ℤ) ∣ j - i ∨ ((n : ℤ) ∣ j - (i + 1) ∧ q = P (i + 1)) ∨
      ((n : ℤ) ∣ j + 1 - i ∧ q = P i) := by
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hi
  obtain ⟨t, ⟨ht0, ht1⟩, he⟩ := hj
  have hend : ∀ k, pt P k 1 = pt P (k + 1) 0 := fun k => by simp [pt]
  rcases hs1.eq_or_lt with rfl | hs
  · rcases ht1.eq_or_lt with rfl | ht
    · left
      rw [hend, hend] at he
      have := (h.pt_inj (by simp) (by simp) he.symm).1
      simpa using this
    · right; left
      rw [hend i] at he
      obtain ⟨hd, rfl⟩ := h.pt_inj ⟨ht0, ht⟩ (by simp) he
      exact ⟨by simpa [neg_sub] using hd.neg_right, by simp [pt]⟩
  · rcases ht1.eq_or_lt with rfl | ht
    · right; right
      rw [hend j] at he
      obtain ⟨hd, e⟩ := h.pt_inj (by simp) ⟨hs0, hs⟩ he
      exact ⟨by simpa [neg_sub] using hd.neg_right, by simp [pt, ← e]⟩
    · left
      exact by simpa [neg_sub] using (h.pt_inj ⟨ht0, ht⟩ ⟨hs0, hs⟩ he).1.neg_right

/-- Renumbering the vertices by a translation keeps a polygon simple. -/
lemma shift (c : ℤ) : IsSimple n fun i => P (i + c) where
  three_le := h.three_le
  periodic i := by show P (i + n + c) = P (i + c); rw [show i + n + c = i + c + n by ring,
    h.periodic]
  inj i j hi0 hin hj0 hjn s hs t ht he := by
    have key : ∀ k r, pt (fun i => P (i + c)) k r = pt P (k + c) r := fun k r => by
      simp only [pt]; ring_nf
    rw [key, key] at he
    obtain ⟨⟨d, hd⟩, hst⟩ := h.pt_inj hs ht he
    have : d = 0 := by nlinarith
    exact ⟨by subst this; linarith, hst⟩

/-- The angle sum once round the polygon is its winding. -/
lemma arcSum_full (a : ℤ) (q : ℂ) : arcSum P a n q = winding n P q := by
  have key : ∀ a, arcSum P (a + 1) n q = arcSum P a n q := fun a => by
    have h1 : arcSum P (a + 1) n q + angle (P a) (P (a + 1)) q =
        arcSum P a n q + angle (P (a + n)) (P (a + n + 1)) q := by
      simp only [arcSum]
      rw [← Finset.sum_range_succ (fun i : ℕ => angle (P (a + i)) (P (a + i + 1)) q),
        Finset.sum_range_succ']
      simp [add_assoc, add_comm (1 : ℤ)]
    rw [h.periodic, show a + n + 1 = a + 1 + n by ring, h.periodic] at h1
    linarith
  have : arcSum P a n q = arcSum P 0 n q := by
    induction a using Int.induction_on with
    | zero => rfl
    | succ k ih => rw [key, ih]
    | pred k ih =>
      rw [← ih]
      simpa using (key (-(k : ℤ) - 1)).symm
  simpa [arcSum, winding] using this

end IsSimple

section Cut

variable {n : ℕ} {P : ℤ → ℂ} {a : ℤ} {k : ℕ}

/-- The vertices of a cut polygon are those of the arc. -/
lemma cut_apply {j : ℤ} (h0 : 0 ≤ j) (h1 : j ≤ k) : cut P a k j = P (a + j) := by
  rw [cut, Int.emod_eq_of_lt h0 (by omega)]

/-- The vertices of a cut polygon repeat with its period. -/
lemma cut_periodic (i : ℤ) : cut P a k (i + ((k + 1 : ℕ) : ℤ)) = cut P a k i := by
  simp [cut]

/-- A cut polygon returns to the start of the arc. -/
lemma cut_apply_succ : cut P a k ((k : ℤ) + 1) = P a := by simp [cut]

/-- The edges of a cut polygon other than the chord are parametrised as in the arc. -/
lemma pt_cut {j : ℤ} (h0 : 0 ≤ j) (h1 : j < k) (s : ℝ) :
    pt (cut P a k) j s = pt P (a + j) s := by
  rw [pt, pt, cut_apply h0 h1.le, cut_apply (by omega) (by omega), add_assoc]

/-- The chord of a cut polygon is parametrised linearly. -/
lemma pt_cut_chord (s : ℝ) :
    pt (cut P a k) k s = P (a + k) + (s : ℂ) * (P a - P (a + k)) := by
  rw [pt, cut_apply (by positivity) le_rfl, cut_apply_succ]

/-- The edges of a cut polygon other than the chord are edges of the arc. -/
lemma edge_cut {j : ℤ} (h0 : 0 ≤ j) (h1 : j < k) : edge (cut P a k) j = edge P (a + j) :=
  image_congr fun s _ => pt_cut h0 h1 s

/-- The last edge of a cut polygon is the chord. -/
lemma edge_cut_chord : edge (cut P a k) k = segment ℝ (P (a + k)) (P a) := by
  rw [edge_eq_segment, cut_apply (by positivity) le_rfl, cut_apply_succ]

/-- The boundary of a cut polygon is the arc with the chord. -/
lemma boundary_cut :
    boundary (k + 1) (cut P a k) = arc P a k ∪ segment ℝ (P (a + k)) (P a) := by
  ext q
  rw [mem_boundary, mem_union, mem_arc]
  constructor
  · rintro ⟨j, ⟨h0, h1⟩, hq⟩
    push_cast at h1
    rcases (Int.lt_add_one_iff.1 h1).lt_or_eq with h | h
    · exact .inl ⟨j, ⟨h0, h⟩, by rwa [edge_cut h0 h] at hq⟩
    · subst h
      exact .inr (by rwa [edge_cut_chord] at hq)
  · rintro (⟨j, ⟨h0, h1⟩, hq⟩ | hq)
    · exact ⟨j, ⟨h0, by push_cast; omega⟩, by rwa [edge_cut h0 h1]⟩
    · exact ⟨k, ⟨by positivity, by push_cast; omega⟩, by rwa [edge_cut_chord]⟩

/-- The winding of a cut polygon is the angle sum of the arc and the chord. -/
lemma winding_cut (q : ℂ) :
    winding (k + 1) (cut P a k) q = arcSum P a k q + angle (P (a + k)) (P a) q := by
  rw [winding, Finset.sum_range_succ, arcSum, cut_apply (by positivity) le_rfl, cut_apply_succ]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.1 hi
  rw [cut_apply (by positivity) (by omega), cut_apply (by positivity) (by omega), add_assoc]

/-- A cut polygon closes. -/
lemma cut_closes : cut P a k ((k + 1 : ℕ) : ℤ) = cut P a k 0 := by
  simpa using cut_periodic (P := P) (a := a) (k := k) 0

/-- Cutting along a chord that misses the arc gives a simple polygon. -/
lemma IsSimple.cut (h : IsSimple n P) (hk : 2 ≤ k) (hkn : k < n)
    (hfree : ∀ s ∈ Ioo (0 : ℝ) 1, P (a + k) + (s : ℂ) * (P a - P (a + k)) ∉ arc P a k) :
    IsSimple (k + 1) (cut P a k) where
  three_le := by omega
  periodic := cut_periodic
  inj i j hi0 hik hj0 hjk s hs t ht he := by
    push_cast at hik hjk
    have mixed : ∀ i : ℤ, 0 ≤ i → i < k → ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1,
        pt P (a + i) s ≠ P (a + k) + (t : ℂ) * (P a - P (a + k)) := by
      intro i hi0 hik s hs t ht e
      rcases ht.1.eq_or_lt with rfl | ht0
      · have e' : pt P (a + i) s = pt P (a + k) 0 := by simpa [pt] using e
        obtain ⟨⟨d, hd⟩, -⟩ := h.pt_inj hs (by simp) e'
        have h1 : 0 < d := by nlinarith
        nlinarith
      · exact hfree t ⟨ht0, ht.2⟩
          (mem_arc.2 ⟨i, ⟨hi0, hik⟩, e ▸ pt_mem_edge P _ ⟨hs.1, hs.2.le⟩⟩)
    rcases (Int.lt_add_one_iff.1 hik).lt_or_eq with hi | rfl <;>
      rcases (Int.lt_add_one_iff.1 hjk).lt_or_eq with hj | rfl
    · rw [pt_cut hi0 hi, pt_cut hj0 hj] at he
      obtain ⟨⟨d, hd⟩, hst⟩ := h.pt_inj hs ht he
      have : d = 0 := by nlinarith
      exact ⟨by subst this; linarith, hst⟩
    · rw [pt_cut hi0 hi, pt_cut_chord] at he
      exact absurd he (mixed i hi0 hi s hs t ht)
    · rw [pt_cut_chord, pt_cut hj0 hj] at he
      exact absurd he.symm (mixed j hj0 hj t ht s hs)
    · rw [pt_cut_chord, pt_cut_chord, add_right_inj] at he
      refine ⟨rfl, ofReal_inj.1 (mul_right_cancel₀ (sub_ne_zero.2 fun e => ?_) he)⟩
      obtain ⟨d, hd⟩ := h.dvd_of_apply_eq e
      have h1 : 0 < d := by nlinarith
      nlinarith

/-- The two pieces of a cut cover the polygon. -/
lemma IsSimple.boundary_eq_union (h : IsSimple n P) (hkn : k ≤ n) :
    boundary n P = arc P a k ∪ arc P (a + k) (n - k) := by
  ext q
  rw [h.mem_boundary_iff, mem_union, mem_arc, mem_arc]
  refine ⟨fun ⟨i, hi⟩ => ?_, ?_⟩
  · have hpos : (0 : ℤ) < n := by have := h.three_le; omega
    set j := (i - a) % (n : ℤ) with hj
    have hj0 : 0 ≤ j := Int.emod_nonneg _ hpos.ne'
    have hjn : j < n := Int.emod_lt_of_pos _ hpos
    have he : edge P (a + j) = edge P i := h.edge_eq_of_dvd (by
      rw [hj, show a + (i - a) % (n : ℤ) - i = -((i - a) - (i - a) % (n : ℤ)) by ring]
      exact (Int.dvd_self_sub_of_emod_eq rfl).neg_right)
    by_cases hjk : j < k
    · exact .inl ⟨j, ⟨hj0, hjk⟩, he ▸ hi⟩
    · exact .inr ⟨j - k, ⟨by omega, by omega⟩,
        by rw [show a + k + (j - k) = a + j by ring]; exact he ▸ hi⟩
  · rintro (⟨j, -, hq⟩ | ⟨j, -, hq⟩) <;> exact ⟨_, hq⟩

/-- Off the polygon and the chord the windings of the two pieces add up. -/
lemma IsSimple.winding_eq_add (h : IsSimple n P) (hkn : k ≤ n) {q : ℂ}
    (hq : q ∉ segment ℝ (P (a + k)) (P a)) :
    winding n P q =
      winding (k + 1) (PlanePolygon.cut P a k) q +
        winding (n - k + 1) (PlanePolygon.cut P (a + k) (n - k)) q := by
  rw [winding_cut, winding_cut, ← h.arcSum_full a q,
    show a + (k : ℤ) + ((n - k : ℕ) : ℤ) = a + n by rw [Nat.cast_sub hkn]; ring, h.periodic,
    angle_swap hq]
  have : arcSum P a n q = arcSum P a k q + arcSum P (a + k) (n - k) q := by
    simp only [arcSum]
    conv_lhs => rw [show n = k + (n - k) by omega, Finset.sum_range_add]
    simp [add_assoc]
  linarith

end Cut

end Port.PlanePolygon

end
