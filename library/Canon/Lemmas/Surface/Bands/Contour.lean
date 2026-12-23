/-
The contours given by bands on the circles of a permutation.
-/
import Canon.Lemmas.Surface.Bands.Basic
import Canon.Lemmas.Surface.Bands.Coordinate

/-!
# Contours of bands

Noncrossing bands on every circle of a permutation, with one of their intervals as the root, give
a contour: the height in the tree over the root.  The points which it identifies are those of one
node, so a relation which holds at the ends of every band holds between identified points, and
the local maxima are the places where the two ends of one band meet.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

* `Surface.Contour.ofBands`: the contour.
* `Surface.Contour.rel_ofBands_iff`, `Surface.Contour.rel_ofBands_induction`: its identifications.
* `Surface.Contour.exists_adjacent_of_isLocalMax`: its local maxima.
-/

noncomputable section

open scoped Classical
open Surface.Bands

namespace Surface

namespace Contour

variable {D : Type} [Finite D] {π : Equiv.Perm D} {ℓ : D → ℝ}
  (B : ∀ b, Bands (cycleLength π ℓ b)) (root : ∀ b, (B b).Index)

/-- The position of a point when its circle is cut at the root. -/
def window (d : D) (t : ℝ) : ℝ :=
  toIcoMod (B (cycleBase π d)).L_pos 0
    (coord π ℓ d + t - (B (cycleBase π d)).start (root (cycleBase π d)))

/-- The height over the root at a point. -/
def bandHeight (b : D) (u : ℝ) : ℝ :=
  (B b).levelHeight (root b) (toIcoMod (B b).L_pos 0 (u - (B b).start (root b)))

/-- A pair of an arc and a distance along it which is the given point of the given circle. -/
def IsAt (π : Equiv.Perm D) (ℓ : D → ℝ) (b : D) (u : ℝ) (p : D × ℝ) : Prop :=
  cycleBase π p.1 = b ∧ p.2 ∈ Set.Icc 0 (ℓ p.1) ∧
    ∃ z : ℤ, coord π ℓ p.1 + p.2 = u + z • cycleLength π ℓ b

variable {B root}

omit [Finite D] in
/-- Heights repeat after every turn. -/
theorem bandHeight_add_zsmul (b : D) (u : ℝ) (z : ℤ) :
    bandHeight B root b (u + z • cycleLength π ℓ b) = bandHeight B root b u := by
  unfold bandHeight
  rw [add_sub_right_comm, toIcoMod_add_zsmul]

omit [Finite D] in
/-- The height at a position of the cut circle, both ends included. -/
theorem bandHeight_start_add {b : D} {u : ℝ} (h₀ : 0 ≤ u) (h₁ : u ≤ cycleLength π ℓ b) :
    bandHeight B root b ((B b).start (root b) + u) = (B b).levelHeight (root b) u := by
  unfold bandHeight
  rw [add_sub_cancel_left]
  rcases h₁.eq_or_lt with rfl | h
  · have e := toIcoMod_apply_right (B b).L_pos 0
    rw [zero_add] at e
    rw [e, levelHeight_zero, levelHeight_L]
  · rw [(toIcoMod_eq_self _).2 ⟨h₀, by linarith⟩]

omit [Finite D] in
/-- The start of an interval on the line and its position. -/
theorem exists_start_eq (b : D) (i : (B b).Index) :
    ∃ z : ℤ, (B b).start i = (B b).start (root b) + (B b).pos (root b) i +
      z • cycleLength π ℓ b :=
  ⟨toIcoDiv (B b).L_pos 0 ((B b).start i - (B b).start (root b)), by
    have h := toIcoMod_add_toIcoDiv_zsmul (B b).L_pos 0 ((B b).start i - (B b).start (root b))
    simp only [Bands.pos]
    linarith⟩

omit [Finite D] in
/-- The height at a place in an interval. -/
theorem bandHeight_start {b : D} {i : (B b).Index} {v : ℝ} (hv₀ : 0 ≤ v) (hv₁ : v ≤ (B b).len i) :
    bandHeight B root b ((B b).start i + v) =
      (B b).levelHeight (root b) ((B b).pos (root b) i + v) := by
  obtain ⟨z, hz⟩ := exists_start_eq (root := root) b i
  have h := pos_add_len_le (B := B b) (root b) i
  have h' := pos_nonneg (B := B b) (root := root b) (i := i)
  rw [hz, show ((B b).start (root b) + (B b).pos (root b) i + z • cycleLength π ℓ b) + v =
    (B b).start (root b) + ((B b).pos (root b) i + v) + z • cycleLength π ℓ b by ring,
    bandHeight_add_zsmul, bandHeight_start_add (by linarith) (by linarith)]

/-- The slope is constant on a stretch of an arc without the start of an interval. -/
theorem bandHeight_slope (hℓ : ∀ d, 0 < ℓ d) {d : D} {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c)
    (hc : c ≤ ℓ d)
    (hfree : ∀ i : (B (cycleBase π d)).Index,
      toIcoMod (B (cycleBase π d)).L_pos 0
        ((B (cycleBase π d)).start i - coord π ℓ d) ≤ a ∨
      c ≤ toIcoMod (B (cycleBase π d)).L_pos 0
        ((B (cycleBase π d)).start i - coord π ℓ d)) :
    bandHeight B root (cycleBase π d) (coord π ℓ d + c) -
        bandHeight B root (cycleBase π d) (coord π ℓ d + a) = c - a ∨
      bandHeight B root (cycleBase π d) (coord π ℓ d + c) -
        bandHeight B root (cycleBase π d) (coord π ℓ d + a) = a - c := by
  have hℓL := coord_add_le (π := π) hℓ d
  have hd₀ := coord_nonneg (π := π) hℓ d
  obtain ⟨b, hb⟩ : ∃ b, cycleBase π d = b := ⟨_, rfl⟩
  rw [hb] at hfree hℓL ⊢
  obtain ⟨i, hi⟩ := (B b).exists_mem (coord π ℓ d + a)
  have hu := toIcoMod_mem_Ico' (B b).L_pos (coord π ℓ d + a - (B b).start i)
  have hd := toIcoMod_add_toIcoDiv_zsmul (B b).L_pos 0 (coord π ℓ d + a - (B b).start i)
  generalize hz : toIcoDiv (B b).L_pos 0 (coord π ℓ d + a - (B b).start i) = z at hd
  generalize hv : toIcoMod (B b).L_pos 0 (coord π ℓ d + a - (B b).start i) = v at hi hu hd
  have hroom : v + (c - a) ≤ (B b).len i := by
    by_contra hlt
    obtain ⟨j, hj⟩ : ∃ j, ∃ k : ℤ,
        (B b).start j = (B b).start i + (B b).len i + k • cycleLength π ℓ b := by
      obtain ⟨z₁, hz₁⟩ := exists_start_eq (root := root) b i
      rcases (pos_add_len_le (B := B b) (root b) i).eq_or_lt with e | e
      · refine ⟨root b, -z₁ - 1, ?_⟩
        rw [hz₁, sub_smul, neg_smul, one_smul]
        linarith
      · obtain ⟨j, hj⟩ := exists_pos_eq_end e
        obtain ⟨z₂, hz₂⟩ := exists_start_eq (root := root) b j
        refine ⟨j, z₂ - z₁, ?_⟩
        rw [hz₁, hz₂, hj, sub_smul]
        ring
    obtain ⟨k, hk⟩ := hj
    have hx : toIcoMod (B b).L_pos 0 ((B b).start j - coord π ℓ d) = a + ((B b).len i - v) := by
      refine (toIcoMod_eq_iff _).2 ⟨⟨by linarith, by linarith⟩, k - z, ?_⟩
      rw [sub_smul]
      linarith
    rcases hfree j with h | h <;> rw [hx] at h <;> linarith
  have e : ∀ s, 0 ≤ v + s → v + s ≤ (B b).len i →
      bandHeight B root b (coord π ℓ d + a + s) =
        (B b).levelHeight (root b) ((B b).pos (root b) i + (v + s)) := fun s h₀ h₁ => by
    rw [← bandHeight_start h₀ h₁,
      show coord π ℓ d + a + s = (B b).start i + (v + s) + z • cycleLength π ℓ b by linarith,
      bandHeight_add_zsmul]
  have e₀ := e 0 (by linarith [hu.1]) (by linarith)
  have e₁ := e (c - a) (by linarith [hu.1]) hroom
  rw [show coord π ℓ d + a + (c - a) = coord π ℓ d + c by ring] at e₁
  rw [add_zero] at e₀
  rw [e₁, e₀, add_zero]
  by_cases ho : (B b).IsOpener (root b) i
  · rw [levelHeight_of_isOpener ho (by linarith [hu.1]) hroom,
      levelHeight_of_isOpener ho hu.1 hi.le]
    exact Or.inl (by ring)
  · rw [levelHeight_of_not_isOpener ho (by linarith [hu.1]) hroom,
      levelHeight_of_not_isOpener ho hu.1 hi.le]
    exact Or.inr (by ring)

variable (B root) in
/-- The contour of bands with roots on the circles. -/
def ofBands (hℓ : ∀ d, 0 < ℓ d) : Contour π ℓ where
  height d t := bandHeight B root (cycleBase π d) (coord π ℓ d + t)
  height_shift d t := by
    obtain ⟨z, hz⟩ := exists_coord_apply (π := π) (ℓ := ℓ) d
    rw [cycleBase_apply, hz,
      show coord π ℓ d + ℓ d + z • cycleLength π ℓ (cycleBase π d) + t =
        coord π ℓ d + (t + ℓ d) + z • cycleLength π ℓ (cycleBase π d) by ring,
      bandHeight_add_zsmul]
  height_nonneg d t := levelHeight_nonneg
  exists_height_eq_zero d :=
    ⟨(B (cycleBase π d)).start (root (cycleBase π d)) - coord π ℓ d, by
      simp [bandHeight, toIcoMod_apply_left, levelHeight_zero]⟩
  breaks d := Finset.univ.image fun i =>
    toIcoMod (B (cycleBase π d)).L_pos 0 ((B (cycleBase π d)).start i - coord π ℓ d)
  slope d a c ha hac hc hfree := bandHeight_slope hℓ ha hac hc fun i =>
    hfree _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

variable {hℓ : ∀ d, 0 < ℓ d} {d e : D} {s t : ℝ}

/-- The height of the contour. -/
theorem ofBands_height (d : D) (t : ℝ) :
    (ofBands B root hℓ).height d t = bandHeight B root (cycleBase π d) (coord π ℓ d + t) :=
  rfl

/-- The height at a given point of a circle. -/
theorem height_of_isAt {b : D} {u : ℝ} {p : D × ℝ} (h : IsAt π ℓ b u p) :
    (ofBands B root hℓ).height p.1 p.2 = bandHeight B root b u := by
  obtain ⟨rfl, -, z, hz⟩ := h
  rw [ofBands_height, hz, bandHeight_add_zsmul]

/-- Positions of the cut circle are less than its length and not negative. -/
theorem window_mem (d : D) (t : ℝ) :
    0 ≤ window B root d t ∧ window B root d t < cycleLength π ℓ (cycleBase π d) :=
  toIcoMod_mem_Ico' _ _

/-- A point and its position. -/
theorem exists_window_eq (d : D) (t : ℝ) : ∃ z : ℤ, coord π ℓ d + t =
    (B (cycleBase π d)).start (root (cycleBase π d)) + window B root d t +
      z • cycleLength π ℓ (cycleBase π d) :=
  ⟨toIcoDiv (B (cycleBase π d)).L_pos 0
      (coord π ℓ d + t - (B (cycleBase π d)).start (root (cycleBase π d))), by
    have h := toIcoMod_add_toIcoDiv_zsmul (B (cycleBase π d)).L_pos 0
      (coord π ℓ d + t - (B (cycleBase π d)).start (root (cycleBase π d)))
    simp only [window]
    linarith⟩

/-- The height is the height over the root at the position. -/
theorem height_eq_levelHeight_window (d : D) (t : ℝ) :
    (ofBands B root hℓ).height d t =
      (B (cycleBase π d)).levelHeight (root (cycleBase π d)) (window B root d t) :=
  rfl

/-- Every point of a circle is on an arc. -/
theorem exists_isAt (hℓ : ∀ d, 0 < ℓ d) {b : D} (hb : cycleBase π b = b) (u : ℝ) :
    ∃ p, IsAt π ℓ b u p := by
  have hL := cycleLength_pos (π := π) hℓ b
  have hu := toIcoMod_mem_Ico' hL u
  obtain ⟨d, hd, h₀, h₁⟩ := exists_arc hℓ hb hu.1 hu.2
  refine ⟨(d, toIcoMod hL 0 u - coord π ℓ d), hd, ⟨by simp only; linarith, by
    simp only; linarith⟩, -toIcoDiv hL 0 u, ?_⟩
  have h := toIcoMod_add_toIcoDiv_zsmul hL 0 u
  simp only [neg_smul]
  linarith

/-- Two pairs at one point are equal or an end of an arc and the start of the next. -/
theorem eq_or_corner_of_isAt (hℓ : ∀ d, 0 < ℓ d) {b : D} {u : ℝ} {p q : D × ℝ}
    (hp : IsAt π ℓ b u p) (hq : IsAt π ℓ b u q) :
    p = q ∨ (q = (π p.1, 0) ∧ p.2 = ℓ p.1) ∨ (p = (π q.1, 0) ∧ q.2 = ℓ q.1) := by
  obtain ⟨hpb, hp, z, hz⟩ := hp
  obtain ⟨hqb, hq, z', hz'⟩ := hq
  subst hpb
  rcases eq_or_corner_of_coord hℓ hqb.symm hp.1 hp.2 hq.1 hq.2 (z := z - z')
    (by rw [hz, hz', sub_smul]; ring) with ⟨h₁, h₂⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
  exacts [Or.inl (Prod.ext h₁ h₂), Or.inr (Or.inl ⟨Prod.ext h₁ h₃, h₂⟩),
    Or.inr (Or.inr ⟨Prod.ext h₁ h₃, h₂⟩)]

/-- A point is at its own coordinate. -/
theorem isAt_self (d : D) (ht : t ∈ Set.Icc 0 (ℓ d)) :
    IsAt π ℓ (cycleBase π d) (coord π ℓ d + t) (d, t) :=
  ⟨rfl, ht, 0, by simp⟩

/-- Identified points are on one circle and at one node. -/
theorem level_of_step (h : (ofBands B root hℓ).Step (d, t) (e, s)) :
    cycleBase π d = cycleBase π e ∧ (B (cycleBase π d)).Level (root (cycleBase π d))
      (window B root d t) (window B root e s) := by
  obtain ⟨n, hn, hle, heq, hmin⟩ := h
  simp only at hn hle heq hmin
  have hb : cycleBase π e = cycleBase π d := by rw [← hn, cycleBase_pow]
  refine ⟨hb.symm, ?_⟩
  obtain ⟨z, hz⟩ := exists_coord_pow (π := π) (ℓ := ℓ) d n
  rw [hn] at hz
  obtain ⟨z₁, hz₁⟩ := exists_window_eq (B := B) (root := root) d t
  obtain ⟨z₂, hz₂⟩ := exists_window_eq (B := B) (root := root) e s
  have hW := window_mem (B := B) (root := root) d t
  have hW' := window_mem (B := B) (root := root) e s
  simp only [height_eq_levelHeight_window] at heq
  rw [hb] at hz₂ hW' heq
  simp only [ofBands_height] at hmin
  generalize window B root d t = w at *
  generalize window B root e s = w' at *
  generalize cycleBase π d = b at *
  set Δ := arcSum π ℓ d n + s - t with hΔ
  have key : ∀ x, w ≤ x → x ≤ w + Δ → x ≤ cycleLength π ℓ b →
      (B b).levelHeight (root b) w ≤ (B b).levelHeight (root b) x := fun x h₀ h₁ h₂ => by
    have h := hmin (t + (x - w)) (by linarith) (by linarith)
    rw [show coord π ℓ d + (t + (x - w)) =
        (B b).start (root b) + x + z₁ • cycleLength π ℓ b by linarith,
      bandHeight_add_zsmul, bandHeight_start_add (by linarith [hW.1]) h₂,
      show coord π ℓ d + t = (B b).start (root b) + w + z₁ • cycleLength π ℓ b from hz₁,
      bandHeight_add_zsmul, bandHeight_start_add hW.1 hW.2.le] at h
    exact h
  by_cases hover : cycleLength π ℓ b ≤ w + Δ
  · have h0 := key _ hW.2.le hover le_rfl
    rw [levelHeight_L] at h0
    have h1 : (B b).levelHeight (root b) w = 0 := le_antisymm h0 levelHeight_nonneg
    exact level_of_eq_zero h1 (heq.trans h1)
  · rw [not_le] at hover
    have hΔ0 : 0 ≤ Δ := by rw [hΔ]; linarith
    have : w' = w + Δ := by
      have h := toIcoMod_mem_Ico' (B b).L_pos w'
      rw [← (toIcoMod_eq_self (B b).L_pos).2 (show w' ∈ Set.Ico (0 : ℝ) (0 + cycleLength π ℓ b) from
        ⟨hW'.1, by linarith⟩)]
      refine (toIcoMod_eq_iff _).2 ⟨⟨by linarith [hW.1], by linarith⟩, z + z₁ - z₂, ?_⟩
      rw [sub_smul, add_smul]
      linarith
    refine ⟨heq.symm, fun x h₀ h₁ => ?_⟩
    rw [this, min_eq_left (by linarith)] at h₀
    rw [this, max_eq_right (by linarith)] at h₁
    exact key x h₀ h₁ (by linarith)

/-- Points at one node are identified. -/
theorem rel_of_level (hd : t ∈ Set.Icc 0 (ℓ d)) (he : s ∈ Set.Icc 0 (ℓ e))
    (hb : cycleBase π d = cycleBase π e)
    (hw : window B root d t ≤ window B root e s)
    (h : (B (cycleBase π d)).Level (root (cycleBase π d))
      (window B root d t) (window B root e s)) :
    (ofBands B root hℓ).Rel (d, t) (e, s) := by
  obtain ⟨z₁, hz₁⟩ := exists_window_eq (B := B) (root := root) d t
  obtain ⟨z₂, hz₂⟩ := exists_window_eq (B := B) (root := root) e s
  have hW := window_mem (B := B) (root := root) d t
  have hW' := window_mem (B := B) (root := root) e s
  have heq : (ofBands B root hℓ).height e s = (ofBands B root hℓ).height d t := by
    rw [height_eq_levelHeight_window, height_eq_levelHeight_window, ← hb]
    exact h.1.symm
  rw [← hb] at hz₂ hW'
  rcases hw.eq_or_lt with hww | hlt
  · rcases eq_or_corner_of_coord hℓ hb hd.1 hd.2 he.1 he.2 (z := z₁ - z₂)
      (by rw [sub_smul]; linarith) with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact Or.inl ⟨0, rfl, by simp, rfl, fun u h₀ h₁ => by
        rw [le_antisymm (by simpa using h₁) h₀]⟩
    · refine Or.inl ⟨1, by simp, by simp, heq, fun u h₀ h₁ => ?_⟩
      rw [le_antisymm (by simpa using h₁) h₀]
    · refine Or.inr ⟨1, by simp, by simp, heq.symm, fun u h₀ h₁ => ?_⟩
      rw [le_antisymm (by simpa using h₁) h₀]
  have hsame : π.SameCycle d e :=
    ((sameCycle_cycleBase (π := π) d).symm.trans (hb ▸ Equiv.Perm.SameCycle.refl π _)).trans
      (sameCycle_cycleBase (π := π) e)
  obtain ⟨n₀, hn₀, hn₀e⟩ : ∃ n, n < Function.minimalPeriod π d ∧ (π ^ n) d = e := by
    obtain ⟨k, hk⟩ := hsame.exists_nat_pow_eq
    refine ⟨k % Function.minimalPeriod π d, Nat.mod_lt _ (minimalPeriod_pos d), ?_⟩
    rw [← hk, Equiv.Perm.coe_pow, Equiv.Perm.coe_pow]
    exact Function.iterate_mod_minimalPeriod_eq
  have hLd : cycleLength π ℓ d = cycleLength π ℓ (cycleBase π d) :=
    cycleLength_eq (sameCycle_cycleBase d).symm
  have hbd : arcSum π ℓ d n₀ + ℓ e ≤ cycleLength π ℓ (cycleBase π d) := by
    have h := arcSum_mono (π := π) (d := d) hℓ (Nat.succ_le_of_lt hn₀)
    rw [arcSum_succ, hn₀e] at h
    exact hLd ▸ h
  have hd' := coord_add_le (π := π) hℓ d
  have hd₀ := coord_nonneg (π := π) hℓ d
  have hn₀' := arcSum_nonneg (π := π) (d := d) hℓ n₀
  obtain ⟨z, hz⟩ := exists_coord_pow (π := π) (ℓ := ℓ) d n₀
  rw [hn₀e] at hz
  obtain ⟨n, hn, hD⟩ : ∃ n, (π ^ n) d = e ∧
      arcSum π ℓ d n + s = t + (window B root e s - window B root d t) := by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, arcSum π ℓ d n₀ + s - t -
        (window B root e s - window B root d t) = m • cycleLength π ℓ (cycleBase π d) :=
      ⟨z₂ - z₁ - z, by rw [sub_smul, sub_smul]; linarith⟩
    have hm1 : (-2 : ℤ) < m ∧ m < 1 := by
      rw [zsmul_eq_mul] at hm
      have hL := cycleLength_pos (π := π) hℓ (cycleBase π d)
      constructor <;> by_contra hcon
      · have : (m : ℝ) ≤ -2 := by exact_mod_cast not_lt.1 hcon
        nlinarith [he.1, hd.2]
      · have : (1 : ℝ) ≤ m := by exact_mod_cast not_lt.1 hcon
        nlinarith [he.2, hd.1]
    obtain rfl | rfl : m = 0 ∨ m = -1 := by omega
    · exact ⟨n₀, hn₀e, by rw [zero_smul] at hm; linarith⟩
    · refine ⟨n₀ + Function.minimalPeriod π d, ?_, ?_⟩
      · rw [pow_add, Equiv.Perm.mul_apply, pow_minimalPeriod, hn₀e]
      · rw [arcSum_add_period, hLd]
        rw [neg_smul, one_smul] at hm
        linarith
  refine Or.inl ⟨n, hn, ?_, heq, fun u h₀ h₁ => ?_⟩
  · show t ≤ arcSum π ℓ d n + s
    linarith
  · show _ ≤ (ofBands B root hℓ).height d u
    simp only at h₀ h₁
    rw [height_eq_levelHeight_window, ofBands_height, show coord π ℓ d + u =
      (B (cycleBase π d)).start (root (cycleBase π d)) + (window B root d t + (u - t)) +
        z₁ • cycleLength π ℓ (cycleBase π d) by linarith, bandHeight_add_zsmul,
      bandHeight_start_add (by linarith [hW.1]) (by linarith)]
    exact h.2 _ (by rw [min_eq_left hw]; linarith) (by rw [max_eq_right hw]; linarith)

/-- The identifications of the contour. -/
theorem rel_ofBands_iff (hd : t ∈ Set.Icc 0 (ℓ d)) (he : s ∈ Set.Icc 0 (ℓ e)) :
    (ofBands B root hℓ).Rel (d, t) (e, s) ↔
      cycleBase π d = cycleBase π e ∧ (B (cycleBase π d)).Level (root (cycleBase π d))
        (window B root d t) (window B root e s) := by
  refine ⟨fun h => ?_, fun ⟨hb, h⟩ => ?_⟩
  · rcases h with h | h
    · exact level_of_step h
    · obtain ⟨hb, h⟩ := level_of_step h
      exact ⟨hb.symm, hb ▸ h.symm⟩
  · rcases le_total (window B root d t) (window B root e s) with hw | hw
    · exact rel_of_level hd he hb hw h
    · exact (rel_of_level he hd hb.symm hw (hb ▸ h.symm)).symm

/-- Identification is transitive. -/
theorem rel_ofBands_trans {f : D} {r : ℝ} (hd : t ∈ Set.Icc 0 (ℓ d)) (he : s ∈ Set.Icc 0 (ℓ e))
    (hf : r ∈ Set.Icc 0 (ℓ f)) (h : (ofBands B root hℓ).Rel (d, t) (e, s))
    (h' : (ofBands B root hℓ).Rel (e, s) (f, r)) : (ofBands B root hℓ).Rel (d, t) (f, r) := by
  obtain ⟨hb, h⟩ := (rel_ofBands_iff hd he).1 h
  obtain ⟨hb', h'⟩ := (rel_ofBands_iff he hf).1 h'
  exact (rel_ofBands_iff hd hf).2 ⟨hb.trans hb', h.trans (hb ▸ h')⟩

/-- The position of a point given by its coordinate. -/
theorem window_of_isAt {b : D} {u : ℝ} {p : D × ℝ} (h : IsAt π ℓ b u p) :
    window B root p.1 p.2 = toIcoMod (B b).L_pos 0 (u - (B b).start (root b)) := by
  obtain ⟨rfl, -, z, hz⟩ := h
  rw [window, hz, add_sub_right_comm, toIcoMod_add_zsmul]

/-- Two pairs at one point are identified. -/
theorem rel_of_isAt {b : D} {u : ℝ} {p q : D × ℝ} (hp : IsAt π ℓ b u p) (hq : IsAt π ℓ b u q) :
    (ofBands B root hℓ).Rel p q := by
  refine (rel_ofBands_iff hp.2.1 hq.2.1).2 ⟨hp.1.trans hq.1.symm, ?_⟩
  rw [window_of_isAt hp, window_of_isAt hq]
  exact level_refl _

/-- The two ends of a band are identified. -/
theorem rel_of_pair {b : D} {i : (B b).Index} {v : ℝ} (hv₀ : 0 ≤ v) (hv₁ : v ≤ (B b).len i)
    {p q : D × ℝ} (hp : IsAt π ℓ b ((B b).start i + v) p)
    (hq : IsAt π ℓ b ((B b).start ((B b).mate i) + (B b).len i - v) q) :
    (ofBands B root hℓ).Rel p q := by
  wlog hi : (B b).IsOpener (root b) i generalizing i v p q
  · refine (this (i := (B b).mate i) (v := (B b).len i - v) (p := q) (q := p) (by linarith)
      (by rw [(B b).len_mate]; linarith) ?_ ?_ (isOpener_mate_iff.2 hi)).symm
    · rwa [← add_sub_assoc]
    · rwa [(B b).mate_mate, (B b).len_mate,
        show (B b).start i + (B b).len i - ((B b).len i - v) = (B b).start i + v by ring]
  refine (rel_ofBands_iff hp.2.1 hq.2.1).2 ⟨hp.1.trans hq.1.symm, ?_⟩
  rw [window_of_isAt hp, window_of_isAt hq, hp.1]
  obtain ⟨k₁, hk₁⟩ := exists_start_eq (root := root) b i
  obtain ⟨k₂, hk₂⟩ := exists_start_eq (root := root) b ((B b).mate i)
  have h := level_pair hi hv₀ hv₁
  have hle := pos_add_len_le_of_lt hi
  have hM := pos_add_len_le (B := B b) (root b) ((B b).mate i)
  rw [(B b).len_mate] at hM
  have h0 := pos_nonneg (B := B b) (root := root b) (i := i)
  have hlp := (B b).len_pos i
  rw [show (B b).start i + v - (B b).start (root b) =
      (B b).pos (root b) i + v + k₁ • cycleLength π ℓ b by linarith,
    show (B b).start ((B b).mate i) + (B b).len i - v - (B b).start (root b) =
      (B b).pos (root b) ((B b).mate i) + (B b).len i - v + k₂ • cycleLength π ℓ b by linarith,
    toIcoMod_add_zsmul, toIcoMod_add_zsmul, (toIcoMod_eq_self _).2 ⟨by linarith, by linarith⟩]
  rcases (show (B b).pos (root b) ((B b).mate i) + (B b).len i - v ≤ cycleLength π ℓ b by
    linarith).eq_or_lt with heq | hlt
  · have e := toIcoMod_apply_right (B b).L_pos 0
    rw [zero_add] at e
    rw [heq, e]
    rw [heq] at h
    exact h.trans (level_of_eq_zero levelHeight_L levelHeight_zero)
  · rw [(toIcoMod_eq_self _).2 ⟨by linarith, by linarith⟩]
    exact h

/-- A relation which holds at the ends of the bands and where two arcs meet holds between
identified points. -/
theorem rel_ofBands_induction {S : D × ℝ → D × ℝ → Prop}
    (hrefl : ∀ d t, t ∈ Set.Icc 0 (ℓ d) → S (d, t) (d, t))
    (hsymm : ∀ p q, S p q → S q p)
    (htrans : ∀ p q r, q.2 ∈ Set.Icc 0 (ℓ q.1) → S p q → S q r → S p r)
    (hcorner : ∀ d, S (d, ℓ d) (π d, 0))
    (hpair : ∀ b, cycleBase π b = b → ∀ (i : (B b).Index) v p q, 0 ≤ v → v < (B b).len i →
      IsAt π ℓ b ((B b).start i + v) p →
      IsAt π ℓ b ((B b).start ((B b).mate i) + (B b).len i - v) q → S p q)
    (hd : t ∈ Set.Icc 0 (ℓ d)) (he : s ∈ Set.Icc 0 (ℓ e))
    (h : (ofBands B root hℓ).Rel (d, t) (e, s)) : S (d, t) (e, s) := by
  obtain ⟨hb, h⟩ := (rel_ofBands_iff hd he).1 h
  obtain ⟨b, hbd⟩ : ∃ b, cycleBase π d = b := ⟨_, rfl⟩
  have hbb : cycleBase π b = b := by rw [← hbd, cycleBase_cycleBase]
  have same : ∀ u p q, IsAt π ℓ b u p → IsAt π ℓ b u q → S p q := fun u p q hp hq => by
    rcases eq_or_corner_of_isAt hℓ hp hq with rfl | ⟨rfl, hp2⟩ | ⟨rfl, hq2⟩
    · exact hrefl p.1 p.2 hp.2.1
    · exact (Prod.ext rfl hp2 : p = (p.1, ℓ p.1)) ▸ hcorner p.1
    · exact hsymm _ _ ((Prod.ext rfl hq2 : q = (q.1, ℓ q.1)) ▸ hcorner q.1)
  have hw := window_mem (B := B) (root := root) d t
  have hw' := window_mem (B := B) (root := root) e s
  obtain ⟨z, hz⟩ := exists_window_eq (B := B) (root := root) d t
  obtain ⟨z', hz'⟩ := exists_window_eq (B := B) (root := root) e s
  rw [← hb, hbd] at hw' hz'
  rw [hbd] at hw hz h
  refine Bands.Level.induction (S := fun x y => ∀ p q,
    IsAt π ℓ b ((B b).start (root b) + x) p → IsAt π ℓ b ((B b).start (root b) + y) q → S p q)
    (fun x _ _ p q hp hq => same _ p q hp hq) (fun x y h p q hp hq => hsymm _ _ (h q p hq hp))
    (fun x y r _ _ h₁ h₂ p q hp hq => ?_) (fun i v _ hv₀ hv₁ p q hp hq => ?_)
    hw.1 hw.2.le hw'.1 hw'.2.le h (d, t) (e, s) ⟨hbd, hd, z, hz⟩ ⟨hb ▸ hbd, he, z', hz'⟩
  · obtain ⟨m, hm⟩ := exists_isAt hℓ hbb ((B b).start (root b) + y)
    exact htrans _ _ _ hm.2.1 (h₁ _ _ hp hm) (h₂ _ _ hm hq)
  · obtain ⟨k₁, hk₁⟩ := exists_start_eq (root := root) b i
    obtain ⟨k₂, hk₂⟩ := exists_start_eq (root := root) b ((B b).mate i)
    obtain ⟨hp₁, hp₂, n, hn⟩ := hp
    obtain ⟨hq₁, hq₂, n', hn'⟩ := hq
    exact hpair b hbb i v p q hv₀ hv₁ ⟨hp₁, hp₂, n - k₁, by rw [sub_smul]; linarith⟩
      ⟨hq₁, hq₂, n' - k₂, by rw [sub_smul]; linarith⟩

/-- At a local maximum the two ends of one band meet, the first one coming before. -/
theorem exists_adjacent_of_isLocalMax
    (h : IsLocalMax ((ofBands B root hℓ).height d) t) :
    ∃ i : (B (cycleBase π d)).Index,
      (B (cycleBase π d)).IsOpener (root (cycleBase π d)) i ∧
      (∃ z : ℤ, coord π ℓ d + t = (B (cycleBase π d)).start i + (B (cycleBase π d)).len i +
        z • cycleLength π ℓ (cycleBase π d)) ∧
      ∃ z : ℤ, coord π ℓ d + t = (B (cycleBase π d)).start ((B (cycleBase π d)).mate i) +
        z • cycleLength π ℓ (cycleBase π d) := by
  obtain ⟨z, hz⟩ := exists_window_eq (B := B) (root := root) d t
  have hw := window_mem (B := B) (root := root) d t
  obtain ⟨b, hbd⟩ : ∃ b, cycleBase π d = b := ⟨_, rfl⟩
  generalize hu : window B root d t = u at hz hw
  rw [hbd] at hz hw ⊢
  have hev := Metric.eventually_nhds_iff.1 h
  obtain ⟨ε, hε, hmax⟩ := hev
  simp only [ofBands_height, hbd, hz, bandHeight_add_zsmul,
    bandHeight_start_add hw.1 hw.2.le] at hmax
  have near : ∀ x, 0 ≤ x → x ≤ cycleLength π ℓ b → |x - u| < ε →
      (B b).levelHeight (root b) x ≤ (B b).levelHeight (root b) u := fun x h₀ h₁ hx => by
    have h := hmax (y := t + (x - u)) (by rw [Real.dist_eq, add_sub_cancel_left]; exact hx)
    rwa [show coord π ℓ d + (t + (x - u)) =
      (B b).start (root b) + x + z • cycleLength π ℓ b by linarith, bandHeight_add_zsmul,
      bandHeight_start_add h₀ h₁] at h
  have up : ∀ i, (B b).IsOpener (root b) i → (B b).pos (root b) i ≤ u →
      u < (B b).pos (root b) i + (B b).len i → False := fun i hi h₀ h₁ => by
    obtain ⟨η, hη₀, hη₁, hη₂⟩ : ∃ η, 0 < η ∧ η < ε ∧
        u + η ≤ (B b).pos (root b) i + (B b).len i :=
      ⟨min (ε / 2) ((B b).pos (root b) i + (B b).len i - u), lt_min (by linarith) (by linarith),
        (min_le_left _ _).trans_lt (by linarith),
        by linarith [min_le_right (ε / 2) ((B b).pos (root b) i + (B b).len i - u)]⟩
    have hL := pos_add_len_le (B := B b) (root b) i
    have h' := near (u + η) (by linarith [hw.1]) (by linarith)
      (by rw [add_sub_cancel_left, abs_of_pos hη₀]; exact hη₁)
    have e₁ := levelHeight_of_isOpener hi (v := u - (B b).pos (root b) i) (by linarith)
      (by linarith)
    have e₂ := levelHeight_of_isOpener hi (v := u + η - (B b).pos (root b) i) (by linarith)
      (by linarith)
    rw [add_sub_cancel] at e₁ e₂
    linarith
  have down : ∀ i, ¬ (B b).IsOpener (root b) i → (B b).pos (root b) i < u →
      u ≤ (B b).pos (root b) i + (B b).len i → False := fun i hi h₀ h₁ => by
    obtain ⟨η, hη₀, hη₁, hη₂⟩ : ∃ η, 0 < η ∧ η < ε ∧ (B b).pos (root b) i + η ≤ u :=
      ⟨min (ε / 2) (u - (B b).pos (root b) i), lt_min (by linarith) (by linarith),
        (min_le_left _ _).trans_lt (by linarith),
        by linarith [min_le_right (ε / 2) (u - (B b).pos (root b) i)]⟩
    have h' := near (u - η) (by linarith [pos_nonneg (B := B b) (root := root b) (i := i)])
      (by linarith [hw.2])
      (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hη₀]; exact hη₁)
    have e₁ := levelHeight_of_not_isOpener hi (v := u - (B b).pos (root b) i) (by linarith)
      (by linarith)
    have e₂ := levelHeight_of_not_isOpener hi (v := u - η - (B b).pos (root b) i) (by linarith)
      (by linarith)
    rw [add_sub_cancel] at e₁ e₂
    linarith
  obtain ⟨j, hj₀, hj₁⟩ := exists_pos_le_lt (root b) hw.1 hw.2
  have hjo : ¬ (B b).IsOpener (root b) j := fun hjo => up j hjo hj₀ hj₁
  obtain rfl : (B b).pos (root b) j = u := by
    by_contra hne
    exact down j hjo (lt_of_le_of_ne hj₀ hne) hj₁.le
  have hu0 : 0 < (B b).pos (root b) j := by
    rcases hw.1.eq_or_lt with h0 | h0
    · exfalso
      obtain rfl := pos_injective (root b) (pos_self.trans h0)
      refine hjo (lt_of_le_of_ne (by rw [pos_self]; exact pos_nonneg) fun e => ?_)
      exact (B b).mate_ne _ (pos_injective _ e).symm
    · exact h0
  obtain ⟨i, hi, himax⟩ := (Finset.univ.filter fun i =>
    (B b).pos (root b) i < (B b).pos (root b) j).exists_max_image ((B b).pos (root b))
      ⟨root b, by simpa using hu0⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi himax
  have hend : (B b).pos (root b) i + (B b).len i = (B b).pos (root b) j := by
    refine le_antisymm (pos_add_len_le_of_lt hi) ?_
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨k, hk⟩ := exists_pos_eq_end (lt_trans hlt pos_lt)
    linarith [himax k (hk ▸ hlt), (B b).len_pos i]
  have hio : (B b).IsOpener (root b) i := by
    by_contra hio
    exact down i hio hi hend.ge
  have hmate : (B b).mate i = j := by
    have hle := pos_add_len_le_of_lt hio
    refine pos_injective (root b) (le_antisymm ?_ (hend ▸ hle))
    by_contra hlt
    rw [not_le] at hlt
    have hm := mem_Ioo_mate (j := j) hi hlt
    have hcl : (B b).pos (root b) ((B b).mate j) < (B b).pos (root b) j :=
      lt_of_le_of_ne (not_lt.1 hjo) fun e => (B b).mate_ne j (pos_injective _ e)
    linarith [pos_add_len_le_of_lt hm.1]
  obtain ⟨k₁, hk₁⟩ := exists_start_eq (root := root) b i
  obtain ⟨k₂, hk₂⟩ := exists_start_eq (root := root) b j
  refine ⟨i, hio, ⟨z - k₁, by rw [sub_smul]; linarith⟩, z - k₂, ?_⟩
  rw [hmate, sub_smul]
  linarith

/-- Where the two ends of one band meet off the root there is a local maximum. -/
theorem isLocalMax_of_adjacent {i : (B (cycleBase π d)).Index}
    (hne : (B (cycleBase π d)).mate i ≠ root (cycleBase π d))
    (h₁ : ∃ z : ℤ, coord π ℓ d + t = (B (cycleBase π d)).start i + (B (cycleBase π d)).len i +
      z • cycleLength π ℓ (cycleBase π d))
    (h₂ : ∃ z : ℤ, coord π ℓ d + t = (B (cycleBase π d)).start ((B (cycleBase π d)).mate i) +
      z • cycleLength π ℓ (cycleBase π d)) :
    IsLocalMax ((ofBands B root hℓ).height d) t := by
  obtain ⟨b, hbd⟩ : ∃ b, cycleBase π d = b := ⟨_, rfl⟩
  obtain ⟨z₁, hz₁⟩ := h₁
  obtain ⟨z₂, hz₂⟩ := h₂
  refine Metric.eventually_nhds_iff.2 ⟨(B (cycleBase π d)).len i, (B _).len_pos i, fun y hy => ?_⟩
  rw [Real.dist_eq, abs_lt] at hy
  simp only [ofBands_height]
  revert i
  rw [hbd]
  intro i hne hz₁ hz₂ hy
  obtain ⟨k₁, hk₁⟩ := exists_start_eq (root := root) b i
  obtain ⟨k₂, hk₂⟩ := exists_start_eq (root := root) b ((B b).mate i)
  have hpμ : 0 < (B b).pos (root b) ((B b).mate i) :=
    lt_of_le_of_ne pos_nonneg fun e => hne (pos_injective _ (pos_self.trans e)).symm
  have hend := pos_add_len_le (B := B b) (root b) i
  have hμ : (B b).pos (root b) ((B b).mate i) = (B b).pos (root b) i + (B b).len i := by
    rcases hend.eq_or_lt with e | e
    · exfalso
      have h : toIcoMod (B b).L_pos 0 ((B b).pos (root b) ((B b).mate i)) = 0 :=
        (toIcoMod_eq_iff _).2 ⟨⟨le_rfl, by linarith [(B b).L_pos]⟩, z₁ + k₁ - z₂ - k₂ + 1, by
          simp only [sub_smul, add_smul, one_smul]; linarith⟩
      rw [(toIcoMod_eq_self _).2 ⟨pos_nonneg, by simpa using pos_lt⟩] at h
      linarith
    · have h : toIcoMod (B b).L_pos 0 ((B b).pos (root b) ((B b).mate i)) =
          (B b).pos (root b) i + (B b).len i :=
        (toIcoMod_eq_iff _).2 ⟨⟨by
          have := pos_nonneg (B := B b) (root := root b) (i := i)
          linarith [(B b).len_pos i], by linarith⟩, z₁ + k₁ - z₂ - k₂, by
          simp only [sub_smul, add_smul]; linarith⟩
      rwa [(toIcoMod_eq_self _).2 ⟨pos_nonneg, by simpa using pos_lt⟩] at h
  have ho : (B b).IsOpener (root b) i := by
    show _ < _
    linarith [(B b).len_pos i]
  have hl := (B b).len_mate i
  have hc : ¬ (B b).IsOpener (root b) ((B b).mate i) := fun h => isOpener_mate_iff.1 h ho
  rw [show coord π ℓ d + t = (B b).start i + (B b).len i + z₁ • cycleLength π ℓ b from hz₁,
    bandHeight_add_zsmul, bandHeight_start ((B b).len_pos i).le le_rfl,
    levelHeight_of_isOpener ho ((B b).len_pos i).le le_rfl]
  rcases le_total y t with hy' | hy'
  · rw [show coord π ℓ d + y = (B b).start i + ((B b).len i + (y - t)) + z₁ • cycleLength π ℓ b by
      linarith, bandHeight_add_zsmul, bandHeight_start (by linarith) (by linarith),
      levelHeight_of_isOpener ho (by linarith) (by linarith)]
    linarith
  · rw [show coord π ℓ d + y = (B b).start ((B b).mate i) + (y - t) + z₂ • cycleLength π ℓ b by
      linarith, bandHeight_add_zsmul, bandHeight_start (by linarith) (by linarith),
      levelHeight_of_not_isOpener hc (by linarith) (by linarith), hμ,
      levelHeight_of_isOpener ho ((B b).len_pos i).le le_rfl]
    linarith

end Contour

end Surface

end
