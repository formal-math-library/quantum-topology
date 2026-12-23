/-
A lifted segment between two translates of a spot, trimmed near its ends, and how it leaves.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Banks
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Interleave
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.ThinLevel

/-!
# Trimmed segments

A trimmed segment runs from the circle of radius `r` about a spot `P` to the one about a translate
of `P` outside the discs of radius `r` about the spots, simple modulo the lattice and level in the
strips of one part. If it starts in the strip of that part at `P`, it leaves this strip at the
level of `P` or at the one below: two neighbouring translates of a passage across the strip
shut the segment in, with `P` between them.

## Main definitions

* `Manifold3.SeifertIsotopy.IsSpotSide`, `Manifold3.SeifertIsotopy.stripCoord`: the strip at a
  spot and the coordinates that make it `0 ≤ re ≤ 1` with the spot at `0`.
* `Manifold3.SeifertIsotopy.IsTrimmedSegment`, `Manifold3.SeifertIsotopy.IsTrimmed`: trimmed
  segments, and those simple and level.

## Main results

* `Manifold3.SeifertIsotopy.IsTrimmed.exists_exit`
* `Manifold3.SeifertIsotopy.IsTrimmed.exit_level`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Complex

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The strip with index `k` is on the side `σ = ±1` of the spot `P`. -/
structure IsSpotSide (P : ℂ) (k σ : ℤ) : Prop where
  /-- The point is a spot. -/
  mem : P ∈ spots
  /-- The strip is at its right for `σ = 1`, at its left for `σ = -1`. -/
  side : σ = 1 ∧ P.re = k / 2 ∨ σ = -1 ∧ P.re = ((k : ℝ) + 1) / 2

/-- Coordinates at the spot `P` that make the strip on the side `σ` the strip `0 ≤ re ≤ 1`. -/
def stripCoord (P : ℂ) (σ : ℤ) (z : ℂ) : ℂ :=
  ⟨σ * (2 * (z.re - P.re)), z.im - P.im⟩

@[simp] theorem stripCoord_re (P : ℂ) (σ : ℤ) (z : ℂ) :
    (stripCoord P σ z).re = σ * (2 * (z.re - P.re)) := rfl

@[simp] theorem stripCoord_im (P : ℂ) (σ : ℤ) (z : ℂ) :
    (stripCoord P σ z).im = z.im - P.im := rfl

theorem continuous_stripCoord (P : ℂ) (σ : ℤ) : Continuous (stripCoord P σ) :=
  (show Continuous fun z : ℂ => ((σ * (2 * (z.re - P.re)) : ℝ) : ℂ) + ((z.im - P.im : ℝ) : ℂ) * I
    by fun_prop).congr fun z => Complex.ext (by simp) (by simp)

namespace IsSpotSide

variable {P : ℂ} {k σ : ℤ}

/-- Every spot has a strip of each part at one side. -/
theorem exists_of_mem {i : Fin 3} (hi : i ≠ 0) (hP : P ∈ spots) :
    ∃ k σ, stripPart k = i ∧ IsSpotSide P k σ := by
  obtain ⟨m, -, hm, -⟩ := id hP
  by_cases h : stripPart m = i
  · exact ⟨m, 1, h, hP, Or.inl ⟨rfl, hm⟩⟩
  refine ⟨m - 1, -1, ?_, hP, Or.inr ⟨rfl, by push_cast; linarith⟩⟩
  unfold stripPart at h ⊢
  simp only [Int.even_sub_one]
  split_ifs at h ⊢ <;> fin_cases i <;> simp_all

theorem cast_sq (h : IsSpotSide P k σ) : (σ : ℝ) * σ = 1 := by
  rcases h.side with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num

theorem injective (h : IsSpotSide P k σ) : Injective (stripCoord P σ) := fun z w e => by
  obtain ⟨e₁, e₂⟩ := Complex.ext_iff.1 e
  simp only [stripCoord_re, stripCoord_im] at e₁ e₂
  refine Complex.ext ?_ (by linarith)
  rcases h.side with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> push_cast at e₁ <;> linarith

theorem mem_spotStrip_iff (h : IsSpotSide P k σ) (z : ℂ) :
    z ∈ spotStrip k ↔ (stripCoord P σ z).re ∈ Icc (0 : ℝ) 1 := by
  simp only [spotStrip, mem_ofPred_eq, mem_Icc, stripCoord_re]
  rcases h.side with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rw [e] <;> push_cast <;>
    constructor <;> rintro ⟨_, _⟩ <;> exact ⟨by linarith, by linarith⟩

theorem mem_Ioo_iff (h : IsSpotSide P k σ) (z : ℂ) :
    z.re ∈ Ioo ((k : ℝ) / 2) ((k + 1) / 2) ↔ (stripCoord P σ z).re ∈ Ioo (0 : ℝ) 1 := by
  simp only [mem_Ioo, stripCoord_re]
  rcases h.side with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rw [e] <;> push_cast <;>
    constructor <;> rintro ⟨_, _⟩ <;> exact ⟨by linarith, by linarith⟩

theorem mem_sides_iff (h : IsSpotSide P k σ) (z : ℂ) :
    z ∈ stripSides k ↔ (stripCoord P σ z).re = 0 ∨ (stripCoord P σ z).re = 1 := by
  simp only [stripSides, mem_ofPred_eq, stripCoord_re]
  rcases h.side with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rw [e] <;> push_cast <;>
    constructor <;> rintro (_ | _) <;>
      first | exact Or.inl (by linarith) | exact Or.inr (by linarith)

/-- On a side the level is that of the spot and the one in the coordinates. -/
theorem sideLevel_eq (h : IsSpotSide P k σ) (d : ℤ) (z : ℂ) :
    sideLevel d k z =
      sideLevel d k P + (⌊(stripCoord P σ z).im⌋ - σ * d * (stripCoord P σ z).re) := by
  obtain ⟨-, n, -, hn⟩ := id h.mem
  simp only [sideLevel, stripCoord_re, stripCoord_im, hn, Int.floor_intCast, Int.floor_sub_intCast,
    Int.cast_sub]
  linear_combination (2 * (z.re - P.re) * d) * h.cast_sq

/-- On a side the level is integral above that of the spot. -/
theorem exists_level (h : IsSpotSide P k σ) (d : ℤ) {z : ℂ} (hz : z ∈ stripSides k) :
    ∃ l : ℤ, sideLevel d k z = sideLevel d k P + l := by
  rw [h.sideLevel_eq]
  rcases (h.mem_sides_iff z).1 hz with e | e <;> rw [e]
  exacts [⟨⌊(stripCoord P σ z).im⌋, by simp⟩,
    ⟨⌊(stripCoord P σ z).im⌋ - σ * d, by push_cast; ring⟩]

/-- The height of a point of a side off the spots, from its level above the spot. -/
theorem coord_of_level (h : IsSpotSide P k σ) {d : ℤ} {z : ℂ} (hz : z ∈ stripSides k)
    (hzs : z ∉ spots) {l : ℤ} (hl : sideLevel d k z = sideLevel d k P + l) :
    ((stripCoord P σ z).re = 0 → (stripCoord P σ z).im ∈ Ioo (l : ℝ) (l + 1)) ∧
      ((stripCoord P σ z).re = 1 →
        (stripCoord P σ z).im ∈ Ioo ((l + σ * d : ℤ) : ℝ) ((l + σ * d : ℤ) + 1)) := by
  rw [h.sideLevel_eq, add_right_inj] at hl
  obtain ⟨-, n₀, -, hn₀⟩ := id h.mem
  have hne : (stripCoord P σ z).im ≠ ⌊(stripCoord P σ z).im⌋ := fun e => im_ne_intCast_of_side hz
    hzs (⌊(stripCoord P σ z).im⌋ + n₀) (by rw [Int.cast_add, ← e, stripCoord_im, hn₀]; ring)
  have hlt := lt_of_le_of_ne (Int.floor_le _) (Ne.symm hne)
  have hlt' := Int.lt_floor_add_one (stripCoord P σ z).im
  constructor <;> intro e <;> rw [e] at hl <;> push_cast <;> constructor <;> linarith

/-- A curve from near the spot to near a translate two periods or more away has a passage across a
translate of the strip at the spot. -/
theorem exists_passage (h : IsSpotSide P k σ) {c : ℝ → ℂ} {a b : ℝ} {p : ℤ} (hp : 2 ≤ |p|)
    (hab : a ≤ b) (hc : ContinuousOn c (Icc a b)) (ha : |(c a).re - P.re| < 1 / 4)
    (hb : |(c b).re - P.re - p| < 1 / 4) :
    ∃ (j : ℤ) (u w : ℝ), a < u ∧ u < w ∧ w < b ∧
      ((c u).re = (k + 2 * j : ℤ) / 2 ∧ (c w).re = (((k + 2 * j : ℤ) : ℝ) + 1) / 2 ∨
        (c u).re = (((k + 2 * j : ℤ) : ℝ) + 1) / 2 ∧ (c w).re = (k + 2 * j : ℤ) / 2) ∧
      ∀ x ∈ Ioo u w,
        (c x).re ∈ Ioo (((k + 2 * j : ℤ) : ℝ) / 2) (((k + 2 * j : ℤ) + 1) / 2) := by
  obtain ⟨l1, l2⟩ := abs_lt.1 ha
  obtain ⟨g1, g2⟩ := abs_lt.1 hb
  have h2p : (2 : ℝ) ≤ |(p : ℝ)| := by exact_mod_cast hp
  obtain ⟨j, hj⟩ : ∃ j : ℤ, (c a).re < ((k + 2 * j : ℤ) : ℝ) / 2 ∧
      (((k + 2 * j : ℤ) : ℝ) + 1) / 2 < (c b).re ∨
      (((k + 2 * j : ℤ) : ℝ) + 1) / 2 < (c a).re ∧ (c b).re < ((k + 2 * j : ℤ) : ℝ) / 2 := by
    rcases le_abs.1 h2p with e | e
    · refine ⟨1, Or.inl ?_⟩
      rcases h.side with ⟨-, e'⟩ | ⟨-, e'⟩ <;> push_cast <;> constructor <;> linarith
    · refine ⟨-1, Or.inr ?_⟩
      rcases h.side with ⟨-, e'⟩ | ⟨-, e'⟩ <;> push_cast <;> constructor <;> linarith
  obtain ⟨u, w, hu, huw, hw, hend, hin⟩ := exists_crossing_passage hab hc
    (hj.imp (fun e => ⟨e.1.le, e.2.le⟩) fun e => ⟨e.1.le, e.2.le⟩)
  refine ⟨j, u, w, lt_of_le_of_ne hu fun e => ?_, huw, lt_of_le_of_ne hw fun e => ?_, hend, hin⟩
  · subst e
    rcases hj with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rcases hend with ⟨f, -⟩ | ⟨f, -⟩ <;> linarith
  · subst e
    rcases hj with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rcases hend with ⟨-, f⟩ | ⟨-, f⟩ <;> linarith

theorem add_lattice (h : IsSpotSide P k σ) (m n : ℤ) :
    IsSpotSide (P + (m + n * I)) (k + 2 * m) σ := by
  obtain ⟨⟨a, b, ha, hb⟩, hside⟩ := h
  refine ⟨⟨a + 2 * m, b + n, by simp [ha]; ring, by simp [hb]⟩, ?_⟩
  rcases hside with ⟨rfl, e⟩ | ⟨rfl, e⟩
  · exact Or.inl ⟨rfl, by simp [e]; ring⟩
  · exact Or.inr ⟨rfl, by simp [e]; ring⟩

end IsSpotSide

/-- A segment from radius `r` about the spot `P` to radius `r` about `P + (p + q * I)`, outside
these discs about all spots. -/
structure IsTrimmedSegment (p q : ℤ) (P : ℂ) (r : ℝ) (c : ℝ → ℂ) (a b : ℝ) : Prop where
  /-- The first centre is a spot. -/
  mem : P ∈ spots
  /-- The segment is proper. -/
  lt : a < b
  /-- The radius is positive. -/
  pos : 0 < r
  /-- The discs are apart. -/
  small : r < 1 / 4
  /-- The centres are at least two periods apart. -/
  two_le : 2 ≤ |p|
  /-- The segment is continuous. -/
  continuousOn : ContinuousOn c (Icc a b)
  /-- It starts on the circle about `P`. -/
  left : ‖c a - P‖ = r
  /-- It ends on the circle about the translate. -/
  right : ‖c b - (P + (p + q * I))‖ = r
  /-- Between, it is outside the discs. -/
  far : ∀ t ∈ Ioo a b, ∀ s ∈ spots, r < ‖c t - s‖

/-- A trimmed segment that is simple modulo the lattice and level in the strips of part `i`. -/
structure IsTrimmed (i : Fin 3) (d p q : ℤ) (P : ℂ) (r : ℝ) (c : ℝ → ℂ) (a b : ℝ) : Prop
    extends IsTrimmedSegment p q P r c a b where
  /-- It is simple modulo the lattice. -/
  eq_of_eq : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ m n : ℤ, c t = c s + (m + n * I) → s = t
  /-- It keeps its level through the strips of part `i`. -/
  level : ∀ k s t, stripPart k = i → a ≤ s → s < t → t ≤ b → c s ∈ stripSides k →
    c t ∈ stripSides k → (∀ x ∈ Ioo s t, (c x).re ∈ Ioo ((k : ℝ) / 2) ((k + 1) / 2)) →
      sideLevel d k (c s) = sideLevel d k (c t)

namespace IsTrimmedSegment

variable {p q : ℤ} {P : ℂ} {r : ℝ} {c : ℝ → ℂ} {a b : ℝ}

/-- The second centre. -/
theorem mem' (h : IsTrimmedSegment p q P r c a b) : P + (p + q * I) ∈ spots := by
  obtain ⟨m, n, hm, hn⟩ := h.mem
  exact ⟨m + 2 * p, n + q, by simp [hm]; ring, by simp [hn]⟩

theorem notMem (h : IsTrimmedSegment p q P r c a b) {t : ℝ} (ht : t ∈ Icc a b) : c t ∉ spots := by
  intro hs
  have hend : ∀ {Q : ℂ}, Q ∈ spots → ‖c t - Q‖ ≠ r := fun hQ e => by
    have := eq_of_mem_spots hQ hs (by linarith [h.small])
    rw [this, sub_self, norm_zero] at e
    exact h.pos.ne e
  rcases ht.1.eq_or_lt with rfl | h1
  · exact hend h.mem h.left
  rcases ht.2.eq_or_lt with rfl | h2
  · exact hend h.mem' h.right
  have := h.far t ⟨h1, h2⟩ _ hs
  rw [sub_self, norm_zero] at this
  linarith [h.pos]

end IsTrimmedSegment

namespace IsTrimmed

variable {i : Fin 3} {d p q : ℤ} {P : ℂ} {r : ℝ} {c : ℝ → ℂ} {a b : ℝ}

/-- Run backwards, the segment is trimmed between the same discs. -/
theorem reverse (h : IsTrimmed i d p q P r c a b) :
    IsTrimmed i d (-p) (-q) (P + (p + q * I)) r (fun t => c (a + b - t)) a b := by
  have hmem : ∀ {t}, t ∈ Icc a b → a + b - t ∈ Icc a b := fun ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨⟨h.mem', h.lt, h.pos, h.small, by rw [abs_neg]; exact h.two_le,
    h.continuousOn.comp (by fun_prop) fun t ht => hmem ht, by simpa using h.right, ?_,
    fun t ht => h.far _ ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩, fun s hs t ht m n e => ?_,
    fun k s t hk hs hst ht hsS htS hin => ?_⟩
  · rw [show P + (p + q * I) + ((-p : ℤ) + (-q : ℤ) * I) = P by push_cast; ring]
    simpa using h.left
  · linarith [h.eq_of_eq _ (hmem hs) _ (hmem ht) m n e]
  · refine (h.level k (a + b - t) (a + b - s) hk (by linarith) (by linarith) (by linarith) htS hsS
      fun x hx => ?_).symm
    have := hin (a + b - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simpa using this

variable {k σ : ℤ}

theorem abs_re_left (h : IsTrimmed i d p q P r c a b) : |(c a).re - P.re| ≤ r := by
  have := Complex.abs_re_le_norm (c a - P)
  rwa [Complex.sub_re, h.left] at this

theorem abs_re_right (h : IsTrimmed i d p q P r c a b) : |(c b).re - P.re - p| ≤ r := by
  have := Complex.abs_re_le_norm (c b - (P + (p + q * I)))
  rw [h.right] at this
  simpa [sub_sub] using this

theorem right_notMem (h : IsTrimmed i d p q P r c a b) (hs : IsSpotSide P k σ) :
    c b ∉ spotStrip k := by
  rintro ⟨h1, h2⟩
  obtain ⟨g1, g2⟩ := abs_le.1 h.abs_re_right
  have h2p : (2 : ℝ) ≤ |(p : ℝ)| := by exact_mod_cast h.two_le
  have := h.small
  rcases le_abs.1 h2p with e | e <;> rcases hs.side with ⟨-, e'⟩ | ⟨-, e'⟩ <;> linarith

/-- **A trimmed segment that starts in the strip at its spot leaves it.** -/
theorem exists_exit (h : IsTrimmed i d p q P r c a b) (hs : IsSpotSide P k σ)
    (ha : (c a).re ∈ Ioo ((k : ℝ) / 2) ((k + 1) / 2)) :
    ∃ e ∈ Ioo a b, c e ∈ stripSides k ∧
      ∀ u ∈ Ico a e, (c u).re ∈ Ioo ((k : ℝ) / 2) ((k + 1) / 2) := by
  have hc : Continuous fun t => c (projIcc a b h.lt.le t) :=
    h.continuousOn.comp_continuous (by fun_prop) fun t => (projIcc a b h.lt.le t).2
  have hproj : ∀ {t}, t ∈ Icc a b → (projIcc a b h.lt.le t : ℝ) = t := fun ht => by
    rw [projIcc_of_mem _ ht]
  have hstart : ∀ {t}, t ∈ Icc a b → c t ∉ spotStrip k → ∃ w ∈ Icc a t, c w ∈ stripSides k := by
    intro t ht hout
    obtain ⟨w, hw, hws⟩ := exists_side_between hc ht.1 (iff_of_true
      (by simp only [hproj (left_mem_Icc.2 h.lt.le)]; exact ⟨ha.1.le, ha.2.le⟩)
      (by simpa only [hproj ht] using hout))
    exact ⟨w, hw, by simpa only [hproj (Icc_subset_Icc_right ht.2 hw)] using hws⟩
  obtain ⟨w, hw, hws⟩ := hstart (right_mem_Icc.2 h.lt.le) (h.right_notMem hs)
  obtain ⟨e, ⟨he, hes⟩, hmin⟩ := (isCompact_Icc.of_isClosed_subset
    (h.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_stripSides k))
    inter_subset_left).exists_isLeast ⟨w, hw, hws⟩
  have hea : e ≠ a := by
    rintro rfl
    rcases hes with e' | e'
    exacts [ha.1.ne' e', ha.2.ne e']
  have heb : e ≠ b := by
    rintro rfl
    exact h.right_notMem hs (stripSides_subset_spotStrip k hes)
  refine ⟨e, ⟨lt_of_le_of_ne he.1 (Ne.symm hea), lt_of_le_of_ne he.2 heb⟩, hes, fun u hu => ?_⟩
  have huI : u ∈ Icc a b := ⟨hu.1, hu.2.le.trans he.2⟩
  refine re_mem_Ioo_of_notMem_sides (by_contra fun hout => ?_)
    fun hus => (hmin ⟨huI, hus⟩).not_gt hu.2
  obtain ⟨x, hx, hxs⟩ := hstart huI hout
  exact (hmin ⟨⟨hx.1, hx.2.trans huI.2⟩, hxs⟩).not_gt (hx.2.trans_lt hu.2)

/-- The segment has a passage across a translate of the strip at the spot. -/
theorem exists_passage (h : IsTrimmed i d p q P r c a b) (hs : IsSpotSide P k σ) :
    ∃ (j : ℤ) (u w : ℝ), a < u ∧ u < w ∧ w < b ∧
      ((c u).re = (k + 2 * j : ℤ) / 2 ∧ (c w).re = (((k + 2 * j : ℤ) : ℝ) + 1) / 2 ∨
        (c u).re = (((k + 2 * j : ℤ) : ℝ) + 1) / 2 ∧ (c w).re = (k + 2 * j : ℤ) / 2) ∧
      ∀ x ∈ Ioo u w,
        (c x).re ∈ Ioo (((k + 2 * j : ℤ) : ℝ) / 2) (((k + 2 * j : ℤ) + 1) / 2) :=
  hs.exists_passage h.two_le h.lt.le h.continuousOn (h.abs_re_left.trans_lt h.small)
    (h.abs_re_right.trans_lt h.small)

/-- **The exit level.** The segment leaves the strip at its spot at the level of the spot or one
below. -/
theorem exit_level (h : IsTrimmed i d p q P r c a b) (hs : IsSpotSide P k σ)
    (hk : stripPart k = i) {e : ℝ} (he : e ∈ Ioo a b) (hside : c e ∈ stripSides k)
    (hin : ∀ u ∈ Ico a e, (c u).re ∈ Ioo ((k : ℝ) / 2) ((k + 1) / 2)) :
    sideLevel d k (c e) = sideLevel d k P ∨ sideLevel d k (c e) = sideLevel d k P - 1 := by
  obtain ⟨j, u, w, hau, huw, hwb, hend, hpass⟩ := h.exists_passage hs
  have hkj : stripPart (k + 2 * j) = i := by
    rw [← hk]
    simp [stripPart, Int.even_add]
  set N := stripCoord P σ
  have hN := continuous_stripCoord P σ
  have hsub : Icc u w ⊆ Ioo a b := fun x hx => ⟨hau.trans_le hx.1, hx.2.trans_lt hwb⟩
  have hu : u ∈ Icc u w := left_mem_Icc.2 huw.le
  have hw : w ∈ Icc u w := right_mem_Icc.2 huw.le
  -- the translates of the passage
  set T : ℤ → ℝ → ℂ := fun n x => c x + (((-j : ℤ) : ℂ) + (n : ℂ) * I) with hTdef
  have hkk : k + 2 * j + 2 * -j = k := by ring
  have huS : c u ∈ stripSides (k + 2 * j) := hend.imp And.left And.left
  have hwS : c w ∈ stripSides (k + 2 * j) :=
    hend.elim (fun e => Or.inr e.2) fun e => Or.inl e.2
  have hTS : ∀ n x, c x ∈ stripSides (k + 2 * j) → T n x ∈ stripSides k := fun n x hx => by
    have := (add_mem_stripSides_iff (k + 2 * j) (-j) n (c x)).2 hx
    rwa [hkk] at this
  have hTstrip : ∀ n x, x ∈ Icc u w → T n x ∈ spotStrip k := fun n x hx => by
    have : c x ∈ spotStrip (k + 2 * j) := by
      rcases hx.1.eq_or_lt with rfl | h1
      · exact stripSides_subset_spotStrip _ huS
      rcases hx.2.eq_or_lt with rfl | h2
      · exact stripSides_subset_spotStrip _ hwS
      · exact Ioo_subset_Icc_self (hpass x ⟨h1, h2⟩)
    have := (add_mem_spotStrip_iff (k + 2 * j) (-j) n (c x)).2 this
    rwa [hkk] at this
  have hToff : ∀ n x, x ∈ Icc u w → T n x ∉ spots := fun n x hx hmem => by
    obtain ⟨m', n', e₁, e₂⟩ := hmem
    refine h.notMem (Ioo_subset_Icc_self (hsub hx)) ⟨m' + 2 * j, n' - n, ?_, ?_⟩ <;>
      simp [T] at e₁ e₂ ⊢ <;> linarith
  obtain ⟨l₀, hl₀⟩ := hs.exists_level d (hTS 0 u huS)
  have hlev : ∀ n x, (x = u ∨ x = w) →
      sideLevel d k (T n x) = sideLevel d k P + (l₀ + n : ℤ) := fun n x hx => by
    have e : ∀ n x, sideLevel d k (T n x) = sideLevel d (k + 2 * j) (c x) + n := fun n x => by
      have := sideLevel_add d (k + 2 * j) (-j) n (c x)
      rwa [hkk] at this
    have huw' : sideLevel d (k + 2 * j) (c x) = sideLevel d (k + 2 * j) (c u) := by
      rcases hx with rfl | rfl
      exacts [rfl, (h.level _ u x hkj hau.le huw hwb.le huS hwS hpass).symm]
    have e0 := e 0 u
    rw [e, huw']
    push_cast at e0 ⊢
    linarith
  obtain ⟨xl, xr, hxl, hxr, hl0, hr1⟩ : ∃ xl xr, (xl = u ∨ xl = w) ∧ (xr = u ∨ xr = w) ∧
      (∀ n, (N (T n xl)).re = 0) ∧ ∀ n, (N (T n xr)).re = 1 := by
    have hre : ∀ n x, (N (T n x)).re = σ * (2 * ((c x).re - j - P.re)) := fun n x => by
      simp [N, T, sub_eq_add_neg]
    rcases hs.side with ⟨hσ, hP⟩ | ⟨hσ, hP⟩ <;> rcases hend with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · exact ⟨u, w, Or.inl rfl, Or.inr rfl, fun n => by rw [hre, hσ, hP, e₁]; push_cast; ring,
        fun n => by rw [hre, hσ, hP, e₂]; push_cast; ring⟩
    · exact ⟨w, u, Or.inr rfl, Or.inl rfl, fun n => by rw [hre, hσ, hP, e₂]; push_cast; ring,
        fun n => by rw [hre, hσ, hP, e₁]; push_cast; ring⟩
    · exact ⟨w, u, Or.inr rfl, Or.inl rfl, fun n => by rw [hre, hσ, hP, e₂]; push_cast; ring,
        fun n => by rw [hre, hσ, hP, e₁]; push_cast; ring⟩
    · exact ⟨u, w, Or.inl rfl, Or.inr rfl, fun n => by rw [hre, hσ, hP, e₁]; push_cast; ring,
        fun n => by rw [hre, hσ, hP, e₂]; push_cast; ring⟩
  have hIcc : ∀ {x}, (x = u ∨ x = w) → x ∈ Icc u w := fun hx => by
    rcases hx with rfl | rfl <;> assumption
  have hS : ∀ n x, (x = u ∨ x = w) → T n x ∈ stripSides k := fun n x hx => by
    rcases hx with rfl | rfl
    exacts [hTS n _ huS, hTS n _ hwS]
  -- the exit point and the piece up to it, prolonged to the spot
  have heI : e ∈ Icc a b := Ioo_subset_Icc_self he
  obtain ⟨le, hle⟩ := hs.exists_level d hside
  suffices le = 0 ∨ le = -1 by
    rcases this with rfl | rfl <;> push_cast at hle
    exacts [Or.inl (by linarith), Or.inr (by linarith)]
  set A := segment ℝ 0 (N (c a)) ∪ (N ∘ c) '' Icc a e
  set G : ℤ → Set ℂ := fun n => (N ∘ T n) '' Icc u w
  have hca : ContinuousOn (N ∘ c) (Icc a e) :=
    hN.comp_continuousOn (h.continuousOn.mono (Icc_subset_Icc_right heI.2))
  have hcT : ∀ n, ContinuousOn (N ∘ T n) (Icc u w) := fun n => hN.comp_continuousOn
    ((h.continuousOn.mono fun x hx => Ioo_subset_Icc_self (hsub hx)).add continuousOn_const)
  have hApc : IsPathConnected A :=
    ((convex_segment _ _).isPathConnected ⟨0, left_mem_segment ℝ _ _⟩).union
      (((convex_Icc a e).isPathConnected ⟨a, left_mem_Icc.2 he.1.le⟩).image' hca)
      ⟨N (c a), right_mem_segment ℝ _ _, ⟨a, left_mem_Icc.2 he.1.le, rfl⟩⟩
  have hAc : IsCompact A := by
    refine IsCompact.union ?_ (isCompact_Icc.image_of_continuousOn hca)
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  have hGpc : ∀ n, IsPathConnected (G n) := fun n =>
    ((convex_Icc u w).isPathConnected ⟨u, hu⟩).image' (hcT n)
  have hGs : ∀ n, ∀ z ∈ G n, z.re ∈ Icc (0 : ℝ) 1 := by
    rintro n _ ⟨x, hx, rfl⟩
    exact (hs.mem_spotStrip_iff _).1 (hTstrip n x hx)
  have hAs : ∀ z ∈ A, z.re ∈ Icc (0 : ℝ) 1 := by
    have h01 : (N (c a)).re ∈ Icc (0 : ℝ) 1 :=
      Ioo_subset_Icc_self ((hs.mem_Ioo_iff _).1 (hin a ⟨le_rfl, he.1⟩))
    rintro z (hz | ⟨x, hx, rfl⟩)
    · obtain ⟨s, t, hs0, ht0, hst, rfl⟩ := hz
      simp only [smul_zero, zero_add, smul_re, smul_eq_mul]
      exact ⟨mul_nonneg ht0 h01.1, mul_le_one₀ (by linarith) h01.1 h01.2⟩
    · refine (hs.mem_spotStrip_iff _).1 ?_
      rcases hx.2.eq_or_lt with rfl | h2
      · exact stripSides_subset_spotStrip _ hside
      · exact Ioo_subset_Icc_self (hin x ⟨hx.1, h2⟩)
  -- either a translate shuts the piece in, or the piece leaves at an end of it
  have key : ∀ n, (l₀ + n = 0 ∨ l₀ + n = -1) → Disjoint A (G n) ∨ le = l₀ + n := by
    intro n hn
    refine or_iff_not_imp_left.2 fun hd => ?_
    obtain ⟨z, hzA, x, hx, rfl⟩ := not_disjoint_iff.1 hd
    rcases hzA with hz | ⟨τ, hτ, hτe⟩
    · exfalso
      obtain ⟨s, t, hs0, ht0, hst, hz⟩ := hz
      have hT : T n x = P + (t : ℂ) * (c a - P) := hs.injective <| by
        refine hz.symm.trans ?_
        apply Complex.ext <;> simp [N]
        ring
      have hfar := h.far x (hsub hx) (P + ((j : ℂ) + ((-n : ℤ) : ℂ) * I)) (by
        obtain ⟨m', n', e₁, e₂⟩ := h.mem
        exact ⟨m' + 2 * j, n' - n, by simp [e₁]; ring, by simp [e₂]; ring⟩)
      rw [show c x - (P + ((j : ℂ) + ((-n : ℤ) : ℂ) * I)) = T n x - P by simp [T]; ring, hT,
        add_sub_cancel_left, norm_mul, h.left, Complex.norm_real, Real.norm_of_nonneg ht0] at hfar
      nlinarith [h.pos]
    · have hc' : c τ = c x + (((-j : ℤ) : ℂ) + (n : ℂ) * I) := hs.injective hτe
      obtain rfl := h.eq_of_eq x (Ioo_subset_Icc_self (hsub hx)) τ
        ⟨hτ.1, hτ.2.trans heI.2⟩ _ _ hc'
      have h0 : ((-j : ℤ) : ℂ) + (n : ℂ) * I = 0 := by linear_combination -hc'
      obtain ⟨h1, h2⟩ := Complex.ext_iff.1 h0
      simp at h1 h2
      obtain rfl : j = 0 := by exact_mod_cast h1
      obtain rfl : n = 0 := by exact_mod_cast h2
      have heu : e ≤ u := by
        by_contra hlt
        have := hin u ⟨hau.le, not_le.1 hlt⟩
        simp only [mul_zero, add_zero] at huS
        rcases huS with f | f <;> rw [f] at this
        exacts [this.1.false, this.2.false]
      obtain rfl : e = u := le_antisymm heu (hx.1.trans hτ.2)
      have := hlev 0 e (Or.inl rfl)
      rw [show T 0 e = c e by simp [T], hle, add_right_inj, Int.cast_inj] at this
      exact this
  obtain ⟨a0, a1⟩ := hs.coord_of_level hside (h.notMem heI) hle
  have hbd : ∀ n, (l₀ + n = 0 ∨ l₀ + n = -1) →
      ((N (T n xl)).im ∈ Ioo ((l₀ + n : ℤ) : ℝ) ((l₀ + n : ℤ) + 1)) ∧
      (N (T n xr)).im ∈ Ioo ((l₀ + n + σ * d : ℤ) : ℝ) ((l₀ + n + σ * d : ℤ) + 1) := fun n _ =>
    ⟨(hs.coord_of_level (hS n _ hxl) (hToff n _ (hIcc hxl)) (hlev n _ hxl)).1 (hl0 n),
      (hs.coord_of_level (hS n _ hxr) (hToff n _ (hIcc hxr)) (hlev n _ hxr)).2 (hr1 n)⟩
  have hNe : N (c e) ∈ A := Or.inr ⟨e, right_mem_Icc.2 he.1.le, rfl⟩
  have hN0 : (0 : ℂ) ∈ A := Or.inl (left_mem_segment ℝ _ _)
  have hup : le ≤ 0 := by
    rcases key (-l₀) (Or.inl (by ring)) with hd | hd
    swap
    · omega
    by_contra hpos
    have h1le : (1 : ℝ) ≤ le := by exact_mod_cast (show (1 : ℤ) ≤ le by omega)
    obtain ⟨bl, br⟩ := hbd (-l₀) (Or.inl (by ring))
    simp only [add_neg_cancel, zero_add, Int.cast_zero] at bl br
    refine not_interleaved (hGpc _) (isCompact_Icc.image_of_continuousOn (hcT _))
      hApc.isConnected.isPreconnected hAc (hGs _) hAs hd.symm ⟨xl, hIcc hxl, rfl⟩
      ⟨xr, hIcc hxr, rfl⟩ hN0 hNe (hl0 _) zero_re (by rw [zero_im]; exact bl.1) (Or.inr (hr1 _))
      ((hs.mem_sides_iff _).1 hside) (fun e => ?_) (fun e => ?_) fun _ e => ?_
    · simp [hr1] at e
    · have := (a0 e).1
      simp only [comp_apply]
      linarith [bl.2]
    · have := (a1 e).1
      push_cast at this br ⊢
      simp only [comp_apply]
      linarith [br.2]
  have hlow : -1 ≤ le := by
    rcases key (-l₀ - 1) (Or.inr (by ring)) with hd | hd
    swap
    · omega
    by_contra hneg
    have h1le : (le : ℝ) ≤ -2 := by exact_mod_cast (show le ≤ (-2 : ℤ) by omega)
    obtain ⟨bl, br⟩ := hbd (-l₀ - 1) (Or.inr (by ring))
    simp only [show l₀ + (-l₀ - 1) = -1 by ring] at bl br
    push_cast at bl br
    refine not_interleaved hApc hAc (hGpc _).isConnected.isPreconnected
      (isCompact_Icc.image_of_continuousOn (hcT _)) hAs (hGs _) hd hN0 hNe ⟨xl, hIcc hxl, rfl⟩
      ⟨xr, hIcc hxr, rfl⟩ zero_re (hl0 _) (by simp only [comp_apply, zero_im]; linarith [bl.2])
      ((hs.mem_sides_iff _).1 hside) (Or.inr (hr1 _)) (fun e => ?_) (fun e => ?_) fun e _ => ?_
    · have := (a0 e).2
      simp only [comp_apply]
      linarith [bl.1]
    · simp [hr1] at e
    · have := (a1 e).2
      push_cast at this
      simp only [comp_apply]
      linarith [br.1]
  omega

end IsTrimmed

end Manifold3.SeifertIsotopy

end
