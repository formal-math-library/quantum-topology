/-
The cells between flat discs with their walls moved onto the discs.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.EdgeLevels
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.CutCells

/-!
# The cells up to the discs

The bands about flat discs are a quarter wide on each side.  Moving the planes of a cell of the
cut complex onto the discs keeps its corners and their sides, so each cell is carried onto the
closed region between its discs by the combinatorics alone.  A point off the discs is in one
region and a point of a disc in exactly two.

## Main results

* `LowDimensionalTopology.Tower.isCornerModel_middle`: the region has the incidences of the cell.
* `LowDimensionalTopology.Tower.exists_two_positions`: a point of a disc is in exactly two regions.
* `LowDimensionalTopology.Tower.middlePoint_eq`: on an edge the moved corner is the nearby point of a disc.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate

noncomputable section

namespace LowDimensionalTopology.Tower

variable {τ : Type} {x : τ × Fin 10 → ℕ} {t : τ}

/-- The cutting functions of a position moved onto the discs. -/
def middleCuts (p : Position x t) (q : PositionSide p) (b : Fin 4) : ℝ :=
  positionCuts p q b + 1 / 4

/-- Moving a plane adds a quarter to its form. -/
theorem cutForm_middleCuts (p : Position x t) (q : PositionSide p) {y : Fin 4 → ℝ}
    (hy : ∑ b, y b = 1) :
    cutForm (middleCuts p) (.inr q) y = cutForm (positionCuts p) (.inr q) y + 1 / 4 := by
  simp only [cutForm, middleCuts, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hy, one_mul]

/-- The moved forms in terms of the levels. -/
theorem cutForm_middleCuts_level (p : Position x t) (q : PositionSide p) {y : Fin 4 → ℝ}
    (hy : ∑ b, y b = 1) :
    cutForm (middleCuts p) (.inr q) y =
      if q.1.2 then discLevel x t q.1.1 y - (p q.1.1 : ℕ)
      else (p q.1.1 : ℕ) + 1 - discLevel x t q.1.1 y := by
  rw [cutForm_middleCuts p q hy, cutForm_positionCuts p q hy]
  split_ifs <;> ring

/-- The disc at a side of a cell. -/
def sideDisc {p : Position x t} (q : PositionSide p) : ℕ :=
  if q.1.2 then (p q.1.1 : ℕ) - 1 else p q.1.1

/-- It is one of the discs. -/
theorem sideDisc_lt {p : Position x t} (q : PositionSide p) :
    sideDisc q < x (t, q.1.1.castLE (by norm_num)) := by
  obtain ⟨⟨k, s⟩, hs⟩ := q
  have := (p k).isLt
  cases s <;> simp [sideDisc] at hs ⊢ <;> omega

/-- A moved form is the distance from the disc at the side, up to sign. -/
theorem abs_cutForm_middleCuts {p : Position x t} (q : PositionSide p) {y : Fin 4 → ℝ}
    (hy : ∑ b, y b = 1) :
    |cutForm (middleCuts p) (.inr q) y| = |discLevel x t q.1.1 y - (sideDisc q + 1)| := by
  rw [cutForm_middleCuts_level p q hy]
  obtain ⟨⟨k, s⟩, hs⟩ := q
  cases s
  · simp [sideDisc, abs_sub_comm]
  · simp only [sideDisc, if_true] at hs ⊢
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hs.ne'), Nat.cast_one, sub_add_cancel]

variable (hx : IsDiscNumbers x)
include hx

/-- Only one moved plane passes near a point. -/
theorem eq_of_middle_near {p : Position x t} {y : stdSimplex ℝ (Fin 4)} {q q' : PositionSide p}
    (h : |cutForm (middleCuts p) (.inr q) (y : Fin 4 → ℝ)| < 1 / 2)
    (h' : |cutForm (middleCuts p) (.inr q') (y : Fin 4 → ℝ)| < 1 / 2) : q = q' := by
  rw [abs_cutForm_middleCuts q (coord_sum y)] at h
  rw [abs_cutForm_middleCuts q' (coord_sum y)] at h'
  obtain ⟨hk, hj⟩ := hx.eq_of_near (sideDisc_lt q) (sideDisc_lt q') h h'
  obtain ⟨⟨k, s⟩, hs⟩ := q
  obtain ⟨⟨k', s'⟩, hs'⟩ := q'
  subst hk
  cases s <;> cases s' <;> simp [sideDisc] at hs hs' hj ⊢ <;> omega

/-- No moved plane passes near a corner of the tetrahedron. -/
theorem half_le_abs_middleCuts (p : Position x t) (q : PositionSide p) (b : Fin 4) :
    1 / 2 ≤ |middleCuts p q b| := by
  by_contra! h
  let y : stdSimplex ℝ (Fin 4) := ⟨Pi.single b 1, single_mem_stdSimplex ℝ b⟩
  refine hx.notMem_flatBand_vertex (t := t) (R := {r | |r| < 1 / 2}) (b := b) (y := y)
    (fun r hr => by simpa using hr) (fun r hr => hr)
    (fun a ha => Pi.single_eq_of_ne ha _) ⟨q.1.1, sideDisc q, sideDisc_lt q, ?_⟩
  rw [mem_ofPred_eq, ← abs_cutForm_middleCuts q (coord_sum y)]
  simpa [y, cutForm, Pi.single_apply] using h

/-- The moved planes do not meet. -/
theorem isSeparatedCuts_middleCuts (p : Position x t) : IsSeparatedCuts (middleCuts p) where
  ne_zero q b h := by
    have := half_le_abs_middleCuts hx p q b
    rw [h, abs_zero] at this
    linarith
  eq_of_zero y hy q q' h h' := eq_of_middle_near hx (y := ⟨y, mem_stdSimplex_of_mem_cutBody hy⟩)
    (show |cutForm _ _ y| < _ by rw [h]; norm_num) (show |cutForm _ _ y| < _ by rw [h']; norm_num)

/-- The corners of the tetrahedron keep their side of a moved plane. -/
theorem sign_middleCuts (p : Position x t) (q : PositionSide p) (b : Fin 4) :
    (0 < positionCuts p q b ↔ 0 < middleCuts p q b) ∧
      (positionCuts p q b < 0 ↔ middleCuts p q b < 0) := by
  have h := half_le_abs_middleCuts hx p q b
  simp only [middleCuts] at h ⊢
  rcases le_abs.1 h with h | h <;>
    exact ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, fun _ => by linarith, fun _ => by linarith⟩

omit hx in
/-- The point on an edge where a plane that separates its ends vanishes. -/
theorem edgeZero_mem_stdSimplex {l : Fin 4 → ℝ} {a b : Fin 4} (ha : l a < 0) (hb : 0 < l b) :
    edgeZero l a b ∈ stdSimplex ℝ (Fin 4) ∧ ∑ c, edgeZero l a b c * l c = 0 := by
  have hab : a ≠ b := by rintro rfl; linarith
  have hd : 0 < l b - l a := by linarith
  obtain ⟨h1, h2, h3⟩ := edgeZero_apply (l := l) hab
  refine ⟨⟨fun c => ?_, ?_⟩, by rw [form_edgeZero]; ring⟩
  · rcases eq_or_ne c a with rfl | hca
    · rw [h1]; exact div_nonneg hb.le hd.le
    rcases eq_or_ne c b with rfl | hcb
    · rw [h2]; exact div_nonneg (by linarith) hd.le
    · rw [h3 c hca hcb]
  · have := form_edgeZero l (fun _ => 1) a b
    simp only [mul_one] at this
    rw [this, div_self hd.ne']

omit hx in
/-- An affine function of a parameter that never vanishes keeps its sign. -/
theorem pos_iff_pos_of_ne_zero {A B : ℝ} (h : ∀ r ∈ Icc (0 : ℝ) 1, (1 - r) * A + r * B ≠ 0) :
    0 < A ↔ 0 < B := by
  have hA : A ≠ 0 := fun e => h 0 (by simp) (by simp [e])
  have hB : B ≠ 0 := fun e => h 1 (by simp) (by simp [e])
  constructor <;> intro hpos <;> by_contra! hle <;>
    refine h (A / (A - B)) ?_ ?_
  · exact ⟨div_nonneg hpos.le (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
  · have : A - B ≠ 0 := by linarith
    field_simp; ring
  · have : A - B < 0 := by linarith
    exact ⟨div_nonneg_of_nonpos (by linarith) this.le, (div_le_one_of_neg this).2 (by linarith)⟩
  · have : A - B ≠ 0 := by linarith
    field_simp; ring

section Segment

variable {p : Position x t} {q : PositionSide p} {a b : Fin 4}
  (ha : positionCuts p q a < 0) (hb : 0 < positionCuts p q b)
include ha hb

/-- Between a zero of a plane and that of the moved plane the moved form is small. -/
theorem exists_segment_point {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ∃ y : stdSimplex ℝ (Fin 4),
      (y : Fin 4 → ℝ) = (1 - r) • edgeZero (positionCuts p q) a b +
        r • edgeZero (middleCuts p q) a b ∧
      |cutForm (middleCuts p) (.inr q) (y : Fin 4 → ℝ)| ≤ 1 / 4 := by
  obtain ⟨h₀, h₀'⟩ := edgeZero_mem_stdSimplex ha hb
  obtain ⟨h₁, h₁'⟩ := edgeZero_mem_stdSimplex ((sign_middleCuts hx p q a).2.1 ha)
    ((sign_middleCuts hx p q b).1.1 hb)
  refine ⟨⟨_, convex_stdSimplex ℝ (Fin 4) h₀ h₁ (by linarith [hr.2]) hr.1 (by ring)⟩, rfl, ?_⟩
  show |cutForm (middleCuts p) (.inr q) ((1 - r) • _ + r • _)| ≤ _
  rw [isAffineForm_cutForm, cutForm_middleCuts p q h₀.2,
    show cutForm (middleCuts p) (.inr q) (edgeZero (middleCuts p q) a b) = 0 from h₁',
    show cutForm (positionCuts p) (.inr q) (edgeZero (positionCuts p q) a b) = 0 from h₀',
    abs_le]
  constructor <;> linarith [hr.1, hr.2]

/-- The other planes are on the same side of a zero and of the moved zero. -/
theorem sign_edgeZero_middle {i : PositionSide p} (hi : i ≠ q) :
    0 < cutForm (positionCuts p) (.inr i) (edgeZero (positionCuts p q) a b) ↔
      0 < cutForm (middleCuts p) (.inr i) (edgeZero (middleCuts p q) a b) := by
  obtain ⟨h₀, -⟩ := edgeZero_mem_stdSimplex ha hb
  set A := cutForm (middleCuts p) (.inr i) (edgeZero (positionCuts p q) a b) with hA
  set B := cutForm (middleCuts p) (.inr i) (edgeZero (middleCuts p q) a b) with hB
  have hfar : ∀ r ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ |(1 - r) * A + r * B| := fun r hr => by
    by_contra! h
    obtain ⟨y, hy, hq⟩ := exists_segment_point hx ha hb hr
    refine hi (eq_of_middle_near hx (y := y) ?_ (hq.trans_lt (by norm_num)))
    rw [hy, isAffineForm_cutForm]
    exact h
  have h := pos_iff_pos_of_ne_zero (A := A) (B := B) fun r hr e => by
    have := hfar r hr
    rw [e, abs_zero] at this
    linarith
  rw [← h]
  have hA' := hfar 0 (by simp)
  simp only [sub_zero, one_mul, zero_mul, add_zero] at hA'
  rw [hA, cutForm_middleCuts p i h₀.2] at hA' ⊢
  rcases le_abs.1 hA' with h | h <;> constructor <;> intro <;> linarith

end Segment

/-- The corners of the cell are those of the region. -/
def middleCorner (p : Position x t) :
    CutCorner (positionCuts p) ≃ CutCorner (middleCuts p) :=
  Equiv.sumCongr (Equiv.subtypeEquivRight fun a => forall_congr' fun q =>
      (sign_middleCuts hx p q a).1)
    (Equiv.subtypeEquivRight fun q => by
      rw [← (sign_middleCuts hx p q.1 q.2.1).2, ← (sign_middleCuts hx p q.1 q.2.2).1]
      refine and_congr_right fun ha => and_congr_right fun hb => forall₂_congr fun i hi => ?_
      exact sign_edgeZero_middle hx ha hb hi)

/-- The moved place of a corner. -/
def middlePoint (p : Position x t) (j : CutCorner (positionCuts p)) : Fin 4 → ℝ :=
  cutPoint (middleCuts p) (middleCorner hx p j)

/-- A corner keeps its sides. -/
theorem cutSides_middleCorner (p : Position x t) (j : CutCorner (positionCuts p)) :
    cutSides (middleCuts p) (middleCorner hx p j) = cutSides (positionCuts p) j := by
  rcases j with a | q <;> rfl

/-- **The region has the incidences of the cell.** -/
theorem isCornerModel_middle (p : Position x t) :
    IsCornerModel (cutSides (positionCuts p)) (cutForm (middleCuts p)) sumOne
      (middlePoint hx p) := by
  have h := (isSeparatedCuts_middleCuts hx p).isCornerModel
  refine ⟨h.affine, h.line_mem, h.compact, fun j => h.corner_mem _, fun j i hi =>
    h.corner_zero _ i (by rwa [cutSides_middleCorner]), fun j i hi =>
    h.corner_pos _ i (by rwa [cutSides_middleCorner]), fun y hy hy' => ?_, fun j S hS i hi => ?_⟩
  · obtain ⟨j', hj'⟩ := h.exists_corner y hy hy'
    obtain ⟨j, rfl⟩ := (middleCorner hx p).surjective j'
    exact ⟨j, by simpa [cutSides_middleCorner] using hj'⟩
  · obtain ⟨j', h1, h2⟩ := h.pattern (middleCorner hx p j) S (by rwa [cutSides_middleCorner]) i hi
    obtain ⟨j', rfl⟩ := (middleCorner hx p).surjective j'
    rw [cutSides_middleCorner] at h1 h2
    exact ⟨j', h1, h2⟩

/-! ### Points in the regions -/

omit hx in
/-- A point of a tetrahedron is in some region. -/
theorem exists_position_middle (y : stdSimplex ℝ (Fin 4)) :
    ∃ p : Position x t, (y : Fin 4 → ℝ) ∈ cutBody (middleCuts p) := by
  classical
  let n : Fin 7 → ℕ := fun k => x (t, k.castLE (by norm_num))
  let m : Fin 7 → ℕ := fun k => Nat.findGreatest (fun i => (i : ℝ) < discLevel x t k y) (n k)
  refine ⟨fun k => ⟨m k, Nat.lt_succ_of_le (Nat.findGreatest_le _)⟩, coord_sum y, ?_⟩
  rintro (a | ⟨⟨k, s⟩, hs⟩)
  · exact coord_nonneg y a
  rw [cutForm_middleCuts_level _ _ (coord_sum y)]
  cases s
  · simp only [Bool.false_eq_true, if_false] at hs ⊢
    have hle : ¬((m k + 1 : ℕ) : ℝ) < discLevel x t k y :=
      Nat.findGreatest_is_greatest (P := fun i : ℕ => (i : ℝ) < discLevel x t k y)
        (Nat.lt_succ_self (m k)) hs
    push_cast at hle
    linarith
  · simp only [if_true] at hs ⊢
    have hlt : ((m k : ℕ) : ℝ) < discLevel x t k y :=
      Nat.findGreatest_of_ne_zero (P := fun i : ℕ => (i : ℝ) < discLevel x t k y) (n := n k)
        rfl hs.ne'
    linarith

omit hx in
/-- The levels of a point of a region lie between its discs. -/
theorem level_bounds {p : Position x t} {y : Fin 4 → ℝ} (hy : y ∈ cutBody (middleCuts p))
    (k : Fin 7) :
    (0 < (p k : ℕ) → ((p k : ℕ) : ℝ) ≤ discLevel x t k y) ∧
      ((p k : ℕ) < x (t, k.castLE (by norm_num)) → discLevel x t k y ≤ (p k : ℕ) + 1) := by
  constructor <;> intro hk
  · have := hy.2 (.inr ⟨(k, true), hk⟩)
    rw [cutForm_middleCuts_level p _ hy.1, if_pos rfl] at this
    linarith
  · have := hy.2 (.inr ⟨(k, false), hk⟩)
    rw [cutForm_middleCuts_level p _ hy.1, if_neg Bool.false_ne_true] at this
    linarith

omit hx in
/-- Two regions at one point differ only at a disc through it. -/
theorem exists_disc_of_ne {p p' : Position x t} {y : Fin 4 → ℝ}
    (hy : y ∈ cutBody (middleCuts p)) (hy' : y ∈ cutBody (middleCuts p')) {k : Fin 7}
    (hk : (p k : ℕ) < p' k) :
    (p k : ℕ) < x (t, k.castLE (by norm_num)) ∧ discLevel x t k y = (p k : ℕ) + 1 := by
  have hlt : (p k : ℕ) < x (t, k.castLE (by norm_num)) := by have := (p' k).isLt; omega
  refine ⟨hlt, le_antisymm ((level_bounds hy k).2 hlt) (le_trans ?_
    ((level_bounds hy' k).1 (by omega)))⟩
  exact_mod_cast hk

omit hx in
/-- A point off the discs is in one region. -/
theorem eq_position_of_notMem {p p' : Position x t} {y : stdSimplex ℝ (Fin 4)}
    (hy : (y : Fin 4 → ℝ) ∈ cutBody (middleCuts p))
    (hy' : (y : Fin 4 → ℝ) ∈ cutBody (middleCuts p')) (h : y ∉ flatBand x t {0}) : p = p' := by
  funext k
  refine Fin.ext (le_antisymm ?_ ?_) <;> by_contra! hk
  · exact h ⟨k, p' k, (exists_disc_of_ne hy' hy hk).1, by
      simp [(exists_disc_of_ne hy' hy hk).2]⟩
  · exact h ⟨k, p k, (exists_disc_of_ne hy hy' hk).1, by
      simp [(exists_disc_of_ne hy hy' hk).2]⟩

omit hx in
/-- Next to a disc through a point the position is the disc or the next. -/
theorem position_eq_or {p : Position x t} {y : Fin 4 → ℝ} (hy : y ∈ cutBody (middleCuts p))
    {k : Fin 7} {j : ℕ} (hj : j < x (t, k.castLE (by norm_num)))
    (hlev : discLevel x t k y = j + 1) : (p k : ℕ) = j ∨ (p k : ℕ) = j + 1 := by
  by_contra! h
  rcases lt_or_gt_of_ne h.1 with hlt | hgt
  · have h1 := (level_bounds hy k).2 (hlt.trans hj)
    have h2 : ((p k : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast hlt
    linarith
  · have h1 := (level_bounds hy k).1 (by omega)
    have h2 : (j : ℝ) + 2 ≤ (p k : ℕ) := by exact_mod_cast (show j + 2 ≤ (p k : ℕ) by omega)
    linarith

omit hx in
/-- A region at a point of a disc has a moved plane through it. -/
theorem exists_side_of_disc {p : Position x t} {y : stdSimplex ℝ (Fin 4)}
    (hy : (y : Fin 4 → ℝ) ∈ cutBody (middleCuts p)) (h : y ∈ flatBand x t {0}) :
    ∃ q, cutForm (middleCuts p) (.inr q) (y : Fin 4 → ℝ) = 0 := by
  obtain ⟨k, j, hj, hr⟩ := h
  rw [mem_singleton_iff, sub_eq_zero] at hr
  rcases position_eq_or hy hj hr with e | e
  · refine ⟨⟨(k, false), show (p k : ℕ) < _ from e.trans_lt hj⟩, ?_⟩
    rw [cutForm_middleCuts_level p _ hy.1, if_neg Bool.false_ne_true, hr, e]
    ring
  · refine ⟨⟨(k, true), show 0 < (p k : ℕ) by omega⟩, ?_⟩
    rw [cutForm_middleCuts_level p _ hy.1, if_pos rfl, hr, e]
    push_cast
    ring

omit hx in
/-- A moved plane lies on a disc. -/
theorem mem_disc_of_side {p : Position x t} {y : stdSimplex ℝ (Fin 4)} {q : PositionSide p}
    (h : cutForm (middleCuts p) (.inr q) (y : Fin 4 → ℝ) = 0) : y ∈ flatBand x t {0} := by
  refine ⟨q.1.1, sideDisc q, sideDisc_lt q, abs_eq_zero.1 ?_⟩
  rw [← abs_cutForm_middleCuts q (coord_sum y), h, abs_zero]

/-- **A point of a disc is in exactly two regions**, one on each side. -/
theorem exists_two_positions {y : stdSimplex ℝ (Fin 4)} (h : y ∈ flatBand x t {0}) :
    ∃ p p' : Position x t, (∃ k, (p k : ℕ) + 1 = p' k) ∧
      (y : Fin 4 → ℝ) ∈ cutBody (middleCuts p) ∧ (y : Fin 4 → ℝ) ∈ cutBody (middleCuts p') ∧
        ∀ p'' : Position x t, (y : Fin 4 → ℝ) ∈ cutBody (middleCuts p'') → p'' = p ∨ p'' = p' := by
  classical
  obtain ⟨k, j, hj, hr⟩ := h
  rw [mem_singleton_iff, sub_eq_zero] at hr
  obtain ⟨p₀, hp₀⟩ := exists_position_middle (x := x) (t := t) y
  let P : Fin (x (t, k.castLE (by norm_num)) + 1) → Position x t := Function.update p₀ k
  have hP : ∀ i : Fin (x (t, k.castLE (by norm_num)) + 1), ((i : ℕ) = j ∨ (i : ℕ) = j + 1) →
      (y : Fin 4 → ℝ) ∈ cutBody (middleCuts (P i)) := by
    refine fun i hi => ⟨coord_sum y, ?_⟩
    rintro (a | ⟨⟨k', s⟩, hs⟩)
    · exact coord_nonneg y a
    rw [cutForm_middleCuts_level _ _ (coord_sum y)]
    rcases eq_or_ne k' k with rfl | hne
    · simp only [P, update_self] at hs ⊢
      have hlo : (i : ℝ) ≤ j + 1 := by exact_mod_cast (show (i : ℕ) ≤ j + 1 by omega)
      have hhi : (j : ℝ) ≤ (i : ℕ) := by exact_mod_cast (show j ≤ (i : ℕ) by omega)
      split_ifs <;> linarith
    · have := hp₀.2 (.inr ⟨(k', s), by simpa [P, update_of_ne hne] using hs⟩)
      rw [cutForm_middleCuts_level _ _ (coord_sum y)] at this
      simpa [P, update_of_ne hne] using this
  refine ⟨P ⟨j, by omega⟩, P ⟨j + 1, by omega⟩, ⟨k, by simp [P]⟩, hP _ (Or.inl rfl),
    hP _ (Or.inr rfl), fun p'' hp'' => ?_⟩
  have hoff : ∀ k', k' ≠ k → p'' k' = p₀ k' := fun k' hk' => by
    refine Fin.ext (le_antisymm ?_ ?_) <;> by_contra! hlt <;>
      [obtain ⟨h1, h2⟩ := exists_disc_of_ne hp₀ hp'' hlt;
       obtain ⟨h1, h2⟩ := exists_disc_of_ne hp'' hp₀ hlt] <;>
      exact hk' (hx.eq_of_near h1 hj (y := y) (by simp [h2]) (by simp [hr])).1
  rcases position_eq_or hp'' hj hr with e | e
  · exact Or.inl (eq_update_iff.2 ⟨Fin.ext e, hoff⟩)
  · exact Or.inr (eq_update_iff.2 ⟨Fin.ext e, hoff⟩)

/-- **On an edge a moved corner is at the point of a disc next to the corner.** -/
theorem middlePoint_eq (p : Position x t) (q : PositionSide p) (a b : Fin 4)
    (hq : positionCuts p q a < 0 ∧ 0 < positionCuts p q b ∧
      ∀ i, i ≠ q → 0 < cutForm (positionCuts p) (.inr i) (edgeZero (positionCuts p q) a b)) :
    ∃ n : ℕ, 0 < edgeGaps x t a b ∧
      middlePoint hx p (.inr ⟨(q, a, b), hq⟩) b * edgeGaps x t a b = n ∧
      |positionPoint ⟨t, p⟩ (.inr ⟨(q, a, b), hq⟩) b * edgeGaps x t a b - n| ≤ 1 / 4 := by
  obtain ⟨ha, hb, -⟩ := id hq
  have hab : a ≠ b := by rintro rfl; linarith
  set z₀ := edgeZero (positionCuts p q) a b with hz₀
  set z₁ := edgeZero (middleCuts p q) a b with hz₁
  set N := edgeGaps x t a b with hN
  show ∃ n : ℕ, 0 < N ∧ z₁ b * N = n ∧ |z₀ b * N - n| ≤ 1 / 4
  have hsupp : ∀ c, c ≠ a → c ≠ b → z₀ c = 0 ∧ z₁ c = 0 := fun c h1 h2 =>
    ⟨(edgeZero_apply hab).2.2 c h1 h2, (edgeZero_apply hab).2.2 c h1 h2⟩
  have hnear : ∀ r ∈ Icc (0 : ℝ) 1, ∃ i : ℕ, i + 1 < N ∧
      |((1 - r) * z₀ b + r * z₁ b) * N - (i + 1)| ≤ 1 / 4 := fun r hr => by
    obtain ⟨y, hy, hyq⟩ := exists_segment_point hx ha hb hr
    obtain ⟨-, -, h3, h4⟩ := band_symm_small (c := 1 / 4) (by norm_num)
    have hband : y ∈ flatBand x t {r | |r| ≤ 1 / 4} := by
      refine ⟨q.1.1, sideDisc q, sideDisc_lt q, ?_⟩
      rw [mem_ofPred_eq, ← abs_cutForm_middleCuts q (coord_sum y)]
      exact hyq
    rw [hx.mem_flatBand_iff_edge h3 h4 hab fun c h1 h2 => by
      simp [hy, ← hz₀, ← hz₁, hsupp c h1 h2]] at hband
    obtain ⟨i, hi, hib⟩ := hband
    exact ⟨i, hi, by simpa [hy, ← hz₀, ← hz₁] using hib⟩
  obtain ⟨h₁, h₁'⟩ := edgeZero_mem_stdSimplex ((sign_middleCuts hx p q a).2.1 ha)
    ((sign_middleCuts hx p q b).1.1 hb)
  have hdisc : (⟨z₁, h₁⟩ : stdSimplex ℝ (Fin 4)) ∈ flatBand x t {0} :=
    mem_disc_of_side (q := q) h₁'
  rw [hx.mem_flatBand_iff_edge (by simp) (by simp) hab fun c h1 h2 => (hsupp c h1 h2).2] at hdisc
  obtain ⟨i₁, hi₁, e₁⟩ := hdisc
  rw [mem_singleton_iff, sub_eq_zero] at e₁
  obtain ⟨i₀, hi₀, h₀⟩ := hnear 0 (by simp)
  change z₁ b * N = i₁ + 1 at e₁
  refine ⟨i₁ + 1, by omega, by push_cast; exact e₁, ?_⟩
  suffices i₀ = i₁ by simpa [← this] using h₀
  by_contra hne
  -- between two integers there is one half
  set A := z₀ b * N
  set B := z₁ b * N
  have hA : |A - (i₀ + 1)| ≤ 1 / 4 := by simpa [A] using h₀
  have hB : B = i₁ + 1 := e₁
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ((i₀ + 1 : ℕ) ≤ m ∧ m < i₁ + 1) ∨ (i₁ + 1 ≤ m ∧ m < i₀ + 1) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨i₀ + 1, Or.inl ⟨le_rfl, by omega⟩⟩
    · exact ⟨i₁ + 1, Or.inr ⟨le_rfl, by omega⟩⟩
  have hhalf : (A ≤ m + 1 / 2 ∧ (m : ℝ) + 1 / 2 ≤ B) ∨ (B ≤ m + 1 / 2 ∧ (m : ℝ) + 1 / 2 ≤ A) := by
    have := abs_le.1 hA
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1' : (i₀ : ℝ) + 1 ≤ m := by exact_mod_cast h1
      have h2' : (m : ℝ) + 1 ≤ i₁ + 1 := by exact_mod_cast h2
      exact Or.inl ⟨by linarith, by linarith⟩
    · have h1' : (i₁ : ℝ) + 1 ≤ m := by exact_mod_cast h1
      have h2' : (m : ℝ) + 1 ≤ i₀ + 1 := by exact_mod_cast h2
      exact Or.inr ⟨by linarith, by linarith⟩
  obtain ⟨r, hr, hrA⟩ : ∃ r ∈ Icc (0 : ℝ) 1, (1 - r) * A + r * B = m + 1 / 2 := by
    have hc : ContinuousOn (fun r : ℝ => (1 - r) * A + r * B) (uIcc 0 1) := by fun_prop
    obtain ⟨r, hr, e⟩ := intermediate_value_uIcc hc (show (m : ℝ) + 1 / 2 ∈ uIcc _ _ by
      rw [mem_uIcc]; simpa using hhalf)
    exact ⟨r, uIcc_of_le (zero_le_one' ℝ) ▸ hr, e⟩
  obtain ⟨i, -, hi⟩ := hnear r hr
  rw [show ((1 - r) * z₀ b + r * z₁ b) * N = (1 - r) * A + r * B by simp [A, B]; ring, hrA,
    abs_le] at hi
  rcases Nat.lt_or_ge m (i + 1) with h | h
  · have : (m : ℝ) + 1 ≤ i + 1 := by exact_mod_cast h
    linarith [hi.2]
  · have : (i : ℝ) + 1 ≤ m := by exact_mod_cast h
    linarith [hi.1]

end LowDimensionalTopology.Tower
