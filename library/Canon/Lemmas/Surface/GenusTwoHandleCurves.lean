/-
Curves along the two handles of the standard surface of genus two.
-/
import Canon.Lemmas.DAHA.GenusTwo.StandardCurves
import Canon.Lemmas.Surface.GenusTwoSheetCircles

/-!
# Curves along the two handles of genus two

The left hole, the middle section, the right hole and the right section form a chain of four
curves of `Surface.standard 2`.  The outer seam, and a circle just inside it in the lower sheet,
each cross the last of them once and miss the first three; with the left and the right hole they
cut off the upper sheet and the inner part of the lower one.

## Main definitions

* `Surface.GenusTwo.leftHole`, `rightHole`, `middleSection`, `rightSection`, `outerSeam`,
  `innerCircle`: these curves.

## Main results

* `Surface.GenusTwo.crossOnce_chain`, `Surface.GenusTwo.disjoint_chain`
* `Surface.GenusTwo.exists_piece_upper`, `Surface.GenusTwo.exists_piece_lower`
-/

noncomputable section

open Topology Set GenusTwoDAHA GenusTwoDAHA.StandardSurface

namespace Surface.GenusTwo

/-- The rim of the left hole. -/
def leftHole : Set (standard 2) := range (holeLoop 2 0)

/-- The rim of the right hole. -/
def rightHole : Set (standard 2) := range (holeLoop 2 1)

/-- The section between the holes. -/
def middleSection : Set (standard 2) := axisSection (-1 / 3) (1 / 3)

/-- The section right of the holes. -/
def rightSection : Set (standard 2) := axisSection (2 / 3) 1

/-- The outer seam. -/
def outerSeam : Set (standard 2) := range outerLoop

/-- The circle of radius `9/10` in the lower sheet. -/
def innerCircle : Set (standard 2) := lowerCircle 0 (9 / 10)

/-- The squared distance from a real centre to a projected point. -/
theorem dist_proj_sq (q : standard 2) (a : ℝ) :
    dist (proj q) (a : ℂ) ^ 2 =
      ((q : EuclideanSpace ℝ (Fin 3)) 0 - a) ^ 2 + (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 := by
  rw [dist_eq_norm, norm_sub_ofReal_sq]; rfl

/-- A point at height zero is on a seam. -/
theorem mem_seams_of_height_eq_zero {q : standard 2}
    (h : (q : EuclideanSpace ℝ (Fin 3)) 2 = 0) :
    q ∈ outerSeam ∪ leftHole ∪ rightHole := by
  rcases mem_seam_of_height_eq_zero h with h | ⟨i, h⟩
  · exact .inl (.inl h)
  · rcases eq_zero_or_eq_one i with rfl | rfl
    exacts [.inl (.inr h), .inr h]

/-- The seams lie at height zero. -/
theorem height_seam {q : standard 2} (h : q ∈ outerSeam ∪ leftHole ∪ rightHole) :
    (q : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
  rcases h with (h | h) | h
  exacts [((mem_range_outerLoop_iff q).1 h).1, ((StandardSurface.mem_range_holeLoop_iff 0 q).1 h).1,
    ((StandardSurface.mem_range_holeLoop_iff 1 q).1 h).1]

/-- The five curves are simple closed curves. -/
theorem isSimpleClosedCurve_chain :
    IsSimpleClosedCurve leftHole ∧ IsSimpleClosedCurve middleSection ∧
      IsSimpleClosedCurve rightHole ∧ IsSimpleClosedCurve rightSection ∧
      IsSimpleClosedCurve outerSeam := by
  refine ⟨isSimpleClosedCurve_range_holeLoop 0, ?_, isSimpleClosedCurve_range_holeLoop 1, ?_,
    isSimpleClosedCurve_range_outerLoop⟩
  · have h := isSimpleClosedCurve_axisSection (m := 0) (h := 1 / 3) (by norm_num)
      (R := fun x => (1 - x ^ 2) * (4 / 9 - x ^ 2)) (by fun_prop)
      (fun x h1 h2 => mul_pos (by nlinarith) (by nlinarith))
      (fun x => by simp only [prof]; ring)
    norm_num at h
    convert h using 2 <;> norm_num [middleSection]
  · have h := isSimpleClosedCurve_axisSection (m := 5 / 6) (h := 1 / 6) (by norm_num)
      (R := fun x => (1 + x) * (x + 2 / 3) * (x + 1 / 3) * (x - 1 / 3)) (by fun_prop)
      (fun x h1 h2 => by
        have : 0 < 1 + x := by linarith
        have : 0 < x + 2 / 3 := by linarith
        have : 0 < x + 1 / 3 := by linarith
        have : 0 < x - 1 / 3 := by linarith
        positivity)
      (fun x => by simp only [prof]; ring)
    norm_num at h
    exact h

/-- Neighbours in the chain cross once, and the outer seam crosses its last curve once. -/
theorem crossOnce_chain :
    CrossOnce leftHole middleSection ∧ CrossOnce rightHole middleSection ∧
      CrossOnce rightHole rightSection ∧ CrossOnce outerSeam rightSection :=
  ⟨crossOnce_seam_oval 1 0 (by decide), crossOnce_seam_oval 2 0 (by decide),
    crossOnce_seam_oval 2 1 (by decide), crossOnce_seam_oval 0 1 (by decide)⟩

/-- The other pairs of the five curves are disjoint. -/
theorem disjoint_chain :
    Disjoint leftHole rightHole ∧ Disjoint leftHole rightSection ∧
      Disjoint middleSection rightSection ∧ Disjoint leftHole outerSeam ∧
      Disjoint middleSection outerSeam ∧ Disjoint rightHole outerSeam :=
  ⟨pairwise_disjoint_seam (show (1 : Fin 3) ≠ 2 by decide), disjoint_seam_oval 1,
    disjoint_axisSection (by norm_num), pairwise_disjoint_seam (show (1 : Fin 3) ≠ 0 by decide),
    (disjoint_seam_oval 0).symm, pairwise_disjoint_seam (show (2 : Fin 3) ≠ 0 by decide)⟩

/-- A circle of the lower sheet misses the seams. -/
theorem disjoint_lowerCircle_seams (c : ℂ) (r : ℝ) :
    Disjoint (lowerCircle c r) (outerSeam ∪ leftHole ∪ rightHole) :=
  disjoint_left.2 fun _ hq h => hq.1.ne (height_seam h)

/-- Circles of the lower sheet about one centre of different radii are disjoint. -/
theorem disjoint_lowerCircle (c : ℂ) {r s : ℝ} (h : r ≠ s) :
    Disjoint (lowerCircle c r) (lowerCircle c s) :=
  disjoint_left.2 fun _ hq hq' => h (hq.2.symm.trans hq'.2)

/-- A circle of the lower sheet misses the sections over intervals free of its two points on the
axis. -/
theorem disjoint_lowerCircle_axisSection {c r a b : ℝ}
    (h₁ : c + r < a ∨ b < c + r) (h₂ : c - r < a ∨ b < c - r) :
    Disjoint (lowerCircle c r) (axisSection a b) :=
  disjoint_left.2 fun q hq ⟨hy, ha, hb⟩ => by
    have h := dist_proj_sq q c
    rw [hq.2, hy] at h
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h.trans (by ring) : r ^ 2 =
      ((q : EuclideanSpace ℝ (Fin 3)) 0 - c) ^ 2) with e | e
    · rcases h₁ with h' | h' <;> linarith
    · rcases h₂ with h' | h' <;> linarith

/-- The circle inside the outer seam is a simple closed curve. -/
theorem isSimpleClosedCurve_innerCircle : IsSimpleClosedCurve innerCircle :=
  isSimpleClosedCurve_lowerCircle (by norm_num) fun w hw => by
    rw [dist_zero_right] at hw
    have h := norm_sq_eq w
    rw [hw] at h
    exact prof_pos_of_norm_sq (by linarith) (by linarith)
where
  prof_pos_of_norm_sq {w : ℂ} (h1 : 4 / 9 < w.re ^ 2 + w.im ^ 2)
      (h2 : w.re ^ 2 + w.im ^ 2 < 1) : 0 < prof w :=
    (prof_pos_iff w).2 ⟨h2, by nlinarith [sq_nonneg (w.re + 3 / 5), sq_nonneg w.im],
      by nlinarith [sq_nonneg (w.re - 3 / 5), sq_nonneg w.im]⟩

/-- The circle inside the outer seam crosses the right section once and misses the other four
curves. -/
theorem innerCircle_spec :
    CrossOnce innerCircle rightSection ∧ Disjoint innerCircle middleSection ∧
      Disjoint innerCircle leftHole ∧ Disjoint innerCircle rightHole ∧
      Disjoint innerCircle outerSeam := by
  have hs := disjoint_lowerCircle_seams 0 (9 / 10)
  simp only [disjoint_union_right] at hs
  refine ⟨?_, ?_, hs.1.2, hs.2, hs.1.1⟩
  · have := crossOnce_lowerCircle_axisSection (c := 0) (r := 9 / 10) (σ := 1) (a := 2 / 3) (b := 1)
      (by norm_num) (by norm_num) (fun w hw => by
        rw [Complex.ofReal_zero, dist_zero_right] at hw
        have h := norm_sq_eq w
        rw [hw] at h
        exact isSimpleClosedCurve_innerCircle.prof_pos_of_norm_sq (by linarith) (by linarith))
      (by norm_num) (by norm_num)
    simpa [innerCircle, rightSection] using this
  · have := disjoint_lowerCircle_axisSection (c := 0) (r := 9 / 10) (a := -1 / 3) (b := 1 / 3)
      (.inr (by norm_num)) (.inl (by norm_num))
    simpa [innerCircle, middleSection] using this

/-- Curves containing the seams and none of whose points is above cut off the upper sheet. -/
theorem exists_piece_upper {T U : Set (standard 2)} (hs : outerSeam ∪ leftHole ∪ rightHole ⊆ T)
    (hT : ∀ q ∈ T, (q : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0)
    (hU : ∀ q ∈ U, (q : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0) :
    ∃ x ∉ T, Disjoint (connectedComponentIn Tᶜ x) U := by
  have hw : 0 < prof 0 := by norm_num [prof]
  let p := upper 0
  have hp : 0 < (p : EuclideanSpace ℝ (Fin 3)) 2 := by
    rw [height_upper hw.le]; exact Real.sqrt_pos.2 hw
  have hpT : p ∉ T := fun h => (hT p h).not_gt hp
  refine ⟨p, hpT, (disjoint_left.2 fun (q : standard 2)
    (hq : q ∈ {q : standard 2 | 0 < (q : EuclideanSpace ℝ (Fin 3)) 2}) hq' =>
    (hU q hq').not_gt hq).mono_left
        (isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
      (isOpen_lt continuous_const continuous_height) ⟨p, mem_connectedComponentIn hpT, hp⟩ ?_)⟩
  rintro q ⟨hq, hqC⟩
  have hqT : q ∉ T := connectedComponentIn_subset _ _ hqC
  have h0 : (0 : ℝ) ≤ (q : EuclideanSpace ℝ (Fin 3)) 2 :=
    closure_lt_subset_le continuous_const continuous_height hq
  rcases h0.lt_or_eq with h | h
  exacts [h, absurd (hs (mem_seams_of_height_eq_zero h.symm)) hqT]

/-- The part of the lower sheet between two circles about `c`. -/
def lowerRing (c : ℂ) (r s : ℝ) : Set (standard 2) :=
  {q | (q : EuclideanSpace ℝ (Fin 3)) 2 < 0 ∧ r < dist (proj q) c ∧ dist (proj q) c < s}

/-- Curves cut off a part of the lower sheet between two circles if they contain the points that
can be on its frontier and none inside. -/
theorem exists_piece_lower {T U : Set (standard 2)} (c : ℂ) (r s : ℝ) {w : ℂ} (hw : 0 < prof w)
    (hw' : r < dist w c ∧ dist w c < s)
    (hT : ∀ q : standard 2, (q : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0 → r ≤ dist (proj q) c →
      dist (proj q) c ≤ s → q ∉ lowerRing c r s → q ∈ T)
    (hT' : Disjoint T (lowerRing c r s)) (hU : Disjoint U (lowerRing c r s)) :
    ∃ x ∉ T, Disjoint (connectedComponentIn Tᶜ x) U := by
  obtain ⟨p, hp, hpw⟩ := exists_lower hw
  have hd : Continuous fun q : standard 2 => dist (proj q) c :=
    continuous_proj.dist continuous_const
  have hpW : p ∈ lowerRing c r s := ⟨hp, hpw.symm ▸ hw'⟩
  have hW : IsOpen (lowerRing c r s) := (isOpen_lt continuous_height continuous_const).inter
    ((isOpen_lt continuous_const hd).inter (isOpen_lt hd continuous_const))
  have hcl : closure (lowerRing c r s) ⊆ {q : standard 2 |
      (q : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0 ∧ r ≤ dist (proj q) c ∧ dist (proj q) c ≤ s} :=
    closure_minimal (fun q h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩)
      ((isClosed_le continuous_height continuous_const).inter
        ((isClosed_le continuous_const hd).inter (isClosed_le hd continuous_const)))
  have hpT : p ∉ T := fun h => disjoint_left.1 hT' h hpW
  refine ⟨p, hpT,
      hU.symm.mono_left (isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
    hW ⟨p, mem_connectedComponentIn hpT, hpW⟩ ?_)⟩
  rintro q ⟨hq, hqC⟩
  have hqT : q ∉ T := connectedComponentIn_subset _ _ hqC
  by_contra h
  exact hqT (hT q (hcl hq).1 (hcl hq).2.1 (hcl hq).2.2 h)

/-- Curves containing the left hole, the right hole and the inner circle, and none of whose points
is inside the last, cut off its inside. -/
theorem exists_piece_inner {T U : Set (standard 2)}
    (hs : leftHole ∪ rightHole ∪ innerCircle ⊆ T) (hT : Disjoint T (lowerRing 0 (-1) (9 / 10)))
    (hU : Disjoint U (lowerRing 0 (-1) (9 / 10))) :
    ∃ x ∉ T, Disjoint (connectedComponentIn Tᶜ x) U := by
  refine exists_piece_lower 0 (-1) (9 / 10) (w := 0) (by norm_num [prof]) (by norm_num) ?_ hT hU
  intro q hz _ hd hn
  rcases hz.lt_or_eq with hz | hz
  · rcases hd.lt_or_eq with hd' | hd'
    · exact absurd ⟨hz, by linarith [dist_nonneg (x := proj q) (y := 0)], hd'⟩ hn
    · exact hs (.inr ⟨hz, hd'⟩)
  · rcases mem_seams_of_height_eq_zero hz with (h | h) | h
    · have e := dist_proj_sq q 0
      rw [Complex.ofReal_zero, sub_zero, ((mem_range_outerLoop_iff q).1 h).2] at e
      nlinarith [dist_nonneg (x := proj q) (y := 0)]
    · exact hs (.inl (.inl h))
    · exact hs (.inl (.inr h))

/-- A circle of the lower sheet has no point in a ring about its centre that does not reach its
radius. -/
theorem disjoint_lowerCircle_ring (c : ℂ) {ρ r s : ℝ} (h : ρ ≤ r ∨ s ≤ ρ) :
    Disjoint (lowerCircle c ρ) (lowerRing c r s) :=
  disjoint_left.2 fun q hq h' => by
    rcases h with h | h <;> linarith [hq.2, h'.2.1, h'.2.2]

/-- Sets at height zero miss the rings. -/
theorem disjoint_seams_ring (c : ℂ) (r s : ℝ) :
    Disjoint leftHole (lowerRing c r s) ∧ Disjoint rightHole (lowerRing c r s) ∧
      Disjoint outerSeam (lowerRing c r s) :=
  ⟨disjoint_left.2 fun _ h h' => h'.1.ne (height_seam (.inl (.inr h))),
    disjoint_left.2 fun _ h h' => h'.1.ne (height_seam (.inr h)),
    disjoint_left.2 fun _ h h' => h'.1.ne (height_seam (.inl (.inl h)))⟩

/-- The curves are not above. -/
theorem height_nonpos (c : ℂ) (r : ℝ) :
    (∀ q ∈ leftHole, (q : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0) ∧
      (∀ q ∈ rightHole, (q : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0) ∧
      (∀ q ∈ outerSeam, (q : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0) ∧
      ∀ q ∈ lowerCircle c r, (q : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0 :=
  ⟨fun _ h => (height_seam (.inl (.inr h))).le, fun _ h => (height_seam (.inr h)).le,
    fun _ h => (height_seam (.inl (.inl h))).le, fun _ h => h.1.le⟩

/-! ### A point and a small circle below -/

/-- A small circle of the lower sheet off the axis. -/
def smallCircle : Set (standard 2) := lowerCircle ⟨0, 1 / 2⟩ (1 / 20)

/-- A point of the lower sheet near the outer seam, off the axis. -/
def lowerPoint : standard 2 :=
  (exists_lower (w := ⟨0, 19 / 20⟩) (by norm_num [prof])).choose

/-- Where the lower point is. -/
theorem lowerPoint_spec :
    (lowerPoint : EuclideanSpace ℝ (Fin 3)) 2 < 0 ∧ proj lowerPoint = ⟨0, 19 / 20⟩ :=
  (exists_lower (w := ⟨0, 19 / 20⟩) (by norm_num [prof])).choose_spec

/-- The lower point is on none of the curves. -/
theorem lowerPoint_notMem :
    lowerPoint ∉ leftHole ∧ lowerPoint ∉ rightHole ∧ lowerPoint ∉ outerSeam ∧
      lowerPoint ∉ innerCircle ∧ lowerPoint ∉ middleSection ∧ lowerPoint ∉ rightSection ∧
      lowerPoint ∉ lowerRing 0 (-1) (9 / 10) := by
  obtain ⟨hz, hw⟩ := lowerPoint_spec
  have e : dist (proj lowerPoint) 0 = 19 / 20 := by
    rw [hw, dist_zero_right, Complex.norm_def, Complex.normSq_mk,
      show (0 : ℝ) * 0 + 19 / 20 * (19 / 20) = (19 / 20) ^ 2 by ring,
      Real.sqrt_sq (by norm_num)]
  have him : (lowerPoint : EuclideanSpace ℝ (Fin 3)) 1 = 19 / 20 := congrArg Complex.im hw
  exact ⟨fun h => hz.ne (height_seam (.inl (.inr h))), fun h => hz.ne (height_seam (.inr h)),
    fun h => hz.ne (height_seam (.inl (.inl h))), fun h => by linarith [h.2],
    fun h => by linarith [h.1], fun h => by linarith [h.1], fun h => by linarith [h.2.2]⟩

/-- The small circle misses every section. -/
theorem disjoint_smallCircle (a b : ℝ) : Disjoint smallCircle (axisSection a b) := by
  refine disjoint_left.2 fun q hq hq' => ?_
  have e : dist (proj q) ⟨0, 1 / 2⟩ = 1 / 20 := hq.2
  have h := Complex.abs_im_le_norm (proj q - ⟨0, 1 / 2⟩)
  rw [← dist_eq_norm, e, Complex.sub_im, show (proj q).im = 0 from hq'.1] at h
  norm_num at h

end Surface.GenusTwo
