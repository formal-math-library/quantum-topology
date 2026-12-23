/-
The skein relation of two flat bands crossing on the square grid.
-/
import Canon.Lemmas.SkeinStructure.TorusCurves.Stack
import Canon.Lemmas.Skein.GridCrossing

/-!
# The oriented crossing on the square grid

Through an orientation-preserving covering of an oriented 3-manifold by `ℝ³` with deck group
`ℤ² × 0` the two flat bands along the axes, the first raised and the second lowered by hills at
the integer points, the same with hills and dips exchanged, and the flat staircase band of slope
`(1, 1)` form a skein triple.

## Main results

* `SkeinStructure.Crossing.isFramedSkeinTriple_grid`: the skein triple.
* `SkeinStructure.mk_crossBands_sub`: the relation in the skein.
-/

open scoped Manifold ContDiff
open Set Skein

noncomputable section

namespace SkeinStructure

namespace Crossing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {π : EuclideanSpace ℝ (Fin 3) → M}

/-- The flat bands along the two axes, raised and lowered by `z` hills. -/
def axes (z : ℝ) : Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![overBand (1 / 8) (1 / 8 / 4) 0 0 z, underBand (1 / 8) (1 / 8 / 4) 0 0 z]

/-- The flat staircase band of slope `(1, 1)`. -/
def diagonal : Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![stairBand 1 (1 / 8) 1 (1 / 8 / 2) 0 0]

/-- The chart about the base point, the standard ball eight times smaller. -/
def crossingChart (π : EuclideanSpace ℝ (Fin 3) → M) (p : EuclideanSpace ℝ (Fin 3)) : M :=
  π (!₂[((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ), 0] + (1 / 8 : ℝ) • p)

/-- The chart is an oriented ball. -/
theorem isOrientedBall_crossingChart [IsManifold I ∞ M] (hπ : IsLatticeCover I π gridLattice)
    {o : Manifold.Orientation I M} (ho : (Manifold.Orientation.euclidean 3).Preserves o π) :
    IsOrientedBall o (crossingChart π) :=
  hπ.isOrientedBall ho _ (by norm_num)
    fun _ hγ h0 => exists_lt_abs_of_mem_gridLattice (by norm_num) hγ h0

/-- Points over the cube about an integer point lie in the ball of the chart. -/
theorem cover_mem_ball (hπ : IsLatticeCover I π gridLattice) {q : EuclideanSpace ℝ (Fin 3)}
    (a b : ℤ) (h0 : |q 0 - a| ≤ 3 / 8) (h1 : |q 1 - b| ≤ 3 / 8) (h2 : |q 2| ≤ 3 / 8) :
    π q ∈ crossingChart π '' standardBall := by
  refine ⟨!₂[8 * (q 0 - a), 8 * (q 1 - b), 8 * q 2], fun k => ?_, ?_⟩
  · rw [abs_le] at h0 h1 h2
    fin_cases k <;> simp only [abs_le] <;> simp <;> constructor <;> linarith
  · refine (hπ.2.2.2 _ _).2 ⟨⟨-a, ?_⟩, ⟨-b, ?_⟩, ?_⟩ <;> simp

/-- A number farther than `3/8` from all integers lies in the middle of a unit interval. -/
theorem mem_Ioo_floor {s : ℝ} (h : 3 / 8 < |s - round s|) :
    s ∈ Ioo ((⌊s⌋ : ℝ) + 3 / 8) (⌊s⌋ + 5 / 8) := by
  have h1 := h.trans_le (round_le s ⌊s⌋)
  have h2 := h.trans_le (round_le s (⌊s⌋ + 1))
  have h3 := Int.floor_le s
  have h4 := Int.lt_floor_add_one s
  push_cast at h2
  rw [abs_of_nonneg (by linarith)] at h1
  rw [abs_of_neg (by linarith)] at h2
  constructor <;> linarith

/-- The hills vanish in the middle of a unit interval. -/
theorem hillWave_eq_zero_of_mem {k : ℤ} {u : ℝ} (h : u ∈ Ioo ((k : ℝ) + 1 / 8) (k + 7 / 8)) :
    hillWave (1 / 8) u = 0 := by
  refine hillWave_eq_zero (by norm_num) ?_
  rcases le_or_gt (round u) k with hr | hr
  · have : (round u : ℝ) ≤ k := by exact_mod_cast hr
    exact le_trans (by linarith [h.1]) (le_abs_self _)
  · have : (k : ℝ) + 1 ≤ round u := by exact_mod_cast hr
    exact le_trans (by linarith [h.2]) (neg_le_abs _)

/-- Outside the ball an axis band is in the middle of a unit interval. -/
theorem far_of_axes_notMem (hπ : IsLatticeCover I π gridLattice) {z : ℝ} (hz : |z| ≤ 1) {i : Fin 2}
    {s t : ℝ} (ht : |t| ≤ 1)
    (h : π (axes z i (s, t)) ∉ crossingChart π '' standardBall) :
    3 / 8 < |s - round s| := by
  by_contra hs
  push Not at hs
  have hh : |z * (1 / 8 * hillWave (1 / 8) s)| ≤ 3 / 8 := by
    have h1 : |1 / 8 * hillWave (1 / 8) s| ≤ 1 / 8 := by
      rw [abs_of_nonneg (mul_nonneg (by norm_num) (hillWave_nonneg _ _))]
      have : hillWave (1 / 8) s ≤ 1 := Skein.hill_le_one _
      linarith
    rw [abs_mul]
    nlinarith [abs_nonneg z, abs_nonneg (1 / 8 * hillWave (1 / 8) s)]
  have hw : |t * (1 / 8 / 4)| ≤ 3 / 8 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8 / 4)]
    linarith
  fin_cases i
  · exact h (cover_mem_ball hπ (round s) 0 (by simpa [axes, overBand] using hs)
      (by simpa [axes, overBand] using hw) (by simpa [axes, overBand] using hh))
  · exact h (cover_mem_ball hπ 0 (round s) (by simpa [axes, underBand] using hw)
      (by simpa [axes, underBand] using hs) (by simpa [axes, underBand] using hh))

/-- Away from the corners the wave of the staircase is the absolute value. -/
theorem triWave_eighth_eq_abs {U : ℝ} (k : ℤ) (h : 3 / 16 ≤ |U - 2 * k|)
    (h' : |U - 2 * k| ≤ 13 / 16) : triWave (1 / 8) U = |U - 2 * k| := by
  rw [triWave_near_even (by norm_num) (by norm_num) k (by norm_num; linarith),
    corner_eq_abs (by norm_num) (by norm_num; linarith)]

/-- Outside the ball the centre lines of the crossing bands run along the staircase. -/
theorem runsAlong_axes_diagonal (hπ : IsLatticeCover I π gridLattice) :
    Homfly.RunsAlong (crossingChart π '' standardBall) (fun i p => π (axes 1 i p))
      (fun i p => π (diagonal i p)) := by
  intro i s hs
  have hk := mem_Ioo_floor (far_of_axes_notMem hπ (by simp) (by simp) hs)
  set k := ⌊s⌋
  refine ⟨0, min (s - (k + 1 / 4)) (k + 3 / 4 - s),
    fun u => if i = 0 then (u - k - 1) / 2 else (u - k) / 2,
    lt_min (by linarith [hk.1]) (by linarith [hk.2]), fun u _ w _ huw => ?_, fun u hu => ?_⟩
  · simp only
    split_ifs <;> linarith
  have hu' : u ∈ Ioo ((k : ℝ) + 1 / 4) (k + 3 / 4) :=
    ⟨by linarith [hu.1, min_le_left (s - (k + 1 / 4)) ((k : ℝ) + 3 / 4 - s)],
      by linarith [hu.2, min_le_right (s - (k + 1 / 4)) ((k : ℝ) + 3 / 4 - s)]⟩
  have hH := hillWave_eq_zero_of_mem (k := k) (u := u)
    ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
  refine (hπ.2.2.2 _ _).2 ?_
  fin_cases i
  · have hT : triWave (1 / 8) (2 * ((u - k - 1) / 2)) = -(u - k - 1) := by
      have e : |2 * ((u - k - 1) / 2) - 2 * ((0 : ℤ) : ℝ)| = -(u - k - 1) := by
        rw [show 2 * ((u - k - 1) / 2) - 2 * ((0 : ℤ) : ℝ) = u - k - 1 by push_cast; ring,
          abs_of_neg (by linarith [hu'.2])]
      rw [triWave_eighth_eq_abs 0 (by rw [e]; linarith [hu'.2]) (by rw [e]; linarith [hu'.1]), e]
    refine ⟨⟨-(k + 1), ?_⟩, ⟨0, ?_⟩, ?_⟩ <;>
      simp only [diagonal, axes, stairBand, overBand, Matrix.cons_val_zero, Fin.mk_zero,
        ↓reduceIte, hT, hH] <;> simp <;> ring
  · have hT : triWave (1 / 8) (2 * ((u - k) / 2)) = u - k := by
      have e : |2 * ((u - k) / 2) - 2 * ((0 : ℤ) : ℝ)| = u - k := by
        rw [show 2 * ((u - k) / 2) - 2 * ((0 : ℤ) : ℝ) = u - k by push_cast; ring,
          abs_of_pos (by linarith [hu'.1])]
      rw [triWave_eighth_eq_abs 0 (by rw [e]; linarith [hu'.1]) (by rw [e]; linarith [hu'.2]), e]
    refine ⟨⟨0, ?_⟩, ⟨-k, ?_⟩, ?_⟩ <;>
      simp only [diagonal, axes, stairBand, underBand, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, hT, hH] <;>
      simp <;> ring

/-- A point of the centre line of the staircase outside the ball is in the middle of one of its
straight pieces. -/
theorem far_of_diagonal_notMem (hπ : IsLatticeCover I π gridLattice) {s : ℝ}
    (h : π (diagonal 0 (s, 0)) ∉ crossingChart π '' standardBall) :
    1 / 4 < |2 * s - 2 * round s| ∧ |2 * s - 2 * round s| < 3 / 4 := by
  set k := round s
  have hr : |2 * s - 2 * k| ≤ 1 := by
    rw [show 2 * s - 2 * k = 2 * (s - k) by ring, abs_mul, abs_two]
    linarith [abs_sub_round s]
  by_contra hc
  rw [not_and_or, not_lt, not_lt] at hc
  rcases hc with hc | hc
  · have hT := triWave_near_even (l := 1 / 8) (by norm_num) (by norm_num) k
      (U := 2 * s) (by norm_num; linarith)
    have hc1 := corner_le (l := 1 / 8) (by norm_num) (2 * s - 2 * k)
    have hc2 := le_corner (l := 1 / 8) (by norm_num) (2 * s - 2 * k)
    rw [← hT] at hc1 hc2
    have hc' := abs_le.1 hc
    refine h (cover_mem_ball hπ k k ?_ ?_ (by simp [diagonal, stairBand]; norm_num)) <;>
      simp [diagonal, stairBand, -one_div, abs_le] <;> constructor <;> linarith
  · obtain ⟨j, hj⟩ : ∃ j : ℤ, |2 * s - (2 * j + 1)| ≤ 1 / 4 := by
      rcases abs_cases (2 * s - 2 * k) with ⟨e, _⟩ | ⟨e, _⟩
      · exact ⟨k, abs_le.2 ⟨by linarith, by linarith⟩⟩
      · exact ⟨k - 1, by push_cast; exact abs_le.2 ⟨by linarith, by linarith⟩⟩
    have hT := triWave_near_odd (l := 1 / 8) (by norm_num) (by norm_num) j
      (U := 2 * s) (by norm_num; linarith)
    have hc1 := corner_le (l := 1 / 8) (by norm_num) (2 * s - (2 * j + 1))
    have hc2 := le_corner (l := 1 / 8) (by norm_num) (2 * s - (2 * j + 1))
    have hj' := abs_le.1 hj
    refine h (cover_mem_ball hπ j (j + 1) ?_ ?_ (by simp [diagonal, stairBand]; norm_num)) <;>
      simp [diagonal, stairBand, -one_div, abs_le] <;> constructor <;> linarith

/-- Outside the ball the centre line of the staircase runs along the crossing bands. -/
theorem runsAlong_diagonal_axes (hπ : IsLatticeCover I π gridLattice) :
    Homfly.RunsAlong (crossingChart π '' standardBall) (fun i p => π (diagonal i p))
      (fun i p => π (axes 1 i p)) := by
  intro i s hs
  fin_cases i
  obtain ⟨h1, h2⟩ := far_of_diagonal_notMem hπ hs
  set k := round s
  set ε := min (|2 * s - 2 * k| - 3 / 16) (13 / 16 - |2 * s - 2 * k|) / 2 with hε
  have hε0 : 0 < ε := by
    rw [hε]
    exact half_pos (lt_min (by linarith) (by linarith))
  have hεa : 2 * ε ≤ |2 * s - 2 * k| - 3 / 16 := by
    rw [hε]; linarith [min_le_left (|2 * s - 2 * k| - 3 / 16) (13 / 16 - |2 * s - 2 * k|)]
  have hεb : 2 * ε ≤ 13 / 16 - |2 * s - 2 * k| := by
    rw [hε]; linarith [min_le_right (|2 * s - 2 * k| - 3 / 16) (13 / 16 - |2 * s - 2 * k|)]
  refine ⟨if 2 * s < 2 * k then 0 else 1, ε, fun u => 2 * u - 2 * k, hε0,
    fun u _ w _ huw => by simp only; linarith, fun u hu => ?_⟩
  refine (hπ.2.2.2 _ _).2 ?_
  obtain ⟨hu1, hu2⟩ := hu
  split_ifs with hneg
  · have e : |2 * s - 2 * k| = -(2 * s - 2 * k) := abs_of_neg (by linarith)
    have eu : |2 * u - 2 * k| = -(2 * u - 2 * k) := abs_of_neg (by linarith)
    have hT := triWave_eighth_eq_abs (U := 2 * u) k (by linarith) (by linarith)
    have hH := hillWave_eq_zero_of_mem (k := -1) (u := 2 * u - 2 * k)
      ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [eu] at hT
    simp only [one_div] at hT hH
    refine ⟨⟨-k, ?_⟩, ⟨-k, ?_⟩, ?_⟩ <;>
      simp [diagonal, axes, stairBand, overBand, hT, hH]; ring
  · have e : |2 * s - 2 * k| = 2 * s - 2 * k := abs_of_nonneg (by linarith)
    have eu : |2 * u - 2 * k| = 2 * u - 2 * k := abs_of_nonneg (by linarith)
    have hT := triWave_eighth_eq_abs (U := 2 * u) k (by linarith) (by linarith)
    have hH := hillWave_eq_zero_of_mem (k := 0) (u := 2 * u - 2 * k)
      ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [eu] at hT
    simp only [one_div] at hT hH
    refine ⟨⟨-k, ?_⟩, ⟨-k, ?_⟩, ?_⟩ <;>
      simp [diagonal, axes, stairBand, underBand, hT, hH]; ring

omit [TopologicalSpace M] in
/-- The ball of the chart, seen in the covering. -/
theorem image_crossingChart (S : Set (EuclideanSpace ℝ (Fin 3))) :
    crossingChart π '' S = π ''
      ((fun q => !₂[((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ), 0] + (1 / 8 : ℝ) • q) '' S) :=
  (image_image π _ S).symm

/-- The hills at the base point are the hill of the standard crossing. -/
theorem hillWave_eighth {t : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3) :
    hillWave (1 / 8) (0 + 1 / 8 * t) = hill t := by
  rw [hillWave_eq (by norm_num) (by norm_num) 0 (by
    push_cast; rw [abs_le]; constructor <;> linarith [ht.1, ht.2])]
  push_cast
  ring_nf

omit [TopologicalSpace M] in
/-- In the ball the first axis band is the over strip, and the opposite under strip after the
change of the heights. -/
theorem axes_strip_zero {t : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3) (s : ℝ) :
    π (axes 1 0 (0 + 1 / 8 * t, 1 * s)) = (crossingChart π) (overStrip (t, s)) ∧
      π (axes (-1) 0 (0 + 1 / 8 * t, 1 * s)) =
        (crossingChart π) (oppositeUnderStrip (t, s)) := by
  constructor <;> refine congrArg π ?_ <;>
    simp only [axes, overBand, overStrip, oppositeUnderStrip, Matrix.cons_val_zero,
      hillWave_eighth ht, vec3_eq_iff] <;>
    refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring

omit [TopologicalSpace M] in
/-- In the ball the second axis band is the under strip, and the opposite over strip after the
change of the heights. -/
theorem axes_strip_one {t : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3) (s : ℝ) :
    π (axes 1 1 (0 + 1 / 8 * t, 1 * s)) = (crossingChart π) (underStrip (t, s)) ∧
      π (axes (-1) 1 (0 + 1 / 8 * t, 1 * s)) =
        (crossingChart π) (oppositeOverStrip (t, s)) := by
  constructor <;> refine congrArg π ?_ <;>
    simp only [axes, underBand, underStrip, oppositeOverStrip, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hillWave_eighth ht, vec3_eq_iff] <;>
    refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring

/-- The axis bands, the same with hills and dips exchanged and the staircase form a skein
triple. -/
theorem isFramedSkeinTriple_grid [IsManifold I ∞ M] (hπ : IsLatticeCover I π gridLattice)
    {o : Manifold.Orientation I M} (ho : (Manifold.Orientation.euclidean 3).Preserves o π) :
    Homfly.IsFramedSkeinTriple o (fun i p => π (axes 1 i p)) (fun i p => π (axes (-1) i p))
      (fun i p => π (diagonal i p)) := by
  have hl : (0 : ℝ) < 1 / 8 := by norm_num
  have hl' : (1 / 8 : ℝ) < 1 / 6 := by norm_num
  have hsatp : saturation gridLattice (bandSet (axes 1)) =
      gridSet (1 / 8) fun _ => Tile.cross := by
    rw [axes, saturation_crossBands hl (by norm_num)]
    ext p
    exact (mem_gridSet_iff_of_cross hl rfl).symm
  have hsat0 : saturation gridLattice (bandSet diagonal) =
      gridSet (1 / 8) fun _ => Tile.zero := by
    rw [diagonal, saturation_stairBand (Or.inl rfl) hl hl'.le]
    ext p
    rw [mem_gridSet_iff_of_zero hl rfl, mem_ofPred_eq, one_mul, add_comm (p 1 - round (p 1))]
  have hdiff : bandSet (fun i p => π (diagonal i p)) \ crossingChart π '' standardBall =
      bandSet (fun i p => π (axes 1 i p)) \ crossingChart π '' standardBall := by
    rw [image_crossingChart, bandSet_comp, bandSet_comp]
    refine hπ.image_diff_image_eq ?_
    rw [hsat0, hsatp]
    exact gridSet_diff_saturation_eq hl 0 0 fun a b h => absurd (vec_mem_gridLattice _ _) h
  refine ⟨crossingChart π, isOrientedBall_crossingChart hπ ho,
    hπ.isBandFamily (isBandFamilyMod_crossBands_pos hl (by norm_num)),
    hπ.isBandFamily (isBandFamilyMod_crossBands_neg hl (by norm_num)),
    hπ.isBandFamily (isBandFamilyMod_stairBand (Or.inl rfl) hl (by norm_num) (by norm_num)
      (by norm_num) (Or.inl (by norm_num))),
    ⟨0, 0, 1 / 8, 1, hl, abs_one, fun t ht s _ => axes_strip_zero ht s⟩,
    ⟨1, 0, 1 / 8, 1, hl, abs_one, fun t ht s _ => axes_strip_one ht s⟩, ?_,
    fun i s t ht hout => ?_, ?_, hdiff, runsAlong_axes_diagonal hπ, runsAlong_diagonal_axes hπ⟩
  · rw [image_crossingChart, image_crossingChart, bandSet_comp, hπ.image_inter_image, hsatp]
    exact congrArg (π '' ·) (gridSet_inter_image_standardBall hl hl' _ 0 0)
  · have hk := mem_Ioo_floor (far_of_axes_notMem hπ (by simp) ht hout)
    have hH := hillWave_eq_zero_of_mem (k := ⌊s⌋) (u := s)
      ⟨by linarith [hk.1], by linarith [hk.2]⟩
    simp only [one_div] at hH
    fin_cases i <;> simp [axes, overBand, underBand, hH]
  · rw [image_crossingChart, image_crossingChart, bandSet_comp, hπ.image_inter_image, hsat0]
    exact congrArg (π '' ·) (gridSet_inter_image_standardBall hl hl' _ 0 0)

end Crossing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {π : EuclideanSpace ℝ (Fin 3) → M} {R : Type*} [CommRing R] (a z δ : R)

/-- **The skein relation of a crossing on the square grid.**  The difference of the two flat
crossings is `z` times the flat staircase. -/
theorem mk_crossBands_sub (hπ : IsLatticeCover I π gridLattice) {o : Manifold.Orientation I M}
    (ho : (Manifold.Orientation.euclidean 3).Preserves o π) :
    Homfly.FramedSkein.mk o a z δ
        (fun i p => π (![overBand (1 / 8) (1 / 8 / 4) 0 0 1,
          underBand (1 / 8) (1 / 8 / 4) 0 0 1] i p))
        (hπ.isBandFamily (isBandFamilyMod_crossBands_pos (by norm_num) (by norm_num))) -
      Homfly.FramedSkein.mk o a z δ
        (fun i p => π (![overBand (1 / 8) (1 / 8 / 4) 0 0 (-1),
          underBand (1 / 8) (1 / 8 / 4) 0 0 (-1)] i p))
        (hπ.isBandFamily (isBandFamilyMod_crossBands_neg (by norm_num) (by norm_num))) =
      z • Homfly.FramedSkein.mk o a z δ
        (fun i p => π (![stairBand 1 (1 / 8) 1 (1 / 8 / 2) 0 0] i p))
        (hπ.isBandFamily (isBandFamilyMod_stairBand (Or.inl rfl) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (Or.inl (by norm_num)))) :=
  Homfly.FramedSkein.mk_triple _ _ _ (Crossing.isFramedSkeinTriple_grid hπ ho)

end SkeinStructure

end
