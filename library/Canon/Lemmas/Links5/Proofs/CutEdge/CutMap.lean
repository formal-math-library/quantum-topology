/-
The map that carries the box of a short edge and of its new leaf into the box of the old edge.
-/
import Canon.Lemmas.Links5.Proofs.CutEdge.Bend
import Canon.Lemmas.Links5.Proofs.CutEdge.Hole
import Canon.Lemmas.Links5.Proofs.CutEdge.ShortEdge

/-!
# The map of a short edge

Space is first squeezed into the boxes of the short edge and of its new leaf, then read in the
coordinates of the leaf, and bent into the band of the old edge.  Near the old end nothing moves.

## Main definitions and results

* `Links5.CutEdge.cutMap`: the map.
* `Links5.CutEdge.isPosEmbedding_cutMap`, `Links5.CutEdge.cutMap_cases`,
  `Links5.CutEdge.cutMap_leafMap`.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Links5.CutEdge

open Canon.UnknotTube (V contDiff_coord)
open Canon.Clasper (Constituent)
open Canon.ClaspModel (clamp clamp_props contDiff_clamp exists_hasDerivAt_clamp)
open Clasper.ModelBridge

/-! ### The squeeze -/

theorem settle_props : 1 < settle (29 / 10) ∧ settle (29 / 10) < settle 3 ∧ settle 3 < 2 := by
  have h := settle_eq_self (x := 1) (by norm_num)
  exact ⟨h ▸ strictMono_settle (by norm_num), strictMono_settle (by norm_num),
    (abs_lt.1 (abs_settle_lt 3)).2⟩

/-- The squeeze of the position along the boxes. -/
def boxRun : ℝ → ℝ := clamp (10 + settle (29 / 10)) (10 + settle 3)

/-- The squeeze of a coordinate across the boxes. -/
def boxSide (X x y : ℝ) : ℝ :=
  (1 - step (-4) (-3) x) * y + step (-4) (-3) x * clamp (settle X) (settle (X + 1)) y

/-- The squeeze of space towards the boxes of a short edge and its leaf. -/
def boxSqueeze (X : ℝ) (p : V) : V := !₂[boxRun (p 0), boxSide X (p 0) (p 1), boxSide X (p 0) (p 2)]

variable {X : ℝ} (hX : 0 ≤ X)
include hX

theorem settle_nonneg : 0 ≤ settle X := by
  have h := settle_eq_self (x := 0) (by norm_num)
  exact h ▸ strictMono_settle.monotone hX

omit hX in
theorem settle_lt : settle X < settle (X + 1) := strictMono_settle (by linarith)

omit hX in
theorem exists_hasDerivAt_boxRun (x : ℝ) : ∃ d, 0 < d ∧ HasDerivAt boxRun d x := by
  obtain ⟨h1, h2, -⟩ := settle_props
  exact exists_hasDerivAt_clamp (by linarith) (by linarith) x

omit hX in
theorem boxRun_props (x : ℝ) :
    (|x| ≤ 10 + settle (29 / 10) → boxRun x = x) ∧ |boxRun x| < 10 + settle 3 := by
  obtain ⟨h1, h2, -⟩ := settle_props
  exact clamp_props (by linarith) (by linarith) x

theorem exists_hasDerivAt_boxSide (x y : ℝ) : ∃ d, 0 < d ∧ HasDerivAt (boxSide X x) d y := by
  obtain ⟨d, hd, h⟩ := exists_hasDerivAt_clamp (settle_nonneg hX) (settle_lt) y
  refine ⟨_, ?_, ((hasDerivAt_id y).const_mul _).add (h.const_mul _)⟩
  have h0 : 0 ≤ step (-4) (-3) x := step_nonneg
  have h1 : step (-4) (-3) x ≤ 1 := step_le_one
  rcases h0.eq_or_lt with h2 | h2
  · rw [← h2]
    norm_num
  · linarith [mul_pos h2 hd]

theorem boxSide_eq_self {x y : ℝ} (h : |y| ≤ settle X) : boxSide X x y = y := by
  rw [boxSide, (clamp_props (settle_nonneg hX) (settle_lt) y).1 h]
  ring

omit hX in
theorem boxSide_eq_self' {x y : ℝ} (h : x ≤ -4) : boxSide X x y = y := by
  simp [boxSide, step_eq_zero (by norm_num : (-4 : ℝ) < -3) h]

theorem boxSide_mem {x y : ℝ} (h : -3 ≤ x) : boxSide X x y ∈ range settle := by
  have h1 := (clamp_props (settle_nonneg hX) (settle_lt) y).2
  rw [boxSide, step_eq_one (by norm_num) h, sub_self, zero_mul, zero_add, one_mul]
  obtain ⟨a, b⟩ := abs_lt.1 h1
  rw [← settle_neg] at a
  exact mem_range_of_exists_le_of_exists_ge contDiff_settle.continuous ⟨_, a.le⟩ ⟨_, b.le⟩

theorem abs_boxSide_le {x y : ℝ} (h : |y| ≤ 2) : |boxSide X x y| ≤ 2 := by
  have h1 := (clamp_props (settle_nonneg hX) (settle_lt) y).2
  have h2 := abs_settle_lt (X + 1)
  have h3 := (le_abs_self _).trans h2.le
  obtain ⟨a, b⟩ := abs_le.1 h
  obtain ⟨a', b'⟩ := abs_lt.1 h1
  have h0 : 0 ≤ step (-4) (-3) x := step_nonneg
  have h1 : step (-4) (-3) x ≤ 1 := step_le_one
  rw [boxSide, abs_le]
  constructor <;> nlinarith

theorem isPosEmbedding_boxSqueeze : IsPosEmbedding univ (boxSqueeze X) := by
  have hs : ContDiff ℝ ∞ fun p : V => step (-4) (-3) (p 0) := contDiff_step.comp (contDiff_coord 0)
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : V => boxSide X (p 0) (p i) := fun i =>
    ((contDiff_const.sub hs).mul (contDiff_coord i)).add
      (hs.mul (contDiff_clamp.comp (contDiff_coord i)))
  have h : ContDiff ℝ ∞ (boxSqueeze X) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    exacts [contDiff_clamp.comp (contDiff_coord 0), hc 1, hc 2]
  refine ⟨fun p _ => h.contDiffAt, fun p _ => ?_, fun p _ q _ h => ?_⟩
  · refine .of_triangular (h.differentiable (by simp) p) (Equiv.refl _)
      (fun i j hij => Eventually.of_forall fun t => ?_) fun i => ?_
    · fin_cases i <;> fin_cases j <;> simp [boxSqueeze] at hij ⊢
    · fin_cases i
      · obtain ⟨d, hd, h⟩ := exists_hasDerivAt_boxRun (p 0)
        exact ⟨d, hd, by
          simpa [boxSqueeze] using HasDerivAt.comp_const_add (p 0) 0 (by simpa using h)⟩
      · obtain ⟨d, hd, h⟩ := exists_hasDerivAt_boxSide hX (p 0) (p 1)
        exact ⟨d, hd, by
          simpa [boxSqueeze] using HasDerivAt.comp_const_add (p 1) 0 (by simpa using h)⟩
      · obtain ⟨d, hd, h⟩ := exists_hasDerivAt_boxSide hX (p 0) (p 2)
        exact ⟨d, hd, by
          simpa [boxSqueeze] using HasDerivAt.comp_const_add (p 2) 0 (by simpa using h)⟩
  · have e0 : p 0 = q 0 := (strictMono_of_exists_hasDerivAt exists_hasDerivAt_boxRun).injective
      (by simpa [boxSqueeze] using congrArg (fun r : V => r 0) h)
    have hm := (strictMono_of_exists_hasDerivAt (exists_hasDerivAt_boxSide hX (q 0))).injective
    ext i
    fin_cases i
    · exact e0
    · exact hm (by simpa [boxSqueeze, e0] using congrArg (fun r : V => r 1) h)
    · exact hm (by simpa [boxSqueeze, e0] using congrArg (fun r : V => r 2) h)

/-! ### The map of the short edge -/

omit hX

/-- Space in the coordinates of the star chart of the new leaf, with the narrow annulus in the place
of the standard one. -/
def leafMap (a : Constituent × Bool) : V → V := shortMap a ∘ holeMap

/-- The old edge in the coordinates of the star chart of the new leaf. -/
def bandMap (d : Bool → Constituent × Bool) : V → V :=
  edgeFlat d ∘ bendMap ∘ planeFlip (!(d false).2)

/-- The map that carries a short edge and its new leaf into the old edge. -/
def cutMap (d : Bool → Constituent × Bool) (X : ℝ) (p : V) : V :=
  if p 0 ≤ -2 then boxSqueeze X p
  else bandMap d (invFun (leafMap (d false)) (boxSqueeze X p))

variable {d : Bool → Constituent × Bool} {a : Constituent × Bool} {r : V}

theorem isPosEmbedding_leafMap (a : Constituent × Bool) : IsPosEmbedding univ (leafMap a) :=
  (isPosEmbedding_shortMap a).comp isPosEmbedding_holeMap (mapsTo_univ _ _)

theorem isPosEmbedding_bandMap (d : Bool → Constituent × Bool) : IsPosEmbedding univ (bandMap d) :=
  (isPosEmbedding_edgeFlat d).comp (isPosEmbedding_bendMap.comp (isPosEmbedding_planeFlip _)
    (mapsTo_univ _ _)) (mapsTo_univ _ _)

theorem bandMap_zero (d : Bool → Constituent × Bool) (r : V) :
    bandMap d r 0 = alongEdge (bendRun (26 / 5 - r 0)) := by
  simp [bandMap, edgeFlat_zero, bendMap, planeFlip]

theorem alongEdge_start : alongEdge (23 / 10) = -9 / 8 := by
  have e : edgeU (-9 / 8) = 23 / 10 := by rw [edgeU_eq_middle (by norm_num)]; norm_num
  rw [alongEdge, if_pos (by norm_num), armRun_eq_edgeX (by norm_num), ← e, edgeX_props.2.1]
  ring

theorem holeMap_eq_of_le_abs (h : 39 / 20 ≤ |holeMap r 0|) : holeMap r = r :=
  holeMap_eq_self ((h.trans (Complex.abs_re_le_norm (planeChart (holeMap r)).2)).trans
    (norm_holeMap_le r))

theorem holeMap_eq_of_le_abs' (h : 39 / 20 ≤ |r 0|) : holeMap r = r :=
  holeMap_eq_self (h.trans (Complex.abs_re_le_norm (planeChart r).2))

theorem shortMap_lt_iff : shortMap a r 0 < -9 / 8 ↔ 29 / 10 < r 0 := by
  rw [shortMap_zero]
  have e' : axisRun 2 2 = armRun 2 := by
    rw [axisRun, slotStep_eq_one (by norm_num)]
    ring
  split_ifs with h
  · refine ⟨fun h' => ?_, fun h' => by linarith⟩
    have h1 := strictMono_endRun.monotone h
    have h2 := armRun_lt_six (x := 2) (by norm_num)
    simp only [e'] at h1
    linarith
  · rw [← alongEdge_start, strictMono_alongEdge.lt_iff_lt]
    constructor <;> intro h' <;> linarith

theorem leafMap_lt_iff : leafMap a r 0 < -9 / 8 ↔ 29 / 10 < r 0 := by
  rw [leafMap, comp_apply, shortMap_lt_iff]
  constructor <;> intro h
  · have e := holeMap_eq_of_le_abs (r := r) (by linarith [le_abs_self (holeMap r 0)])
    rwa [e] at h
  · rwa [holeMap_eq_of_le_abs' (by linarith [le_abs_self (r 0)])]

/-- Near the old end nothing moves. -/
theorem bandMap_eq_leafMap (h : 29 / 10 < r 0) : bandMap d r = leafMap (d false) r := by
  have h1 : planeFlip (!(d false).2) r 0 < 23 / 10 := by
    simp [planeFlip]
    linarith
  rw [bandMap, comp_apply, comp_apply, bendMap_eq_self h1.le, leafMap, comp_apply,
    holeMap_eq_of_le_abs' (by linarith [le_abs_self (r 0)]), shortMap, if_neg (by linarith)]
  exact edgeFlat_congr rfl (by linarith)

theorem neg_three_lt (h : leafMap a r 0 < 10 + settle 3) : -3 < r 0 := by
  by_contra hr
  rw [not_lt] at hr
  have h1 := strictMono_settle.monotone hr
  rw [settle_neg] at h1
  rw [leafMap, comp_apply, holeMap_eq_of_le_abs' (by linarith [neg_le_abs (r 0)]), shortMap_zero,
    if_pos (by linarith), axisRun_bounds.1 (by linarith)] at h
  linarith

theorem boxSqueeze_mem (hX : 0 ≤ X) {p : V} (h : -3 ≤ p 0) :
    boxSqueeze X p ∈ range (leafMap a) := by
  have h3 := abs_lt.1 (boxRun_props (p 0)).2
  have h4 := (strictMono_of_exists_hasDerivAt exists_hasDerivAt_boxRun).monotone h
  rw [(boxRun_props (-3)).1 (by
    rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith [settle_props.1])] at h4
  obtain ⟨q, hq⟩ := exists_shortMap_eq a (p := boxSqueeze X p)
    (by simp [boxSqueeze]; linarith) (by simp [boxSqueeze]; linarith [h3.2])
    (by simpa [boxSqueeze, -mem_range] using boxSide_mem hX h)
    (by simpa [boxSqueeze, -mem_range] using boxSide_mem hX h)
  obtain ⟨r, rfl⟩ := surjective_holeMap q
  exact ⟨r, hq⟩

theorem boxRun_start : boxRun (-9 / 8) = -9 / 8 :=
  (boxRun_props _).1 (by rw [abs_of_neg (by norm_num)]; linarith [settle_props.1])

theorem strictMono_boxRun : StrictMono boxRun :=
  strictMono_of_exists_hasDerivAt exists_hasDerivAt_boxRun

/-- The second formula for the map of a short edge. -/
theorem exists_bandMap_eq (hX : 0 ≤ X) (d : Bool → Constituent × Bool) {p : V} (h : -3 ≤ p 0) :
    ∃ r : V, -3 < r 0 ∧ leafMap (d false) r = boxSqueeze X p ∧
      bandMap d (invFun (leafMap (d false)) (boxSqueeze X p)) = bandMap d r ∧
      (p 0 < -9 / 8 → bandMap d r = boxSqueeze X p) ∧ (-9 / 8 ≤ p 0 → r 0 ≤ 29 / 10) := by
  obtain ⟨r, hr⟩ := boxSqueeze_mem (a := d false) hX h
  have h0 : leafMap (d false) r 0 = boxRun (p 0) := by rw [hr]; rfl
  refine ⟨r, neg_three_lt (a := d false) ?_, hr, ?_, fun h => ?_, fun h => not_lt.1 fun hn => ?_⟩
  · rw [h0]
    exact (abs_lt.1 (boxRun_props (p 0)).2).2
  · rw [← hr, leftInverse_invFun (injOn_univ.1 (isPosEmbedding_leafMap _).injOn)]
  · rw [bandMap_eq_leafMap (leafMap_lt_iff.1 (h0.trans_lt (boxRun_start ▸ strictMono_boxRun h))),
      hr]
  · have := (leafMap_lt_iff (a := d false)).2 hn
    rw [h0, ← boxRun_start, strictMono_boxRun.lt_iff_lt] at this
    linarith

/-- The map of a short edge is the squeeze near the old end, and elsewhere goes into the band. -/
theorem cutMap_cases (hX : 0 ≤ X) (d : Bool → Constituent × Bool) (p : V) :
    (p 0 < -9 / 8 ∧ cutMap d X p = boxSqueeze X p) ∨
      (-9 / 8 ≤ p 0 ∧ ∃ r : V, -3 < r 0 ∧ r 0 ≤ 29 / 10 ∧ leafMap (d false) r = boxSqueeze X p ∧
        cutMap d X p = bandMap d r) := by
  by_cases h2 : p 0 ≤ -2
  · exact .inl ⟨by linarith, by rw [cutMap, if_pos h2]⟩
  obtain ⟨r, h1, h3, h4, h5, h6⟩ := exists_bandMap_eq hX d (by linarith : -3 ≤ p 0)
  rcases lt_or_ge (p 0) (-9 / 8) with h | h
  · exact .inl ⟨h, by rw [cutMap, if_neg h2, h4, h5 h]⟩
  · exact .inr ⟨h, r, h1, h6 h, h3, by rw [cutMap, if_neg h2, h4]⟩

theorem isPosEmbedding_cutMap (hX : 0 ≤ X) (d : Bool → Constituent × Bool) :
    IsPosEmbedding univ (cutMap d X) := by
  refine IsPosEmbedding.glue (f := boxSqueeze X)
    (g := (bandMap d ∘ invFun (leafMap (d false))) ∘ boxSqueeze X) (a := -3) (b := -9 / 8)
    (by norm_num) (by norm_num) ((isPosEmbedding_boxSqueeze hX).mono (subset_univ _))
    (((isPosEmbedding_bandMap d).comp (isPosEmbedding_leafMap _).invFun (mapsTo_univ _ _)).comp
      ((isPosEmbedding_boxSqueeze hX).mono (subset_univ _)) fun p (hp : -3 < p 0) =>
        boxSqueeze_mem hX hp.le)
    (fun p h h' => ?_) fun p q hp hq h => ?_
  · obtain ⟨r, -, -, h4, h5, -⟩ := exists_bandMap_eq hX d h.le
    exact (h4.trans (h5 h')).symm
  · obtain ⟨r, -, h3, h4, h5, h6⟩ := exists_bandMap_eq hX d (by linarith : -3 ≤ q 0)
    have h0 : boxRun (p 0) = bandMap d r 0 := congrArg (fun v : V => v 0) (h.trans h4)
    rcases lt_or_ge (q 0) (-9 / 8) with h7 | h7
    · rw [h5 h7] at h0
      have := strictMono_boxRun.injective h0
      linarith
    · have h8 := strictMono_boxRun (by linarith : p 0 < -9 / 8)
      rw [boxRun_start, h0, bandMap_zero, ← alongEdge_start, strictMono_alongEdge.lt_iff_lt] at h8
      have h9 := strictMono_bendRun.monotone (by linarith [h6 h7] : 23 / 10 ≤ 26 / 5 - r 0)
      rw [bendRun_eq_self le_rfl] at h9
      linarith

/-- Where the squeeze does nothing, the map reads the band in the coordinates of the leaf. -/
theorem cutMap_leafMap (hX : 0 ≤ X) (d : Bool → Constituent × Bool) {r : V}
    (h : boxSqueeze X (leafMap (d false) r) = leafMap (d false) r) :
    cutMap d X (leafMap (d false) r) = bandMap d r := by
  have hi := injOn_univ.1 (isPosEmbedding_leafMap (d false)).injOn
  rcases cutMap_cases hX d (leafMap (d false) r) with ⟨h1, h2⟩ | ⟨-, q, -, -, h2, h3⟩
  · rw [h2, h, bandMap_eq_leafMap (leafMap_lt_iff.1 h1)]
  · rw [h3, hi (h2.trans h)]

end Links5.CutEdge
