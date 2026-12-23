/-
The glued surface along the lines of the boundary cycles and round the vertices.
-/
import Canon.Lemmas.Surface.FatGraph.Gluing.Band
import Canon.Lemmas.Surface.FatGraph.Gluing.Fold
import Canon.Lemmas.Surface.FatGraph.Gluing.GluedPanels
import Canon.Lemmas.Surface.FatGraph.Gluing.Stem

/-!
# Places

The four quarters of a rectangle go to its corners.  At a corner the quarter after it and the one
before it are halves of a block, and in each of them the folded square of the cycle fills the
triangle at the long side and that of the vertex the triangle at the short side.  So a point of
the line along a boundary cycle, or round a vertex, with a share of the way up to the top gives a
point of the glued surface, and at the share `0` it is the place of the profile.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

* `Surface.FatGraph.FatMap.Folding.spot`: the point of the surface of a point of the rectangles.
* `Surface.FatGraph.FatMap.Folding.cycleLinePt`, `vertexLinePt`: the points of the lines.
* `Surface.FatGraph.FatMap.Folding.cycleLinePt_zero`, `vertexLinePt_zero`: their bottoms.
-/

noncomputable section

open Set Filter
open scoped Topology Classical

namespace Surface

namespace FatGraph

variable {G : FatGraph}

theorem nextPerm_backDart (e : G.Dart) : G.nextPerm (G.backDart e) = e :=
  next_backDart e

theorem nextPerm_inv_apply (e : G.Dart) : G.nextPerm⁻¹ e = G.backDart e := by
  rw [Equiv.Perm.inv_eq_iff_eq, nextPerm_backDart]

theorem τ_backDart (e : G.Dart) : G.τ (G.backDart e) = G.σ⁻¹ e :=
  G.τ_τ _

namespace FatMap

namespace Folding

open Rectangles

variable {g : FatMap G G} (R : g.Folding)

/-- The point of the glued surface of a point of the rectangles. -/
def spot (p : RectPoint G) : R.panels.Space :=
  if h : R.InRect p then R.panels.pt (R.point p h)
  else R.panels.pt
    (R.point (p.1, 0, 0) ⟨⟨le_rfl, (R.len_pos _).le⟩, ⟨le_rfl, (R.wid_pos _).le⟩⟩)

/-- The point with the shares `p` of the half sides in the quarter of a corner on the side of the
sign of `v`. -/
def cornerPt (e : G.Dart) (v : ℝ) (p : ℝ × ℝ) : RectPoint G :=
  if 0 ≤ v then (e, R.len e / 2 * p.1, R.wid e / 2 * p.2)
  else (G.backDart e, R.len (G.backDart e) - R.len (G.backDart e) / 2 * p.1,
    R.wid (G.backDart e) / 2 * p.2)

/-- The point of the triangle at the long side. -/
def cyclePlace (e : G.Dart) (v l : ℝ) : RectPoint G :=
  R.cornerPt e v (Contour.foldPt (R.along.collapse e) |v| l)

/-- The point of the triangle at the short side. -/
def vertexPlace (e : G.Dart) (v l : ℝ) : RectPoint G :=
  R.cornerPt e v (Contour.foldPt (R.cross.collapse e) |v| l).swap

/-- The point of the surface over a line along a boundary cycle. -/
def cycleLinePt (d : G.Dart) (U l : ℝ) : R.panels.Space :=
  R.spot (R.cyclePlace ((G.nextPerm ^ Contour.blockIndex U) d)
    (U - 2 * Contour.blockIndex U) l)

/-- The point of the surface over a line round a vertex. -/
def vertexLinePt (d : G.Dart) (U l : ℝ) : R.panels.Space :=
  R.spot (R.vertexPlace ((G.σ ^ Contour.blockIndex U) d) (U - 2 * Contour.blockIndex U) l)

theorem spot_of_inRect {p : RectPoint G} (h : R.InRect p) :
    R.spot p = R.panels.pt (R.point p h) :=
  dif_pos h

theorem spot_eq_iff {p q : RectPoint G} (hp : R.InRect p) (hq : R.InRect q) :
    R.spot p = R.spot q ↔ R.Related p q := by
  rw [R.spot_of_inRect hp, R.spot_of_inRect hq, R.pt_eq_pt_iff]

theorem spot_turn {p : RectPoint G} (hp : R.InRect p) : R.spot (R.turnPt p) = R.spot p :=
  ((R.spot_eq_iff hp (R.inRect_turnPt hp)).2 (SamePoint.related (.inr rfl) hp)).symm

theorem continuousOn_spot : ContinuousOn R.spot {p | R.InRect p} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : {p : RectPoint G | R.InRect p}.domRestrict R.spot =
      fun p => R.panels.pt (R.point p.1 p.2) := funext fun p => R.spot_of_inRect p.2
  rw [this]
  refine R.panels.continuous_pt.comp (Continuous.subtype_mk ?_ _)
  exact (continuous_fst.comp continuous_subtype_val).prodMk
    (Complex.equivRealProdCLM.symm.continuous.comp
      (f := fun p : {p : RectPoint G | R.InRect p} => (p.1.2.1, -p.1.2.2)) (by fun_prop))

theorem cornerPt_mem (e : G.Dart) (v : ℝ) {p : ℝ × ℝ} (h1 : p.1 ∈ Icc (0 : ℝ) 1)
    (h2 : p.2 ∈ Icc (0 : ℝ) 1) : R.InRect (R.cornerPt e v p) := by
  have ml : ∀ d, R.len d / 2 * p.1 ∈ Icc 0 (R.len d / 2) := fun d =>
    ⟨mul_nonneg (half_pos (R.len_pos d)).le h1.1,
      mul_le_of_le_one_right (half_pos (R.len_pos d)).le h1.2⟩
  have mw : ∀ d, R.wid d / 2 * p.2 ∈ Icc 0 (R.wid d / 2) := fun d =>
    ⟨mul_nonneg (half_pos (R.wid_pos d)).le h2.1,
      mul_le_of_le_one_right (half_pos (R.wid_pos d)).le h2.2⟩
  unfold cornerPt
  split_ifs
  · exact ⟨⟨(ml e).1, by linarith [(ml e).2, R.len_pos e]⟩,
      ⟨(mw e).1, by linarith [(mw e).2, R.wid_pos e]⟩⟩
  · exact ⟨⟨by linarith [(ml (G.backDart e)).2, R.len_pos (G.backDart e)],
      by linarith [(ml (G.backDart e)).1]⟩,
      ⟨(mw _).1, by linarith [(mw (G.backDart e)).2, R.wid_pos (G.backDart e)]⟩⟩

theorem foldPt_mem_square {c v l : ℝ} (hc : c ∈ Icc (0 : ℝ) (1 / 2))
    (hv : v ∈ Icc (-1 : ℝ) 1) (hl : l ∈ Icc (0 : ℝ) 1) :
    (Contour.foldPt c |v| l).1 ∈ Icc (0 : ℝ) 1 ∧ (Contour.foldPt c |v| l).2 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2, h3⟩ := Contour.foldPt_mem hc ⟨abs_nonneg v, abs_le.2 hv⟩ hl
  exact ⟨⟨h1.trans h2, h3⟩, ⟨h1, h2.trans h3⟩⟩

theorem cyclePlace_mem (e : G.Dart) {v l : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1)
    (hl : l ∈ Icc (0 : ℝ) 1) : R.InRect (R.cyclePlace e v l) :=
  R.cornerPt_mem e v (foldPt_mem_square (R.along.collapse_mem e) hv hl).1
    (foldPt_mem_square (R.along.collapse_mem e) hv hl).2

theorem vertexPlace_mem (e : G.Dart) {v l : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1)
    (hl : l ∈ Icc (0 : ℝ) 1) : R.InRect (R.vertexPlace e v l) :=
  R.cornerPt_mem e v (foldPt_mem_square (R.cross.collapse_mem e) hv hl).2
    (foldPt_mem_square (R.cross.collapse_mem e) hv hl).1

/-- The two names of a corner. -/
theorem spot_cornerPt_zero (e : G.Dart) (v : ℝ) :
    R.spot (R.cornerPt e v (0, 0)) = R.spot (e, 0, 0) := by
  unfold cornerPt
  split_ifs
  · simp
  · simp only [mul_zero, sub_zero]
    refine (R.spot_eq_iff (R.inRect_longPt (p := (G.backDart e, _)) ⟨(R.len_pos _).le, le_rfl⟩)
      (R.inRect_longPt (p := (e, 0)) ⟨le_rfl, (R.len_pos e).le⟩)).2 ?_
    refine .rel _ _ (Glued.long _ _ _ _ ⟨(R.len_pos _).le, le_rfl⟩ ⟨le_rfl, (R.len_pos e).le⟩ ?_)
    have := along_rel_end (R := R.toRectangles) (G.backDart e)
    rwa [nextPerm_backDart] at this

theorem spot_cyclePlace_corner {e : G.Dart} {v l : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1)
    (hl : l ∈ Icc (0 : ℝ) 1) (h : v = 0 ∨ l = 0 ∧ |v| ≤ R.along.collapse e) :
    R.spot (R.cyclePlace e v l) = R.spot (e, 0, 0) := by
  rw [cyclePlace, (Contour.foldPt_eq_zero_iff (R.along.collapse_mem e)
    ⟨abs_nonneg v, abs_le.2 hv⟩ hl).2 (h.imp_left abs_eq_zero.2), spot_cornerPt_zero]

theorem spot_vertexPlace_corner {e : G.Dart} {v l : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1)
    (hl : l ∈ Icc (0 : ℝ) 1) (h : v = 0 ∨ l = 0 ∧ |v| ≤ R.cross.collapse e) :
    R.spot (R.vertexPlace e v l) = R.spot (e, 0, 0) := by
  rw [vertexPlace, (Contour.foldPt_eq_zero_iff (R.cross.collapse_mem e)
    ⟨abs_nonneg v, abs_le.2 hv⟩ hl).2 (h.imp_left abs_eq_zero.2)]
  exact R.spot_cornerPt_zero e v

/-- The triangles of a corner meet in the diagonals. -/
theorem cyclePlace_one (e : G.Dart) {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1) :
    R.cyclePlace e v 1 = R.vertexPlace e v 1 := by
  simp only [cyclePlace, vertexPlace, Contour.foldPt_diag (R.along.collapse_mem e) (abs_le.2 hv),
    Contour.foldPt_diag (R.cross.collapse_mem e) (abs_le.2 hv), Prod.swap_prod_mk]

theorem cyclePlace_next (e : G.Dart) {l : ℝ} (hl : l ≤ 1) :
    R.cyclePlace (G.nextPerm e) (-1) l = R.cyclePlace e 1 l := by
  have hb : G.backDart (G.nextPerm e) = e := backDart_next e
  simp only [cyclePlace, cornerPt, abs_neg, abs_one,
      Contour.foldPt_side (R.along.collapse_mem _) hl,
    hb, zero_le_one, if_true, show ¬ (0 : ℝ) ≤ -1 by norm_num, if_false, mul_one]
  norm_num
  ring

theorem spot_vertexPlace_σ (e : G.Dart) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    R.spot (R.vertexPlace (G.σ e) (-1) l) = R.spot (R.vertexPlace e 1 l) := by
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  rw [← R.spot_turn (R.vertexPlace_mem e h1 hl)]
  simp only [vertexPlace, cornerPt, abs_neg, abs_one,
    Contour.foldPt_side (R.cross.collapse_mem _) hl.2, Prod.swap_prod_mk, backDart_σ, zero_le_one,
    if_true, show ¬ (0 : ℝ) ≤ -1 by norm_num, if_false, mul_one, turnPt, R.isLength_len.2,
    R.isLength_wid.2, sub_half]

theorem cycleLinePt_eq {d : G.Dart} {k : ℤ} {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1) {l : ℝ}
    (hl : l ≤ 1) :
    R.cycleLinePt d (2 * k + v) l = R.spot (R.cyclePlace ((G.nextPerm ^ k) d) v l) := by
  rcases hv.2.eq_or_lt with rfl | hlt
  · rw [cycleLinePt, show (2 : ℝ) * k + 1 = 2 * (k + 1 : ℤ) + -1 by push_cast; ring,
      Contour.blockIndex_eq ⟨le_rfl, by norm_num⟩, add_sub_cancel_left, add_comm k, zpow_one_add,
      Equiv.Perm.mul_apply, cyclePlace_next _ _ hl]
  · rw [cycleLinePt, Contour.blockIndex_eq ⟨hv.1, hlt⟩, add_sub_cancel_left]

theorem vertexLinePt_eq {d : G.Dart} {k : ℤ} {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1) {l : ℝ}
    (hl : l ∈ Icc (0 : ℝ) 1) :
    R.vertexLinePt d (2 * k + v) l = R.spot (R.vertexPlace ((G.σ ^ k) d) v l) := by
  rcases hv.2.eq_or_lt with rfl | hlt
  · rw [vertexLinePt, show (2 : ℝ) * k + 1 = 2 * (k + 1 : ℤ) + -1 by push_cast; ring,
      Contour.blockIndex_eq ⟨le_rfl, by norm_num⟩, add_sub_cancel_left, add_comm k, zpow_one_add,
      Equiv.Perm.mul_apply, spot_vertexPlace_σ _ _ hl]
  · rw [vertexLinePt, Contour.blockIndex_eq ⟨hv.1, hlt⟩, add_sub_cancel_left]

theorem cycleLinePt_zpow (d : G.Dart) (n : ℤ) (U l : ℝ) :
    R.cycleLinePt ((G.nextPerm ^ n) d) U l = R.cycleLinePt d (U + 2 * n) l := by
  simp only [cycleLinePt, blockIndex_add_two_mul, zpow_zpow_apply]
  congr 2
  push_cast
  ring

theorem vertexLinePt_zpow (d : G.Dart) (n : ℤ) (U l : ℝ) :
    R.vertexLinePt ((G.σ ^ n) d) U l = R.vertexLinePt d (U + 2 * n) l := by
  simp only [vertexLinePt, blockIndex_add_two_mul, zpow_zpow_apply]
  congr 2
  push_cast
  ring

theorem continuousOn_cornerPt (e : G.Dart) {X : Type*} [TopologicalSpace X] {f : X → ℝ × ℝ}
    {v : X → ℝ} {S : Set X} (hS : IsClosed S) (hv : Continuous v) (hf : Continuous f)
    (hmem : ∀ x ∈ S, (f x).1 ∈ Icc (0 : ℝ) 1 ∧ (f x).2 ∈ Icc (0 : ℝ) 1)
    (h0 : ∀ x ∈ S, v x = 0 → f x = (0, 0)) :
    ContinuousOn (fun x => R.spot (R.cornerPt e (v x) (f x))) S := by
  rw [show S = (S ∩ {x | 0 ≤ v x}) ∪ (S ∩ {x | v x ≤ 0}) by
    rw [← inter_union_distrib_left]
    exact (inter_eq_left.2 fun x _ => le_total 0 (v x)).symm]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (hS.inter (isClosed_le continuous_const hv))
    (hS.inter (isClosed_le hv continuous_const))
  · refine (R.continuousOn_spot.comp (f := fun x => R.cornerPt e 1 (f x))
      ?_ fun x hx => R.cornerPt_mem e 1 (hmem x hx.1).1 (hmem x hx.1).2).congr fun x hx => ?_
    · simp only [cornerPt, zero_le_one, if_true]
      exact (continuous_const.prodMk ((continuous_const.mul hf.fst).prodMk
        (continuous_const.mul hf.snd))).continuousOn
    · simp [cornerPt, show 0 ≤ v x from hx.2]
  · refine (R.continuousOn_spot.comp (f := fun x => R.cornerPt e (-1) (f x))
      ?_ fun x hx => R.cornerPt_mem e (-1) (hmem x hx.1).1 (hmem x hx.1).2).congr fun x hx => ?_
    · simp only [cornerPt, show ¬ (0 : ℝ) ≤ -1 by norm_num, if_false]
      exact (continuous_const.prodMk ((continuous_const.sub (continuous_const.mul hf.fst)).prodMk
        (continuous_const.mul hf.snd))).continuousOn
    · rcases (show v x ≤ 0 from hx.2).eq_or_lt with e0 | e0
      · simp only [Function.comp_apply, h0 x hx.1 e0, spot_cornerPt_zero]
      · simp [cornerPt, not_le.2 e0, show ¬ (1 : ℝ) ≤ 0 by norm_num]

theorem continuousOn_foldPt_abs {c : ℝ} :
    Continuous fun p : ℝ × ℝ => Contour.foldPt c |p.1| p.2 := by
  simp only [Contour.foldPt, Contour.foldRow]
  fun_prop

theorem continuousOn_cyclePlace (e : G.Dart) : ContinuousOn
    (fun p : ℝ × ℝ => R.spot (R.cyclePlace e p.1 p.2)) (Icc (-1) 1 ×ˢ Icc 0 1) := by
  refine R.continuousOn_cornerPt e (isClosed_Icc.prod isClosed_Icc) continuous_fst
    continuousOn_foldPt_abs (fun p hp => foldPt_mem_square (R.along.collapse_mem e) hp.1 hp.2)
    fun p _ h => ?_
  rw [h, abs_zero, Contour.foldPt_zero (R.along.collapse_mem e)]

theorem continuousOn_vertexPlace (e : G.Dart) : ContinuousOn
    (fun p : ℝ × ℝ => R.spot (R.vertexPlace e p.1 p.2)) (Icc (-1) 1 ×ˢ Icc 0 1) := by
  refine R.continuousOn_cornerPt e (isClosed_Icc.prod isClosed_Icc) continuous_fst
    (continuous_swap.comp continuousOn_foldPt_abs)
    (fun p hp => (foldPt_mem_square (R.cross.collapse_mem e) hp.1 hp.2).symm) fun p _ h => ?_
  show Prod.swap _ = _
  rw [h, abs_zero, Contour.foldPt_zero (R.cross.collapse_mem e), Prod.swap_prod_mk]

theorem continuousOn_cycleLinePt (d : G.Dart) : ContinuousOn
    (fun p : ℝ × ℝ => R.cycleLinePt d p.1 p.2) (univ ×ˢ Icc 0 1) := by
  refine continuousOn_of_blocks isClosed_Icc fun k => ?_
  refine ((R.continuousOn_cyclePlace ((G.nextPerm ^ k) d)).comp
    (f := fun p : ℝ × ℝ => (p.1 - 2 * k, p.2)) (by fun_prop) fun p hp =>
      ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩).congr fun p hp => ?_
  have := R.cycleLinePt_eq (d := d) (k := k) (v := p.1 - 2 * k)
    ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩ hp.2.2
  rwa [add_sub_cancel] at this

theorem continuousOn_vertexLinePt (d : G.Dart) : ContinuousOn
    (fun p : ℝ × ℝ => R.vertexLinePt d p.1 p.2) (univ ×ˢ Icc 0 1) := by
  refine continuousOn_of_blocks isClosed_Icc fun k => ?_
  refine ((R.continuousOn_vertexPlace ((G.σ ^ k) d)).comp
    (f := fun p : ℝ × ℝ => (p.1 - 2 * k, p.2)) (by fun_prop) fun p hp =>
      ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩).congr fun p hp => ?_
  have := R.vertexLinePt_eq (d := d) (k := k) (v := p.1 - 2 * k)
    ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩ (l := p.2) hp.2
  rwa [add_sub_cancel] at this

/-! ### The bottoms -/

theorem exists_liesAt {π : Equiv.Perm G.Dart} {ℓ : G.Dart → ℝ} (d : G.Dart) (m : ℤ) {t : ℝ}
    (ht : t ∈ Icc 0 (ℓ ((π ^ m) d))) :
    Contour.LiesAt π ℓ d (Contour.arcStart π ℓ d m + t) ((π ^ m) d, t) :=
  ⟨(m % orderOf π).toNat, m / orderOf π, (Contour.zpow_apply_eq π d m).symm, ht, by
    simp only [Contour.arcStart]; ring⟩

theorem liesAt_zpow {π : Equiv.Perm G.Dart} {ℓ : G.Dart → ℝ} {d : G.Dart} {k : ℤ} {x : ℝ}
    {a : G.Dart × ℝ} (h : Contour.LiesAt π ℓ ((π ^ k) d) x a) :
    Contour.LiesAt π ℓ d (Contour.arcStart π ℓ d k + x) a := by
  obtain ⟨n, j, h1, h2, rfl⟩ := h
  have hN : π ^ (j * (orderOf π : ℤ)) = 1 := by
    rw [mul_comm, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
  have hm : (π ^ ((n : ℤ) + j * orderOf π + k)) d = a.1 := by
    rw [zpow_add, zpow_add, hN, mul_one, zpow_natCast, Equiv.Perm.mul_apply, h1]
  have := exists_liesAt (π := π) (ℓ := ℓ) d ((n : ℤ) + j * orderOf π + k) (t := a.2)
    (by rwa [hm])
  rw [hm] at this
  convert this using 1
  rw [add_comm ((n : ℤ) + _) k, Contour.arcStart_add, Contour.arcStart_add,
    Contour.arcStart_natCast, Contour.arcStart_orderOf, zpow_natCast, Contour.linePeriod_pow]
  ring

/-- The bottom point of a place in a block along a cycle. -/
theorem exists_longPt (e : G.Dart) {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1) :
    ∃ a : G.Dart × ℝ, Contour.LiesAt G.nextPerm R.len e (R.along.cornerShift e v) a ∧
      R.cyclePlace e v 0 = longPt a := by
  have hc := R.along.collapse_lt_one e
  have hc0 := (R.along.collapse_mem e).1
  have hr : ∀ w : ℝ, Contour.ramp (R.along.collapse e) w ≥ 0 := fun w => le_max_left _ _
  have hr1 : Contour.ramp (R.along.collapse e) |v| ≤ 1 :=
    (Contour.ramp_mono hc (abs_le.2 hv)).trans (Contour.ramp_one hc).le
  rcases le_or_gt 0 v with h0 | h0
  · refine ⟨(e, R.len e / 2 * Contour.ramp (R.along.collapse e) v), ?_, ?_⟩
    · have h1 : Contour.ramp (R.along.collapse e) v ≤ 1 := by rwa [abs_of_nonneg h0] at hr1
      have h2 := exists_liesAt (π := G.nextPerm) (ℓ := R.len) e 0
        (t := R.len e / 2 * Contour.ramp (R.along.collapse e) v) ⟨mul_nonneg (half_pos
          (R.len_pos e)).le (hr v), by
          simp only [zpow_zero, Equiv.Perm.one_apply]
          nlinarith [R.len_pos e, mul_le_mul_of_nonneg_left h1 (R.len_pos e).le]⟩
      rw [Contour.cornerShift, Contour.ramp_of_le hc (show -v ≤ R.along.collapse e by linarith),
        mul_zero, sub_zero]
      simpa [Contour.arcStart_zero] using h2
    · simp [cyclePlace, cornerPt, h0, Contour.foldPt_bottom, longPt, abs_of_nonneg h0]
  · set b := G.backDart e
    have hb : (G.nextPerm ^ (-1 : ℤ)) e = b := by rw [zpow_neg_one, nextPerm_inv_apply]
    refine ⟨(b, R.len b - R.len b / 2 * Contour.ramp (R.along.collapse e) (-v)), ?_, ?_⟩
    · have h1 : Contour.ramp (R.along.collapse e) (-v) ≤ 1 := by rwa [abs_of_neg h0] at hr1
      have h2 := exists_liesAt (π := G.nextPerm) (ℓ := R.len) e (-1)
        (t := R.len b - R.len b / 2 * Contour.ramp (R.along.collapse e) (-v))
        ⟨by nlinarith [R.len_pos b, mul_le_mul_of_nonneg_left h1 (R.len_pos b).le], by
          rw [hb]; nlinarith [R.len_pos b, mul_nonneg (R.len_pos b).le (hr (-v))]⟩
      have hs := Contour.arcStart_add_one (π := G.nextPerm) (ℓ := R.len) e (-1)
      rw [neg_add_cancel, Contour.arcStart_zero, hb] at hs
      rw [hb, show Contour.arcStart G.nextPerm R.len e (-1) = -R.len b by linarith] at h2
      rw [Contour.cornerShift, Contour.ramp_of_le hc (show v ≤ R.along.collapse e by linarith),
        nextPerm_inv_apply, mul_zero, zero_sub]
      convert h2 using 1
      ring
    · simp [cyclePlace, cornerPt, not_le.2 h0, Contour.foldPt_bottom, longPt, abs_of_neg h0, b]

/-- The bottom point of a place in a block round a vertex. -/
theorem exists_shortPt (e : G.Dart) {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1) :
    ∃ a : G.Dart × ℝ, Contour.LiesAt G.σ R.wid e (R.cross.cornerShift e v) a ∧
      R.spot (R.vertexPlace e v 0) = R.spot (shortPt a) := by
  have hc := R.cross.collapse_lt_one e
  have hc0 := (R.cross.collapse_mem e).1
  have hr : ∀ w : ℝ, Contour.ramp (R.cross.collapse e) w ≥ 0 := fun w => le_max_left _ _
  have hr1 : Contour.ramp (R.cross.collapse e) |v| ≤ 1 :=
    (Contour.ramp_mono hc (abs_le.2 hv)).trans (Contour.ramp_one hc).le
  rcases le_or_gt 0 v with h0 | h0
  · refine ⟨(e, R.wid e / 2 * Contour.ramp (R.cross.collapse e) v), ?_, ?_⟩
    · have h1 : Contour.ramp (R.cross.collapse e) v ≤ 1 := by rwa [abs_of_nonneg h0] at hr1
      have h2 := exists_liesAt (π := G.σ) (ℓ := R.wid) e 0
        (t := R.wid e / 2 * Contour.ramp (R.cross.collapse e) v) ⟨mul_nonneg (half_pos
          (R.wid_pos e)).le (hr v), by
          simp only [zpow_zero, Equiv.Perm.one_apply]
          nlinarith [R.wid_pos e, mul_le_mul_of_nonneg_left h1 (R.wid_pos e).le]⟩
      rw [Contour.cornerShift, Contour.ramp_of_le hc (show -v ≤ R.cross.collapse e by linarith),
        mul_zero, sub_zero]
      simpa [Contour.arcStart_zero] using h2
    · simp [vertexPlace, cornerPt, h0, Contour.foldPt_bottom, shortPt, abs_of_nonneg h0]
  · set b := G.σ⁻¹ e with hbdef
    have hwb : R.wid b = R.wid (G.backDart e) := by
      rw [hbdef, ← τ_backDart, R.isLength_wid.2]
    refine ⟨(b, R.wid b - R.wid b / 2 * Contour.ramp (R.cross.collapse e) (-v)), ?_, ?_⟩
    · have h1 : Contour.ramp (R.cross.collapse e) (-v) ≤ 1 := by rwa [abs_of_neg h0] at hr1
      have hb : (G.σ ^ (-1 : ℤ)) e = b := by rw [zpow_neg_one]
      have h2 := exists_liesAt (π := G.σ) (ℓ := R.wid) e (-1)
        (t := R.wid b - R.wid b / 2 * Contour.ramp (R.cross.collapse e) (-v))
        ⟨by nlinarith [R.wid_pos b, mul_le_mul_of_nonneg_left h1 (R.wid_pos b).le], by
          rw [hb]; nlinarith [R.wid_pos b, mul_nonneg (R.wid_pos b).le (hr (-v))]⟩
      have hs := Contour.arcStart_add_one (π := G.σ) (ℓ := R.wid) e (-1)
      rw [neg_add_cancel, Contour.arcStart_zero, hb] at hs
      rw [hb, show Contour.arcStart G.σ R.wid e (-1) = -R.wid b by linarith] at h2
      rw [Contour.cornerShift, Contour.ramp_of_le hc (show v ≤ R.cross.collapse e by linarith),
        mul_zero, zero_sub]
      convert h2 using 1
      ring
    · rw [← R.spot_turn (R.vertexPlace_mem e hv ⟨le_rfl, zero_le_one⟩)]
      simp only [shortPt, hwb]
      simp [vertexPlace, cornerPt, not_le.2 h0, Contour.foldPt_bottom, abs_of_neg h0,
        turnPt, τ_backDart, hbdef]

/-- A bottom point is the place of the profile on the long sides. -/
theorem cycleLinePt_zero (d : G.Dart) (U : ℝ) {a : G.Dart × ℝ}
    (ha : Contour.LiesAt G.nextPerm R.len d (R.along.profilePos d U) a) :
    R.cycleLinePt d U 0 = R.spot (longPt a) := by
  have hv := Contour.blockIndex_spec U
  obtain ⟨b, hb0, hb⟩ :=
    R.exists_longPt ((G.nextPerm ^ Contour.blockIndex U) d) (Ico_subset_Icc_self hv)
  have hlb := liesAt_zpow hb0
  show R.spot (R.cyclePlace _ _ 0) = _
  rw [hb]
  have hb2 := hb0.choose_spec.choose_spec.2.1
  have hq := ha.choose_spec.choose_spec.2.1
  exact (R.spot_eq_iff (R.inRect_longPt hb2) (R.inRect_longPt hq)).2 (.rel _ _
    (Glued.long _ _ _ _ hb2 hq (hlb.rel R.len_pos ha ((R.along.line R.len_pos d).lineRel_refl _))))

/-- A bottom point is the place of the profile on the short sides. -/
theorem vertexLinePt_zero (d : G.Dart) (U : ℝ) {a : G.Dart × ℝ}
    (ha : Contour.LiesAt G.σ R.wid d (R.cross.profilePos d U) a) :
    R.vertexLinePt d U 0 = R.spot (shortPt a) := by
  have hv := Contour.blockIndex_spec U
  obtain ⟨b, hb0, hb⟩ :=
    R.exists_shortPt ((G.σ ^ Contour.blockIndex U) d) (Ico_subset_Icc_self hv)
  have hlb := liesAt_zpow hb0
  show R.spot (R.vertexPlace _ _ 0) = _
  rw [hb]
  have hb2 := hb0.choose_spec.choose_spec.2.1
  have hq := ha.choose_spec.choose_spec.2.1
  exact (R.spot_eq_iff (R.inRect_shortPt hb2) (R.inRect_shortPt hq)).2 (.rel _ _
    (Glued.short _ _ _ _ hb2 hq (hlb.rel R.wid_pos ha ((R.cross.line R.wid_pos d).lineRel_refl _))))

end Folding

end FatMap

end FatGraph

end Surface

end
