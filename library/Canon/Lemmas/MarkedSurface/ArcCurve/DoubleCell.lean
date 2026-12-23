/-
Cells made of two segments of faces along a common piece of an edge.
-/
import Canon.Lemmas.MarkedSurface.ArcCurve.CellMove
import Canon.Lemmas.MarkedSurface.ArcCurve.FaceDisc
import Canon.Lemmas.MarkedSurface.ArcCurve.Segments

/-!
# Double cells

Two glued sides of faces and an interval of their common parameters give two segments of the
closed face discs, glued along their arcs.  Together they are a cell of the surface: the image of
the closed disc, the diameter running along the edge.  The two faces may be one face.

## Main results

* `MarkedSurface.DoubleCell`: the glued sides with their two segments.
* `MarkedSurface.DoubleCell.exists_cellMap`: the map of the closed disc onto the cell.
-/

open Set Metric Topology Filter Surface Surface.TriangleDisc

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S] {M : Set S}
  {F E : Type*} (T : Surface.IdealTriangulation {x : S // x ∉ M} F E)

/-- Two glued sides, and segments of the two faces over corresponding intervals of them. -/
structure DoubleCell where
  /-- The first face. -/
  f : F
  /-- The second face. -/
  g : F
  /-- The segment of the first face. -/
  D : CapData
  /-- The segment of the second face. -/
  D' : CapData
  ne : (f, D.k) ≠ (g, D'.k)
  side_eq : T.side f D.k = T.side g D'.k
  left_eq : D'.a = 1 - D.b
  right_eq : D'.b = 1 - D.a

namespace DoubleCell

variable {T} (W : DoubleCell T)

/-- The open cell: the points of the two segments off the chords. -/
noncomputable def openCell : Set S :=
  discMap T W.f '' {z | z ∈ closedBall (0 : ℂ) 1 ∧ 0 < W.D.form z} ∪
    discMap T W.g '' {z | z ∈ closedBall (0 : ℂ) 1 ∧ 0 < W.D'.form z}

omit [CompactSpace S] [T2Space S] in
/-- A point of the circle where the form of a segment is positive lies on the open arc. -/
theorem exists_eq_of_form_pos {D : CapData} {z : ℂ} (hz : ‖z‖ = 1) (h : 0 < D.form z) :
    ∃ t ∈ Ioo D.a D.b, z = sideArc D.k t := by
  by_contra hcon
  exact not_le.2 h (D.form_nonpos hz fun ⟨t, ht, e⟩ => hcon ⟨t, ht, e.symm⟩)

omit [CompactSpace S] [T2Space S] in
/-- A point where the form of a segment is positive is no corner. -/
theorem notMem_range_corner {D : CapData} {z : ℂ} (h : 0 < D.form z) : z ∉ range corner := by
  rintro ⟨i, rfl⟩
  obtain ⟨t, ht, e⟩ := exists_eq_of_form_pos (norm_corner i) h
  exact sideArc_notMem_range_corner D.k (D.nonneg.trans_lt ht.1) (ht.2.trans_le D.le_one)
    (e ▸ mem_range_self i)

/-- The preimages of the open cell in the closed faces. -/
theorem discMap_mem_openCell_iff (hM : M.Finite) {h : F} {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    discMap T h z ∈ W.openCell ↔
      (h = W.f ∧ 0 < W.D.form z) ∨ (h = W.g ∧ 0 < W.D'.form z) := by
  refine ⟨?_, fun h' => h'.elim (fun h' => Or.inl (h'.1 ▸ ⟨z, ⟨hz, h'.2⟩, rfl⟩))
    fun h' => Or.inr (h'.1 ▸ ⟨z, ⟨hz, h'.2⟩, rfl⟩)⟩
  rintro (⟨w, ⟨hw, hpos⟩, he⟩ | ⟨w, ⟨hw, hpos⟩, he⟩)
  all_goals rcases eq_or_lt_of_le (mem_closedBall_zero_iff.1 hw) with hn | hn
  -- inside an open face the preimage is unique
  case inl.inr =>
    obtain ⟨rfl, rfl⟩ := eq_of_discMap_eq_of_mem_ball hM (mem_ball_zero_iff.2 hn) hz he
    exact Or.inl ⟨rfl, hpos⟩
  case inr.inr =>
    obtain ⟨rfl, rfl⟩ := eq_of_discMap_eq_of_mem_ball hM (mem_ball_zero_iff.2 hn) hz he
    exact Or.inr ⟨rfl, hpos⟩
  -- on the arc it is one of the two glued points
  all_goals
    obtain ⟨t, ht, rfl⟩ := exists_eq_of_form_pos hn hpos
    have hzc : z ∉ range corner := fun hzc =>
      notMem_range_corner hpos ((discMap_mem_iff hM hw).1 (he ▸ (discMap_mem_iff hM hz).2 hzc))
    have hzn : ‖z‖ = 1 := by
      by_contra hne
      obtain ⟨-, rfl⟩ := eq_of_discMap_eq_of_mem_ball hM
        (mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz) hne)) hw he.symm
      exact hne hn
    obtain ⟨l, s, hs, rfl⟩ := exists_eq_sideArc (mem_sphere_zero_iff_norm.2 hzn)
    have hs0 : 0 < s := lt_of_le_of_ne hs.1 fun e => hzc ⟨l, by rw [← e, sideArc_zero]⟩
    have hs1 : s < 1 := lt_of_le_of_ne hs.2 fun e => hzc ⟨l + 1, by rw [e, sideArc_one]⟩
  case inl.inl =>
    rcases (discMap_sideArc_eq_iff (W.D.nonneg.trans_lt ht.1) (ht.2.trans_le W.D.le_one)
      hs0 hs1).1 he with ⟨e, rfl⟩ | ⟨hne, hside, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact Or.inl ⟨rfl, hpos⟩
    · obtain ⟨rfl, rfl⟩ : h = W.g ∧ l = W.D'.k := by
        rcases T.side_le_two (W.f, W.D.k) (h, l) (W.g, W.D'.k) hside
          (hside.symm.trans W.side_eq) with e | e | e
        · exact absurd e hne
        · exact Prod.mk.inj e
        · exact absurd e W.ne
      exact Or.inr ⟨rfl, W.D'.form_pos ⟨by linarith [W.left_eq, ht.2],
        by linarith [W.right_eq, ht.1]⟩⟩
  case inr.inl =>
    rcases (discMap_sideArc_eq_iff (W.D'.nonneg.trans_lt ht.1) (ht.2.trans_le W.D'.le_one)
      hs0 hs1).1 he with ⟨e, rfl⟩ | ⟨hne, hside, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact Or.inr ⟨rfl, hpos⟩
    · obtain ⟨rfl, rfl⟩ : h = W.f ∧ l = W.D.k := by
        rcases T.side_le_two (W.g, W.D'.k) (h, l) (W.f, W.D.k) hside
          (hside.symm.trans W.side_eq.symm) with e | e | e
        · exact absurd e hne
        · exact Prod.mk.inj e
        · exact absurd e W.ne.symm
      exact Or.inl ⟨rfl, W.D.form_pos ⟨by linarith [W.right_eq, ht.2],
        by linarith [W.left_eq, ht.1]⟩⟩

/-- The open cell contains no marked point. -/
theorem disjoint_openCell (hM : M.Finite) : Disjoint W.openCell M := by
  rw [disjoint_left]
  rintro _ (⟨z, ⟨hz, hpos⟩, rfl⟩ | ⟨z, ⟨hz, hpos⟩, rfl⟩) hm <;>
    exact notMem_range_corner hpos ((discMap_mem_iff hM hz).1 hm)

/-- The open cell is open. -/
theorem isOpen_openCell (hM : M.Finite) : IsOpen W.openCell := by
  have himg : W.openCell = Subtype.val '' {x : {x : S // x ∉ M} | x.1 ∈ W.openCell} :=
    Subset.antisymm (fun x hx => ⟨⟨x, fun h => disjoint_left.1 (W.disjoint_openCell hM) hx h⟩,
      hx, rfl⟩) (by rintro _ ⟨x, hx, rfl⟩; exact hx)
  rw [himg]
  refine hM.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.isOpenMap _ ?_
  rw [T.isOpen_iff_faceMap]
  intro h
  have key : {y : idealTriangle | (T.faceMap h y).1 ∈ W.openCell} =
      {y | h = W.f ∧ 0 < W.D.form (point y.1)} ∪ {y | h = W.g ∧ 0 < W.D'.form (point y.1)} := by
    ext y
    have hs : (y : Fin 3 → ℝ) 0 + (y : Fin 3 → ℝ) 1 + (y : Fin 3 → ℝ) 2 = 1 := by
      rw [← Fin.sum_univ_three]
      exact y.2.1.2
    have he : (T.faceMap h y).1 = discMap T h (point y.1) := by
      rw [discMap_eq (by rw [coord_point hs]; exact y.2)]
      exact congrArg (fun u => (T.faceMap h u).1) (Subtype.ext (coord_point hs).symm)
    show (T.faceMap h y).1 ∈ W.openCell ↔ _
    rw [he, W.discMap_mem_openCell_iff hM (point_mem y.2).1]
    rfl
  show IsOpen {y : idealTriangle | (T.faceMap h y).1 ∈ W.openCell}
  rw [key]
  have hD : ∀ D : CapData, IsOpen {y : idealTriangle | 0 < D.form (point y.1)} := fun D =>
    isOpen_lt continuous_const
      (D.continuous_form.comp (continuous_point.comp continuous_subtype_val))
  refine IsOpen.union ?_ ?_
  · by_cases e : h = W.f
    · simpa [e] using hD W.D
    · simp [e]
  · by_cases e : h = W.g
    · simpa [e] using hD W.D'
    · simp [e]

omit [CompactSpace S] [T2Space S] in
/-- When the two faces are one, the inside of the second segment is off the first one. -/
theorem form_nonpos_of_eq (hfg : W.f = W.g) :
    (∀ z ∈ W.D'.region, W.D.form z ≤ 0) ∧ ∀ z ∈ interior W.D'.region, W.D.form z < 0 := by
  refine W.D'.nonpos_of_forall_arc W.D.left_ne_right W.D.σ_ne_zero fun z hz => ?_
  refine W.D.form_nonpos (W.D'.norm_of_mem_arc hz) ?_
  rintro ⟨t, ht, e⟩
  obtain ⟨s, -, rfl⟩ := hz
  obtain ⟨hk, -⟩ := sideArc_eq_sideArc (W.D.nonneg.trans_lt ht.1) (ht.2.trans_le W.D.le_one) e
  exact W.ne (by rw [hfg, hk])

/-- The chord of the first segment stays off the open cell. -/
theorem discMap_notMem_openCell_of_segment (hM : M.Finite) {z : ℂ}
    (hz : z ∈ segment ℝ W.D.left W.D.right) : discMap T W.f z ∉ W.openCell := by
  have hzb : z ∈ closedBall (0 : ℂ) 1 := (convex_closedBall (0 : ℂ) 1).segment_subset
    (mem_closedBall_zero_iff.2 W.D.norm_left.le) (mem_closedBall_zero_iff.2 W.D.norm_right.le) hz
  rw [W.discMap_mem_openCell_iff hM hzb]
  rintro (⟨-, h⟩ | ⟨hfg, h⟩)
  · exact h.ne' (W.D.form_eq_zero hz)
  · have hend : ∀ t ∈ Icc (0 : ℝ) 1, W.D'.form (sideArc W.D.k t) ≤ 0 := by
      intro t ht
      refine W.D'.form_nonpos (mem_sphere_zero_iff_norm.1 (sideArc_mem_sphere _ ht)) ?_
      rintro ⟨s, hs, e⟩
      obtain ⟨hk, -⟩ := sideArc_eq_sideArc (W.D'.nonneg.trans_lt hs.1)
        (hs.2.trans_le W.D'.le_one) e
      exact W.ne (by rw [hfg, hk])
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    have h1 : W.D'.form W.D.left ≤ 0 :=
      hend _ ⟨W.D.nonneg, W.D.lt.le.trans W.D.le_one⟩
    have h2 : W.D'.form W.D.right ≤ 0 :=
      hend _ ⟨W.D.nonneg.trans W.D.lt.le, W.D.le_one⟩
    rw [W.D'.form_combo _ _ hab] at h
    linarith [mul_nonpos_of_nonneg_of_nonpos ha h1, mul_nonpos_of_nonneg_of_nonpos hb h2]

omit [CompactSpace S] [T2Space S] in
/-- The same cell with the two faces exchanged. -/
def swap : DoubleCell T where
  f := W.g
  g := W.f
  D := W.D'
  D' := W.D
  ne := W.ne.symm
  side_eq := W.side_eq.symm
  left_eq := by linarith [W.right_eq]
  right_eq := by linarith [W.left_eq]

omit [CompactSpace S] [T2Space S] in
/-- Exchanging the faces does not change the open cell. -/
theorem openCell_swap : W.swap.openCell = W.openCell :=
  union_comm _ _

/-- The two parts of the diameter have the same image. -/
theorem discMap_glue (hM : M.Finite) {t : ℝ} (ht : t ∈ Icc W.D.a W.D.b) :
    discMap T W.f (sideArc W.D.k t) = discMap T W.g (sideArc W.D'.k (1 - t)) := by
  have h0 : 0 ≤ t := W.D.nonneg.trans ht.1
  have h1 : t ≤ 1 := ht.2.trans W.D.le_one
  rcases eq_or_lt_of_le h0 with rfl | h0
  · rw [sub_zero, sideArc_zero, sideArc_one, discMap_corner, discMap_corner]
    exact cornerPoint_eq_of_side_eq T hM W.ne W.side_eq
  rcases eq_or_lt_of_le h1 with rfl | h1
  · rw [sub_self, sideArc_zero, sideArc_one, discMap_corner, discMap_corner]
    exact (cornerPoint_eq_of_side_eq T hM W.ne.symm W.side_eq.symm).symm
  exact (discMap_sideArc_eq_iff h0 h1 (by linarith) (by linarith)).2
    (Or.inr ⟨W.ne, W.side_eq, rfl⟩)

/-- The map of the closed disc onto a double cell, with its two halves read in the face discs. -/
structure CellMap where
  /-- The map. -/
  ψ : ℂ → S
  /-- The upper half, in the first face disc. -/
  P : ℂ → ℂ
  /-- The lower half, in the second face disc. -/
  N : ℂ → ℂ
  continuousOn : ContinuousOn ψ (closedBall (0 : ℂ) 1)
  injOn : InjOn ψ (ball (0 : ℂ) 1)
  image_ball : ψ '' ball (0 : ℂ) 1 = W.openCell
  disjoint_sphere : Disjoint (ψ '' ball (0 : ℂ) 1) (ψ '' sphere (0 : ℂ) 1)
  continuousOn_P : ContinuousOn P {z | ‖z‖ ≤ 1 ∧ 0 ≤ 1 * z.im}
  injOn_P : InjOn P {z | ‖z‖ ≤ 1 ∧ 0 ≤ 1 * z.im}
  image_P : P '' {z | ‖z‖ ≤ 1 ∧ 0 ≤ 1 * z.im} = W.D.region
  continuousOn_N : ContinuousOn N {z | ‖z‖ ≤ 1 ∧ 0 ≤ (-1) * z.im}
  injOn_N : InjOn N {z | ‖z‖ ≤ 1 ∧ 0 ≤ (-1) * z.im}
  image_N : N '' {z | ‖z‖ ≤ 1 ∧ 0 ≤ (-1) * z.im} = W.D'.region
  eq_P : ∀ z, ‖z‖ ≤ 1 → 0 ≤ z.im → ψ z = discMap T W.f (P z)
  eq_N : ∀ z, ‖z‖ ≤ 1 → z.im ≤ 0 → ψ z = discMap T W.g (N z)
  P_diameter : ∀ x ∈ Icc (-1 : ℝ) 1,
    P x = sideArc W.D.k ((W.D.a * (1 - x) + W.D.b * (1 + x)) / 2)
  N_diameter : ∀ x ∈ Icc (-1 : ℝ) 1,
    N x = sideArc W.D'.k (1 - (W.D.a * (1 - x) + W.D.b * (1 + x)) / 2)
  P_circle : ∀ z, ‖z‖ = 1 → 0 ≤ z.im → P z ∈ segment ℝ W.D.left W.D.right
  N_circle : ∀ z, ‖z‖ = 1 → z.im ≤ 0 → N z ∈ segment ℝ W.D'.left W.D'.right
  P_interior : ∀ z, ‖z‖ < 1 → 0 < z.im → P z ∈ interior W.D.region
  N_interior : ∀ z, ‖z‖ < 1 → z.im < 0 → N z ∈ interior W.D'.region

/-- **Double cells are cells.** -/
theorem exists_cellMap (hM : M.Finite) : Nonempty W.CellMap := by
  classical
  obtain ⟨P, hPc, hPi, hPimg, hPd, hPs, hPint⟩ :=
    W.D.exists_param (ε := 1) (Or.inl rfl) (c := W.D.a) (d := W.D.b) (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨N, hNc, hNi, hNimg, hNd, hNs, hNint⟩ :=
    W.D'.exists_param (ε := -1) (Or.inr rfl) (c := 1 - W.D.a) (d := 1 - W.D.b)
      (Or.inr ⟨W.right_eq.symm, W.left_eq.symm⟩)
  have hparam : ∀ x : ℝ, ((1 - W.D.a) * (1 - x) + (1 - W.D.b) * (1 + x)) / 2 =
      1 - (W.D.a * (1 - x) + W.D.b * (1 + x)) / 2 := fun x => by ring
  simp only [hparam] at hNd
  have hreI : ∀ z : ℂ, ‖z‖ ≤ 1 → z.re ∈ Icc (-1 : ℝ) 1 := fun z hz =>
    abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
  have hw : ∀ x ∈ Icc (-1 : ℝ) 1,
      (W.D.a * (1 - x) + W.D.b * (1 + x)) / 2 ∈ Icc W.D.a W.D.b := fun x hx => by
    have := mul_le_mul_of_nonneg_right W.D.lt.le (sub_nonneg.2 hx.2)
    have := mul_le_mul_of_nonneg_right W.D.lt.le (neg_le_iff_add_nonneg'.1 hx.1)
    constructor <;> linarith
  have hdiam : ∀ z : ℂ, ‖z‖ ≤ 1 → z.im = 0 → discMap T W.f (P z) = discMap T W.g (N z) := by
    intro z hz hzi
    have e : z = (z.re : ℂ) := Complex.ext rfl hzi
    rw [e, hPd _ (hreI z hz), hNd _ (hreI z hz)]
    exact W.discMap_glue hM (hw _ (hreI z hz))
  set ψ : ℂ → S := fun z => if 0 ≤ z.im then discMap T W.f (P z) else discMap T W.g (N z) with hψ
  have hψP : ∀ z, ‖z‖ ≤ 1 → 0 ≤ z.im → ψ z = discMap T W.f (P z) := fun z _ h => if_pos h
  have hψN : ∀ z, ‖z‖ ≤ 1 → z.im ≤ 0 → ψ z = discMap T W.g (N z) := by
    intro z hz h
    by_cases h0 : z.im = 0
    · rw [hψP z hz h0.ge, hdiam z hz h0]
    · exact if_neg (not_le.2 (lt_of_le_of_ne h h0))
  have hPreg : ∀ z : ℂ, ‖z‖ ≤ 1 → 0 ≤ z.im → P z ∈ W.D.region := fun z hz h =>
    hPimg ▸ mem_image_of_mem P ⟨hz, by linarith⟩
  have hNreg : ∀ z : ℂ, ‖z‖ ≤ 1 → z.im ≤ 0 → N z ∈ W.D'.region := fun z hz h =>
    hNimg ▸ mem_image_of_mem N ⟨hz, by linarith⟩
  have hcb : ∀ D : CapData, D.region ⊆ closedBall (0 : ℂ) 1 := fun D z hz =>
    mem_closedBall_zero_iff.2 hz.1
  -- the values on the open disc
  have hdiamI : ∀ z : ℂ, ‖z‖ < 1 → z.im = 0 →
      (W.D.a * (1 - z.re) + W.D.b * (1 + z.re)) / 2 ∈ Ioo W.D.a W.D.b := by
    intro z hz hzi
    obtain ⟨h1, h2⟩ := abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt hz)
    have := mul_lt_mul_of_pos_right W.D.lt (sub_pos.2 h2)
    have := mul_lt_mul_of_pos_right W.D.lt (neg_lt_iff_pos_add'.1 h1)
    constructor <;> linarith
  have hformP : ∀ z : ℂ, ‖z‖ < 1 → 0 ≤ z.im → 0 < W.D.form (P z) := by
    intro z hz h
    rcases eq_or_lt_of_le h with h0 | h0
    · rw [show z = (z.re : ℂ) from Complex.ext rfl h0.symm, hPd _ (hreI z hz.le)]
      exact W.D.form_pos (hdiamI z hz h0.symm)
    · have h' := hPint z hz (by linarith)
      rw [W.D.interior_region] at h'
      exact h'.2
  have hformN : ∀ z : ℂ, ‖z‖ < 1 → z.im ≤ 0 → 0 < W.D'.form (N z) := by
    intro z hz h
    rcases eq_or_lt_of_le h with h0 | h0
    · rw [show z = (z.re : ℂ) from Complex.ext rfl h0, hNd _ (hreI z hz.le)]
      have ht := hdiamI z hz h0
      exact W.D'.form_pos ⟨by linarith [W.left_eq, ht.2], by linarith [W.right_eq, ht.1]⟩
    · have h' := hNint z hz (by linarith)
      rw [W.D'.interior_region] at h'
      exact h'.2
  have himage : ψ '' ball (0 : ℂ) 1 = W.openCell := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      rw [mem_ball_zero_iff] at hz
      rcases le_total 0 z.im with h | h
      · rw [hψP z hz.le h]
        exact Or.inl ⟨_, ⟨hcb _ (hPreg z hz.le h), hformP z hz h⟩, rfl⟩
      · rw [hψN z hz.le h]
        exact Or.inr ⟨_, ⟨hcb _ (hNreg z hz.le h), hformN z hz h⟩, rfl⟩
    · rintro _ (⟨w, ⟨hw, hpos⟩, rfl⟩ | ⟨w, ⟨hw, hpos⟩, rfl⟩)
      · obtain ⟨z, ⟨hz, hz'⟩, rfl⟩ : w ∈ P '' {z | ‖z‖ ≤ 1 ∧ 0 ≤ 1 * z.im} :=
          hPimg ▸ ⟨mem_closedBall_zero_iff.1 hw, hpos.le⟩
        refine ⟨z, mem_ball_zero_iff.2 (lt_of_le_of_ne hz fun e => ?_), hψP z hz (by linarith)⟩
        exact hpos.ne' (W.D.form_eq_zero (hPs z e hz'))
      · obtain ⟨z, ⟨hz, hz'⟩, rfl⟩ : w ∈ N '' {z | ‖z‖ ≤ 1 ∧ 0 ≤ (-1) * z.im} :=
          hNimg ▸ ⟨mem_closedBall_zero_iff.1 hw, hpos.le⟩
        refine ⟨z, mem_ball_zero_iff.2 (lt_of_le_of_ne hz fun e => ?_), hψN z hz (by linarith)⟩
        exact hpos.ne' (W.D'.form_eq_zero (hNs z e hz'))
  refine ⟨⟨ψ, P, N, ?_, ?_, himage, ?_, hPc, hPi, hPimg, hNc, hNi, hNimg, hψP, hψN, hPd, hNd,
    fun z hz h => hPs z hz (by linarith), fun z hz h => hNs z hz (by linarith),
    fun z hz h => hPint z hz (by linarith), fun z hz h => hNint z hz (by linarith)⟩⟩
  · -- continuity
    have hcover : closedBall (0 : ℂ) 1 =
        {z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ 1 * z.im} ∪ {z | ‖z‖ ≤ 1 ∧ 0 ≤ (-1) * z.im} := by
      ext z
      simp only [mem_closedBall_zero_iff, mem_union, mem_ofPred_eq, one_mul, neg_mul,
        Left.nonneg_neg_iff]
      exact ⟨fun h => (le_total 0 z.im).imp (⟨h, ·⟩) (⟨h, ·⟩), fun h => h.elim And.left And.left⟩
    rw [hcover]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      ((isClosed_le continuous_norm continuous_const).inter
        (isClosed_le continuous_const (continuous_const.mul Complex.continuous_im)))
      ((isClosed_le continuous_norm continuous_const).inter
        (isClosed_le continuous_const (continuous_const.mul Complex.continuous_im)))
    · exact ((continuousOn_discMap hM W.f).comp hPc fun z hz =>
        hcb _ (hPimg ▸ mem_image_of_mem P hz)).congr fun z hz => hψP z hz.1 (by linarith [hz.2])
    · exact ((continuousOn_discMap hM W.g).comp hNc fun z hz =>
        hcb _ (hNimg ▸ mem_image_of_mem N hz)).congr fun z hz => hψN z hz.1 (by linarith [hz.2])
  · -- injectivity
    intro z hz z' hz' e
    rw [mem_ball_zero_iff] at hz hz'
    have hopenP : ∀ z : ℂ, ‖z‖ < 1 → 0 < z.im → P z ∈ ball (0 : ℂ) 1 := fun z hz h => by
      have h' := hPint z hz (by linarith)
      rw [W.D.interior_region] at h'
      exact mem_ball_zero_iff.2 h'.1
    have hopenN : ∀ z : ℂ, ‖z‖ < 1 → z.im < 0 → N z ∈ ball (0 : ℂ) 1 := fun z hz h => by
      have h' := hNint z hz (by linarith)
      rw [W.D'.interior_region] at h'
      exact mem_ball_zero_iff.2 h'.1
    have hud : ∀ z z' : ℂ, ‖z‖ < 1 → ‖z'‖ < 1 → 0 < z.im → ψ z = ψ z' → z = z' := by
      intro z z' hz hz' h e
      rcases le_or_gt 0 z'.im with h' | h'
      · rw [hψP z hz.le h.le, hψP z' hz'.le h'] at e
        obtain ⟨-, e'⟩ := eq_of_discMap_eq_of_mem_ball hM (hopenP z hz h)
          (hcb _ (hPreg z' hz'.le h')) e
        exact hPi ⟨hz.le, by linarith⟩ ⟨hz'.le, by linarith⟩ e'
      · rw [hψP z hz.le h.le, hψN z' hz'.le h'.le] at e
        obtain ⟨hfg, e'⟩ := eq_of_discMap_eq_of_mem_ball hM (hopenP z hz h)
          (hcb _ (hNreg z' hz'.le h'.le)) e
        have h1 := (W.form_nonpos_of_eq hfg).2 _ (hNint z' hz' (by linarith))
        rw [← e'] at h1
        exact absurd (hformP z hz h.le) (not_lt.2 h1.le)
    have hld : ∀ z z' : ℂ, ‖z‖ < 1 → ‖z'‖ < 1 → z.im < 0 → z'.im ≤ 0 → ψ z = ψ z' → z = z' := by
      intro z z' hz hz' h h' e
      rw [hψN z hz.le h.le, hψN z' hz'.le h'] at e
      obtain ⟨-, e'⟩ := eq_of_discMap_eq_of_mem_ball hM (hopenN z hz h)
        (hcb _ (hNreg z' hz'.le h')) e
      exact hNi ⟨hz.le, by linarith⟩ ⟨hz'.le, by linarith⟩ e'
    rcases lt_trichotomy 0 z.im with h | h | h
    · exact hud z z' hz hz' h e
    all_goals rcases lt_trichotomy 0 z'.im with h' | h' | h'
    · exact (hud z' z hz' hz h' e.symm).symm
    · rw [hψP z hz.le h.le, hψP z' hz'.le h'.le, show z = (z.re : ℂ) from Complex.ext rfl h.symm,
        show z' = (z'.re : ℂ) from Complex.ext rfl h'.symm, hPd _ (hreI z hz.le),
        hPd _ (hreI z' hz'.le)] at e
      have ht := hdiamI z hz h.symm
      have ht' := hdiamI z' hz' h'.symm
      rcases (discMap_sideArc_eq_iff (W.D.nonneg.trans_lt ht.1) (ht.2.trans_le W.D.le_one)
        (W.D.nonneg.trans_lt ht'.1) (ht'.2.trans_le W.D.le_one)).1 e with ⟨-, hp⟩ | ⟨hne, -⟩
      · have : (W.D.b - W.D.a) * (z.re - z'.re) = 0 := by linarith
        exact Complex.ext (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left
          (sub_ne_zero.2 W.D.lt.ne'))) (h.symm.trans h')
      · exact absurd rfl hne
    · exact (hld z' z hz' hz h' h.ge e.symm).symm
    · exact (hud z' z hz' hz h' e.symm).symm
    · exact hld z z' hz hz' h h'.ge e
    · exact hld z z' hz hz' h h'.le e
  · -- the circle stays outside
    rw [himage, disjoint_right]
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hz
    rcases le_total 0 z.im with h | h
    · rw [hψP z hz.le h]
      exact W.discMap_notMem_openCell_of_segment hM (hPs z hz (by linarith))
    · rw [hψN z hz.le h, ← W.openCell_swap]
      exact W.swap.discMap_notMem_openCell_of_segment hM (hNs z hz (by linarith))

end DoubleCell

end MarkedSurface
