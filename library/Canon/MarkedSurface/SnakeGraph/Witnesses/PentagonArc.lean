/-
The diagonal of the pentagon that crosses the two others of a triangulation.
-/
import Canon.Lemmas.MarkedSurface.SnakeGraph.MatchingsSum
import Canon.Lemmas.Surface.TriangulationOfSides
import Canon.MarkedSurface.SnakeGraph.Crossing
import Canon.MarkedSurface.TaggedArc.Witnesses.Pentagon

/-!
# A diagonal of the pentagon with two crossings

The pentagon of `MarkedSurface.PentagonModel` is cut by the diagonals from the vertex `m` to the
two upper corners. The diagonal below them joins the two lower corners: it is a parabola over the
bottom side, which runs above `m` and crosses first the diagonal `1` and then the diagonal `0`.

* `FurtherTheory.PentagonArc.arc`: the diagonal, as an arc.
* `FurtherTheory.PentagonArc.isCrossingSequence`: its two crossings are a crossing sequence.
* `FurtherTheory.PentagonArc.eq_or_eq`: every crossing sequence is this one or its reverse.
* `FurtherTheory.PentagonArc.sum_perfectMatchings`: the weighted sum over the perfect matchings.
-/

open Set Metric Manifold Surface
open scoped Manifold Topology

noncomputable section

namespace FurtherTheory.PentagonArc

open MarkedSurface MarkedSurface.PentagonModel
open Surface.MarkedSquare (toDisc squareHomeomorph)
open Cluster.Farey (stripSum stripStart stripNext)

/-! ### The arc -/

/-- The height of the parabola over the point `t` of the bottom side. -/
def height (t : ℝ) : ℝ := 8 / 3 * (t * (1 - t))

/-- The parabola is continuous. -/
theorem continuous_height : Continuous height := by unfold height; fun_prop

/-- The parabola stays below the height one. -/
theorem height_mem {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : 0 ≤ height t ∧ height t < 1 := by
  obtain ⟨h0, h1⟩ := h
  constructor <;> unfold height <;> nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), sq_nonneg (t - 1 / 2)]

/-- Between its ends the parabola lies above the bottom side. -/
theorem height_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : 0 < height t := by
  have := mul_pos h0 (sub_pos.2 h1)
  unfold height
  linarith

/-- The parabola in the square. -/
def squarePath (t : unitInterval) : Sq :=
  (t, ⟨height t, (height_mem t.2).1, (height_mem t.2).2.le⟩)

/-- The parabola in the disc. -/
def curve (t : unitInterval) : ClosedBall 2 := toDisc (squarePath t)

/-- The parabola in the disc is continuous. -/
theorem continuous_curve : Continuous curve :=
  Surface.MarkedSquare.continuous_toDisc.comp (continuous_id.prodMk
    ((continuous_height.comp continuous_subtype_val).subtype_mk _))

/-- A point of the square lies on the curve when it lies on the parabola. -/
theorem toDisc_mem_range_iff (q : Sq) : toDisc q ∈ range curve ↔ (q.2 : ℝ) = height q.1 := by
  constructor
  · rintro ⟨t, ht⟩
    rw [← squareHomeomorph.injective ht]
    rfl
  · exact fun h => ⟨q.1, congrArg toDisc (Prod.ext rfl (Subtype.ext h.symm))⟩

/-- The part of the open square below or above the parabola. -/
def region (b : Bool) : Set Sq :=
  {q | (0 < (q.1 : ℝ) ∧ (q.1 : ℝ) < 1) ∧ (0 < (q.2 : ℝ) ∧ (q.2 : ℝ) < 1) ∧
    cond b ((q.2 : ℝ) < height q.1) (height q.1 < q.2)}

/-- Both parts of the open square are connected. -/
theorem isPreconnected_region (b : Bool) : IsPreconnected (region b) := by
  let f : ℝ × ℝ → ℝ × ℝ := fun z =>
    (z.1, cond b (z.2 * height z.1) (height z.1 + z.2 * (1 - height z.1)))
  have hf : Continuous f := by
    have := continuous_height
    cases b <;> simp only [f, cond_true, cond_false] <;> fun_prop
  have hind : Topology.IsInducing fun q : Sq => ((q.1 : ℝ), (q.2 : ℝ)) :=
    Topology.IsInducing.subtypeVal.prodMap Topology.IsInducing.subtypeVal
  refine hind.isPreconnected_image.1 ?_
  have himg : (fun q : Sq => ((q.1 : ℝ), (q.2 : ℝ))) '' region b =
      f '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
    ext ⟨u, v⟩
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hu, hv, h⟩, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
      obtain ⟨-, h1⟩ := height_mem ⟨hu.1.le, hu.2.le⟩
      have h0 := height_pos hu.1 hu.2
      cases b
      · have h1' : 0 < 1 - height x := by linarith
        refine ⟨(x, (y - height x) / (1 - height x)), ⟨hu, div_pos (sub_pos.2 h) h1',
          (div_lt_one h1').2 (by linarith [hv.2])⟩, Prod.ext rfl ?_⟩
        simp only [f, cond_false, div_mul_cancel₀ _ h1'.ne']
        ring
      · refine ⟨(x, y / height x), ⟨hu, div_pos hv.1 h0, (div_lt_one h0).2 h⟩, Prod.ext rfl ?_⟩
        simp only [f, cond_true, div_mul_cancel₀ _ h0.ne']
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
      obtain ⟨-, h1⟩ := height_mem ⟨hx.1.le, hx.2.le⟩
      have h0 := height_pos hx.1 hx.2
      simp only [mem_Ioo] at hy
      cases b
      · have hp := mul_pos hy.1 (sub_pos.2 h1)
        have hp' := mul_pos (sub_pos.2 hy.2) (sub_pos.2 h1)
        have a0 : 0 < height x + y * (1 - height x) := by linarith
        have a1 : height x + y * (1 - height x) < 1 := by nlinarith
        exact ⟨(⟨x, hx.1.le, hx.2.le⟩, ⟨_, a0.le, a1.le⟩), ⟨hx, ⟨a0, a1⟩, by simpa using hp⟩, rfl⟩
      · have a0 := mul_pos hy.1 h0
        have a1 : y * height x < height x := by nlinarith
        exact ⟨(⟨x, hx.1.le, hx.2.le⟩, ⟨_, a0.le, by linarith⟩), ⟨hx, ⟨a0, a1.trans h1⟩, a1⟩, rfl⟩
  rw [himg]
  exact ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected.image f hf.continuousOn

/-- The image of the parabola in the plane has no inner point. -/
theorem interior_curve : interior (ClosedBall.val '' range curve) = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun v hv => ?_
  obtain ⟨_, ⟨t, rfl⟩, rfl⟩ := interior_subset hv
  have hc : Continuous fun s : unitInterval => (toDisc (t, s)).val :=
    ClosedBall.continuous_val.comp
      (Surface.MarkedSquare.continuous_toDisc.comp (continuous_const.prodMk continuous_id))
  have e : (fun s : unitInterval => (toDisc (t, s)).val) ⁻¹'
      interior (ClosedBall.val '' range curve) = {(squarePath t).2} := by
    refine eq_singleton_iff_unique_mem.2 ⟨hv, fun s hs => Subtype.ext ?_⟩
    obtain ⟨y, hy, e⟩ := interior_subset hs
    exact (toDisc_mem_range_iff (t, s)).1 (ClosedBall.ext e ▸ hy)
  exact not_isOpen_singleton _ (e ▸ isOpen_interior.preimage hc)

/-- The parabola cuts the disc into a part with the vertex `m` and one with the upper corners, so
it cuts out no unpunctured monogon or digon. -/
theorem not_cutsOut : ¬ CutsOutUnpuncturedPolygon (𝓡∂ 2) marked (range curve) := by
  refine DiscModel.not_cutsOut_of_cover marked (fun b => (fun q => (toDisc q).val) '' region b)
    interior_curve (fun b => ?_) (fun b => ?_) ?_ fun b => ?_
  · rintro _ ⟨q, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      refine lt_of_le_of_ne (ClosedBall.norm_val_le _) fun h => ?_
      have := (toDisc_mem_boundary_iff q).1 (by rw [ClosedBall.boundary_eq]; exact h)
      grind
    · rintro ⟨y, hy, h⟩
      rw [ClosedBall.ext h, toDisc_mem_range_iff] at hy
      cases b
      · exact (show height q.1 < q.2 from h3).ne' hy
      · exact (show (q.2 : ℝ) < height q.1 from h3).ne hy
  · exact (isPreconnected_region b).image _
      (ClosedBall.continuous_val.comp Surface.MarkedSquare.continuous_toDisc).continuousOn
  · rintro v ⟨hv1, hv2⟩
    obtain ⟨q, hq⟩ := squareHomeomorph.surjective (ClosedBall.mk v (mem_ball_zero_iff.1 hv1).le)
    have hqv : (toDisc q).val = v := congrArg ClosedBall.val hq
    have hb : toDisc q ∉ (𝓡∂ 2).boundary (ClosedBall 2) := by
      rw [ClosedBall.boundary_eq, mem_ofPred_eq, hqv]
      exact (mem_ball_zero_iff.1 hv1).ne
    rw [toDisc_mem_boundary_iff] at hb
    obtain ⟨hu0, hu1⟩ := q.1.2
    obtain ⟨hw0, hw1⟩ := q.2.2
    rcases lt_trichotomy (q.2 : ℝ) (height q.1) with h | h | h
    · exact mem_iUnion.2 ⟨true, q, ⟨by grind, by grind, h⟩, hqv⟩
    · exact absurd ⟨toDisc q, (toDisc_mem_range_iff q).2 h, hqv⟩ hv2
    · exact mem_iUnion.2 ⟨false, q, ⟨by grind, by grind, h⟩, hqv⟩
  · obtain ⟨q, hq, hne, f, hf, hf0, hfr⟩ : ∃ q : Sq, q ∈ vertices ∧ (q.2 : ℝ) ≠ height q.1 ∧
        ∃ f : ℝ → Sq, Continuous f ∧ f 0 = q ∧ ∀ t ∈ Ioo (0 : ℝ) (1 / 4), f t ∈ region b := by
      cases b
      · refine ⟨(0, 1), (mem_vertices_iff _).2 (Or.inl ⟨Or.inl rfl, Or.inr rfl⟩), by simp [height],
          fun t => (projIcc 0 1 zero_le_one t, projIcc 0 1 zero_le_one (1 - t)),
          continuous_projIcc.prodMk (continuous_projIcc.comp (by fun_prop)), by simp,
          fun t ht => ?_⟩
        obtain ⟨h0, h1⟩ := ht
        simp only [region, projIcc_of_mem zero_le_one (show t ∈ Icc (0 : ℝ) 1 from
          ⟨h0.le, by linarith⟩), projIcc_of_mem zero_le_one (show 1 - t ∈ Icc (0 : ℝ) 1 from
          ⟨by linarith, by linarith⟩), mem_ofPred_eq, cond_false]
        refine ⟨⟨h0, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
        unfold height
        nlinarith
      · refine ⟨middle, (mem_vertices_iff _).2 (Or.inr ⟨rfl, rfl⟩),
          by simp [height, middle]; norm_num,
          fun t => (middle.1, projIcc 0 1 zero_le_one t), continuous_const.prodMk
            continuous_projIcc, by simp [middle], fun t ht => ?_⟩
        obtain ⟨h0, h1⟩ := ht
        simp only [region, projIcc_of_mem zero_le_one (show t ∈ Icc (0 : ℝ) 1 from
          ⟨h0.le, by linarith⟩), mem_ofPred_eq, cond_true, middle]
        refine ⟨by norm_num, ⟨h0, by linarith⟩, ?_⟩
        unfold height
        linarith
    refine ⟨toDisc q, (toDisc_mem_marked_iff q).2 hq, fun h => hne ((toDisc_mem_range_iff q).1 h),
      image_closure_subset_closure_image
        (ClosedBall.continuous_val.comp Surface.MarkedSquare.continuous_toDisc) ⟨q, ?_, rfl⟩⟩
    refine mem_closure_of_tendsto (f := f) (b := 𝓝[>] (0 : ℝ))
      ((hf.tendsto' 0 q hf0).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with t ht using hfr t ht

/-- The parabola begins and ends at the lower corners. -/
theorem ends_mem : curve 0 ∈ marked ∧ curve 1 ∈ marked := by
  constructor <;>
    exact (toDisc_mem_marked_iff _).2 ((mem_vertices_iff _).2
      (Or.inl (by simp [squarePath, height])))

/-- The parabola represents an arc. -/
theorem isSimpleArcCurve_curve : IsSimpleArcCurve (𝓡∂ 2) marked (range curve) := by
  refine ⟨⟨curve, continuous_curve, rfl, ends_mem.1, ends_mem.2,
    fun s t h => Or.inl (congrArg Prod.fst (squareHomeomorph.injective h)), fun t h0 h1 => ?_⟩,
    not_cutsOut⟩
  have h0' : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h => h0 (Subtype.ext h.symm)
  have h1' : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => h1 (Subtype.ext h)
  have hp := height_pos h0' h1'
  have hl := (height_mem t.2).2
  rw [curve, toDisc_mem_marked_iff, mem_vertices_iff, toDisc_mem_boundary_iff]
  simp only [squarePath]
  constructor <;> grind

/-- The lower diagonal of the pentagon. -/
def arc : Arc (𝓡∂ 2) marked := Arc.mk (range curve) isSimpleArcCurve_curve

/-- The diagonal is none of the two that cut the pentagon, which end at the vertex `m`. -/
theorem notMem_range_arcs : arc ∉ range arcs := by
  rintro ⟨i, hi⟩
  have h : chord i ∩ ↑marked = range curve ∩ ↑marked := congrArg Arc.ends hi
  obtain ⟨⟨t, ht⟩, -⟩ : curve 0 ∈ chord i ∩ ↑marked := h ▸ ⟨mem_range_self 0, ends_mem.1⟩
  have h' := (mem_range_segmentPath i _).1 ⟨t, squareHomeomorph.injective ht⟩
  simp [squarePath, height] at h'

/-- All vertices of the pentagon lie on the boundary. -/
theorem mem_boundary (p : ClosedBall 2) (hp : p ∈ marked) : p ∈ (𝓡∂ 2).boundary (ClosedBall 2) := by
  obtain ⟨q, rfl⟩ := squareHomeomorph.surjective p
  have hq := (mem_vertices_iff q).1 ((toDisc_mem_marked_iff q).1 hp)
  refine (toDisc_mem_boundary_iff q).2 ?_
  grind

/-! ### Its crossings -/

/-- The three triangles from left to right: first the diagonal `1` is crossed, then the diagonal
`0`. -/
def path : CrossingPath realisation.triangulation.side 2 where
  exists_triangulation := exists_idealTriangulation_side (by decide +kernel) (by decide +kernel)
  face := fun j => (![0, 1, 2] : Fin 3 → Fin 3) j
  exit := ![1, 0]
  entry := ![2, 2]
  label := ![1, 0]
  side_exit j := by fin_cases j <;> rfl
  side_entry j := by fin_cases j <;> rfl
  exit_ne_entry j := by fin_cases j <;> decide
  entry_ne_exit j j' h := by fin_cases j <;> fin_cases j' <;> simp_all

/-- The reversed path. -/
def reversed : CrossingPath realisation.triangulation.side 2 where
  exists_triangulation := exists_idealTriangulation_side (by decide +kernel) (by decide +kernel)
  face := fun j => (![2, 1, 0] : Fin 3 → Fin 3) j
  exit := ![2, 2]
  entry := ![0, 1]
  label := ![0, 1]
  side_exit j := by fin_cases j <;> rfl
  side_entry j := by fin_cases j <;> rfl
  exit_ne_entry j := by fin_cases j <;> decide
  entry_ne_exit j j' h := by fin_cases j <;> fin_cases j' <;> simp_all

/-- The cutting times. -/
def times : Fin 4 → ℝ := ![0, 1 / 4, 3 / 4, 1]

/-- The lifts of the parabola to the three triangles. -/
def lift : Fin 3 → ℝ → Fin 3 → ℝ :=
  ![fun s => ![1 - 2 * s - height s, 2 * s, height s],
    fun s => ![1 - height s, (2 * s + height s - 1) / 2, (height s - 2 * s + 1) / 2],
    fun s => ![2 * (1 - s), 2 * s - 1 - height s, height s]]

/-- Inside each triangle the lift has positive coordinates. -/
theorem lift_pos (j : Fin 3) {s : ℝ} (hs : s ∈ Ioo (times j.castSucc) (times j.succ)) (i : Fin 3) :
    0 < lift j s i := by
  obtain ⟨h0, h1⟩ : times j.castSucc < s ∧ s < times j.succ := hs
  fin_cases j <;> simp [times] at h0 h1 <;> fin_cases i <;> simp [lift, height] <;> nlinarith

/-- The diagonal runs along the path. -/
theorem follows : path.Follows arc := by
  have hinj : InjOn (fun s => curve (projIcc 0 1 zero_le_one s)) (Icc 0 1) := fun s hs t ht h => by
    have h' := congrArg Prod.fst (squareHomeomorph.injective h)
    simp only [squarePath, projIcc_of_mem _ hs, projIcc_of_mem _ ht] at h'
    exact congrArg Subtype.val h'
  refine ⟨fun s => curve (projIcc 0 1 zero_le_one s), times, lift,
    ⟨(continuous_curve.comp continuous_projIcc).continuousOn, ?_, by simp [times],
      by simp [times, Fin.last], fun j => ?_, fun j s hs => ?_, fun j => ?_⟩, ?_,
    hinj.mono Ico_subset_Icc_self, hinj.mono Ioc_subset_Icc_self, ?_, ?_⟩
  · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i <;> simp [times] <;> norm_num
  · have hc := continuous_height
    refine Continuous.continuousOn (continuous_pi fun i => ?_)
    fin_cases j <;> fin_cases i <;> simp [lift] <;> fun_prop
  · have hpos := lift_pos j hs
    have hsum : lift j s 0 + lift j s 1 + lift j s 2 = 1 := by
      fin_cases j <;> simp [lift] <;> ring
    have hx : lift j s ∈ idealTriangle := mem_idealTriangle_iff.2
      ⟨fun i => (hpos i).le, hsum, fun i h => by
        have h0 := hpos 0
        have h1 := hpos 1
        have h2 := hpos 2
        fin_cases i <;> simp at h <;> linarith⟩
    have hIcc : s ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨hs0, hs1⟩ : times j.castSucc < s ∧ s < times j.succ := hs
      fin_cases j <;> simp [times] at hs0 hs1 <;> constructor <;> linarith
    refine ⟨hx, hpos, ?_⟩
    show toDisc (squareFace ((![0, 1, 2] : Fin 3 → Fin 3) j) (toSimplex ⟨lift j s, hx⟩)) =
      curve (projIcc 0 1 zero_le_one s)
    rw [projIcc_of_mem _ hIcc]
    refine congrArg toDisc (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) <;>
      fin_cases j <;> simp [squareFace, squarePath, cornerU, cornerV, lift] <;> ring
  · fin_cases j
    · simp [CrossingPath.OnSide, path, lift, times, height]
      norm_num
    · simp [CrossingPath.OnSide, path, lift, times, height]
      norm_num
  · have : (fun s => curve (projIcc 0 1 zero_le_one s)) '' Icc 0 1 = range curve := by
      ext y
      constructor
      · rintro ⟨s, -, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨t, rfl⟩
        exact ⟨t, t.2, congrArg curve (projIcc_val zero_le_one t)⟩
    rw [this]
    exact ⟨isSimpleArcCurve_curve, rfl⟩
  · simp only [projIcc_left]
    exact ends_mem.1
  · simp only [projIcc_right]
    exact ends_mem.2

/-- Two sides on one diagonal of the triangulation lie in the middle triangle and in an outer
one. -/
theorem sides_on_arc : ∀ (f g i j : Fin 3) (l : Fin 2), side f i = Sum.inl l → side g j = Sum.inl l →
    (f, i) ≠ (g, j) → (f, i, g, j, l) = (0, 1, 1, 2, 1) ∨ (f, i, g, j, l) = (1, 2, 0, 1, 1) ∨
      (f, i, g, j, l) = (1, 0, 2, 2, 0) ∨ (f, i, g, j, l) = (2, 2, 1, 0, 0) := by
  decide

/-- Two crossings without a return lead from an outer triangle to the other one. -/
theorem path_data (f : Fin 3 → Fin 3) (e n : Fin 2 → Fin 3) (l : Fin 2 → Fin 2)
    (he : ∀ j : Fin 2, side (f j.castSucc) (e j) = Sum.inl (l j))
    (hn : ∀ j : Fin 2, side (f j.succ) (n j) = Sum.inl (l j))
    (h1 : ∀ j : Fin 2, (f j.castSucc, e j) ≠ (f j.succ, n j)) (h2 : n 0 ≠ e 1) :
    (f = ![0, 1, 2] ∧ e = ![1, 0] ∧ n = ![2, 2] ∧ l = ![1, 0]) ∨
      f = ![2, 1, 0] ∧ e = ![2, 2] ∧ n = ![0, 1] ∧ l = ![0, 1] := by
  have h0 := sides_on_arc _ _ _ _ _ (he 0) (hn 0) (h1 0)
  have h0' := sides_on_arc _ _ _ _ _ (he 1) (hn 1) (h1 1)
  have key : ∀ {α : Type} (g : Fin 3 → α) a b c, g 0 = a → g 1 = b → g 2 = c → g = ![a, b, c] :=
    fun g a b c ha hb hc => funext fun i => by fin_cases i <;> assumption
  have key' : ∀ {α : Type} (g : Fin 2 → α) a b, g 0 = a → g 1 = b → g = ![a, b] :=
    fun g a b ha hb => funext fun i => by fin_cases i <;> assumption
  simp only [Prod.mk.injEq, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one,
    Fin.succ_one_eq_two] at h0 h0'
  rcases h0 with ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4, a5⟩ |
      ⟨a1, a2, a3, a4, a5⟩ <;>
    rcases h0' with ⟨b1, b2, b3, b4, b5⟩ | ⟨b1, b2, b3, b4, b5⟩ | ⟨b1, b2, b3, b4, b5⟩ |
      ⟨b1, b2, b3, b4, b5⟩ <;>
    first
    | exact absurd (a3.symm.trans b1) (by decide)
    | exact absurd (a4.trans b2.symm) h2
    | exact Or.inl ⟨key _ _ _ _ a1 a3 b3, key' _ _ _ a2 b2, key' _ _ _ a4 b4, key' _ _ _ a5 b5⟩
    | exact Or.inr ⟨key _ _ _ _ a1 a3 b3, key' _ _ _ a2 b2, key' _ _ _ a4 b4, key' _ _ _ a5 b5⟩

/-- The paths with two crossings are the one from left to right and its reverse. -/
theorem eq_or_eq : ∀ c : CrossingPath realisation.triangulation.side 2,
    c = path ∨ c = reversed := by
  rintro ⟨hT, f, e, n, l, he, hn, h1, h2⟩
  rcases path_data f e n l he hn h1 (h2 0 1 rfl) with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  exacts [Or.inl rfl, Or.inr rfl]

/-- Between two cuts a curve that passes through a path stays in the closed triangle. -/
theorem image_subset {d : ℕ} {c : CrossingPath realisation.triangulation.side d}
    {g : ℝ → ClosedBall 2} {t : Fin (d + 2) → ℝ} {h : Fin (d + 1) → ℝ → Fin 3 → ℝ}
    (hp : c.PassesThrough g t h) (j : Fin (d + 1)) :
    g '' Icc (t j.castSucc) (t j.succ) ⊆ range fun x => toDisc (squareFace (c.face j) x) := by
  obtain ⟨hg, ht, h0, h1, -, hface, -⟩ := hp
  have hcl : IsClosed (range fun x => toDisc (squareFace (c.face j) x)) :=
    (isCompact_range (Surface.MarkedSquare.continuous_toDisc.comp
      (continuous_squareFace (c.face j)))).isClosed
  have hlt : t j.castSucc < t j.succ := ht (Fin.castSucc_lt_succ)
  have hIcc : Icc (t j.castSucc) (t j.succ) ⊆ Icc 0 1 :=
    Icc_subset_Icc (h0 ▸ ht.monotone (Fin.zero_le _)) (h1 ▸ ht.monotone (Fin.le_last _))
  have hopen : g '' Ioo (t j.castSucc) (t j.succ) ⊆
      range fun x => toDisc (squareFace (c.face j) x) := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨hx, -, he⟩ := hface j s hs
    exact ⟨toSimplex ⟨h j s, hx⟩, he⟩
  rw [← closure_Ioo hlt.ne] at hIcc ⊢
  exact (hg.mono hIcc).image_closure.trans (closure_minimal hopen hcl)

/-- The lower left corner lies in the first triangle only, the lower right one in the last
only. -/
theorem face_of_end (f : Fin 3) (x : stdSimplex ℝ (Fin 3)) :
    (toDisc (squareFace f x) = curve 0 → f = 0) ∧ (toDisc (squareFace f x) = curve 1 → f = 2) := by
  obtain ⟨h0, h1, h2, hs⟩ := stdSimplex_coords x
  obtain ⟨e0, e1, e2⟩ := squareFace_coords x
  constructor <;> intro h <;>
    (have h' := squareHomeomorph.injective h
     have hu := congrArg (fun q : Sq => (q.1 : ℝ)) h'
     have hv := congrArg (fun q : Sq => (q.2 : ℝ)) h'
     fin_cases f <;> simp only [Fin.zero_eta, Fin.mk_one, show (⟨2, by norm_num⟩ : Fin 3) = 2 from rfl, e0.1, e0.2, e1.1, e1.2, e2.1, e2.2, squarePath, height] at hu hv <;>
       first | rfl | (exfalso; simp at hu hv; linarith))

/-- No representative of the diagonal has fewer than two crossings: its ends lie in the outer
triangles, which have no side in common. -/
theorem two_le {d : ℕ} {c : CrossingPath realisation.triangulation.side d} (hc : c.Follows arc) :
    2 ≤ d := by
  obtain ⟨g, t, h, hp, ⟨hC, he⟩, -, -, -, -⟩ := hc
  have hends : g '' Icc 0 1 ∩ ↑marked = range curve ∩ ↑marked := congrArg Arc.ends he
  by_contra hd
  have hmem : ∀ y ∈ range curve, y ∈ marked →
      ∃ j, y ∈ range fun x => toDisc (squareFace (c.face j) x) := fun y hy hm => by
    obtain ⟨⟨s, hs, rfl⟩, -⟩ : y ∈ g '' Icc 0 1 ∩ ↑marked := hends ▸ ⟨hy, hm⟩
    have h0 : t 0 ≤ s := hp.2.2.1.trans_le hs.1
    have h1 : s ≤ t (Fin.last (d + 1)) := hs.2.trans hp.2.2.2.1.ge
    obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
    · exact ⟨0, image_subset hp 0 ⟨s, ⟨h0, h1⟩, rfl⟩⟩
    · rcases le_total s (t 1) with h | h
      · exact ⟨0, image_subset hp 0 ⟨s, ⟨h0, h⟩, rfl⟩⟩
      · exact ⟨1, image_subset hp 1 ⟨s, ⟨h, h1⟩, rfl⟩⟩
  obtain ⟨j, x, hx⟩ := hmem _ ⟨0, rfl⟩ ends_mem.1
  obtain ⟨k, y, hy⟩ := hmem _ ⟨1, rfl⟩ ends_mem.2
  have hj : c.face j = (0 : Fin 3) := (face_of_end _ x).1 hx
  have hk : c.face k = (2 : Fin 3) := (face_of_end _ y).2 hy
  obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
  · obtain rfl : j = k := Fin.ext (by omega)
    exact absurd (show (0 : Fin 3) = 2 from hj.symm.trans hk) (by decide)
  · have hside : ∀ f g : Fin 3, (∃ i i' l, side f i = Sum.inl l ∧ side g i' = Sum.inl l ∧
        (f, i) ≠ (g, i')) → f = 1 ∨ g = 1 := by decide
    have hfin : ∀ (f : Fin 2 → Fin 3) (j k : Fin 2), f j = 0 → f k = 2 → ¬ (f 0 = 1 ∨ f 1 = 1) := by
      decide
    exact hfin c.face j k hj hk (hside _ _ ⟨_, _, _, c.side_exit 0, c.side_entry 0,
      c.exit_ne_entry 0⟩)

/-- The path through the three triangles is a crossing sequence of the diagonal. -/
theorem isCrossingSequence : path.IsCrossingSequence arc :=
  ⟨follows, fun _ _ h => two_le h⟩

/-- Every crossing sequence of the diagonal has two crossings. -/
theorem length_eq {d : ℕ} {c : CrossingPath realisation.triangulation.side d}
    (hc : c.IsCrossingSequence arc) : d = 2 :=
  le_antisymm (hc.2 2 path follows) (two_le hc.1)

/-- The product of the weights of the crossed diagonals, and the weighted sum over the three
perfect matchings of the snake graph, for any crossing sequence: the minimal matching has the
weight of the diagonal `1`, the next one has the tile of the diagonal `0` in its height, and the
last one both tiles. -/
theorem sum_perfectMatchings {d : ℕ} {c : CrossingPath realisation.triangulation.side d}
    (hc : c.IsCrossingSequence arc) {A : Type*} [CommSemiring A] (w v : Fin 2 → A)
    {Pmin : Finset c.SnakeEdge} (hmin : c.IsMinimalMatching Pmin)
    (J : Finset c.SnakeEdge → Finset (Fin d))
    (hJ : ∀ Q, c.IsPerfectMatching Q → c.IsHeightSet Pmin Q (J Q)) :
    ∏ j, w (c.label j) = w 0 * w 1 ∧
      ∑ Q ∈ c.perfectMatchings, (∏ j ∈ J Q, v (c.label j)) * c.matchingWeight w Q =
        w 1 + v 0 + v 0 * v 1 * w 0 := by
  obtain rfl := length_eq hc
  have hside : realisation.triangulation.side = side := rfl
  rcases eq_or_eq c with rfl | rfl
  · refine ⟨by simp [path, mul_comm], ?_⟩
    rw [path.sum_perfectMatchings_eq_stripSum w v (by norm_num)
        (glue := fun d : Fin 3 × Fin 3 => ((![1, 2, 0] : Fin 3 → Fin 3) d.1, 2))
        (fun j => by fin_cases j <;> rfl) hmin J hJ,
      show path.turnBits = [false] by decide]
    simp only [stripSum, stripStart, stripNext, CrossingPath.exitDart, path, cond_false]
    simp [hside, side, Sum.elim]
    ring
  · refine ⟨by simp [reversed], ?_⟩
    rw [reversed.sum_perfectMatchings_eq_stripSum w v (by norm_num)
        (glue := fun d : Fin 3 × Fin 3 =>
          ((![2, 0, 1] : Fin 3 → Fin 3) d.1, (![2, 1, 0] : Fin 3 → Fin 3) d.1))
        (fun j => by fin_cases j <;> rfl) hmin J hJ,
      show reversed.turnBits = [true] by decide]
    simp only [stripSum, stripStart, stripNext, CrossingPath.exitDart, reversed, cond_true]
    simp [hside, side, Sum.elim]
    ring

end FurtherTheory.PentagonArc

end
