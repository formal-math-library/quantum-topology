/-
The closed disc with five marked points on its boundary circle, cut into three triangles.
-/
import Canon.MarkedSurface.TaggedArc.Realisation
import Canon.MarkedSurface.TaggedArc.Witnesses.DiscArcs
import Canon.MarkedSurface.TaggedArc.Witnesses.DiscFaces
import Canon.MarkedSurface.TaggedArc.Witnesses.Square
import Canon.MarkedSurface.TaggedArc.Witnesses.PentagonGeometry
import Canon.Topology.Surface.MarkedSurface.Bordered

/-!
# The pentagon

The unit square with its four corners and the middle `m = (1/2, 0)` of its bottom side is a
pentagon.  It is cut by the segments from `m` to `(1, 1)` and to `(0, 1)` into three triangles,
and carried to the closed disc by the homeomorphism of `Surface.MarkedSquare`.
-/

open Set Metric Manifold Module Surface
open scoped Manifold Topology ContDiff

noncomputable section

namespace MarkedSurface.PentagonModel

open Surface.MarkedSquare (toDisc squareHomeomorph)
open Surface.IdealTriangulation (squareCorners)

/-- The sides of the three triangles: the arcs `0`, `1` from `m` to `(1, 1)` and to `(0, 1)` and
the five sides of the pentagon. -/
def side : Fin 3 → Fin 3 → Fin 2 ⊕ Fin 5 :=
  ![![Sum.inr 0, Sum.inl 1, Sum.inr 1], ![Sum.inl 0, Sum.inr 2, Sum.inl 1],
    ![Sum.inr 3, Sum.inr 4, Sum.inl 0]]

/-- The first coordinates of the vertices of the triangles. -/
def cornerU : Fin 3 → Fin 3 → ℝ := ![![0, 1 / 2, 0], ![1 / 2, 1, 0], ![1 / 2, 1, 1]]

/-- The second coordinates of the vertices of the triangles. -/
def cornerV : Fin 3 → Fin 3 → ℝ := ![![0, 0, 1], ![0, 1, 1], ![0, 0, 1]]

/-- The affine map of the triangle `f` into the square. -/
def squareFace (f : Fin 3) (x : stdSimplex ℝ (Fin 3)) : Sq :=
  (⟨cornerU f 0 * x 0 + cornerU f 1 * x 1 + cornerU f 2 * x 2, by
      obtain ⟨h0, h1, h2, h⟩ := stdSimplex_coords x
      fin_cases f <;> constructor <;> simp [cornerU] <;> linarith⟩,
    ⟨cornerV f 0 * x 0 + cornerV f 1 * x 1 + cornerV f 2 * x 2, by
      obtain ⟨h0, h1, h2, h⟩ := stdSimplex_coords x
      fin_cases f <;> constructor <;> simp [cornerV] <;> linarith⟩)

/-- The coordinates of the points of the three triangles. -/
theorem squareFace_coords (x : stdSimplex ℝ (Fin 3)) :
    (((squareFace 0 x).1 : ℝ) = x 1 / 2 ∧ ((squareFace 0 x).2 : ℝ) = x 2) ∧
    (((squareFace 1 x).1 : ℝ) = x 0 / 2 + x 1 ∧ ((squareFace 1 x).2 : ℝ) = x 1 + x 2) ∧
      ((squareFace 2 x).1 : ℝ) = x 0 / 2 + x 1 + x 2 ∧ ((squareFace 2 x).2 : ℝ) = x 2 := by
  simp [squareFace, cornerU, cornerV]
  ring_nf
  simp

/-- The maps of the triangles into the square are continuous. -/
theorem continuous_squareFace (f : Fin 3) : Continuous (squareFace f) := by
  have h : ∀ i : Fin 3, Continuous fun x : stdSimplex ℝ (Fin 3) => (x : Fin 3 → ℝ) i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _) <;>
    exact ((continuous_const.mul (h 0)).add (continuous_const.mul (h 1))).add
      (continuous_const.mul (h 2))

/-- The three triangles cover the square. -/
theorem squareFace_cover (q : Sq) : ∃ f x, squareFace f x = q := by
  obtain ⟨⟨u, hu0, hu1⟩, ⟨v, hv0, hv1⟩⟩ := q
  have key : ∀ (f : Fin 3) (a b c : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 →
      cornerU f 0 * a + cornerU f 1 * b + cornerU f 2 * c = u →
      cornerV f 0 * a + cornerV f 1 * b + cornerV f 2 * c = v →
      ∃ f x, squareFace f x = ((⟨u, hu0, hu1⟩, ⟨v, hv0, hv1⟩) : Sq) := by
    intro f a b c ha hb hc hs hU hV
    refine ⟨f, ⟨![a, b, c], fun i => ?_, by simp [Fin.sum_univ_three, hs]⟩,
      Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · fin_cases i <;> simpa
    · exact hU
    · exact hV
  rcases le_total v (1 - 2 * u) with h | h
  · exact key 0 (1 - 2 * u - v) (2 * u) v (by linarith) (by linarith) hv0 (by ring)
      (by simp [cornerU]) (by simp [cornerV])
  rcases le_total v (2 * u - 1) with h' | h'
  · exact key 2 (2 * (1 - u)) (2 * u - 1 - v) v (by linarith) (by linarith) hv0 (by ring)
      (by simp [cornerU]; ring) (by simp [cornerV])
  · exact key 1 (1 - v) ((2 * u - 1 + v) / 2) ((v - 2 * u + 1) / 2) (by linarith) (by linarith)
      (by linarith) (by ring) (by simp [cornerU]; ring) (by simp [cornerV]; ring)

/-- A point of a triangle goes to a vertex of the pentagon exactly when it is a vertex. -/
theorem squareFace_mem_vertices (f : Fin 3) (x : stdSimplex ℝ (Fin 3)) :
    squareFace f x ∈ vertices ↔ ∃ i, (x : Fin 3 → ℝ) i = 1 := by
  obtain ⟨h0, h1, h2, hs⟩ := stdSimplex_coords x
  obtain ⟨e0, e1, e2⟩ := squareFace_coords x
  have hv : (∃ i, (x : Fin 3 → ℝ) i = 1) ↔ x 0 = 1 ∨ x 1 = 1 ∨ x 2 = 1 := by
    simp [Fin.exists_fin_succ]
  rw [mem_vertices_iff, hv]
  fin_cases f
  · simp only [Fin.zero_eta, e0.1, e0.2]
    grind
  · simp only [Fin.mk_one, e1.1, e1.2]
    grind
  · simp only [show (⟨2, by norm_num⟩ : Fin 3) = 2 from rfl, e2.1, e2.2]
    grind

/-- Two points of the triangles have the same image exactly when they are equal or glued along
one of the two arcs. -/
theorem squareFace_eq_iff (p q : (_ : Fin 3) × idealTriangle) :
    squareFace p.1 (toSimplex p.2) =
        squareFace q.1 (toSimplex q.2) ↔
      p = q ∨ SideGlued side p q := by
  obtain ⟨f, x⟩ := p
  obtain ⟨g, y⟩ := q
  obtain ⟨a0, a1, a2, as, b0, b1, b2⟩ := idealTriangle_facts x
  obtain ⟨c0, c1, c2, cs, d0, d1, d2⟩ := idealTriangle_facts y
  rw [Prod.ext_iff, Subtype.ext_iff, Subtype.ext_iff]
  obtain ⟨e0, e1, e2⟩ := squareFace_coords (toSimplex x)
  obtain ⟨g0, g1, g2⟩ := squareFace_coords (toSimplex y)
  simp only [toSimplex_apply] at e0 e1 e2 g0 g1 g2
  constructor
  · intro h
    fin_cases f <;> fin_cases g <;>
      simp only [Fin.zero_eta, Fin.mk_one, show (⟨2, by norm_num⟩ : Fin 3) = 2 from rfl,
        e0.1, e0.2, e1.1, e1.2, e2.1, e2.2, g0.1, g0.2, g1.1, g1.2, g2.1, g2.2] at h ⊢ <;>
      first
      | exact Or.inl (congrArg (Sigma.mk _) (idealTriangle_ext (by linarith) (by linarith)
          (by linarith)))
      | (exfalso; linarith)
      | (right; exact ⟨1, 2, by simp, rfl, by grind, by grind, by grind, by grind⟩)
      | (right; exact ⟨2, 1, by simp, rfl, by grind, by grind, by grind, by grind⟩)
      | (right; exact ⟨0, 2, by simp, rfl, by grind, by grind, by grind, by grind⟩)
      | (right; exact ⟨2, 0, by simp, rfl, by grind, by grind, by grind, by grind⟩)
  · rintro (h | ⟨k, l, hne, hs, hp, hq, h1, h2⟩)
    · cases h
      exact ⟨rfl, rfl⟩
    · fin_cases f <;> fin_cases g <;> fin_cases k <;> fin_cases l <;>
        first
        | (exfalso; simp [side] at hs hne; done)
        | (simp at hp hq h1 h2
           simp only [Fin.zero_eta, Fin.mk_one, show (⟨2, by norm_num⟩ : Fin 3) = 2 from rfl,
             e0.1, e0.2, e1.1, e1.2, e2.1, e2.2, g0.1, g0.2, g1.1, g1.2, g2.1, g2.2]
           constructor <;> linarith)

/-- The pentagon cut into three ideal triangles, in the closed disc. -/
def triangulation :
    Surface.IdealTriangulation {y : ClosedBall 2 // y ∉ marked} (Fin 3) (Fin 2 ⊕ Fin 5) :=
  IdealTriangulation.ofClosed (marked : Set (ClosedBall 2)) side (by decide)
    (by unfold SideLeTwo; decide) (fun f x => toDisc (squareFace f x))
    (fun f => Surface.MarkedSquare.continuous_toDisc.comp (continuous_squareFace f))
    (fun y _ => by
      obtain ⟨f, x, h⟩ := squareFace_cover (squareHomeomorph.symm y)
      exact ⟨f, x, by rw [h]; exact squareHomeomorph.apply_symm_apply y⟩)
    (fun f x => (toDisc_mem_marked_iff _).trans (squareFace_mem_vertices f x))
    (fun p q => squareHomeomorph.injective.eq_iff.trans (squareFace_eq_iff p q))

/-- The face maps of the cut pentagon. -/
theorem triangulation_faceMap (f : Fin 3) (x : idealTriangle) :
    (triangulation.faceMap f x).1 = toDisc (squareFace f (toSimplex x)) :=
  rfl

/-- The boundary edges of the cut pentagon are its five sides. -/
theorem triangulation_isBoundaryEdge_iff (e : Fin 2 ⊕ Fin 5) :
    triangulation.IsBoundaryEdge e ↔ e.isRight := by
  have key : ∀ e : Fin 2 ⊕ Fin 5, (∃! p : Fin 3 × Fin 3, side p.1 p.2 = e) ↔ e.isRight = true := by
    unfold ExistsUnique
    decide
  exact key e

/-- The three triangles of the cut pentagon are positively oriented. -/
theorem positive (f : Fin 3) : IsPositiveFaceMap (ClosedBall.orientation 2)
    fun x => (triangulation.faceMap f x).1 := by
  refine DiscModel.isPositiveFaceMap_of_planeMap
    (cA := (cornerU f 0 - cornerV f 0, cornerU f 1 - cornerV f 1 - (cornerU f 0 - cornerV f 0),
      cornerU f 2 - cornerV f 2 - (cornerU f 0 - cornerV f 0)))
    (cB := (cornerU f 0 + cornerV f 0 - 1, cornerU f 1 + cornerV f 1 - cornerU f 0 - cornerV f 0,
      cornerU f 2 + cornerV f 2 - cornerU f 0 - cornerV f 0)) ?_ (fun p hp => ?_)
    fun p hp hpos => ?_
  · fin_cases f <;> simp [cornerU, cornerV] <;> norm_num
  · have h0 := hp 0
    have h1 := hp 1
    have h2 := hp 2
    simp [planeToTriangle] at h0 h1 h2
    constructor <;> rw [sq_lt_one_iff_abs_lt_one, abs_lt] <;> constructor <;>
      fin_cases f <;> simp [DiscSquare.aff, cornerU, cornerV] <;> linarith
  · rw [triangulation_faceMap]
    refine PiLp.ext fun i => ?_
    have hu : DiscSquare.aff (cornerU f 0 - cornerV f 0,
        cornerU f 1 - cornerV f 1 - (cornerU f 0 - cornerV f 0),
        cornerU f 2 - cornerV f 2 - (cornerU f 0 - cornerV f 0)) p = Surface.MarkedSquare.sqA
        (squareFace f (toSimplex ⟨planeToTriangle p, hp⟩)) := by
      simp only [DiscSquare.aff, Surface.MarkedSquare.sqA, squareFace, toSimplex_apply,
        planeToTriangle, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    have hv : DiscSquare.aff (cornerU f 0 + cornerV f 0 - 1,
        cornerU f 1 + cornerV f 1 - cornerU f 0 - cornerV f 0,
        cornerU f 2 + cornerV f 2 - cornerU f 0 - cornerV f 0) p = Surface.MarkedSquare.sqB
        (squareFace f (toSimplex ⟨planeToTriangle p, hp⟩)) := by
      simp only [DiscSquare.aff, Surface.MarkedSquare.sqB, squareFace, toSimplex_apply,
        planeToTriangle, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    simp only [DiscSquare.planeMap]
    fin_cases i
    · simp [Surface.MarkedSquare.toDisc_val_zero, hu, hv]
    · simp [Surface.MarkedSquare.toDisc_val_one, hu, hv]

/-- A point of the square goes to the boundary circle when it is on a side. -/
theorem toDisc_mem_boundary_iff (q : Sq) : toDisc q ∈ (𝓡∂ 2).boundary (ClosedBall 2) ↔
    (((q.1 : ℝ) = 0 ∨ (q.1 : ℝ) = 1) ∨ ((q.2 : ℝ) = 0 ∨ (q.2 : ℝ) = 1)) := by
  obtain ⟨⟨u, hu0, hu1⟩, ⟨v, hv0, hv1⟩⟩ := q
  rw [ClosedBall.boundary_eq, mem_ofPred_eq, Surface.MarkedSquare.norm_toDisc_eq_one_iff,
    sq_eq_one_iff, sq_eq_one_iff]
  simp only [Surface.MarkedSquare.sqA, Surface.MarkedSquare.sqB]
  grind

/-- The arc `i` represents an arc exactly if it cuts out no unpunctured monogon or
digon. -/
theorem isSimpleArcCurve_chord_iff (i : Fin 2) : IsSimpleArcCurve (𝓡∂ 2) marked (chord i) ↔
    ¬ CutsOutUnpuncturedPolygon (𝓡∂ 2) marked (chord i) := by
  refine and_iff_right ⟨_, Surface.MarkedSquare.continuous_toDisc.comp (continuous_segmentPath i),
    rfl, ?_, ?_,
    fun s t h => Or.inl (congrArg Prod.snd (squareHomeomorph.injective h)), fun t h0 h1 => ?_⟩
  · rw [Function.comp_apply, toDisc_mem_marked_iff, mem_vertices_iff]
    simp [segmentPath]
  · rw [Function.comp_apply, toDisc_mem_marked_iff, mem_vertices_iff]
    rcases slope_cases i with h | h <;> simp [segmentPath, h] <;> norm_num
  · have h0' : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h => h0 (Subtype.ext h.symm)
    have h1' : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => h1 (Subtype.ext h)
    rw [Function.comp_apply, toDisc_mem_marked_iff, mem_vertices_iff, toDisc_mem_boundary_iff]
    simp only [segmentPath]
    rcases slope_cases i with h | h <;> rw [h] <;> constructor <;> grind

/-- The part of the open square on one side of the line of the arc `i`. -/
def halfSquare (i : Fin 2) (ε : ℝ) : Set Sq :=
  {q | (0 < (q.1 : ℝ) ∧ (q.1 : ℝ) < 1) ∧ (0 < (q.2 : ℝ) ∧ (q.2 : ℝ) < 1) ∧
    0 < ε * ((q.1 : ℝ) - 1 / 2 - slope i * (q.2 : ℝ) / 2)}

/-- The part of the open square on one side of an arc is connected. -/
theorem isPreconnected_halfSquare (i : Fin 2) (ε : ℝ) : IsPreconnected (halfSquare i ε) := by
  have hind : Topology.IsInducing fun q : Sq => ((q.1 : ℝ), (q.2 : ℝ)) :=
    Topology.IsInducing.subtypeVal.prodMap Topology.IsInducing.subtypeVal
  refine hind.isPreconnected_image.1 (Convex.isPreconnected ?_)
  have himg : (fun q : Sq => ((q.1 : ℝ), (q.2 : ℝ))) '' halfSquare i ε =
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ∩ {z | 0 < ε * (z.1 - 1 / 2 - slope i * z.2 / 2)} := by
    ext z
    constructor
    · rintro ⟨q, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨(⟨z.1, h1.1.le, h1.2.le⟩, ⟨z.2, h2.1.le, h2.2.le⟩), ⟨h1, h2, h3⟩, rfl⟩
  rw [himg]
  refine ((convex_Ioo _ _).prod (convex_Ioo _ _)).inter ?_
  intro x hx y hy a b ha hb hab
  have e : ε * ((a • x + b • y).1 - 1 / 2 - slope i * (a • x + b • y).2 / 2) =
      a * (ε * (x.1 - 1 / 2 - slope i * x.2 / 2)) +
        b * (ε * (y.1 - 1 / 2 - slope i * y.2 / 2)) := by
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    linear_combination (ε / 2) * hab
  simp only [mem_ofPred_eq] at hx hy ⊢
  rw [e]
  rcases ha.eq_or_lt with rfl | ha'
  · rw [show b = 1 by linarith, zero_mul, zero_add, one_mul]; exact hy
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)

/-- The arc `i` cuts out no unpunctured monogon or digon. -/
theorem not_cutsOut_chord (i : Fin 2) : ¬ CutsOutUnpuncturedPolygon (𝓡∂ 2) marked (chord i) := by
  have hsig : ∀ b : Bool, |cond b (1 : ℝ) (-1)| = 1 := fun b => by cases b <;> simp
  refine DiscModel.not_cutsOut_of_cover marked
    (fun b : Bool => (fun q => (toDisc q).val) '' halfSquare i (cond b 1 (-1))) ?_
    (fun b => ?_) (fun b => ?_) ?_ fun b => ?_
  · refine eq_empty_iff_forall_notMem.2 fun v hv => ?_
    obtain ⟨_, ⟨t, rfl⟩, hv'⟩ := interior_subset hv
    have hcont : Continuous fun q : Sq => (toDisc q).val :=
      ClosedBall.continuous_val.comp Surface.MarkedSquare.continuous_toDisc
    have hline : ∀ q : Sq, (toDisc q).val ∈ interior (ClosedBall.val '' chord i) →
        (q.1 : ℝ) = 1 / 2 + slope i * (q.2 : ℝ) / 2 := by
      intro q hq
      obtain ⟨_, ⟨s, rfl⟩, hs⟩ := interior_subset hq
      rw [← squareHomeomorph.injective (ClosedBall.ext hs)]
      rfl
    have hu := (isOpen_interior.preimage hcont).mem_nhds
      (show segmentPath i t ∈ _ from show (toDisc (segmentPath i t)).val ∈ _ from hv' ▸ hv)
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hu
    rw [nhds_subtype_eq_comap] at hU
    obtain ⟨U', hU', hU'sub⟩ := hU
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU'
    obtain ⟨h0, h1⟩ := (segmentPath i t).1.2
    have hd := lt_min (half_pos hr) (show (0 : ℝ) < 1 / 4 by norm_num)
    have hd' := min_le_left (r / 2) (1 / 4 : ℝ)
    have hd'' := min_le_right (r / 2) (1 / 4 : ℝ)
    obtain ⟨w, hw, hwr⟩ : ∃ w : unitInterval, (w : ℝ) ≠ (segmentPath i t).1 ∧
        |(w : ℝ) - (segmentPath i t).1| < r := by
      rcases le_or_gt ((segmentPath i t).1 : ℝ) (1 / 2) with h | h
      · refine ⟨⟨(segmentPath i t).1 + min (r / 2) (1 / 4), ?_, ?_⟩, ?_, ?_⟩
        · linarith
        · linarith
        · exact fun he => hd.ne' (add_eq_left.1 he)
        · rw [add_sub_cancel_left, abs_of_pos hd]
          linarith
      · refine ⟨⟨(segmentPath i t).1 - min (r / 2) (1 / 4), ?_, ?_⟩, ?_, ?_⟩
        · linarith
        · linarith
        · exact fun he => hd.ne' (sub_eq_self.1 he)
        · rw [sub_sub_cancel_left, abs_neg, abs_of_pos hd]
          linarith
    refine hw ((hline (w, (segmentPath i t).2) ?_).trans rfl)
    exact hUV ⟨hU'sub (hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hwr)), mem_of_mem_nhds hV⟩
  · rintro _ ⟨q, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      refine lt_of_le_of_ne (ClosedBall.norm_val_le _) fun h => ?_
      have := (toDisc_mem_boundary_iff q).1 (by rw [ClosedBall.boundary_eq]; exact h)
      grind
    · rintro ⟨_, ⟨t, rfl⟩, h⟩
      rw [← squareHomeomorph.injective (ClosedBall.ext h)] at h3
      simp [segmentPath] at h3
  · exact (isPreconnected_halfSquare i _).image _
      (ClosedBall.continuous_val.comp Surface.MarkedSquare.continuous_toDisc).continuousOn
  · rintro v ⟨hv1, hv2⟩
    obtain ⟨q, hq⟩ := squareHomeomorph.surjective
      (ClosedBall.mk v (mem_ball_zero_iff.1 hv1).le)
    have hqv : (toDisc q).val = v := congrArg ClosedBall.val hq
    have hb : toDisc q ∉ (𝓡∂ 2).boundary (ClosedBall 2) := by
      rw [ClosedBall.boundary_eq, mem_ofPred_eq, hqv]
      exact (mem_ball_zero_iff.1 hv1).ne
    rw [toDisc_mem_boundary_iff] at hb
    obtain ⟨hu0, hu1⟩ := q.1.2
    obtain ⟨hw0, hw1⟩ := q.2.2
    rcases lt_trichotomy ((q.1 : ℝ) - 1 / 2 - slope i * (q.2 : ℝ) / 2) 0 with h | h | h
    · exact mem_iUnion.2 ⟨false, q, ⟨by grind, by grind, by simp; linarith⟩, hqv⟩
    · exact absurd ⟨toDisc q, ⟨q.2, congrArg toDisc
        (Prod.ext (Subtype.ext (show 1 / 2 + slope i * (q.2 : ℝ) / 2 = q.1 by linarith)) rfl)⟩,
        hqv⟩ hv2
    · exact mem_iUnion.2 ⟨true, q, ⟨by grind, by grind, by simp; linarith⟩, hqv⟩
  · have hcorner : ∃ q : Sq, q ∈ squareCorners ∧
        0 < cond b (1 : ℝ) (-1) * ((q.1 : ℝ) - 1 / 2 - slope i * (q.2 : ℝ) / 2) := by
      cases b <;> rcases slope_cases i with h | h
      · exact ⟨(0, 1), ⟨Or.inl rfl, Or.inr rfl⟩, by simp [h]⟩
      · exact ⟨(0, 0), ⟨Or.inl rfl, Or.inl rfl⟩, by simp [h]⟩
      · exact ⟨(1, 0), ⟨Or.inr rfl, Or.inl rfl⟩, by simp [h]; norm_num⟩
      · exact ⟨(1, 1), ⟨Or.inr rfl, Or.inr rfl⟩, by simp [h]; norm_num⟩
    obtain ⟨q, hqc, hq⟩ := hcorner
    refine ⟨toDisc q, (toDisc_mem_marked_iff q).2 (Or.inl hqc), ?_, ?_⟩
    · rintro ⟨t, ht⟩
      rw [← squareHomeomorph.injective ht] at hq
      simp [segmentPath] at hq
    · refine image_closure_subset_closure_image
        (ClosedBall.continuous_val.comp Surface.MarkedSquare.continuous_toDisc) ⟨q, ?_, rfl⟩
      obtain ⟨hu0, hu1⟩ := q.1.2
      obtain ⟨hw0, hw1⟩ := q.2.2
      let f : ℝ → Sq := fun t =>
        (projIcc 0 1 zero_le_one ((q.1 : ℝ) + t * (1 / 2 - q.1)),
          projIcc 0 1 zero_le_one ((q.2 : ℝ) + t * (1 / 2 - q.2)))
      have hf : Continuous f := (continuous_projIcc.comp (by fun_prop)).prodMk
        (continuous_projIcc.comp (by fun_prop))
      have hf0 : f 0 = q := by simp [f]
      refine mem_closure_of_tendsto (f := f) (b := 𝓝[>] (0 : ℝ))
        ((hf.tendsto' 0 q hf0).mono_left nhdsWithin_le_nhds) ?_
      have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < cond b (1 : ℝ) (-1) *
          (((f t).1 : ℝ) - 1 / 2 - slope i * ((f t).2 : ℝ) / 2) := by
        refine ContinuousAt.eventually_lt continuousAt_const ?_ ?_ |>.filter_mono nhdsWithin_le_nhds
        · fun_prop
        · rwa [hf0]
      filter_upwards [hev, Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht ht01
      have key : ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
          0 < ((projIcc 0 1 zero_le_one (a + t * (1 / 2 - a))) : ℝ) ∧
            ((projIcc 0 1 zero_le_one (a + t * (1 / 2 - a))) : ℝ) < 1 := by
        intro a ha0 ha1
        have h1 : 0 < a + t * (1 / 2 - a) := by nlinarith [ht01.1, ht01.2]
        have h2 : a + t * (1 / 2 - a) < 1 := by nlinarith [ht01.1, ht01.2]
        rw [projIcc_of_mem zero_le_one ⟨h1.le, h2.le⟩]
        exact ⟨h1, h2⟩
      exact ⟨key _ hu0 hu1, key _ hw0 hw1, ht⟩

/-- The arc `i` represents an arc. -/
theorem isSimpleArcCurve_chord (i : Fin 2) : IsSimpleArcCurve (𝓡∂ 2) marked (chord i) :=
  (isSimpleArcCurve_chord_iff i).2 (not_cutsOut_chord i)

/-- The two arcs of the cut pentagon, labelled. -/
def arcs (i : Fin 2) : Arc (𝓡∂ 2) marked :=
  Arc.mk (chord i) (isSimpleArcCurve_chord i)

/-- The edge of the arc `i`, in the disc. -/
theorem image_edgeSet (i : Fin 2) :
    Subtype.val '' triangulation.edgeSet (Sum.inl i) =
      (fun t => toDisc (segmentPath i t)) '' {t | t ≠ 0 ∧ t ≠ 1} := by
  have key : ∀ (f k : Fin 3), side f k = Sum.inl i →
      ∀ x : idealTriangle, (x : Fin 3 → ℝ) (k + 2) = 0 →
        squareFace f (toSimplex x) ∈ range (segmentPath i) := by
    intro f k hk x hx
    obtain ⟨e0, e1, e2⟩ := squareFace_coords (toSimplex x)
    obtain ⟨a0, a1, a2, as, -⟩ := idealTriangle_facts x
    simp only [toSimplex_apply] at e0 e1 e2
    rw [mem_range_segmentPath]
    fin_cases f <;> fin_cases k <;> simp [side] at hk <;> subst hk <;> simp at hx <;>
      simp only [Fin.zero_eta, Fin.mk_one, show (⟨2, by norm_num⟩ : Fin 3) = 2 from rfl,
        e0.1, e0.2, e1.1, e1.2, e2.1, e2.2, slope, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      linarith
  ext y
  constructor
  · rintro ⟨_, ⟨f, k, x, hk, hx, rfl⟩, rfl⟩
    obtain ⟨t, ht⟩ := key f k hk x hx
    refine ⟨t, ?_, by rw [triangulation_faceMap, ← ht]⟩
    have hnv : squareFace f (toSimplex x) ∉ vertices := fun h => by
      obtain ⟨j, hj⟩ := (squareFace_mem_vertices f _).1 h
      exact x.2.2 j hj
    rw [← ht, mem_vertices_iff] at hnv
    constructor
    · rintro rfl; simp [segmentPath] at hnv
    · rintro rfl
      rcases slope_cases i with h | h <;> simp [segmentPath, h] at hnv <;> norm_num at hnv
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    have h0' : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h => h0 (Subtype.ext h.symm)
    have h1' : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => h1 (Subtype.ext h)
    let x : idealTriangle := ⟨![1 - (t : ℝ), 0, t], mem_idealTriangle_iff.2
      ⟨fun j => by fin_cases j <;> simp <;> linarith, by simp, fun j => by
        fin_cases j <;> simp <;> first | linarith | exact h0 | exact h1⟩⟩
    fin_cases i
    · refine ⟨_, ⟨2, 2, x, rfl, rfl, rfl⟩, ?_⟩
      rw [triangulation_faceMap]
      congr 1
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;>
        simp [x, squareFace, segmentPath, cornerU, cornerV, slope]
      ring
    · refine ⟨_, ⟨1, 2, x, rfl, rfl, rfl⟩, ?_⟩
      rw [triangulation_faceMap]
      congr 1
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;>
        simp [x, squareFace, segmentPath, cornerU, cornerV, slope]
      ring

/-- The closure of the edge of the arc `i` is the arc with its two ends. -/
theorem closure_edgeSet (i : Fin 2) :
    closure (Subtype.val '' triangulation.edgeSet (Sum.inl i)) = chord i := by
  have hc : Continuous fun t => toDisc (segmentPath i t) :=
    Surface.MarkedSquare.continuous_toDisc.comp (continuous_segmentPath i)
  rw [image_edgeSet]
  refine subset_antisymm
    (closure_minimal (image_subset_range _ _) (isCompact_range hc).isClosed) ?_
  rintro _ ⟨t, rfl⟩
  refine image_closure_subset_closure_image hc ⟨t, ?_, rfl⟩
  have hpre : {s : unitInterval | s ≠ 0 ∧ s ≠ 1} = Subtype.val ⁻¹' Ioo (0 : ℝ) 1 := by
    ext s
    exact ⟨fun h => ⟨lt_of_le_of_ne s.2.1 fun e => h.1 (Subtype.ext e.symm),
      lt_of_le_of_ne s.2.2 fun e => h.2 (Subtype.ext e)⟩,
      fun h => ⟨fun e => by simp [e] at h, fun e => by simp [e] at h⟩⟩
  rw [hpre, Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
    Subtype.image_preimage_coe, Set.inter_eq_right.2 Ioo_subset_Icc_self,
    closure_Ioo zero_ne_one]
  exact t.2

/-- The pentagon cut by its two arcs, as a realisation. -/
def realisation : Realisation (ClosedBall.orientation 2) arcs where
  faceCount := 3
  segmentCount := 5
  triangulation := triangulation
  isBoundaryEdge_iff := triangulation_isBoundaryEdge_iff
  isRepresentative i := by
    rw [closure_edgeSet]
    exact ⟨isSimpleArcCurve_chord i, rfl⟩
  positive := positive

/-- The pentagon is a bordered surface with marked points. -/
theorem isBordered [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    [ConnectedSpace (ClosedBall 2)] :
    IsBordered (ClosedBall.orientation 2) marked := by
  classical
  have hbd : (marked : Set (ClosedBall 2)) ∩ (𝓡∂ 2).boundary (ClosedBall 2) = marked := by
    refine inter_eq_left.2 fun y hy => ?_
    simp only [marked, Finset.coe_insert, mem_insert_iff, SquareModel.coe_marked] at hy
    rcases hy with rfl | hy
    · rw [toDisc_mem_boundary_iff]; simp [middle]
    · exact Surface.MarkedSquare.marks_subset_boundary hy
  have h2 : 4 ≤ marked.card := by
    refine le_trans ?_ (Finset.card_le_card (Finset.subset_insert _ _))
    exact SquareModel.card_marked.ge
  refine ⟨⟨toDisc middle, Finset.mem_insert_self _ _⟩, fun x hx => ?_, fun _ => ?_,
    fun _ h => ?_, fun _ h => ?_, fun _ h => ?_⟩
  · refine ⟨toDisc middle, Finset.mem_insert_self _ _, ?_⟩
    have hpre : IsPreconnected ((𝓡∂ 2).boundary (ClosedBall 2)) := by
      refine ClosedBall.isEmbedding_val.isInducing.isPreconnected_image.1 ?_
      have : ClosedBall.val '' (𝓡∂ 2).boundary (ClosedBall 2) =
          sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        ext v
        rw [ClosedBall.boundary_eq, mem_sphere_zero_iff_norm]
        exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun h => ⟨ClosedBall.mk v h.le, h, rfl⟩⟩
      rw [this]
      exact isPreconnected_sphere (by rw [← finrank_eq_rank]; simp) 0 1
    exact hpre.subset_connectedComponentIn hx subset_rfl
      (by rw [toDisc_mem_boundary_iff]; simp [middle])
  · simp only [mem_insert_iff, mem_singleton_iff]
    omega
  all_goals rw [hbd, ncard_coe_finset] at h; omega

end MarkedSurface.PentagonModel
