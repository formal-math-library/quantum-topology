import Canon.Lemmas.Skein.Stated.SquareEdgeChart
import Canon.Lemmas.Skein.Stated.SquareOrientedChart
import Canon.Lemmas.Skein.Stated.SumOrientedCharts

/-!
# Two discs with one edge each fuse to a disc with one edge

The two discs are squares whose edge is the bottom side, run from left to right. The triangle in
the middle of a third square, with its base on the bottom side and its apex at the middle of the
top side, leaves two regions, and each region is a copy of one of the two squares with its edge on
a slanted side of the triangle.

## Main results

* `DiscFusion.side`: the square with its bottom side as edge.
* `DiscFusion.isPositive_side`: the edge runs along the boundary orientation.
* `DiscFusion.exists_quotientMap`: the fusion of two of them is `SquareEdgeChart.surface`.
-/

noncomputable section

open Set Topology Function unitInterval ThickenedOrientation
open scoped Manifold ContDiff

namespace DiscFusion

open SquareEdgeChart (Square model coe_clamp mem_boundary)
open SquareOrientedChart (coord)
open CombinatorialTriangulation (triangleEdge)

attribute [local instance] SquareEdgeChart.fact_finrank SquareEdgeChart.fact_finrank_thick

/-- The square with its bottom side, run from left to right, as its one edge. -/
def side : ArcMarkedSurface model Square where
  Edge := Unit
  edge _ := ⟨fun t ↦ (clamp (2 * (t : ℝ) - 1), clamp (-1)),
    (continuous_clamp.comp (by fun_prop)).prodMk continuous_const⟩
  injective := by
    rintro ⟨⟨⟩, s⟩ ⟨⟨⟩, t⟩ h
    have h1 := congrArg (fun q : Square ↦ (q.1 : ℝ)) h
    simp only [ContinuousMap.coe_mk] at h1
    rw [coe_clamp ⟨by linarith [s.2.1], by linarith [s.2.2]⟩,
      coe_clamp ⟨by linarith [t.2.1], by linarith [t.2.2]⟩] at h1
    exact Prod.ext rfl (Subtype.ext (by linarith))
  edge_mem _ t := (mem_boundary _).2 (Or.inl (Or.inl (coe_clamp ⟨le_rfl, by norm_num⟩)))
  finrank_eq := SquareEdgeChart.fact_finrank.out
  compactSpace := inferInstance
  t2Space := inferInstance

theorem coe_side (t : I) : ((side.edge () t).1 : ℝ) = 2 * t - 1 ∧ ((side.edge () t).2 : ℝ) = -1 :=
  ⟨coe_clamp ⟨by linarith [t.2.1], by linarith [t.2.2]⟩, coe_clamp ⟨le_rfl, by norm_num⟩⟩

/-- The point of the thickened square with given coordinates. -/
def ofCoord (v : ℝ × ℝ × ℝ) : ThickenedSquare := ((clamp v.1, clamp v.2.1), clamp v.2.2)

theorem continuous_ofCoord : Continuous ofCoord :=
  ((continuous_clamp.comp continuous_fst).prodMk
    (continuous_clamp.comp (continuous_fst.comp continuous_snd))).prodMk
    (continuous_clamp.comp (continuous_snd.comp continuous_snd))

theorem coord_ofCoord {v : ℝ × ℝ × ℝ} (hv : v ∈ Icc (-1 : ℝ × ℝ × ℝ) 1) : coord (ofCoord v) = v :=
  Prod.ext (coe_clamp ⟨hv.1.1, hv.2.1⟩)
    (Prod.ext (coe_clamp ⟨hv.1.2.1, hv.2.2.1⟩) (coe_clamp ⟨hv.1.2.2, hv.2.2.2⟩))

/-- The side of the square runs along the boundary orientation. -/
theorem isPositive_side : side.IsPositive squareOrientation := fun _ ↦ by
  let T : C(SkeinCube, ThickenedSquare) :=
    ⟨fun p ↦ ofCoord p.1, continuous_ofCoord.comp continuous_subtype_val⟩
  refine ⟨T, (T.continuous.isClosedEmbedding fun p q h ↦ Subtype.ext ?_).isEmbedding, ?_,
    fun p q ↦ ⟨coe_clamp ⟨p.2.1.2.2, p.2.2.2.2⟩, fun h1 h2 ↦ ?_⟩, fun t ↦ rfl⟩
  · rw [← coord_ofCoord p.2, ← coord_ofCoord q.2]
    exact congrArg coord h
  · have h : ∀ v ∈ Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2,
        coord (ofCoord ((2⁻¹ : ℝ) • v)) = (2⁻¹ : ℝ) • v := fun v hv ↦ coord_ofCoord (by
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := hv
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp <;> linarith)
    have hU : IsOpen (Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2) :=
      isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
    refine SquareOrientedChart.mem_of hU ?_
      (T := fun v ↦ ofCoord ((2⁻¹ : ℝ) • v))
      (fun v _ ↦ (continuous_ofCoord.comp (continuous_const_smul _)).continuousAt)
      (fun v hv w hw hvw ↦ ?_) (fun v hv ↦ ?_) fun q ↦ ?_
    · rintro v ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
      simp only [Prod.fst_neg, Prod.fst_one, Prod.snd_neg, Prod.snd_one] at h1 h2 h3 h4 h5 h6
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · have := congrArg coord hvw
      simp only [h v hv, h w hw] at this
      exact smul_right_injective _ (by norm_num) this
    · have he : (fun y ↦ coord (ofCoord ((2⁻¹ : ℝ) • y))) =ᶠ[𝓝 v] fun y ↦ (2⁻¹ : ℝ) • y :=
        Filter.eventually_of_mem (hU.mem_nhds hv) h
      have hd : HasFDerivAt (fun y : ℝ × ℝ × ℝ ↦ (2⁻¹ : ℝ) • y)
          ((2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) v :=
        ((2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)).hasFDerivAt
      refine ⟨(contDiff_const_smul _).contDiffAt.congr_of_eventuallyEq he, ?_⟩
      have hdet : 0 < LinearMap.det ((2⁻¹ : ℝ) • (LinearMap.id : (ℝ × ℝ × ℝ) →ₗ[ℝ] _)) := by
        rw [LinearMap.det_smul, LinearMap.det_id]
        positivity
      rw [he.fderiv_eq, hd.fderiv]
      exact hdet
    · simp [T, SkeinCube.halfBall]
  · exact congrArg (fun v : ℝ × ℝ ↦ (clamp v.1, clamp v.2)) 
      (Prod.ext h1 h2 : ((p.1.1, p.1.2.1) : ℝ × ℝ) = (q.1.1, q.1.2.1))

/-- The width of the region beside the triangle, at the height where the triangle has the half
width `(1 + x) / 4`. -/
def reach (x y : ℝ) : ℝ := (1 + x) / 4 + (1 + y) * (3 - x) / 8

theorem reach_mem {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    reach x y ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨x0, x1⟩ := hx
  obtain ⟨y0, y1⟩ := hy
  simp only [reach]
  constructor <;> nlinarith

/-- The copy of the square on the right of the triangle. -/
def right : C(Square, Square) :=
  ⟨fun w ↦ (clamp (reach w.1 w.2), clamp (-w.1)), by
    unfold reach
    exact (continuous_clamp.comp (by fun_prop)).prodMk (continuous_clamp.comp (by fun_prop))⟩

/-- The copy of the square on the left of the triangle. -/
def left : C(Square, Square) :=
  ⟨fun w ↦ (clamp (-reach (-w.1) w.2), clamp w.1), by
    unfold reach
    exact (continuous_clamp.comp (by fun_prop)).prodMk (continuous_clamp.comp (by fun_prop))⟩

theorem continuous_vertex (i : Fin 3) : Continuous fun l : stdSimplex ℝ (Fin 3) ↦ l i :=
  (continuous_apply i).comp continuous_subtype_val

/-- The triangle in the middle of the square. -/
def triangle : C(stdSimplex ℝ (Fin 3), Square) :=
  ⟨fun l ↦ (clamp ((l 0 - l 2) / 2), clamp (2 * l 1 - 1)),
    (continuous_clamp.comp (((continuous_vertex 0).sub (continuous_vertex 2)).div_const 2)).prodMk
      (continuous_clamp.comp ((continuous_const.mul (continuous_vertex 1)).sub continuous_const))⟩

theorem coe_right (w : Square) :
    ((right w).1 : ℝ) = reach w.1 w.2 ∧ ((right w).2 : ℝ) = -w.1 :=
  ⟨coe_clamp (reach_mem w.1.2 w.2.2), coe_clamp ⟨by linarith [w.1.2.2], by linarith [w.1.2.1]⟩⟩

theorem coe_left (w : Square) :
    ((left w).1 : ℝ) = -reach (-w.1) w.2 ∧ ((left w).2 : ℝ) = w.1 := by
  have h := reach_mem (x := -(w.1 : ℝ)) ⟨by linarith [w.1.2.2], by linarith [w.1.2.1]⟩ w.2.2
  exact ⟨coe_clamp ⟨by linarith [h.2], by linarith [h.1]⟩, coe_clamp w.1.2⟩

theorem simplex_sum (l : stdSimplex ℝ (Fin 3)) :
    l 0 + l 1 + l 2 = 1 ∧ 0 ≤ l 0 ∧ 0 ≤ l 1 ∧ 0 ≤ l 2 :=
  ⟨(Fin.sum_univ_three _).symm.trans l.2.2, l.2.1 0, l.2.1 1, l.2.1 2⟩

theorem coe_triangle (l : stdSimplex ℝ (Fin 3)) :
    ((triangle l).1 : ℝ) = (l 0 - l 2) / 2 ∧ ((triangle l).2 : ℝ) = 2 * l 1 - 1 := by
  obtain ⟨h, h0, h1, h2⟩ := simplex_sum l
  exact ⟨coe_clamp ⟨by linarith, by linarith⟩, coe_clamp ⟨by linarith, by linarith⟩⟩

/-- The quotient map of the fusion. -/
def fuse : C((Square ⊕ Square) ⊕ stdSimplex ℝ (Fin 3), Square) :=
  ⟨Sum.elim (Sum.elim right left) triangle,
    (right.continuous.sumElim left.continuous).sumElim triangle.continuous⟩

/-- The sides of the triangle to which the edges of the squares are glued. -/
def Glued (x y : (Square ⊕ Square) ⊕ stdSimplex ℝ (Fin 3)) : Prop :=
  ∃ t : I, (x = .inl ((side.sum side).edge (.inl ()) (σ t)) ∧ y = .inr (triangleEdge 0 t)) ∨
    (x = .inl ((side.sum side).edge (.inr ()) (σ t)) ∧ y = .inr (triangleEdge 1 t))

theorem triangleEdge_zero (t : I) : triangleEdge 0 t 0 = 1 - (t : ℝ) ∧ triangleEdge 0 t 1 = t ∧
    triangleEdge 0 t 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [triangleEdge, DFunLike.coe]

theorem triangleEdge_one (t : I) : triangleEdge 1 t 0 = 0 ∧ triangleEdge 1 t 1 = 1 - (t : ℝ) ∧
    triangleEdge 1 t 2 = t := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [triangleEdge, DFunLike.coe]

theorem triangleEdge_two (t : I) : triangleEdge 2 t 0 = t ∧ triangleEdge 2 t 1 = 0 ∧
    triangleEdge 2 t 2 = 1 - (t : ℝ) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [triangleEdge, DFunLike.coe]

theorem square_ext {w w' : Square} (h1 : (w.1 : ℝ) = w'.1) (h2 : (w.2 : ℝ) = w'.2) : w = w' :=
  Prod.ext (Subtype.ext h1) (Subtype.ext h2)

theorem simplex_ext {l l' : stdSimplex ℝ (Fin 3)} (h0 : l 0 = l' 0) (h1 : l 1 = l' 1)
    (h2 : l 2 = l' 2) : l = l' :=
  Subtype.ext (funext fun i ↦ by fin_cases i <;> assumption)

/-- The region beside the triangle lies beyond its side, and touches it along the edge only. -/
theorem le_reach {x y : ℝ} (hx : x ≤ 1) (hy : -1 ≤ y) :
    (1 + x) / 4 ≤ reach x y ∧ (reach x y ≤ (1 + x) / 4 → y = -1) := by
  have h : 0 ≤ (1 + y) * (3 - x) := mul_nonneg (by linarith) (by linarith)
  simp only [reach]
  refine ⟨by linarith, fun h' ↦ ?_⟩
  have h0 : (1 + y) * (3 - x) = 0 := by linarith
  rcases mul_eq_zero.1 h0 with h1 | h1 <;> linarith

theorem injective_right : Injective right := fun w w' h ↦ by
  have h1 := (coe_right w).1.symm.trans ((congrArg (fun v : Square ↦ (v.1 : ℝ)) h).trans
    (coe_right w').1)
  have h2 := (coe_right w).2.symm.trans ((congrArg (fun v : Square ↦ (v.2 : ℝ)) h).trans
    (coe_right w').2)
  have hx : (w.1 : ℝ) = w'.1 := by linarith
  refine square_ext hx ?_
  simp only [reach, hx] at h1
  have h3 : (0 : ℝ) < 3 - w'.1 := by linarith [w'.1.2.2]
  have h4 : ((w.2 : ℝ) - w'.2) * (3 - w'.1) = 0 := by linarith
  rcases mul_eq_zero.1 h4 with h | h <;> linarith

theorem injective_left : Injective left := fun w w' h ↦ by
  have h1 := (coe_left w).1.symm.trans ((congrArg (fun v : Square ↦ (v.1 : ℝ)) h).trans
    (coe_left w').1)
  have hx := (coe_left w).2.symm.trans ((congrArg (fun v : Square ↦ (v.2 : ℝ)) h).trans
    (coe_left w').2)
  refine square_ext hx ?_
  simp only [reach, hx] at h1
  have h3 : (0 : ℝ) < 3 + w'.1 := by linarith [w'.1.2.1]
  have h4 : ((w.2 : ℝ) - w'.2) * (3 + w'.1) = 0 := by linarith
  rcases mul_eq_zero.1 h4 with h | h <;> linarith

theorem injective_triangle : Injective triangle := fun l l' h ↦ by
  have h1 := (coe_triangle l).1.symm.trans ((congrArg (fun v : Square ↦ (v.1 : ℝ)) h).trans
    (coe_triangle l').1)
  have h2 := (coe_triangle l).2.symm.trans ((congrArg (fun v : Square ↦ (v.2 : ℝ)) h).trans
    (coe_triangle l').2)
  have h3 := (simplex_sum l).1
  have h4 := (simplex_sum l').1
  exact simplex_ext (by linarith) (by linarith) (by linarith)

theorem right_eq_triangle {w : Square} {l : stdSimplex ℝ (Fin 3)} (h : right w = triangle l) :
    ∃ t : I, w = side.edge () (σ t) ∧ l = triangleEdge 0 t := by
  have h1 := (coe_right w).1.symm.trans ((congrArg (fun v : Square ↦ (v.1 : ℝ)) h).trans
    (coe_triangle l).1)
  have h2 := (coe_right w).2.symm.trans ((congrArg (fun v : Square ↦ (v.2 : ℝ)) h).trans
    (coe_triangle l).2)
  obtain ⟨hs, h0, -, h3⟩ := simplex_sum l
  obtain ⟨hr, hr'⟩ := le_reach w.1.2.2 w.2.2.1
  have hy := hr' (by linarith)
  have ht : l 1 ∈ I := ⟨by linarith [w.1.2.2], by linarith [w.1.2.1]⟩
  refine ⟨⟨l 1, ht⟩, square_ext ?_ (hy.trans (coe_side _).2.symm), simplex_ext ?_ ?_ ?_⟩
  · rw [(coe_side _).1, coe_symm_eq]
    simp only
    linarith
  · rw [(triangleEdge_zero _).1]
    simp only
    linarith
  · rw [(triangleEdge_zero _).2.1]
  · rw [(triangleEdge_zero _).2.2]
    linarith

theorem left_eq_triangle {w : Square} {l : stdSimplex ℝ (Fin 3)} (h : left w = triangle l) :
    ∃ t : I, w = side.edge () (σ t) ∧ l = triangleEdge 1 t := by
  have h1 := (coe_left w).1.symm.trans ((congrArg (fun v : Square ↦ (v.1 : ℝ)) h).trans
    (coe_triangle l).1)
  have h2 := (coe_left w).2.symm.trans ((congrArg (fun v : Square ↦ (v.2 : ℝ)) h).trans
    (coe_triangle l).2)
  obtain ⟨hs, h0, -, h3⟩ := simplex_sum l
  obtain ⟨hr, hr'⟩ := le_reach (x := -(w.1 : ℝ)) (by linarith [w.1.2.1]) w.2.2.1
  have hy := hr' (by linarith)
  have ht : l 2 ∈ I := ⟨h3, by linarith [w.1.2.1]⟩
  refine ⟨⟨l 2, ht⟩, square_ext ?_ (hy.trans (coe_side _).2.symm), simplex_ext ?_ ?_ ?_⟩
  · rw [(coe_side _).1, coe_symm_eq]
    simp only
    linarith
  · rw [(triangleEdge_one _).1]
    linarith
  · rw [(triangleEdge_one _).2.1]
    simp only
    linarith
  · rw [(triangleEdge_one _).2.2]

/-- The two regions beside the triangle touch at its apex only. -/
theorem right_eq_left {w w' : Square} (h : right w = left w') :
    w = side.edge () (σ 1) ∧ w' = side.edge () (σ 0) := by
  have h1 := (coe_right w).1.symm.trans ((congrArg (fun v : Square ↦ (v.1 : ℝ)) h).trans
    (coe_left w').1)
  have h2 := (coe_right w).2.symm.trans ((congrArg (fun v : Square ↦ (v.2 : ℝ)) h).trans
    (coe_left w').2)
  obtain ⟨hr, hr'⟩ := le_reach w.1.2.2 w.2.2.1
  obtain ⟨hl, hl'⟩ := le_reach (x := -(w'.1 : ℝ)) (by linarith [w'.1.2.1]) w'.2.2.1
  have hx := w.1.2.1
  have hx' := w'.1.2.2
  refine ⟨square_ext ?_ ((hr' (by linarith)).trans (coe_side _).2.symm),
    square_ext ?_ ((hl' (by linarith)).trans (coe_side _).2.symm)⟩
  · rw [(coe_side _).1, coe_symm_eq]
    simp only [Icc.coe_one]
    linarith
  · rw [(coe_side _).1, coe_symm_eq]
    simp only [Icc.coe_zero]
    linarith

theorem fuse_eq_of_glued {x y : (Square ⊕ Square) ⊕ stdSimplex ℝ (Fin 3)} (h : Glued x y) :
    fuse x = fuse y := by
  obtain ⟨t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · show right (side.edge () (σ t)) = triangle (triangleEdge 0 t)
    obtain ⟨a, b, c⟩ := triangleEdge_zero t
    obtain ⟨d, e⟩ := coe_side (σ t)
    rw [coe_symm_eq] at d
    refine square_ext ?_ ?_
    · rw [(coe_right _).1, (coe_triangle _).1, a, c, d, e, reach]
      ring
    · rw [(coe_right _).2, (coe_triangle _).2, b, d]
      ring
  · show left (side.edge () (σ t)) = triangle (triangleEdge 1 t)
    obtain ⟨a, b, c⟩ := triangleEdge_one t
    obtain ⟨d, e⟩ := coe_side (σ t)
    rw [coe_symm_eq] at d
    refine square_ext ?_ ?_
    · rw [(coe_left _).1, (coe_triangle _).1, a, c, d, e, reach]
      ring
    · rw [(coe_left _).2, (coe_triangle _).2, b, d]

/-- The quotient map identifies exactly the edges of the squares with the sides of the triangle. -/
theorem fuse_eq_iff (x y : (Square ⊕ Square) ⊕ stdSimplex ℝ (Fin 3)) :
    fuse x = fuse y ↔ Relation.EqvGen Glued x y := by
  constructor
  · have hR : ∀ w l, right w = triangle l → Relation.EqvGen Glued (.inl (.inl w)) (.inr l) := by
      intro w l h
      obtain ⟨t, rfl, rfl⟩ := right_eq_triangle h
      exact .rel _ _ ⟨t, .inl ⟨rfl, rfl⟩⟩
    have hL : ∀ w l, left w = triangle l → Relation.EqvGen Glued (.inl (.inr w)) (.inr l) := by
      intro w l h
      obtain ⟨t, rfl, rfl⟩ := left_eq_triangle h
      exact .rel _ _ ⟨t, .inr ⟨rfl, rfl⟩⟩
    have hRL : ∀ w w', right w = left w' →
        Relation.EqvGen Glued (.inl (.inl w)) (.inl (.inr w')) := by
      intro w w' h
      obtain ⟨rfl, rfl⟩ := right_eq_left h
      have h0 : triangleEdge 0 1 = triangleEdge 1 0 := by
        obtain ⟨a, b, c⟩ := triangleEdge_zero 1
        obtain ⟨a', b', c'⟩ := triangleEdge_one 0
        exact simplex_ext (by rw [a, a']; simp) (by rw [b, b']; simp) (by rw [c, c']; simp)
      exact .trans _ (.inr (triangleEdge 0 1)) _ (.rel _ _ ⟨1, .inl ⟨rfl, rfl⟩⟩)
        (.symm _ _ (.rel _ _ ⟨0, .inr ⟨rfl, congrArg Sum.inr h0⟩⟩))
    rcases x with (w | w) | l <;> rcases y with (w' | w') | l' <;> intro h
    · rw [injective_right h]; exact .refl _
    · exact hRL _ _ h
    · exact hR _ _ h
    · exact .symm _ _ (hRL _ _ h.symm)
    · rw [injective_left h]; exact .refl _
    · exact hL _ _ h
    · exact .symm _ _ (hR _ _ h.symm)
    · exact .symm _ _ (hL _ _ h.symm)
    · rw [injective_triangle h]; exact .refl _
  · intro h
    induction h with
    | rel _ _ h => exact fuse_eq_of_glued h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i₁ i₂ => exact i₁.trans i₂

/-- Every distance from the side of the triangle is reached. -/
theorem exists_reach {X Y : ℝ} (hY : Y ∈ Icc (-1 : ℝ) 1) (h : (1 - Y) / 4 ≤ X) (hX : X ≤ 1) :
    ∃ y ∈ Icc (-1 : ℝ) 1, reach (-Y) y = X := by
  have h3 : 0 < 3 + Y := by linarith [hY.1]
  refine ⟨8 * (X - (1 - Y) / 4) / (3 + Y) - 1, ⟨?_, ?_⟩, ?_⟩
  · have : 0 ≤ 8 * (X - (1 - Y) / 4) / (3 + Y) := div_nonneg (by linarith) h3.le
    linarith
  · have : 8 * (X - (1 - Y) / 4) / (3 + Y) ≤ 2 := by rw [div_le_iff₀ h3]; linarith
    linarith
  · rw [reach]
    field_simp
    ring

theorem surjective_fuse : Surjective fuse := by
  intro v
  by_cases h1 : (1 - (v.2 : ℝ)) / 4 ≤ v.1
  · obtain ⟨y, hy, h⟩ := exists_reach v.2.2 h1 v.1.2.2
    let w : Square := (clamp (-v.2), ⟨y, hy⟩)
    have hw : (w.1 : ℝ) = -v.2 := coe_clamp ⟨by linarith [v.2.2.2], by linarith [v.2.2.1]⟩
    refine ⟨.inl (.inl w), square_ext ?_ ?_⟩
    · exact (coe_right w).1.trans (by rw [hw]; exact h)
    · exact (coe_right w).2.trans (by rw [hw, neg_neg])
  by_cases h2 : (1 - (v.2 : ℝ)) / 4 ≤ -v.1
  · obtain ⟨y, hy, h⟩ := exists_reach v.2.2 h2 (by linarith [v.1.2.1])
    let w : Square := (v.2, ⟨y, hy⟩)
    refine ⟨.inl (.inr w), square_ext ?_ (coe_left w).2⟩
    exact (coe_left w).1.trans (by rw [show reach (-(w.1 : ℝ)) w.2 = -v.1 from h, neg_neg])
  · have hY := v.2.2
    let l : stdSimplex ℝ (Fin 3) :=
      ⟨![(1 - (v.2 : ℝ)) / 4 + v.1, (1 + v.2) / 2, (1 - (v.2 : ℝ)) / 4 - v.1], fun i ↦ by
        fin_cases i
        · show 0 ≤ (1 - (v.2 : ℝ)) / 4 + v.1
          linarith
        · show 0 ≤ (1 + (v.2 : ℝ)) / 2
          linarith [hY.1]
        · show 0 ≤ (1 - (v.2 : ℝ)) / 4 - v.1
          linarith, by
        rw [Fin.sum_univ_three]
        show (1 - (v.2 : ℝ)) / 4 + v.1 + (1 + v.2) / 2 + ((1 - (v.2 : ℝ)) / 4 - v.1) = 1
        ring⟩
    refine ⟨.inr l, square_ext ((coe_triangle l).1.trans ?_) ((coe_triangle l).2.trans ?_)⟩
    · show ((1 - (v.2 : ℝ)) / 4 + v.1 - ((1 - (v.2 : ℝ)) / 4 - v.1)) / 2 = v.1
      ring
    · show 2 * ((1 + (v.2 : ℝ)) / 2) - 1 = v.2
      ring

theorem isQuotientMap_fuse : IsQuotientMap fuse :=
  fuse.continuous.isClosedMap.isQuotientMap fuse.continuous surjective_fuse

/-! ### Orientation -/

/-- A map of the thickened square which moves the first two coordinates only. -/
theorem smooth_of_planar {f g : ℝ × ℝ × ℝ → ℝ} {f' g' : (ℝ × ℝ × ℝ) →L[ℝ] ℝ} {v : ℝ × ℝ × ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hf' : HasFDerivAt f f' v)
    (hg' : HasFDerivAt g g' v) (hf0 : f' (0, 0, 1) = 0) (hg0 : g' (0, 0, 1) = 0)
    (hd : 0 < f' (1, 0, 0) * g' (0, 1, 0) - g' (1, 0, 0) * f' (0, 1, 0)) :
    ContDiffAt ℝ ∞ (fun v ↦ (f v, g v, v.2.2)) v ∧ 0 < LinearMap.det
      ((fderiv ℝ (fun v : ℝ × ℝ × ℝ ↦ (f v, g v, v.2.2)) v :
        (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) := by
  refine ⟨(hf.prodMk (hg.prodMk (by fun_prop))).contDiffAt, ?_⟩
  let r : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have h : HasFDerivAt (fun v : ℝ × ℝ × ℝ ↦ (f v, g v, v.2.2)) (f'.prod (g'.prod r)) v :=
    hf'.prodMk (hg'.prodMk r.hasFDerivAt)
  rw [h.fderiv, SquareEdgeChart.det_of_vertical _ hf0 hg0 (by simp [r])]
  exact hd

/-- The right region is a copy of the square with its orientation. -/
theorem right_comp_mem {β : C(SkeinCube, ThickenedSquare)}
    (hβ : β ∈ SkeinCube.orientedCharts squareOrientation) :
    (right.prodMap (ContinuousMap.id _)).comp β ∈ SkeinCube.orientedCharts squareOrientation := by
  refine SquareOrientedChart.prodMap_comp_mem right
    (fun v ↦ (reach v.1 v.2.1, -v.1, v.2.2)) (fun w ↦ ?_) injective_right.injOn
    (fun v hx hy ↦ ?_) hβ
  · obtain ⟨h1, h2⟩ := coe_right w.1
    simp [coord, h1, h2]
  · let p : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
    let q : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    have hf : HasFDerivAt (fun v : ℝ × ℝ × ℝ ↦ reach v.1 v.2.1)
        ((1 / 4 - (1 + v.2.1) / 8) • p + ((3 - v.1) / 8) • q) v := by
      have h := ((p.hasFDerivAt (x := v)).const_add 1).mul_const (1 / 4 : ℝ) |>.add
        ((((q.hasFDerivAt (x := v)).const_add 1).mul
          ((p.hasFDerivAt (x := v)).const_sub 3)).mul_const (1 / 8 : ℝ))
      refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
      · ext <;> simp [p, q] <;> ring
      · simp [reach, p, q]
        ring
    refine smooth_of_planar (by unfold reach; fun_prop) (by fun_prop) hf
      (p.hasFDerivAt.neg) (by simp [p, q]) (by simp [p]) ?_
    simp [p, q]
    linarith [hx.2]

/-- The left region is a copy of the square with its orientation. -/
theorem left_comp_mem {β : C(SkeinCube, ThickenedSquare)}
    (hβ : β ∈ SkeinCube.orientedCharts squareOrientation) :
    (left.prodMap (ContinuousMap.id _)).comp β ∈ SkeinCube.orientedCharts squareOrientation := by
  refine SquareOrientedChart.prodMap_comp_mem left
    (fun v ↦ (-reach (-v.1) v.2.1, v.1, v.2.2)) (fun w ↦ ?_) injective_left.injOn
    (fun v hx hy ↦ ?_) hβ
  · obtain ⟨h1, h2⟩ := coe_left w.1
    simp [coord, h1, h2]
  · let p : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
    let q : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    have hf : HasFDerivAt (fun v : ℝ × ℝ × ℝ ↦ -reach (-v.1) v.2.1)
        ((1 / 4 - (1 + v.2.1) / 8) • p - ((3 + v.1) / 8) • q) v := by
      have h := ((p.hasFDerivAt (x := v)).sub_const 1).mul_const (1 / 4 : ℝ) |>.sub
        ((((q.hasFDerivAt (x := v)).const_add 1).mul
          ((p.hasFDerivAt (x := v)).const_add 3)).mul_const (1 / 8 : ℝ))
      refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
      · ext <;> simp [p, q] <;> ring
      · simp [reach, p, q]
        ring
    refine smooth_of_planar (by unfold reach; fun_prop) (by fun_prop) hf
      p.hasFDerivAt (by simp [p, q]) (by simp [p]) ?_
    simp [p, q]
    linarith [hx.1]

/-- **Two squares with their bottom sides as edges fuse to the square with one edge.** These are
the clauses of `ArcMarkedSurface.IsFusion` about the quotient map. -/
theorem exists_quotientMap :
    ∃ q : C((Square ⊕ Square) ⊕ stdSimplex ℝ (Fin 3), Square), IsQuotientMap q ∧
      (∀ x y, q x = q y ↔ Relation.EqvGen (fun x y ↦ ∃ t : I,
        (x = .inl ((side.sum side).edge (.inl ()) (σ t)) ∧ y = .inr (triangleEdge 0 t)) ∨
          (x = .inl ((side.sum side).edge (.inr ()) (σ t)) ∧ y = .inr (triangleEdge 1 t))) x y) ∧
      (∀ β ∈ SkeinCube.orientedCharts (squareOrientation.sum squareOrientation),
        ∃ β' ∈ SkeinCube.orientedCharts squareOrientation,
          ((q.comp ⟨Sum.inl, continuous_inl⟩).prodMap (ContinuousMap.id _)).comp β ∈
            isotopicBalls (Square × Icc (-1 : ℝ) 1) β') ∧
      ∃ e : {c : (side.sum side).Edge // c ≠ .inl () ∧ c ≠ .inr ()} ⊕ Unit ≃
          SquareEdgeChart.surface.Edge,
        (∀ c t, SquareEdgeChart.surface.edge (e (.inl c)) t =
          q (.inl ((side.sum side).edge c t))) ∧
        ∀ t, SquareEdgeChart.surface.edge (e (.inr ())) t = q (.inr (triangleEdge 2 t)) := by
  refine ⟨fuse, isQuotientMap_fuse, fuse_eq_iff, fun β hβ ↦ ?_, ?_⟩
  · have key : ((fuse.comp ⟨Sum.inl, continuous_inl⟩).prodMap (ContinuousMap.id _)).comp β ∈
        SkeinCube.orientedCharts squareOrientation := by
      rcases ManifoldOrientation.exists_of_mem_orientedCharts_sum hβ with
        ⟨β₁, hβ₁, rfl⟩ | ⟨β₂, hβ₂, rfl⟩
      · exact right_comp_mem hβ₁
      · exact left_comp_mem hβ₂
    exact ⟨_, key, SkeinCube.mem_isotopicBalls_self
      (SkeinCube.isTameBall_of_mem_orientedCharts _ key)⟩
  · have hempty : IsEmpty {c : (side.sum side).Edge // c ≠ .inl () ∧ c ≠ .inr ()} := by
      refine ⟨?_⟩
      rintro ⟨⟨⟩ | ⟨⟩, h1, h2⟩
      · exact h1 rfl
      · exact h2 rfl
    refine ⟨Equiv.emptySum _ _, fun c ↦ hempty.elim c, fun t ↦ ?_⟩
    show SquareEdgeChart.surface.edge () t = triangle (triangleEdge 2 t)
    obtain ⟨a, b, c⟩ := triangleEdge_two t
    refine square_ext ?_ ?_
    · rw [(coe_triangle _).1, a, c]
      refine (coe_clamp ⟨?_, ?_⟩).trans ?_
      · linarith [t.2.1]
      · linarith [t.2.2]
      · ring
    · rw [(coe_triangle _).2, b]
      exact (coe_clamp ⟨by norm_num, by norm_num⟩).trans (by norm_num)

end DiscFusion
