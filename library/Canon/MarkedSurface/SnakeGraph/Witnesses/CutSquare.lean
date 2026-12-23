/-
The square in the closed disc cut along its vertical diagonal.
-/
import Canon.MarkedSurface.TaggedArc.Realisation
import Canon.MarkedSurface.TaggedArc.Witnesses.DiscFaces
import Canon.MarkedSurface.TaggedArc.Witnesses.Square

/-!
# The square cut along a diagonal

The triangles of `Surface.MarkedSquare`, with the sides relabelled as one arc and four segments.
-/

noncomputable section

namespace MarkedSurface.CutSquare

open Set Manifold SquareModel Surface Surface.IdealTriangulation
open Surface.MarkedSquare (toDisc squareHomeomorph sqA sqB)
open scoped Manifold

/-- The square in the unit square. -/
abbrev Sq : Type := unitInterval × unitInterval

/-- The sides: in each of the two triangles two segments and the diagonal. -/
def side : Fin 2 → Fin 3 → Fin 1 ⊕ Fin 4 :=
  ![![Sum.inr 0, Sum.inr 1, Sum.inl 0], ![Sum.inl 0, Sum.inr 2, Sum.inr 3]]

/-- Sides carry one label exactly when they do in the cut unit square. -/
theorem side_eq_iff : ∀ f k f' l, side f k = side f' l ↔ squareSide f k = squareSide f' l := by
  decide

/-- The glued pairs are those of the cut unit square. -/
theorem sideGlued_iff (p q : (_ : Fin 2) × idealTriangle) :
    SideGlued side p q ↔ SideGlued squareSide p q := by
  simp [SideGlued, side_eq_iff]

/-- The disc without its marked points, cut into two triangles. -/
def triangulation :
    Surface.IdealTriangulation {y : Disc // y ∉ marked} (Fin 2) (Fin 1 ⊕ Fin 4) :=
  IdealTriangulation.ofClosed (marked : Set Disc) side (by decide) (by unfold SideLeTwo; decide)
    (fun f x => toDisc (squareMap f x))
    (fun f => Surface.MarkedSquare.continuous_toDisc.comp (continuous_squareMap f))
    (fun y _ => by
      obtain ⟨f, x, h⟩ := squareMap_cover (squareHomeomorph.symm y)
      exact ⟨f, x, by rw [h]; exact squareHomeomorph.apply_symm_apply y⟩)
    (fun f x => by
      rw [coe_marked, Surface.MarkedSquare.toDisc_mem_marks_iff]
      exact squareMap_mem_corners f x)
    (fun p q => by
      rw [sideGlued_iff]
      exact squareHomeomorph.injective.eq_iff.trans (squareMap_eq_iff p q))

/-- The face maps. -/
theorem triangulation_faceMap (f : Fin 2) (x : idealTriangle) :
    (triangulation.faceMap f x).1 = toDisc (squareMap f (toSimplex x)) :=
  rfl

/-- The diagonal is the only inner edge. -/
theorem triangulation_isBoundaryEdge_iff (e : Fin 1 ⊕ Fin 4) :
    triangulation.IsBoundaryEdge e ↔ e.isRight := by
  have key : ∀ e : Fin 1 ⊕ Fin 4,
      (∃! p : Fin 2 × Fin 3, side p.1 p.2 = e) ↔ e.isRight = true := by
    unfold ExistsUnique
    decide
  exact key e

/-- Both triangles are positively oriented. -/
theorem positive (f : Fin 2) : IsPositiveFaceMap (ClosedBall.orientation 2)
    fun x => (triangulation.faceMap f x).1 := by
  refine DiscModel.isPositiveFaceMap_of_planeMap (Surface.MarkedSquare.chart_det_pos f)
    (fun p hp => ?_) fun p hp _ => ?_
  · have h0 := hp 0
    have h1 := hp 1
    have h2 := hp 2
    simp [planeToTriangle] at h0 h1 h2
    constructor <;> rw [sq_lt_one_iff_abs_lt_one, abs_lt] <;> constructor <;>
      fin_cases f <;>
        simp [DiscSquare.aff, Surface.MarkedSquare.chartA, Surface.MarkedSquare.chartB] <;>
        linarith
  · have h := Surface.MarkedSquare.planeFace_val f hp
    rw [Surface.MarkedSquare.planeFace_of_mem f hp] at h
    exact h

/-- A point of the diagonal of the unit square, in the disc. -/
def diagonalPoint (t : unitInterval) : Disc :=
  toDisc (t, t)

/-- The diagonal goes to the vertical diameter. -/
theorem range_diagonalPoint : range diagonalPoint = diameter 1 := by
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    show (toDisc (t, t)).val 0 = 0
    simp [Surface.MarkedSquare.toDisc_val_zero, sqA, DiscSquare.discX]
  · intro hy
    have hy' : y.val 0 = 0 := hy
    have hA := Surface.MarkedSquare.sqA_ofDisc y
    rw [hy', mul_zero, sqA, sub_eq_zero] at hA
    refine ⟨(Surface.MarkedSquare.ofDisc y).1, ?_⟩
    rw [diagonalPoint, show ((Surface.MarkedSquare.ofDisc y).1, (Surface.MarkedSquare.ofDisc y).1) =
      Surface.MarkedSquare.ofDisc y from Prod.ext rfl (Subtype.ext hA)]
    exact squareHomeomorph.apply_symm_apply y

/-- The edge of the diagonal, with its ends, is the vertical diameter. -/
theorem closure_edgeSet (i : Fin 1) :
    closure (Subtype.val '' triangulation.edgeSet (Sum.inl i)) = diameter 1 := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have hc : Continuous diagonalPoint :=
    Surface.MarkedSquare.continuous_toDisc.comp (continuous_id.prodMk continuous_id)
  rw [← range_diagonalPoint]
  refine subset_antisymm (closure_minimal ?_ (isCompact_range hc).isClosed) ?_
  · rintro _ ⟨_, ⟨f, k, x, hk, hx, rfl⟩, rfl⟩
    obtain ⟨-, -, -, hs, -⟩ := idealTriangle_facts x
    rw [triangulation_faceMap]
    change side f k = Sum.inl 0 at hk
    fin_cases f <;> fin_cases k <;> simp [side] at hk <;> simp at hx
    · exact ⟨(squareMap 0 (toSimplex x)).2, congrArg toDisc
        (Prod.ext (Subtype.ext (by simp [squareMap, hx])) rfl)⟩
    · exact ⟨(squareMap 1 (toSimplex x)).1, congrArg toDisc
        (Prod.ext rfl (Subtype.ext (by simp [squareMap, hx])))⟩
  · rintro _ ⟨t, rfl⟩
    refine closure_mono ?_ (image_closure_subset_closure_image hc
      ⟨t, (?_ : t ∈ closure {s : unitInterval | (s : ℝ) ∈ Ioo (0 : ℝ) 1}), rfl⟩)
    · rintro _ ⟨s, ⟨h0, h1⟩, rfl⟩
      let x : idealTriangle := ⟨![1 - (s : ℝ), (s : ℝ), 0], mem_idealTriangle_iff.2
        ⟨fun j => by fin_cases j <;> simp <;> linarith, by simp, fun j => by
          fin_cases j <;> simp <;> first | linarith | (intro e; simp [e] at h0 h1)⟩⟩
      refine ⟨_, ⟨1, 0, x, rfl, rfl, rfl⟩, ?_⟩
      rw [triangulation_faceMap, diagonalPoint]
      exact congrArg toDisc (Prod.ext (Subtype.ext (by simp [x, squareMap]))
        (Subtype.ext (by simp [x, squareMap])))
    · rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
        show {s : unitInterval | (s : ℝ) ∈ Ioo (0 : ℝ) 1} = Subtype.val ⁻¹' Ioo (0 : ℝ) 1 from rfl,
        Subtype.image_preimage_coe, Set.inter_eq_right.2 Ioo_subset_Icc_self,
        closure_Ioo zero_ne_one]
      exact t.2

/-- The arc of the vertical diagonal. -/
def arcs (_ : Fin 1) : Arc (𝓡∂ 2) marked := diameterArc 1

/-- The square cut along its vertical diagonal. -/
def realisation : Realisation (ClosedBall.orientation 2) arcs where
  faceCount := 2
  segmentCount := 4
  triangulation := triangulation
  isBoundaryEdge_iff := triangulation_isBoundaryEdge_iff
  isRepresentative i := by
    rw [closure_edgeSet]
    exact ⟨isSimpleArcCurve_diameter 1, rfl⟩
  positive := positive

end MarkedSurface.CutSquare

end
