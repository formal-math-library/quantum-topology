import Canon.Other.Proofs.Lemmas.Manifold.Surface.BandsCut
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DualCurves.Primitive
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Tree

/-!
# The cut along dual circles

The circles with their bands are a collared set, so the pieces of the complement are the vertices
of a tree. The labels map this tree to the given one, the two sides of a lift of a circle to the
two ends of its edge; lifts of one circle are told apart by their edges.

## Main definitions

* `Canon.DualCurves.cut`: the collared set of the circles.

## Main results

* `Canon.DualCurves.lift_vertex_minus`, `Canon.DualCurves.lift_vertex_plus`
* `Canon.DualCurves.eq_of_lift_edge_eq`: one circle has one lift for each edge.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff Real unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace Canon

namespace DualCurves

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  {V : Type*} {T : SimpleGraph V} {x₀ : M} [MulAction (FundamentalGroup M x₀) V]
  (C : DualCurves T x₀)

theorem exists_apply_zero_eq {y : M} (hy : y ∈ bandCores C.band) :
    ∃ q : Fin C.card × ℝ, C.band q.1 (q.2, 0) = y := by
  obtain ⟨c, ⟨x, s⟩, ⟨-, rfl : s = 0⟩, h⟩ := mem_iUnion.1 hy
  exact ⟨(c, x), h⟩

variable [T2Space M]

/-- The circles with the collar of their bands. -/
@[reducible] def cut : TwoSidedCut M :=
  bandsCut C.isAnnularBand C.pairwise_disjoint (S := bandCores C.band) fun _ =>
    ⟨fun h => let ⟨q, hq⟩ := C.exists_apply_zero_eq h; ⟨q.1, q.2, hq⟩,
      fun ⟨c, x, h⟩ => h ▸ C.apply_zero_mem c x⟩

theorem cut_collar_band (c : Fin C.card) (x t : ℝ) (h : C.band c (x, 0) ∈ C.cut.surface) :
    C.cut.collar (⟨C.band c (x, 0), h⟩, t) = C.band c (x, t) :=
  bandsCut_collar C.isAnnularBand C.pairwise_disjoint _ c x t h

omit [T2Space M] in
/-- A vertex label may be read at any point with the same value. -/
private theorem vertex_congr {z y w : M} (e : z = y) (hz : z ∈ (bandCores C.band)ᶜ)
    (hy : y ∈ (bandCores C.band)ᶜ) (p : Quotient x₀ w) (P : Path w z) (P' : Path w y)
    (hP : ∀ t, P t = P' t) :
    C.vertex.toFun z hz (p.trans (qmk P)) = C.vertex.toFun y hy (p.trans (qmk P')) := by
  subst e
  rw [show P = P' from Path.ext (funext hP)]

/-- The vertex of the side of a lift of a circle is the end of its edge on that side. -/
theorem lift_vertex_side {a : ℝ} (ha : a ≠ 0) (P : Piece x₀ C.cut.surface) :
    (a < 0 → Piece.lift C.vertex (C.cut.side ha P) = (Piece.lift C.edge P).1) ∧
      (0 < a → Piece.lift C.vertex (C.cut.side ha P) = (Piece.lift C.edge P).2) := by
  obtain ⟨y, hy, p, rfl⟩ := P.exists_of
  obtain ⟨⟨c, x⟩, rfl⟩ := C.exists_apply_zero_eq hy
  rw [TwoSidedCut.side_of, TwoSidedCut.out_eq]
  have hs : C.band c (x, a) ∈ (bandCores C.band)ᶜ := fun h => ha ((C.band_mem_iff c x a).1 h)
  have key := C.vertex_congr (C.cut_collar_band c x a hy)
    (z := C.cut.collar (⟨C.band c (x, 0), hy⟩, a))
    (fun h => ha (C.cut.collar_mem_surface_iff.1 h)) hs p
    ((C.cut.fibrePath ⟨C.band c (x, 0), hy⟩ 0 a).cast
      (C.cut.collar_zero ⟨C.band c (x, 0), hy⟩).symm rfl)
    (bandSegment (C.isAnnularBand c) x a) fun t => by
      show C.cut.collar (_, _) = _
      rw [cut_collar_band]
      rfl
  constructor <;> intro h
  · exact key.trans ((C.vertex_band c x a hy hs p).1 h)
  · exact key.trans ((C.vertex_band c x a hy hs p).2 h)

theorem lift_vertex_minus (P : Piece x₀ C.cut.surface) :
    Piece.lift C.vertex (C.cut.minus P) = (Piece.lift C.edge P).1 :=
  (C.lift_vertex_side _ P).1 (by norm_num)

theorem lift_vertex_plus (P : Piece x₀ C.cut.surface) :
    Piece.lift C.vertex (C.cut.plus P) = (Piece.lift C.edge P).2 :=
  (C.lift_vertex_side _ P).2 one_pos

theorem adj_lift_edge (P : Piece x₀ C.cut.surface) :
    T.Adj (Piece.lift C.edge P).1 (Piece.lift C.edge P).2 := by
  obtain ⟨y, hy, p, rfl⟩ := P.exists_of
  exact C.adj y hy p

end

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] [ConnectedSpace M]
  {V : Type*} {T : SimpleGraph V} {x₀ : M} [MulAction (FundamentalGroup M x₀) V]
  (C : DualCurves T x₀)

/-- Lifts of one essential circle with one edge are equal. -/
theorem eq_of_lift_edge_eq (o : ManifoldOrientation (𝓡 2) M)
    (hess : ∀ c, ¬ (C.coreLoop c).Homotopic (Path.refl _))
    (hcyc : ∀ u v, T.Adj u v → ∃ d : FundamentalGroup M x₀,
      ∀ g : FundamentalGroup M x₀, g • (u, v) = (u, v) → g ∈ Subgroup.zpowers d)
    {c : Fin C.card} {x y : ℝ} (p : Quotient x₀ (C.band c (x, 0)))
    (q : Quotient x₀ (C.band c (y, 0)))
    (h : C.edge.toFun _ (C.apply_zero_mem c x) p = C.edge.toFun _ (C.apply_zero_mem c y) q) :
    Piece.of (W := C.cut.surface) (C.apply_zero_mem c x) p =
      Piece.of (W := C.cut.surface) (C.apply_zero_mem c y) q := by
  have hP := C.injective_lift_edge o c (hess c) hcyc
    (a₁ := Piece.of (C.apply_zero_mem_core c x) p)
    (a₂ := Piece.of (C.apply_zero_mem_core c y) q) h
  obtain ⟨η, hη, he⟩ := Piece.of_eq_of_iff.1 hP
  exact Piece.of_eq_of_iff.2 ⟨η, fun t => C.core_subset_bandCores c (hη t), he⟩

end DualCurves

end Canon

end
