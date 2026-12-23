/-
The strips and the horizontal part of the central region of coordinates with links.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.CentralSides
import Canon.Lemmas.NormalSurfaces.Crushing.CoreMap
import Canon.Lemmas.NormalSurfaces.Crushing.OuterBands

/-!
# The strips and the horizontal part of the central region

For coordinates with links the points of the central region on the boundary of the outer set are
those on the sides of the cells at the corners, and those in the bundle of fibres of the same
margin are those on the sides along the edges.

## Main results

* `NormalSurfaces.IsFlatCoordinates.centralRegion_inter_outerBoundary`.
* `NormalSurfaces.IsFlatCoordinates.centralRegion_inter_bundle`.
-/

open Set NormalSurface TetrahedralGluing

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {x : τ × Fin 10 → ℕ} {q : τ → Option (Fin 3)}
  {η ε : ℝ} {t : τ} {y : stdSimplex ℝ (Fin 4)} (hx : IsFlatCoordinates g x)
  (hc : IsSquareChoice (withLinks x) q)

include hx hc

/-- The horizontal sides of a cell. -/
theorem IsFlatCoordinates.isOnSide_corner_iff_outerBoundary (hη : 0 < η) (hη' : η < 1 / 2)
    (hy : y ∈ centralCells (withLinks x) η ε t q) :
    toSpace g t y ∈ outerBoundary g x η ↔
      IsOnSide (withLinks x) η ε t q IsCornerSide IsCornerSide y := by
  have hy' := hy
  rcases hq : q t with _ | k
  · simp only [centralCells, hq, Option.elim] at hy'
    rw [hx.mk_mem_outerBoundary_iff_of_core hc hη hη' hq hy']
    simp only [IsOnSide, hq, Option.elim]
    exact ⟨fun ⟨a, ha⟩ => ⟨.inr (.inl a), trivial, ha⟩,
      fun ⟨i, hi, h⟩ => by rcases i with a | a | P <;> first | exact hi.elim | exact ⟨a, h⟩⟩
  · simp only [centralCells, hq, Option.elim, mem_iUnion] at hy'
    simp only [IsOnSide, hq, Option.elim]
    constructor
    · intro h
      obtain ⟨c, hyc⟩ := hy'
      obtain ⟨b, hb⟩ := (hx.mk_mem_outerBoundary_iff_of_prism hc hη hη' hq hyc).1 h
      exact ⟨c, hyc, .inr (.inl b), trivial, hb⟩
    · rintro ⟨c, hyc, i, hi, h⟩
      refine (hx.mk_mem_outerBoundary_iff_of_prism hc hη hη' hq hyc).2 ?_
      rcases i with a | a | P <;> first | exact hi.elim | exact ⟨a, h⟩

/-- The sides of a cell along the edges. -/
theorem IsFlatCoordinates.isOnSide_edge_iff_bundle (hm : IsMargin (withLinks x) η ε)
    (hy : y ∈ centralCells (withLinks x) η ε t q) :
    (Quot.mk g.Glued ⟨t, y⟩ : g.space) ∈ (crushFibres hx hc hm).bundle ↔
      IsOnSide (withLinks x) η ε t q IsEdgeSide IsEdgeSide y := by
  have key : (Quot.mk g.Glued ⟨t, y⟩ : g.space) ∈ (crushFibres hx hc hm).bundle ↔
      ∃ L : RimLabel τ, L.1 = t ∧ y ∈ sideRegion (withLinks x) q η ε L ∧
        sideMargin q L (y : Fin 4 → ℝ) = ε := by
    constructor
    · intro h
      obtain ⟨L, hLt, hL, hle⟩ := hx.exists_side_of_mem_centralCells hc hm hy h
      exact ⟨L, hLt, hL, hL.1.antisymm hle⟩
    · rintro ⟨L, rfl, hL, -⟩
      exact ⟨.inr L, y, hL, rfl⟩
  have hy' := hy
  rw [key]
  rcases hq : q t with _ | k
  · simp only [centralCells, hq, Option.elim] at hy'
    rw [exists_sideMargin_eq_iff_of_core hq hy']
    simp only [IsOnSide, hq, Option.elim]
    exact ⟨fun ⟨a, ha⟩ => ⟨.inr (.inr a), trivial, ha⟩,
      fun ⟨i, hi, h⟩ => by rcases i with a | a | P <;> first | exact hi.elim | exact ⟨P, h⟩⟩
  · simp only [centralCells, hq, Option.elim, mem_iUnion] at hy'
    simp only [IsOnSide, hq, Option.elim]
    constructor
    · intro h
      obtain ⟨c, hyc⟩ := hy'
      obtain ⟨b, hb⟩ :=
        (exists_sideMargin_eq_iff_of_prism hm.eta_pos hm.eps_pos (hc.ne_zero hq) hq hyc).1 h
      exact ⟨c, hyc, .inr (.inr b), trivial, hb⟩
    · rintro ⟨c, hyc, i, hi, h⟩
      refine (exists_sideMargin_eq_iff_of_prism hm.eta_pos hm.eps_pos (hc.ne_zero hq) hq hyc).2 ?_
      rcases i with a | a | P <;> first | exact hi.elim | exact ⟨P, h⟩

/-- **The horizontal part of the central region.** -/
theorem IsFlatCoordinates.centralRegion_inter_outerBoundary (hη : 0 < η) (hη' : η < 1 / 2) :
    centralRegion (withLinks x) η ε g q ∩ outerBoundary g x η =
      cornerSides g q (withLinks x) η ε := by
  ext z
  simp only [centralRegion, mem_inter_iff, mem_iUnion, mem_image]
  constructor
  · rintro ⟨⟨t, y, hy, rfl⟩, h⟩
    exact ⟨t, y, hy, (hx.isOnSide_corner_iff_outerBoundary hc hη hη' hy).1 h, rfl⟩
  · rintro ⟨t, y, hy, h, rfl⟩
    exact ⟨⟨t, y, hy, rfl⟩, (hx.isOnSide_corner_iff_outerBoundary hc hη hη' hy).2 h⟩

/-- **The strips of the central region.** -/
theorem IsFlatCoordinates.centralRegion_inter_bundle (hm : IsMargin (withLinks x) η ε) :
    centralRegion (withLinks x) η ε g q ∩ (crushFibres hx hc hm).bundle =
      stripSides g q (withLinks x) η ε := by
  ext z
  simp only [centralRegion, mem_inter_iff, mem_iUnion, mem_image]
  constructor
  · rintro ⟨⟨t, y, hy, rfl⟩, h⟩
    exact ⟨t, y, hy, (hx.isOnSide_edge_iff_bundle hc hm hy).1 h, rfl⟩
  · rintro ⟨t, y, hy, h, rfl⟩
    exact ⟨⟨t, y, hy, rfl⟩, (hx.isOnSide_edge_iff_bundle hc hm hy).2 h⟩

end NormalSurfaces
