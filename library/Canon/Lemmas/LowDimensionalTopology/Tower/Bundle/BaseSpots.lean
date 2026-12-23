/-
Spots of cells, and the marked points of the boundary on spots.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.BaseRuns
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.PatchVertices
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.ModelMarks

/-!
# Spots of cells

Each cell is a spot with that cell alone, and reading spots on cells undoes this.  So the marked
points of the boundary go to marked faces of a patched complex.

## Main definitions

* `LowDimensionalTopology.Tower.Bundle.FlagSurface.cellSpot`.

## Main results

* `LowDimensionalTopology.Tower.Bundle.FlagSurface.markedPoints_eq_image`, `exists_markedFaces`.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

namespace FlagSurface

variable {Φ : Type} {B : FlagSurface Φ}

/-- The spot of a cell alone. -/
def cellSpot : B.CellPoint → B.Spot
  | ⟨0, c⟩ => (some c, none, none)
  | ⟨1, c⟩ => (none, some c, none)
  | ⟨2, c⟩ => (none, none, some c)

theorem cellSpot_cellPoint (φ : Φ) :
    cellSpot (B.cellPoint φ 0) = (B.vertexPoint φ).1 ∧
      cellSpot (B.cellPoint φ 1) = (B.edgePoint none φ).1 :=
  ⟨rfl, rfl⟩

/-- A flag at a boundary edge is on the boundary. -/
theorem sf_eq_self_of_edge {φ ψ : Φ} (hψ : B.sf ψ = ψ) (h : B.cellOf 1 ψ = B.cellOf 1 φ) :
    B.sf φ = φ := by
  rcases B.flag_of_cellOf_one h with g | g | g | g <;> rw [g]
  · exact hψ
  · rw [← B.sv_sf, hψ]
  · rw [B.sf_sf, hψ]
  · rw [hψ, ← B.sv_sf, hψ]

variable [Fintype B.CellPoint] [DecidableEq B.CellPoint]

omit [DecidableEq B.CellPoint] in
theorem spotCells_cellSpot (p : B.CellPoint) : B.spotCells (cellSpot p) = {p} := by
  obtain ⟨k, c⟩ := p
  ext ⟨j, d⟩
  rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j with rfl | rfl | rfl <;>
    rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) k with rfl | rfl | rfl <;>
    simp [mem_spotCells, cellSpot, eq_comm]

omit [DecidableEq B.CellPoint] in
theorem cellSpot_injective : Function.Injective (cellSpot (B := B)) := fun p q h =>
  Finset.singleton_injective (by rw [← spotCells_cellSpot, h, spotCells_cellSpot])

variable [Fintype B.Spot] [DecidableEq B.Spot]

/-- Reading spots on cells undoes the spots of cells. -/
theorem spotMap_cellSpot (y : B.CellPoint → ℝ) :
    B.spotMap (pushWeights cellSpot y) = y := by
  funext p
  rw [spotMap_apply, Finset.sum_eq_single (cellSpot p)]
  · rw [spotCells_cellSpot, pushWeights_apply_of_injective cellSpot_injective]
    simp
  · intro g _ hg
    by_cases h : p ∈ B.spotCells g
    · suffices hz : pushWeights cellSpot y g = 0 by rw [hz, zero_mul]
      rw [pushWeights_eval]
      refine Finset.sum_eq_zero fun q _ => if_neg ?_
      rintro rfl
      rw [spotCells_cellSpot, Finset.mem_singleton] at h
      exact hg (h ▸ rfl)
    · simp [h]
  · simp

omit [Fintype B.CellPoint] [Fintype B.Spot] in
/-- The cells of a boundary flag as spots. -/
theorem image_cellSpot (φ : Φ) :
    ({B.cellPoint φ 0, B.cellPoint φ 1} : Finset B.CellPoint).image cellSpot =
      {(B.vertexPoint φ).1, (B.edgePoint none φ).1} := by
  simp [cellSpot_cellPoint]

/-- **The marked points of the boundary, on spots.** -/
theorem markedPoints_eq_image {C : Set B.CellPoint}
    (hsub : ∀ p ∈ C, ∃ φ, B.sf φ = φ ∧ (B.cellPoint φ 0 = p ∨ B.cellPoint φ 1 = p)) :
    B.markedPoints C = B.spotMap '' markedSpots C := by
  refine subset_antisymm ?_ ?_
  · rintro y ⟨hy, hC⟩
    obtain ⟨_, ⟨φ, rfl⟩, hyφ⟩ := mem_iUnion₂.1 hy
    have hface : y (B.cellPoint φ 2) = 0 := by_contra fun h => by
      obtain ⟨ψ, -, e | e⟩ := hsub _ (hC _ h) <;> simp [B.cellPoint_eq_iff] at e
    obtain ⟨ψ, hψ, hyψ⟩ : ∃ ψ, B.sf ψ = ψ ∧
        y ∈ weightsOn ({B.cellPoint ψ 0, B.cellPoint ψ 1} : Finset B.CellPoint) := by
      by_cases h : y (B.cellPoint φ 1) = 0
      · obtain ⟨k, hk⟩ := BaseModel.exists_cellPoint_ne_zero hyφ
        obtain rfl : k = 0 := by
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
          exacts [rfl, absurd h hk, absurd hface hk]
        obtain ⟨ψ, hψ, e | e⟩ := hsub _ (hC _ hk)
        · refine ⟨ψ, hψ, hyφ.1, hyφ.2.1, fun p hp => ?_⟩
          by_contra hne
          obtain ⟨j, rfl⟩ := BaseModel.exists_of_ne_zero hyφ hne
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
          exacts [hp (by simp [e]), hne h, hne hface]
        · simp [B.cellPoint_eq_iff] at e
      · obtain ⟨ψ, hψ, e | e⟩ := hsub _ (hC _ h)
        · simp [B.cellPoint_eq_iff] at e
        refine ⟨φ, sf_eq_self_of_edge hψ (B.cellPoint_eq_iff.1 e).2, hyφ.1, hyφ.2.1,
          fun p hp => ?_⟩
        by_contra hne
        obtain ⟨j, rfl⟩ := BaseModel.exists_of_ne_zero hyφ hne
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
        exacts [hp (by simp), hp (by simp), hne hface]
    refine ⟨pushWeights cellSpot y, ⟨ψ, hψ, ?_, fun h => ?_, fun h => ?_⟩, spotMap_cellSpot y⟩
    · rw [← image_cellSpot]
      exact pushWeights_mem _ hyψ
    · refine hC (B.cellPoint ψ 0) ?_
      rwa [← (cellSpot_cellPoint ψ).1, pushWeights_apply_of_injective cellSpot_injective] at h
    · refine hC (B.cellPoint ψ 1) ?_
      rwa [← (cellSpot_cellPoint ψ).2, pushWeights_apply_of_injective cellSpot_injective] at h
  · rintro _ ⟨z, ⟨φ, hφ, hz, h0, h1⟩, rfl⟩
    rw [← image_cellSpot, ← image_pushWeights cellSpot_injective.injOn] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    rw [← (cellSpot_cellPoint φ).1, pushWeights_apply_of_injective cellSpot_injective] at h0
    rw [← (cellSpot_cellPoint φ).2, pushWeights_apply_of_injective cellSpot_injective] at h1
    rw [spotMap_cellSpot]
    refine ⟨BaseModel.mem_space_of_flag (φ := φ) ⟨hy.1, hy.2.1, fun p hp => hy.2.2 p fun h => ?_⟩,
      fun p hp => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl
      exacts [hp (B.mem_flagCells.2 ⟨0, rfl⟩), hp (B.mem_flagCells.2 ⟨1, rfl⟩)]
    · have := by_contra fun h => hp (hy.2.2 p h)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      exacts [h0 hp, h1 hp]

variable [DecidableEq B.Point] {N : Type} [Fintype N] [DecidableEq N]
  {l : N → List B.Point} {P : Set B.Spot}

/-- **Marked points of the boundary go to faces of the patched complex.** -/
theorem exists_markedFaces {T F : Set (B.Cell 1)} (hl : IsGluedLists Prod.fst l P)
    {pos : B.Spot → B.Spot → ℝ} {place : N → B.Point → B.Point → ℝ}
    (hp : IsPlacing Prod.fst l P pos place)
    (hside : ∀ φ, B.sf φ = φ →
      {(B.vertexPoint φ).1, (B.edgePoint none φ).1} ∈ geoSides Prod.fst l)
    (hvertex : ∀ s ∈ geoSides Prod.fst l, ∀ v : B.Cell 0, (some v, none, none) ∈ s →
      ∃ φ, B.sf φ = φ ∧ B.cellOf 0 φ = v ∧ s = {(B.vertexPoint φ).1, (B.edgePoint none φ).1})
    (hforest : ∀ s ∈ geoSides Prod.fst l, ∀ φ, B.sf φ = φ → (B.edgePoint none φ).1 ∈ s →
      B.cellOf 1 φ ∈ F → ∃ ψ, B.sf ψ = ψ ∧ B.cellOf 1 ψ = B.cellOf 1 φ ∧
        s = {(B.vertexPoint ψ).1, (B.edgePoint none ψ).1})
    (hT : ∀ φ, B.cellOf 1 φ ∈ T → B.sf φ ≠ φ)
    (hcut : ∀ φ, B.cellOf 1 φ ∉ T → B.cellOf 1 φ ∉ F → (B.edgePoint none φ).1 ∈ P)
    {U : Finset ((N × Option B.Point) ⊕ B.Spot)} (hU : ∀ μ ∈ patchTriangles Prod.fst l P, μ ⊆ U)
    {vtx : B.Spot → U} (hvtx : ∀ g, Sum.inr g ∈ U → (vtx g).1 = Sum.inr g)
    {m : (B.CellPoint → ℝ) → (N × Option B.Point) ⊕ B.Spot → ℝ}
    (hm : ∀ s ∈ geoSides Prod.fst l, ∀ z ∈ weightsOn s, m (B.spotMap z) =
      Sum.elim (0 : N × Option B.Point → ℝ) (Fintype.linearCombination ℝ pos z))
    {C : Set B.CellPoint}
    (hsub : ∀ p ∈ C, ∃ φ, B.sf φ = φ ∧ (B.cellPoint φ 0 = p ∨ B.cellPoint φ 1 = p))
    (hC : ∀ φ, B.sf φ = φ → (B.vertexPoint φ).1 ∉ P → (B.edgePoint none φ).1 ∉ P →
      (B.cellPoint φ 0 ∈ C ↔ B.cellPoint φ 1 ∈ C)) :
    ∃ G : Finset (Finset U),
      (∀ e ∈ G, ∃ μ ∈ patchTriangles Prod.fst l P, ∀ w ∈ e, w.1 ∈ μ) ∧
      (fun x => restrictWeights U (m x)) '' B.markedPoints C = trianglesSpace ↑G := by
  classical
  obtain ⟨E, hE, himg⟩ :=
    exists_markedEdges T F hl hp hside hvertex hforest hT hcut (C := C) hC
  have hEU : ∀ e ∈ E, ∃ μ ∈ patchTriangles Prod.fst l P, ∀ g ∈ e, Sum.inr g ∈ μ := fun e he => by
    obtain ⟨t, a, b, hab, hsub'⟩ := hE e he
    obtain ⟨μ, hμ, h1, h2⟩ := exists_patchTriangle_of_side hab
    refine ⟨μ, hμ, fun g hg => ?_⟩
    rcases Finset.mem_insert.1 (hsub' hg) with rfl | h
    exacts [h1, Finset.mem_singleton.1 h ▸ h2]
  refine ⟨(E.toFinite.image fun e => e.image vtx).toFinset, fun e he => ?_, ?_⟩
  · obtain ⟨e, he', rfl⟩ := (Set.Finite.mem_toFinset _).1 he
    obtain ⟨μ, hμ, hmem⟩ := hEU e he'
    refine ⟨μ, hμ, fun w hw => ?_⟩
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hw
    rw [hvtx g (hU μ hμ (hmem g hg))]
    exact hmem g hg
  rw [Set.Finite.coe_toFinset, ← image_trianglesSpace fun e he g hg g' hg' h => by
      obtain ⟨μ, hμ, hmem⟩ := hEU e he
      have := congrArg Subtype.val h
      rw [hvtx g (hU μ hμ (hmem g hg)), hvtx g' (hU μ hμ (hmem g' hg'))] at this
      exact Sum.inr_injective this,
    ← himg, markedPoints_eq_image hsub, image_image, image_image]
  refine image_congr fun z hz => ?_
  obtain ⟨φ, hφ, hzφ, -, -⟩ := id hz
  rw [hm _ (hside φ hφ) z hzφ]
  refine restrictWeights_elim fun g hg => ?_
  obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 (himg.subset ⟨z, hz, rfl⟩)
  obtain ⟨μ, hμ, hmem⟩ := hEU e he
  exact hvtx g (hU μ hμ (hmem g (by_contra fun h => hg (hze.2.2 g h))))

end FlagSurface

end LowDimensionalTopology.Tower.Bundle
