/-
The cut of every flag into three triangles.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.BaseModel
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.BasePoints

/-!
# The refined flags

Without owners, the points of the two fans at a flag are its three cells, the middle between
vertex and face, and one middle on the edge side: at an edge of the dual forest that between
vertex and edge, at another that between edge and face.  The two fans cut the triangle of the flag
into three.  Reading each point as the mean of its cells carries these triangles one to one onto
the triangles of the flags.

## Main definitions

* `LowDimensionalTopology.Tower.Bundle.FlagSurface.spotMap`, `FlagSurface.refinedFaces`.

## Main results

* `LowDimensionalTopology.Tower.Bundle.FlagSurface.bijOn_spotMap`.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

/-- Five weights on a cut triangle are known from the three weights they give. -/
theorem cutWeights_unique {u m e w k u' m' e' w' k' : ℝ}
    (h : 0 ≤ u ∧ 0 ≤ m ∧ 0 ≤ e ∧ 0 ≤ w ∧ 0 ≤ k)
    (h' : 0 ≤ u' ∧ 0 ≤ m' ∧ 0 ≤ e' ∧ 0 ≤ w' ∧ 0 ≤ k')
    (p : (e = 0 ∧ w = 0) ∨ (e = 0 ∧ u = 0) ∨ (u = 0 ∧ k = 0))
    (p' : (e' = 0 ∧ w' = 0) ∨ (e' = 0 ∧ u' = 0) ∨ (u' = 0 ∧ k' = 0))
    (hA : u + m / 2 + k / 2 = u' + m' / 2 + k' / 2) (hB : e + m / 2 = e' + m' / 2)
    (hC : w + k / 2 = w' + k' / 2) :
    u = u' ∧ m = m' ∧ e = e' ∧ w = w' ∧ k = k' := by
  rcases p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases p' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Three weights come from five on a cut triangle. -/
theorem exists_cutWeights {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∃ u m e w k : ℝ, (0 ≤ u ∧ 0 ≤ m ∧ 0 ≤ e ∧ 0 ≤ w ∧ 0 ≤ k) ∧
      ((e = 0 ∧ w = 0) ∨ (e = 0 ∧ u = 0) ∨ (u = 0 ∧ k = 0)) ∧
      A = u + m / 2 + k / 2 ∧ B = e + m / 2 ∧ C = w + k / 2 := by
  rcases le_total A B with h | h
  · exact ⟨0, 2 * A, B - A, C, 0, ⟨le_rfl, by linarith, by linarith, hC, le_rfl⟩,
      .inr (.inr ⟨rfl, rfl⟩), by ring, by ring, by ring⟩
  rcases le_total (A - B) C with h' | h'
  · exact ⟨0, 2 * B, 0, C - (A - B), 2 * (A - B),
      ⟨le_rfl, by linarith, le_rfl, by linarith, by linarith⟩,
      .inr (.inl ⟨rfl, rfl⟩), by ring, by ring, by ring⟩
  · exact ⟨A - B - C, 2 * B, 0, 0, 2 * C,
      ⟨by linarith, by linarith, le_rfl, le_rfl, by linarith⟩,
      .inl ⟨rfl, rfl⟩, by ring, by ring, by ring⟩

namespace FlagSurface

variable {Φ : Type} (B : FlagSurface Φ)

/-- A point without its owner. -/
abbrev Spot : Type :=
  Option (B.Cell 0) × Option (B.Cell 1) × Option (B.Cell 2)

variable [Fintype B.CellPoint] [DecidableEq B.CellPoint]

open scoped Classical in
/-- The cells of a point. -/
def spotCells (g : B.Spot) : Finset B.CellPoint :=
  Finset.univ.filter fun p => match p with
    | ⟨0, c⟩ => g.1 = some c
    | ⟨1, c⟩ => g.2.1 = some c
    | ⟨2, c⟩ => g.2.2 = some c

variable [Fintype B.Spot] [DecidableEq B.Spot]

/-- Weights on points read on cells. -/
def spotMap : (B.Spot → ℝ) →ₗ[ℝ] (B.CellPoint → ℝ) :=
  ∑ g, (LinearMap.proj (R := ℝ) g).smulRight
    fun p => if p ∈ B.spotCells g then ((B.spotCells g).card : ℝ)⁻¹ else 0

variable [DecidableEq B.Point] (T F : Set (B.Cell 1))

/-- The triangles of both fans at a flag, without owners. -/
def refinedFaces : Set (Finset B.Spot) :=
  ⋃ φ, (fun σ => σ.image Prod.fst) '' ((B.vertexFan T F (B.cellOf 0 φ)).flagTriangles φ ∪
    (B.faceFan T (B.cellOf 2 φ)).flagTriangles φ)

open scoped Classical in
/-- The cell of the flag at the far end of the middle of its edge. -/
def outerSpot (φ : Φ) : B.Spot :=
  if B.cellOf 1 φ ∈ T then (B.vertexPoint φ).1 else (B.facePoint φ).1

open scoped Classical in
/-- The middle on the side of the edge. -/
def pairSpot (φ : Φ) : B.Spot :=
  if B.cellOf 1 φ ∈ T then (B.vertexMid φ).1 else (B.edgeMid none φ).1

open scoped Classical in
/-- The cell of the flag opposite that middle. -/
def oppSpot (φ : Φ) : B.Spot :=
  if B.cellOf 1 φ ∈ T then (B.facePoint φ).1 else (B.vertexPoint φ).1

open scoped Classical in
/-- The cell at the far end of the middle of the edge. -/
def outerCell (φ : Φ) : B.CellPoint :=
  if B.cellOf 1 φ ∈ T then ⟨0, B.cellOf 0 φ⟩ else ⟨2, B.cellOf 2 φ⟩

open scoped Classical in
/-- The cell opposite that middle. -/
def oppCell (φ : Φ) : B.CellPoint :=
  if B.cellOf 1 φ ∈ T then ⟨2, B.cellOf 2 φ⟩ else ⟨0, B.cellOf 0 φ⟩

/-- The five points at a flag. -/
def flagSpots (φ : Φ) : Finset B.Spot :=
  {B.outerSpot T φ, B.pairSpot T φ, (B.edgePoint none φ).1, B.oppSpot T φ, (B.cornerMid φ).1}

variable {B T F}

omit [Fintype B.Spot] [DecidableEq B.Spot] [DecidableEq B.Point] [Fintype B.CellPoint] in
theorem flagCells_eq (φ : Φ) :
    B.flagCells φ = {B.outerCell T φ, ⟨1, B.cellOf 1 φ⟩, B.oppCell T φ} := by
  unfold flagCells outerCell oppCell
  split_ifs <;> ext p <;> simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

omit [Fintype B.Spot] [DecidableEq B.Spot] [DecidableEq B.Point] [DecidableEq B.CellPoint] in
theorem mem_spotCells {g : B.Spot} :
    (∀ c, (⟨0, c⟩ : B.CellPoint) ∈ B.spotCells g ↔ g.1 = some c) ∧
      (∀ c, (⟨1, c⟩ : B.CellPoint) ∈ B.spotCells g ↔ g.2.1 = some c) ∧
      ∀ c, (⟨2, c⟩ : B.CellPoint) ∈ B.spotCells g ↔ g.2.2 = some c := by
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_⟩ <;> simp [spotCells]

omit [Fintype B.Spot] [DecidableEq B.Spot] [DecidableEq B.Point] in
/-- The cells of the five points. -/
theorem spotCells_flag (φ : Φ) :
    B.spotCells (B.outerSpot T φ) = {B.outerCell T φ} ∧
      B.spotCells (B.pairSpot T φ) = {B.outerCell T φ, ⟨1, B.cellOf 1 φ⟩} ∧
      B.spotCells (B.edgePoint none φ).1 = {⟨1, B.cellOf 1 φ⟩} ∧
      B.spotCells (B.oppSpot T φ) = {B.oppCell T φ} ∧
      B.spotCells (B.cornerMid φ).1 = {B.outerCell T φ, B.oppCell T φ} := by
  by_cases hT : B.cellOf 1 φ ∈ T <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext ⟨k, c⟩ <;>
    rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) k with rfl | rfl | rfl <;>
    simp [mem_spotCells, outerSpot, pairSpot, oppSpot, outerCell, oppCell, vertexPoint, facePoint,
      vertexMid, edgeMid, edgePoint, cornerMid, hT, eq_comm]

omit [Fintype B.Spot] [DecidableEq B.Spot] [DecidableEq B.Point] [Fintype B.CellPoint]
  [DecidableEq B.CellPoint] in
/-- The three cells are different. -/
theorem cells_ne (φ : Φ) :
    B.outerCell T φ ≠ ⟨1, B.cellOf 1 φ⟩ ∧ B.oppCell T φ ≠ ⟨1, B.cellOf 1 φ⟩ ∧
      B.outerCell T φ ≠ B.oppCell T φ := by
  unfold outerCell oppCell
  split_ifs <;> simp

omit [Fintype B.Spot] [DecidableEq B.Point] in
/-- A point of the five with its cells in a flag is one of the five of that flag. -/
theorem mem_flagSpots_of_subset {φ ψ : Φ} {g : B.Spot} (hg : g ∈ B.flagSpots T φ)
    (hsub : B.spotCells g ⊆ B.flagCells ψ) : g ∈ B.flagSpots T ψ := by
  by_cases hT : B.cellOf 1 φ ∈ T <;> by_cases hT' : B.cellOf 1 ψ ∈ T <;>
    simp only [flagSpots, outerSpot, pairSpot, oppSpot, hT, hT', if_true, if_false,
      Finset.mem_insert, Finset.mem_singleton] at hg ⊢ <;>
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
    simp [vertexPoint, facePoint, vertexMid, edgeMid, edgePoint, cornerMid, Finset.subset_iff,
      Sigma.forall, Fin.forall_fin_succ, mem_spotCells, flagCells] at hsub ⊢ <;>
    grind

omit [Fintype B.CellPoint] [DecidableEq B.CellPoint] [Fintype B.Spot] in
/-- The triangles at a flag. -/
theorem image_flagTriangles (φ : Φ) :
    (fun σ => σ.image Prod.fst) '' ((B.vertexFan T F (B.cellOf 0 φ)).flagTriangles φ ∪
        (B.faceFan T (B.cellOf 2 φ)).flagTriangles φ) =
      ({{B.outerSpot T φ, B.pairSpot T φ, (B.cornerMid φ).1},
        {B.pairSpot T φ, (B.cornerMid φ).1, B.oppSpot T φ},
        {B.pairSpot T φ, (B.edgePoint none φ).1, B.oppSpot T φ}} : Set (Finset B.Spot)) := by
  have hrev : ∀ a b c : B.Spot, ({a, b, c} : Finset B.Spot) = {c, b, a} := fun a b c => by
    ext g
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hrot : ∀ a b c : B.Spot, ({a, b, c} : Finset B.Spot) = {b, c, a} := fun a b c => by
    ext g
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  ext s
  by_cases hT : B.cellOf 1 φ ∈ T <;>
    simp only [FanData.flagTriangles, vertexFan, faceFan, hT, if_true, if_false, image_union,
      image_insert_eq, image_singleton, Finset.image_insert, Finset.image_singleton, outerSpot,
      pairSpot, oppSpot, vertexPoint, facePoint, vertexMid, edgeMid, edgePoint, cornerMid,
      mem_union, mem_insert_iff, mem_singleton_iff]
  · rw [hrev (none, none, some (B.cellOf 2 φ)) (none, some (B.cellOf 1 φ), none) _,
      hrot (none, none, some (B.cellOf 2 φ)) _ _]
    tauto
  · rw [hrev (some (B.cellOf 0 φ), none, none) (none, some (B.cellOf 1 φ), none) _,
      hrot (some (B.cellOf 0 φ), none, none) _ _]
    tauto

omit [Fintype B.CellPoint] [DecidableEq B.CellPoint] [Fintype B.Spot] [DecidableEq B.Point] in
/-- A triangle at a flag has no two points of another flag that its cut keeps apart. -/
theorem apart {φ : Φ} (ψ : Φ) {τ : Finset B.Spot}
    (hτ : τ = {B.outerSpot T φ, B.pairSpot T φ, (B.cornerMid φ).1} ∨
      τ = {B.pairSpot T φ, (B.cornerMid φ).1, B.oppSpot T φ} ∨
      τ = {B.pairSpot T φ, (B.edgePoint none φ).1, B.oppSpot T φ}) :
    ((B.edgePoint none ψ).1 ∉ τ ∧ B.oppSpot T ψ ∉ τ) ∨
      ((B.edgePoint none ψ).1 ∉ τ ∧ B.outerSpot T ψ ∉ τ) ∨
      (B.outerSpot T ψ ∉ τ ∧ (B.cornerMid ψ).1 ∉ τ) := by
  by_cases hT : B.cellOf 1 φ ∈ T <;> by_cases hT' : B.cellOf 1 ψ ∈ T <;>
    rcases hτ with rfl | rfl | rfl <;>
    simp [outerSpot, pairSpot, oppSpot, vertexPoint, facePoint, vertexMid, edgeMid, edgePoint,
      cornerMid, hT, hT'] <;>
    grind

omit [DecidableEq B.Point] [DecidableEq B.Spot] in
theorem spotMap_apply (x : B.Spot → ℝ) (p : B.CellPoint) :
    B.spotMap x p =
      ∑ g, x g * if p ∈ B.spotCells g then ((B.spotCells g).card : ℝ)⁻¹ else 0 := by
  simp [spotMap]

omit [DecidableEq B.Point] [DecidableEq B.Spot] in
/-- A point with weight has its cells where the cells have weight. -/
theorem spotCells_subset_of_spotMap {φ : Φ} {x : B.Spot → ℝ} (hx : ∀ g, 0 ≤ x g)
    (h : B.spotMap x ∈ weightsOn (B.flagCells φ)) {g : B.Spot} (hg : x g ≠ 0) :
    B.spotCells g ⊆ B.flagCells φ := by
  intro p hp
  by_contra hn
  have h0 := h.2.2 p hn
  rw [spotMap_apply, Finset.sum_eq_zero_iff_of_nonneg fun g' _ =>
    mul_nonneg (hx g') (by split_ifs <;> positivity)] at h0
  have := h0 g (Finset.mem_univ g)
  rw [if_pos hp] at this
  exact mul_ne_zero hg
    (inv_ne_zero (Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨p, hp⟩).ne')) this

omit [DecidableEq B.Point] in
/-- The weights of five points read on the cells of their flag. -/
theorem spotMap_flag {φ : Φ} {x : B.Spot → ℝ} (hx : ∀ g ∉ B.flagSpots T φ, x g = 0) :
    B.spotMap x (B.outerCell T φ) = x (B.outerSpot T φ) + x (B.pairSpot T φ) / 2 +
        x (B.cornerMid φ).1 / 2 ∧
      B.spotMap x ⟨1, B.cellOf 1 φ⟩ = x (B.edgePoint none φ).1 + x (B.pairSpot T φ) / 2 ∧
      B.spotMap x (B.oppCell T φ) = x (B.oppSpot T φ) + x (B.cornerMid φ).1 / 2 ∧
      (∀ p ∉ B.flagCells φ, B.spotMap x p = 0) ∧
      ∑ g, x g = x (B.outerSpot T φ) + x (B.pairSpot T φ) + x (B.edgePoint none φ).1 +
        x (B.oppSpot T φ) + x (B.cornerMid φ).1 := by
  obtain ⟨n₁, n₂, n₃⟩ := cells_ne (T := T) φ
  obtain ⟨c₁, c₂, c₃, c₄, c₅⟩ := spotCells_flag (T := T) φ
  have hexp : ∀ f : B.Spot → ℝ, ∑ g, x g * f g =
      x (B.outerSpot T φ) * f (B.outerSpot T φ) + (x (B.pairSpot T φ) * f (B.pairSpot T φ) +
      (x (B.edgePoint none φ).1 * f (B.edgePoint none φ).1 + (x (B.oppSpot T φ) *
      f (B.oppSpot T φ) + x (B.cornerMid φ).1 * f (B.cornerMid φ).1))) := by
    intro f
    rw [← Finset.sum_subset (Finset.subset_univ (B.flagSpots T φ))
      fun g _ hg => by simp [hx g hg], flagSpots]
    by_cases hT : B.cellOf 1 φ ∈ T <;>
      (rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
        Finset.sum_singleton] <;>
        simp [outerSpot, pairSpot, oppSpot, vertexPoint, facePoint, vertexMid, edgeMid, edgePoint,
          cornerMid, hT])
  refine ⟨?_, ?_, ?_, fun p hp => ?_, ?_⟩
  · rw [spotMap_apply, hexp, c₁, c₂, c₃, c₄, c₅]
    simp [n₁, n₃, Finset.card_pair n₁, Finset.card_pair n₃]
    ring
  · rw [spotMap_apply, hexp, c₁, c₂, c₃, c₄, c₅]
    simp [n₁.symm, n₂.symm, Finset.card_pair n₁]
    ring
  · rw [spotMap_apply, hexp, c₁, c₂, c₃, c₄, c₅]
    simp [n₂, n₃.symm, Finset.card_pair n₃]
    ring
  · rw [flagCells_eq (T := T), Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
      not_or, not_or] at hp
    rw [spotMap_apply, hexp, c₁, c₂, c₃, c₄, c₅]
    simp [hp.1, hp.2.1, hp.2.2]
  · simpa [add_assoc] using hexp fun _ => 1

omit [Fintype B.CellPoint] [DecidableEq B.CellPoint] [Fintype B.Spot] in
/-- A triangle at a flag is among its five points. -/
theorem exists_of_mem_refined {φ : Φ} {σ : Finset B.Point}
    (hσ : σ ∈ (B.vertexFan T F (B.cellOf 0 φ)).flagTriangles φ ∪
      (B.faceFan T (B.cellOf 2 φ)).flagTriangles φ) :
    (σ.image Prod.fst = {B.outerSpot T φ, B.pairSpot T φ, (B.cornerMid φ).1} ∨
      σ.image Prod.fst = {B.pairSpot T φ, (B.cornerMid φ).1, B.oppSpot T φ} ∨
      σ.image Prod.fst = {B.pairSpot T φ, (B.edgePoint none φ).1, B.oppSpot T φ}) ∧
      σ.image Prod.fst ⊆ B.flagSpots T φ := by
  have h : σ.image Prod.fst ∈ ({{B.outerSpot T φ, B.pairSpot T φ, (B.cornerMid φ).1},
      {B.pairSpot T φ, (B.cornerMid φ).1, B.oppSpot T φ},
      {B.pairSpot T φ, (B.edgePoint none φ).1, B.oppSpot T φ}} : Set (Finset B.Spot)) :=
    (image_flagTriangles (T := T) (F := F) φ).subset (mem_image_of_mem _ hσ)
  refine ⟨h, ?_⟩
  rcases h with h | h | h <;> rw [h] <;> simp [flagSpots, Finset.insert_subset_iff]

/-- Weights on a triangle at a flag go to weights on the flag. -/
theorem spotMap_mem_weightsOn {φ : Φ} {σ : Finset B.Point}
    (hσ : σ ∈ (B.vertexFan T F (B.cellOf 0 φ)).flagTriangles φ ∪
      (B.faceFan T (B.cellOf 2 φ)).flagTriangles φ) {x : B.Spot → ℝ}
    (hx : x ∈ weightsOn (σ.image Prod.fst)) : B.spotMap x ∈ weightsOn (B.flagCells φ) := by
  obtain ⟨-, hsub⟩ := exists_of_mem_refined hσ
  obtain ⟨h0, h1, hz⟩ := hx
  obtain ⟨eA, eB, eC, hoff, hsum⟩ := spotMap_flag (T := T) (φ := φ)
    fun g hg => hz g fun hg' => hg (hsub hg')
  refine ⟨fun p => ?_, ?_, hoff⟩
  · rw [spotMap_apply]
    exact Finset.sum_nonneg fun g _ => mul_nonneg (h0 g) (by split_ifs <;> positivity)
  · obtain ⟨n₁, n₂, n₃⟩ := cells_ne (T := T) φ
    rw [← Finset.sum_subset (Finset.subset_univ (B.flagCells φ)) fun p _ hp => hoff p hp,
      flagCells_eq (T := T), Finset.sum_insert (by simp [n₁, n₃]),
      Finset.sum_pair n₂.symm, eA, eB, eC]
    linarith

variable (B T F) in
/-- **The refined flags are carried onto the flags.** -/
theorem bijOn_spotMap :
    BijOn B.spotMap (trianglesSpace (B.refinedFaces T F))
      (trianglesSpace (range B.flagCells)) := by
  have hread : ∀ x ∈ trianglesSpace (B.refinedFaces T F), ∃ φ, ∃ σ,
      σ ∈ (B.vertexFan T F (B.cellOf 0 φ)).flagTriangles φ ∪
        (B.faceFan T (B.cellOf 2 φ)).flagTriangles φ ∧ x ∈ weightsOn (σ.image Prod.fst) :=
    fun x hx => by
      obtain ⟨τ, hτ, hxτ⟩ := mem_iUnion₂.1 hx
      obtain ⟨φ, σ, hσ, rfl⟩ := mem_iUnion.1 hτ
      exact ⟨φ, σ, hσ, hxτ⟩
  have hnorm : ∀ x ∈ trianglesSpace (B.refinedFaces T F), ∀ ψ,
      B.spotMap x ∈ weightsOn (B.flagCells ψ) → (∀ g ∉ B.flagSpots T ψ, x g = 0) ∧
        ((x (B.edgePoint none ψ).1 = 0 ∧ x (B.oppSpot T ψ) = 0) ∨
          (x (B.edgePoint none ψ).1 = 0 ∧ x (B.outerSpot T ψ) = 0) ∨
          (x (B.outerSpot T ψ) = 0 ∧ x (B.cornerMid ψ).1 = 0)) := fun x hx ψ hψ => by
    obtain ⟨φ, σ, hσ, h0, -, hz⟩ := hread x hx
    obtain ⟨hform, hsub⟩ := exists_of_mem_refined hσ
    refine ⟨fun g hg => by_contra fun hne => hg (mem_flagSpots_of_subset
      (hsub (by_contra fun g' => hne (hz g g'))) (spotCells_subset_of_spotMap h0 hψ hne)), ?_⟩
    exact (apart ψ hform).imp (And.imp (hz _) (hz _))
      (Or.imp (And.imp (hz _) (hz _)) (And.imp (hz _) (hz _)))
  refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun z hz => ?_⟩
  · obtain ⟨φ, σ, hσ, hxσ⟩ := hread x hx
    exact mem_iUnion₂.2 ⟨_, mem_range_self φ, spotMap_mem_weightsOn hσ hxσ⟩
  · obtain ⟨φ, σ, hσ, hxσ⟩ := hread x hx
    obtain ⟨ψ, τ, hτ, hyτ⟩ := hread y hy
    have hψ := spotMap_mem_weightsOn hτ hyτ
    obtain ⟨xoff, px⟩ := hnorm x hx ψ (hxy ▸ hψ)
    obtain ⟨yoff, py⟩ := hnorm y hy ψ hψ
    obtain ⟨xA, xB, xC, -, -⟩ := spotMap_flag xoff
    obtain ⟨yA, yB, yC, -, -⟩ := spotMap_flag yoff
    rw [hxy] at xA xB xC
    obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := cutWeights_unique
      ⟨hxσ.1 _, hxσ.1 _, hxσ.1 _, hxσ.1 _, hxσ.1 _⟩
      ⟨hyτ.1 _, hyτ.1 _, hyτ.1 _, hyτ.1 _, hyτ.1 _⟩ px py
      (xA.symm.trans yA) (xB.symm.trans yB) (xC.symm.trans yC)
    funext g
    by_cases hg : g ∈ B.flagSpots T ψ
    · simp only [flagSpots, Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl
      exacts [e₁, e₂, e₃, e₄, e₅]
    · rw [xoff g hg, yoff g hg]
  · obtain ⟨_, ⟨φ, rfl⟩, hzσ⟩ := mem_iUnion₂.1 hz
    obtain ⟨u, m, e, w, k, ⟨hu, hm, he, hw, hk⟩, hcase, hA, hB, hC⟩ := exists_cutWeights
      (hzσ.1 (B.outerCell T φ)) (hzσ.1 ⟨1, B.cellOf 1 φ⟩) (hzσ.1 (B.oppCell T φ))
    set x : B.Spot → ℝ := Pi.single (B.outerSpot T φ) u + Pi.single (B.pairSpot T φ) m +
      Pi.single (B.edgePoint none φ).1 e + Pi.single (B.oppSpot T φ) w +
      Pi.single (B.cornerMid φ).1 k with hxdef
    have hval : x (B.outerSpot T φ) = u ∧ x (B.pairSpot T φ) = m ∧
        x (B.edgePoint none φ).1 = e ∧ x (B.oppSpot T φ) = w ∧ x (B.cornerMid φ).1 = k := by
      by_cases hT : B.cellOf 1 φ ∈ T <;>
        simp [hxdef, outerSpot, pairSpot, oppSpot, vertexPoint, facePoint,
          vertexMid, edgeMid, edgePoint, cornerMid, hT]
    obtain ⟨v₁, v₂, v₃, v₄, v₅⟩ := hval
    have hoff : ∀ g ∉ B.flagSpots T φ, x g = 0 := fun g hg => by
      simp only [flagSpots, Finset.mem_insert, Finset.mem_singleton, not_or] at hg
      simp [hxdef, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2]
    obtain ⟨xA, xB, xC, xoff, xsum⟩ := spotMap_flag hoff
    rw [v₁, v₂, v₅] at xA
    rw [v₂, v₃] at xB
    rw [v₄, v₅] at xC
    have h1 : ∑ g, x g = 1 := by
      obtain ⟨n₁, n₂, n₃⟩ := cells_ne (T := T) φ
      rw [xsum, v₁, v₂, v₃, v₄, v₅, ← hzσ.2.1, ← Finset.sum_subset
        (Finset.subset_univ (B.flagCells φ)) fun p _ hp => hzσ.2.2 p hp,
        flagCells_eq (T := T), Finset.sum_insert (by simp [n₁, n₃]), Finset.sum_pair n₂.symm,
        hA, hB, hC]
      ring
    have h0 : ∀ g, 0 ≤ x g := fun g => by
      simp only [hxdef, Pi.add_apply, Pi.single_apply]
      split_ifs <;> positivity
    refine ⟨x, ?_, funext fun p => ?_⟩
    · have key : ∀ s, s ∈ ({{B.outerSpot T φ, B.pairSpot T φ, (B.cornerMid φ).1},
          {B.pairSpot T φ, (B.cornerMid φ).1, B.oppSpot T φ},
          {B.pairSpot T φ, (B.edgePoint none φ).1, B.oppSpot T φ}} : Set (Finset B.Spot)) →
          (∀ g ∈ B.flagSpots T φ, g ∉ s → x g = 0) → x ∈ trianglesSpace (B.refinedFaces T F) :=
        fun s hs hzero => mem_iUnion₂.2 ⟨s,
          mem_iUnion.2 ⟨φ, (image_flagTriangles (T := T) (F := F) φ).superset hs⟩,
          h0, h1, fun g hg => (em (g ∈ B.flagSpots T φ)).elim (hzero g · hg) (hoff g)⟩
      rcases hcase with ⟨r₁, r₂⟩ | ⟨r₁, r₂⟩ | ⟨r₁, r₂⟩
      · refine key _ (.inl rfl) fun g hg hgs => ?_
        simp only [flagSpots, Finset.mem_insert, Finset.mem_singleton, not_or] at hg hgs
        rcases hg with rfl | rfl | rfl | rfl | rfl
        exacts [absurd rfl hgs.1, absurd rfl hgs.2.1, v₃.trans r₁, v₄.trans r₂, absurd rfl hgs.2.2]
      · refine key _ (.inr (.inl rfl)) fun g hg hgs => ?_
        simp only [flagSpots, Finset.mem_insert, Finset.mem_singleton, not_or] at hg hgs
        rcases hg with rfl | rfl | rfl | rfl | rfl
        exacts [v₁.trans r₂, absurd rfl hgs.1, v₃.trans r₁, absurd rfl hgs.2.2, absurd rfl hgs.2.1]
      · refine key _ (.inr (.inr rfl)) fun g hg hgs => ?_
        simp only [flagSpots, Finset.mem_insert, Finset.mem_singleton, not_or] at hg hgs
        rcases hg with rfl | rfl | rfl | rfl | rfl
        exacts [v₁.trans r₁, absurd rfl hgs.1, absurd rfl hgs.2.1, absurd rfl hgs.2.2, v₅.trans r₂]
    · by_cases hp : p ∈ B.flagCells φ
      · rw [flagCells_eq (T := T)] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        exacts [xA.trans hA.symm, xB.trans hB.symm, xC.trans hC.symm]
      · rw [xoff p hp, hzσ.2.2 p hp]

end FlagSurface

end LowDimensionalTopology.Tower.Bundle
