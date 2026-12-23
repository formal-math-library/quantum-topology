/-
The points of the two trees at a flag, and bits on them.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.BaseBits
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.BaseSides
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.Patchwork
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.RefinedFlags

/-!
# Lifts at flags

The points of a tree at a flag lie over cells of the flag.  Measured against the orientation of
the tree, each point gets a bit, and at two flags with one image the bits differ by the shift of
the flags.

## Main definitions

* `LowDimensionalTopology.Tower.Bundle.FlagSurface.SplitForests.kindTriangles`, `IsAt`.

## Main results

* `LowDimensionalTopology.Tower.Bundle.FlagSurface.SplitForests.exists_liftBits`.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

namespace FlagSurface

variable {Φ : Type} {B : FlagSurface Φ}

namespace SplitForests

variable (S : B.SplitForests) [DecidableEq B.Point]

/-- The triangles of the fan of a kind at a flag. -/
def kindTriangles : Bool → Φ → Set (Finset B.Point)
  | false, φ => (B.vertexFan S.T S.F (B.cellOf 0 φ)).flagTriangles φ
  | true, φ => (B.faceFan S.T (B.cellOf 2 φ)).flagTriangles φ

/-- A point of a tree is at a flag if it is in a triangle there. -/
def IsAt (t : Bool × B.Component) (φ : Φ) (w : B.Point) : Prop :=
  B.componentOf φ = t.2 ∧ ∃ σ ∈ S.kindTriangles t.1 φ, w ∈ σ

theorem kindTriangles_subset (b : Bool) (φ : Φ) :
    S.kindTriangles b φ ⊆ (B.vertexFan S.T S.F (B.cellOf 0 φ)).flagTriangles φ ∪
      (B.faceFan S.T (B.cellOf 2 φ)).flagTriangles φ := by
  cases b
  exacts [subset_union_left, subset_union_right]

/-- The triangles of a tree are those at its flags. -/
theorem mem_treeTriangles {t : Bool × B.Component} {σ : Finset B.Point} :
    σ ∈ S.treeTriangles t ↔ ∃ φ, B.componentOf φ = t.2 ∧ σ ∈ S.kindTriangles t.1 φ := by
  obtain ⟨_ | _, C⟩ := t <;> simp [treeTriangles, kindTriangles]

/-- The glued triangles are the refined flags. -/
theorem patchFaces_treeTriangles [DecidableEq B.Spot] :
    patchFaces Prod.fst S.treeTriangles = B.refinedFaces S.T S.F := by
  ext s
  simp only [patchFaces, refinedFaces, mem_iUnion, mem_image, mem_union]
  constructor
  · rintro ⟨t, σ, hσ, rfl⟩
    obtain ⟨φ, -, hφ⟩ := S.mem_treeTriangles.1 hσ
    exact ⟨φ, σ, S.kindTriangles_subset _ φ hφ, rfl⟩
  · rintro ⟨φ, σ, hσ | hσ, rfl⟩
    · exact ⟨(false, B.componentOf φ), σ, S.mem_treeTriangles.2 ⟨φ, rfl, hσ⟩, rfl⟩
    · exact ⟨(true, B.componentOf φ), σ, S.mem_treeTriangles.2 ⟨φ, rfl, hσ⟩, rfl⟩

variable {S}

/-- A point at a flag is named by its fan. -/
theorem touches_of_mem {V : Type*} [DecidableEq V] {D : FanData V Φ} {φ : Φ} {σ : Finset V}
    (hσ : σ ∈ D.flagTriangles φ) {u : V} (hu : u ∈ σ) : D.Touches φ u := by
  rcases hq : D.q φ with _ | q <;> simp only [FanData.flagTriangles, hq] at hσ
  · obtain rfl := hσ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> simp [FanData.Touches]
  · rcases hσ with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hu <;>
      rcases hu with rfl | rfl | rfl <;> simp [FanData.Touches, hq]

/-- The cells of a point at a flag are cells of the flag. -/
theorem IsAt.spotCells [Fintype B.CellPoint] [DecidableEq B.CellPoint] [DecidableEq B.Spot]
    {t : Bool × B.Component} {φ : Φ} {w : B.Point} (h : S.IsAt t φ w) :
    (B.spotCells w.1).Nonempty ∧ B.spotCells w.1 ⊆ B.flagCells φ := by
  obtain ⟨-, σ, hσ, hw⟩ := h
  have hg := (exists_of_mem_refined (S.kindTriangles_subset _ φ hσ)).2
    (Finset.mem_image_of_mem Prod.fst hw)
  obtain ⟨c₁, c₂, c₃, c₄, c₅⟩ := spotCells_flag (T := S.T) φ
  rw [flagCells_eq (T := S.T)]
  simp only [flagSpots, Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with e | e | e | e | e <;> rw [e] <;> simp [c₁, c₂, c₃, c₄, c₅, Finset.subset_iff]

variable (S)

/-- **Bits on the points of the trees.** -/
theorem exists_liftBits [Finite Φ] [Fintype B.CellPoint] [DecidableEq B.CellPoint]
    [DecidableEq B.Spot] {n : ℕ} (L : ProductLabels B n) (hc : B.HasUniqueCorners) :
    ∃ (o : Bool → Φ → Bool) (β : Bool × B.Component → B.Point → Bool),
      ∀ t t' φ φ' w w', S.IsAt t φ w → S.IsAt t' φ' w' → w.1 = w'.1 →
        xor (xor (o t.1 φ) (β t w)) (xor (o t'.1 φ') (β t' w')) = L.shift φ φ' := by
  classical
  obtain ⟨o₀, o₂, h₀, h₂⟩ := S.exists_orientations L hc
  let o : Bool → Φ → Bool := fun b => bif b then o₂ else o₀
  have ho : ∀ t φ ψ w, S.IsAt t φ w → S.IsAt t ψ w → xor (o t.1 φ) (o t.1 ψ) = L.shift φ ψ := by
    rintro ⟨_ | _, C⟩ φ ψ w ⟨-, σ, hσ, hw⟩ ⟨-, τ, hτ, hw'⟩
    exacts [h₀ φ ψ w (touches_of_mem hσ hw) (touches_of_mem hτ hw'),
      h₂ φ ψ w (touches_of_mem hσ hw) (touches_of_mem hτ hw')]
  choose flagOf hflag using fun p : B.CellPoint => B.cellOf_surjective p.1 p.2
  let u : Φ → B.Spot → Bool := fun φ g =>
    if h : (B.spotCells g).Nonempty then L.shift φ (flagOf h.choose) else false
  have hu : ∀ {φ φ' g}, (B.spotCells g).Nonempty → B.spotCells g ⊆ B.flagCells φ →
      B.spotCells g ⊆ B.flagCells φ' → xor (u φ g) (u φ' g) = L.shift φ φ' := by
    intro φ φ' g hg hφ hφ'
    simp only [u, dif_pos hg]
    set p := hg.choose
    have key : ∀ {ψ}, B.spotCells g ⊆ B.flagCells ψ → B.cellOf p.1 ψ = p.2 := fun {ψ} hψ => by
      have := hψ hg.choose_spec
      simp only [flagCells, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with e | e | e <;> rw [show p = _ from e]
    rw [L.shift_trans hc (k := p.1) ((key hφ).trans (key hφ').symm)
      ((key hφ').trans (hflag p).symm)]
    cases L.shift φ φ' <;> cases L.shift φ' (flagOf p) <;> rfl
  let β : Bool × B.Component → B.Point → Bool := fun t w =>
    if h : ∃ χ, S.IsAt t χ w then xor (o t.1 h.choose) (u h.choose w.1) else false
  have hβ : ∀ t φ w, S.IsAt t φ w → xor (o t.1 φ) (β t w) = u φ w.1 := fun t φ w hw => by
    have hex : ∃ χ, S.IsAt t χ w := ⟨φ, hw⟩
    simp only [β, dif_pos hex]
    have h1 := ho t φ hex.choose w hw hex.choose_spec
    rw [← hu hw.spotCells.1 hw.spotCells.2 hex.choose_spec.spotCells.2] at h1
    revert h1
    cases o t.1 φ <;> cases o t.1 hex.choose <;> cases u φ w.1 <;> cases u hex.choose w.1 <;> simp
  refine ⟨o, β, fun t t' φ φ' w w' hw hw' he => ?_⟩
  rw [hβ t φ w hw, hβ t' φ' w' hw', ← he]
  exact hu hw.spotCells.1 hw.spotCells.2 (he ▸ hw'.spotCells.2)

end SplitForests

end FlagSurface

end LowDimensionalTopology.Tower.Bundle
