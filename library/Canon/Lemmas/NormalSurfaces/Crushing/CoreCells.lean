/-
The central cells on the chains between surviving tetrahedra, with their places after crushing.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.CellMap
import Canon.Lemmas.NormalSurfaces.Crushing.CorePoints
import Canon.Lemmas.NormalSurfaces.Crushing.Chains
import Canon.Lemmas.NormalSurfaces.Crushing.CrushedModels
import Canon.Lemmas.NormalSurfaces.Crushing.Side

/-!
# Cells on chains and their images

The cells are the central regions of the surviving tetrahedra and the prisms at the places of the
chains, each chain read from its owner.  A central region goes to the core of its tetrahedron
shrunk away from the faces that own chains, a prism to the layer of its place.

## Main definitions

* `NormalSurfaces.IsCentralData`: the hypotheses on coordinates, types and margins.
* `NormalSurfaces.CoreCell`, `NormalSurfaces.cellSet`, `NormalSurfaces.CellPoint`.
* `NormalSurfaces.cellRep`, `NormalSurfaces.imageRep`: a point and its image.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv Set NormalSurface TetrahedralGluing

namespace NormalSurfaces

variable {τ : Type} [Finite τ]

/-- Flat coordinates, the type of their squares in each tetrahedron, and margins. -/
structure IsCentralData (g : TetrahedralGluing τ) (q : τ → Option (Fin 3))
    (x : τ × Fin 10 → ℕ) (η ε : ℝ) : Prop where
  /-- The coordinates are flat. -/
  flat : IsFlatCoordinates g x
  /-- The margins are small. -/
  margin : IsMargin x η ε
  /-- The type in `q` is that of the squares. -/
  choice : IsSquareChoice x q

variable {g : TetrahedralGluing τ} {q : τ → Option (Fin 3)} {x : τ × Fin 10 → ℕ} {η ε : ℝ}

/-- The places of prisms: an owner and a number below the length of its chain. -/
abbrev ChainPlace (g : TetrahedralGluing τ) (q : τ → Option (Fin 3)) : Type :=
  Σ f : {f : Survivor q × Fin 4 // IsOwner g f}, Fin (chainLength g f.1)

/-- A central region of a surviving tetrahedron or a prism on a chain between two. -/
abbrev CoreCell (g : TetrahedralGluing τ) (q : τ → Option (Fin 3)) : Type :=
  Survivor q ⊕ ChainPlace g q

/-- The entry face of the prism at a place. -/
def placeFace (s : ChainPlace g q) : τ × Fin 4 := chainFace g s.1.1 s.2

/-- The type of the squares beside the prism at a place. -/
def placeKind (s : ChainPlace g q) : Fin 3 := (q (placeFace s).1).getD 0

/-- The prism at a place lies beside squares of the type of the place. -/
theorem placeKind_spec (s : ChainPlace g q) : q (placeFace s).1 = some (placeKind s) := by
  obtain ⟨k, hk⟩ := exists_kind_chainFace (g := g) s.2.2
  simp [placeKind, placeFace, hk]

/-- The exit face of a prism is the mate of its entry across the squares. -/
theorem chainTurn_placeFace (s : ChainPlace g q) :
    chainTurn q (placeFace s) = ((placeFace s).1, squareMate (placeKind s) (placeFace s).2) := by
  simp [chainTurn, placeKind_spec s]

/-- The exit face of the prism at a place is glued to the next face of its chain. -/
theorem chainTurn_placeFace_eq (s : ChainPlace g q) :
    chainTurn q (placeFace s) = g.partner (chainFace g s.1.1 (s.2 + 1)) := by
  rw [chainFace_succ, chainStep, g.partner_partner]
  rfl

/-- The tetrahedron of a cell. -/
def cellTet : CoreCell g q → τ
  | .inl t => t.1
  | .inr s => (placeFace s).1

/-- The surviving tetrahedron that takes a cell after crushing. -/
def imageTet : CoreCell g q → Survivor q
  | .inl t => t
  | .inr s => s.1.1.1

/-- The distances by which the core of a surviving tetrahedron shrinks. -/
noncomputable def shrinking (g : TetrahedralGluing τ) (t : Survivor q) (a : Fin 4) : ℝ :=
  faceDepth g (t, a)

/-- The points of a cell. -/
def cellSet (x : τ × Fin 10 → ℕ) (η ε : ℝ) : CoreCell g q → Set (Fin 4 → ℝ)
  | .inl t => {y | y ∈ sumOne ∧ ∀ i, 0 ≤ coreForm x η ε t.1 i y}
  | .inr s => {y | y ∈ sumOne ∧
      ∀ i, 0 ≤ prismForm x η ε (placeFace s).1 (placeKind s) (placeFace s).2 i y}

/-- A point of a cell. -/
abbrev CellPoint (g : TetrahedralGluing τ) (q : τ → Option (Fin 3)) (x : τ × Fin 10 → ℕ)
    (η ε : ℝ) : Type :=
  Σ i : CoreCell g q, cellSet x η ε i

namespace IsCentralData

variable (H : IsCentralData g q x η ε)
include H

omit [Finite τ] in
/-- A surviving tetrahedron has no square. -/
theorem no_square (t : Survivor q) (l : Fin 3) : squares x t.1 l = 0 := by
  have h := H.choice t.1
  rw [t.2] at h
  exact h l

omit [Finite τ] in
/-- A deleted tetrahedron has a square of its type. -/
theorem squares_ne_zero {t : τ} {l : Fin 3} (h : q t = some l) : squares x t l ≠ 0 := by
  have h' := H.choice t
  rwa [h] at h'

/-- Beside a prism there are no squares of the other types. -/
theorem other_square (s : ChainPlace g q) (l : Fin 3) (hl : l ≠ placeKind s) :
    squares x (placeFace s).1 l = 0 :=
  H.choice.squares_eq_zero H.flat (placeKind_spec s) l hl

omit [Finite τ] in
/-- The corners of a central region. -/
theorem coreModel (t : Survivor q) :
    IsCornerModel coreCorner (coreForm x η ε t.1) sumOne (rimVertex x η ε t.1) :=
  isCornerModel_centralCore H.flat H.margin (H.no_square t)

/-- The corners of a prism. -/
theorem prismModel (s : ChainPlace g q) :
    IsCornerModel (prismCorner (placeFace s).2)
      (prismForm x η ε (placeFace s).1 (placeKind s) (placeFace s).2) sumOne
      fun j : PrismLabel (placeFace s).2 =>
        if j.1 then rimVertex x η ε (placeFace s).1
          (swap (placeFace s).2 (squareMate (placeKind s) (placeFace s).2) * j.2.1)
        else rimVertex x η ε (placeFace s).1 j.2.1 :=
  isCornerModel_centralPrism H.flat H.margin (H.other_square s)

omit H in
/-- The corners of the shrunk core. -/
theorem _root_.NormalSurfaces.shrunkModel (g : TetrahedralGluing τ) (t : Survivor q) :
    IsCornerModel coreCorner (shrunkForm (shrinking g t)) sumOne
      fun e => crushedPoint (shrinking g t (e 0)) e :=
  isCornerModel_shrunk fun a => faceDepth_mem g (t, a)

omit H in
/-- The corners of a layer. -/
theorem _root_.NormalSurfaces.layerModel (s : ChainPlace g q) :
    IsCornerModel (prismCorner (placeFace s).2)
      (layerForm (placeFace s).2 (chainDepth g s.1.1 (s.2 + 1)) (chainDepth g s.1.1 s.2)) sumOne
      fun j : PrismLabel (placeFace s).2 =>
        crushedPoint (if j.1 then chainDepth g s.1.1 (s.2 + 1) else chainDepth g s.1.1 s.2)
          j.2.1 :=
  isCornerModel_layer _ (chainDepth_nonneg s.2.2) (chainDepth_lt s.2.2) (chainDepth_le s.2.2.le)

/-- The image of a point, in the coordinates of the surviving tetrahedron that takes it. -/
noncomputable def imageCoord : (i : CoreCell g q) → cellSet x η ε i → Fin 4 → ℝ
  | .inl t, y => (cellMap (H.coreModel t) (shrunkModel g t) y : Fin 4 → ℝ)
  | .inr s, y => fun a =>
      (cellMap (H.prismModel s) (layerModel s) y : Fin 4 → ℝ) (chainPerm g s.1.1 s.2 a)

/-- A central region is mapped to the shrunk core. -/
theorem imageCoord_inl (t : Survivor q) (y : cellSet x η ε (.inl t)) :
    H.imageCoord (.inl t) y = (cellMap (H.coreModel t) (shrunkModel g t) y : Fin 4 → ℝ) := rfl

/-- A prism is mapped to a layer, in the labels of its owner. -/
theorem imageCoord_inr (s : ChainPlace g q) (y : cellSet x η ε (.inr s)) (a : Fin 4) :
    H.imageCoord (.inr s) y a =
      (cellMap (H.prismModel s) (layerModel s) y : Fin 4 → ℝ) (chainPerm g s.1.1 s.2 a) := rfl

/-- The image coordinates are continuous. -/
theorem continuous_imageCoord (i : CoreCell g q) : Continuous (H.imageCoord i) := by
  rcases i with t | s
  · exact continuous_subtype_val.comp (cellMap (H.coreModel t) (shrunkModel g t)).continuous
  · exact continuous_pi fun a => (continuous_apply _).comp
      (continuous_subtype_val.comp (cellMap (H.prismModel s) (layerModel s)).continuous)

/-- The image coordinates are injective on each cell. -/
theorem imageCoord_injective (i : CoreCell g q) : Function.Injective (H.imageCoord i) := by
  rcases i with t | s
  · exact Subtype.val_injective.comp (cellMap (H.coreModel t) (shrunkModel g t)).injective
  · intro y y' h
    refine (cellMap (H.prismModel s) (layerModel s)).injective (Subtype.ext (funext fun a => ?_))
    obtain ⟨b, rfl⟩ := (chainPerm g s.1.1 s.2).surjective a
    exact congrFun h b

/-- The coordinates of a point of a cell are not negative. -/
theorem cell_nonneg (i : CoreCell g q) (y : cellSet x η ε i) (a : Fin 4) :
    0 ≤ (y : Fin 4 → ℝ) a := by
  rcases i with t | s
  · exact y.2.2 (.inl a)
  · exact prism_coords_nonneg H.margin y.2.2 a

omit H in
/-- The coordinates of a point of a cell add up to one. -/
theorem _root_.NormalSurfaces.cell_sum (i : CoreCell g q) (y : cellSet x η ε i) :
    ∑ a, (y : Fin 4 → ℝ) a = 1 := by
  rcases i with t | s <;> exact y.2.1

/-- The facts about the image coordinates that do not depend on the sort of the cell. -/
theorem image_mem (i : CoreCell g q) (y : cellSet x η ε i) :
    H.imageCoord i y ∈ sumOne ∧ ∀ k, 0 ≤ crushedForm k (H.imageCoord i y) := by
  rcases i with t | s
  · set u := cellMap (H.coreModel t) (shrunkModel g t) y
    refine ⟨u.2.1, fun k => ?_⟩
    have h := u.2.2 k
    rcases k with a | k
    · have h' : (0 : ℝ) ≤ (u : Fin 4 → ℝ) a - shrinking g t a := h
      show (0 : ℝ) ≤ (u : Fin 4 → ℝ) a
      have h'' : 0 ≤ shrinking g t a := (faceDepth_mem g (t, a)).1
      linarith
    · exact h
  · have himg := H.imageCoord_inr s y
    generalize cellMap (H.prismModel s) (layerModel s) y = u at himg
    have hlo := chainDepth_nonneg (g := g) (f := s.1.1) s.2.2
    have hhi := chainDepth_le (g := g) (f := s.1.1) s.2.2.le
    have h0 := u.2.2 (.inl false)
    have h1 := u.2.2 (.inl true)
    simp only [layerForm, Bool.false_eq_true, if_false, if_true] at h0 h1
    have hb : ∀ b, b ≠ (placeFace s).2 →
        1 / 16 ≤ (u : Fin 4 → ℝ) (placeFace s).2 + (u : Fin 4 → ℝ) b ∧
        (u : Fin 4 → ℝ) b ≤ 3 / 4 := fun b hb => by
      have h2 := u.2.2 (.inr (.inr b))
      have h3 := u.2.2 (.inr (.inl b))
      simp only [layerForm, if_neg hb] at h2 h3
      exact ⟨by linarith, by linarith⟩
    have hsum : H.imageCoord (.inr s) y ∈ sumOne := by
      simp only [sumOne, mem_ofPred_eq, himg]
      exact (Equiv.sum_comp (chainPerm g s.1.1 s.2) _).trans u.2.1
    refine ⟨hsum, ?_⟩
    rintro (a | a | P)
    · simp only [crushedForm, himg]
      rcases eq_or_ne ((chainPerm g s.1.1 s.2) a) (placeFace s).2 with e | e
      · rw [e]; linarith
      · linarith [(hb _ e).1]
    · simp only [crushedForm, himg]
      rcases eq_or_ne ((chainPerm g s.1.1 s.2) a) (placeFace s).2 with e | e
      · rw [e]; linarith
      · linarith [(hb _ e).2]
    · obtain ⟨a, b, hab, hP⟩ := Finset.card_eq_two.1 P.2
      simp only [crushedForm, himg]
      rw [hP, Finset.sum_pair hab]
      have hne := (chainPerm g s.1.1 s.2).injective.ne hab
      rcases eq_or_ne ((chainPerm g s.1.1 s.2) a) (placeFace s).2 with e | e
      · have := (hb _ (e ▸ hne.symm)).1
        rw [e]
        linarith
      rcases eq_or_ne ((chainPerm g s.1.1 s.2) b) (placeFace s).2 with e' | e'
      · have := (hb _ e).1
        rw [e']
        linarith
      · linarith [(hb _ e).1, (hb _ e').1]

/-- A point of a cell in its tetrahedron. -/
def cellRep (a : CellPoint g q x η ε) : Σ _ : τ, stdSimplex ℝ (Fin 4) :=
  ⟨cellTet a.1, ⟨a.2.1, H.cell_nonneg a.1 a.2, cell_sum a.1 a.2⟩⟩

/-- The image of a point in its surviving tetrahedron. -/
noncomputable def imageRep (a : CellPoint g q x η ε) :
    Σ _ : Survivor q, stdSimplex ℝ (Fin 4) :=
  ⟨imageTet a.1, ⟨H.imageCoord a.1 a.2, fun b => (H.image_mem a.1 a.2).2 (.inl b),
    (H.image_mem a.1 a.2).1⟩⟩

omit H in
/-- A point satisfying the crushed forms has at most one coordinate zero. -/
theorem _root_.NormalSurfaces.isCrushedCore_coord_zero {u : Fin 4 → ℝ}
    (hu : ∀ k, 0 ≤ crushedForm k u) {a b : Fin 4} (ha : u a = 0) (hb : u b = 0) : a = b := by
  by_contra hab
  have h := hu (.inr (.inr ⟨{a, b}, Finset.card_pair hab⟩))
  simp only [crushedForm, Finset.sum_pair hab] at h
  linarith

/-- Points of cells have at most one vanishing coordinate. -/
theorem cell_zero_coord (i : CoreCell g q) (y : cellSet x η ε i) {a b : Fin 4}
    (ha : (y : Fin 4 → ℝ) a = 0) (hb : (y : Fin 4 → ℝ) b = 0) : a = b := by
  rcases i with t | s
  · exact core_zero_coord H.margin y.2.2 ha hb
  · rcases prism_zero_coord H.margin y.2.2 ha with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
      rcases prism_zero_coord H.margin y.2.2 hb with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
    exacts [rfl, (h hb).elim, (h hb).elim, rfl]

end IsCentralData

/-- Every cell is compact. -/
theorem compactSpace_cellSet (H : IsCentralData g q x η ε) (i : CoreCell g q) :
    CompactSpace (cellSet x η ε i) := by
  rcases i with t | s
  exacts [isCompact_iff_compactSpace.1 (H.coreModel t).compact,
    isCompact_iff_compactSpace.1 (H.prismModel s).compact]

end NormalSurfaces
