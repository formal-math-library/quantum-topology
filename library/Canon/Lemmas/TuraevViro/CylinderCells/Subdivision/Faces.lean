import Canon.Lemmas.StringNet.FaceLetters
import Canon.Lemmas.StringNet.SphereSubdivision
import Canon.Lemmas.TuraevViro.CylinderCells.Subdivision.Basic
import Canon.Lemmas.TuraevViro.GluedPairing

/-!
# The 2-cells of a combinatorial 3-manifold with cut edges

The 2-cells of a subdivision of a combinatorial 3-manifold are those of the manifold, with one more
side for every side along a cut edge.

## Main definitions

* `TuraevViro.CombinatorialThreeManifold.cutSides`: the sides that a side is cut into.
* `TuraevViro.CombinatorialThreeManifold.IsSubdivision.faceEquiv`: the 2-cells correspond.

## Main results

* `TuraevViro.CombinatorialThreeManifold.IsSubdivision.partner_faceEquiv`: glued 2-cells correspond.
* `TuraevViro.CombinatorialThreeManifold.IsSubdivision.sides_faceEquiv`: the sides of a 2-cell.
-/

namespace TuraevViro.CombinatorialThreeManifold

open Function StringNet

section Sides

variable (M : CombinatorialThreeManifold) {M' : CombinatorialThreeManifold} (σ : M'.Cell ≃ M.Cell)
  (ι : ∀ p, M'.Dart p → M.Dart (σ p))

/-- The sides in `M` of a side of a 2-cell of `M'`: one, or two along a cut edge. -/
noncomputable def cutSides (x : Σ p, M'.Dart p) : List (Σ p, M.Dart p) :=
  (StringNet.sides (M.sphere (σ x.1)) (isCutSide (M.sphere (σ x.1)) (ι x.1) x.2) (ι x.1 x.2)).map
    (Sigma.mk (σ x.1))

end Sides

namespace IsSubdivision

variable {M M' : CombinatorialThreeManifold} {σ : M'.Cell ≃ M.Cell}
  {ι : ∀ p, M'.Dart p → M.Dart (σ p)}

/-- Along an edge that is not cut there is one side. -/
theorem cutSides_of_mem {x : Σ p, M'.Dart p}
    (hx : M.toCellGluing.flip (Sigma.map σ ι x) ∈ Set.range (Sigma.map σ ι)) :
    M.cutSides σ ι x = [Sigma.map σ ι x] := by
  have hx' : isCutSide (M.sphere (σ x.1)) (ι x.1) x.2 = false :=
    (isCutSide_eq_false_iff x.2).2 (mem_range_iff.1 hx)
  rw [cutSides, hx']
  rfl

variable (h : M.IsSubdivision M' σ ι)
include h

/-- Along a cut edge there are two sides. -/
theorem cutSides_of_notMem {x : Σ p, M'.Dart p}
    (hx : M.toCellGluing.flip (Sigma.map σ ι x) ∉ Set.range (Sigma.map σ ι)) :
    M.cutSides σ ι x = [Sigma.map σ ι x,
      M.toCellGluing.flip (Sigma.map σ ι (M'.toCellGluing.flip x))] := by
  have hx' := mt mem_range_iff.2 hx
  have hc : isCutSide (M.sphere (σ x.1)) (ι x.1) x.2 = true := (isCutSide_eq_true_iff x.2).2 hx'
  rw [cutSides, hc]
  exact congrArg (fun y => [Sigma.map σ ι x, (⟨σ x.1, y⟩ : Σ p, M.Dart p)])
    ((h.sphere x.1).faceStep_eq hx')

/-- A side glued to a side along an edge that is not cut is along such an edge. -/
theorem flip_mem_range_glue {x : Σ p, M'.Dart p} (hx : M'.toCellGluing.IsInterior x)
    (hc : M.toCellGluing.flip (Sigma.map σ ι x) ∈ Set.range (Sigma.map σ ι)) :
    M.toCellGluing.flip (Sigma.map σ ι (M'.glue x)) ∈ Set.range (Sigma.map σ ι) := by
  have h₁ := h.glue_flip x hx
  rw [← h.flip_apply hc, M.flip_flip', h.glue_apply hx] at h₁
  rw [← h₁, M.flip_flip']
  exact ⟨_, rfl⟩

/-- The sides glued to the sides of a side are met in the opposite order. -/
theorem cutSides_glue {x : Σ p, M'.Dart p} (hx : M'.toCellGluing.IsInterior x) :
    M.cutSides σ ι (M'.glue x) = (M.cutSides σ ι x).reverse.map M.glue := by
  by_cases hc : M.toCellGluing.flip (Sigma.map σ ι x) ∈ Set.range (Sigma.map σ ι)
  · rw [cutSides_of_mem hc, cutSides_of_mem (h.flip_mem_range_glue hx hc)]
    have h₁ := h.glue_flip x hx
    rw [← h.flip_apply hc, M.flip_flip'] at h₁
    exact congrArg (fun y => [y]) h₁.symm
  · have hx' : M'.toCellGluing.IsInterior (M'.glue x) := by
      rw [CellGluing.IsInterior, M'.glue_glue]
      exact Ne.symm hx
    have hc' : M.toCellGluing.flip (Sigma.map σ ι (M'.glue x)) ∉ Set.range (Sigma.map σ ι) :=
      fun h' => hc (by
        have := h.flip_mem_range_glue hx' h'
        rwa [M'.glue_glue] at this)
    rw [h.cutSides_of_notMem hc, h.cutSides_of_notMem hc', ← h.glue_apply hx, ← h.glue_flip x hx]
    rfl

/-- The 2-cells of the subdivision are those of the manifold. -/
noncomputable def faceEquiv (b' : M'.FirstSides) : (Σ p, M'.Face p) ≃ Σ p, M.Face p :=
  Equiv.ofBijective (fun i => M.toCellGluing.faceOf (Sigma.map σ ι (M'.firstSide b' i)))
    ⟨fun i j hij => by
      rw [h.faceOf_eq_iff, M'.faceOf_firstSide, M'.faceOf_firstSide] at hij
      exact hij, fun i => by
      obtain ⟨x, rfl⟩ := h.exists_faceOf_eq i
      exact ⟨M'.toCellGluing.faceOf x, (h.faceOf_eq_iff _ _).2 (M'.faceOf_firstSide b' _)⟩⟩

/-- The 2-cell of a side that starts at an old vertex. -/
theorem faceEquiv_faceOf (b' : M'.FirstSides) (x : Σ p, M'.Dart p) :
    h.faceEquiv b' (M'.toCellGluing.faceOf x) = M.toCellGluing.faceOf (Sigma.map σ ι x) :=
  (h.faceOf_eq_iff _ _).2 (M'.faceOf_firstSide b' _)

/-- Glued 2-cells correspond. -/
theorem partner_faceEquiv (b : M.FirstSides) (b' : M'.FirstSides) (i : Σ p, M'.Face p) :
    M.partner b (h.faceEquiv b' i) = h.faceEquiv b' (M'.partner b' i) := by
  have hi : h.faceEquiv b' i = M.toCellGluing.faceOf (Sigma.map σ ι (M'.firstSide b' i)) := rfl
  rw [hi, M.partner_faceOf, partner, h.faceEquiv_faceOf]
  by_cases hx : M'.toCellGluing.IsInterior (M'.firstSide b' i)
  · rw [h.glue_apply hx, ← h.step_symm_apply_step, ← M.faceOf_step, Equiv.apply_symm_apply,
      h.faceOf_eq_iff, M'.faceOf_step]
  · have hx' := mt (h.isInterior_iff _).1 hx
    rw [CellGluing.IsInterior, not_not] at hx hx'
    rw [hx, hx']

/-- The sides of a 2-cell when edges are cut. -/
theorem sides_faceEquiv {b : M.FirstSides} {b' : M'.FirstSides}
    (hb : ∀ i, M.firstSide b (M.toCellGluing.faceOf (Sigma.map σ ι (M'.firstSide b' i))) =
      Sigma.map σ ι (M'.firstSide b' i)) (i : Σ p, M'.Face p) :
    M.sides b (h.faceEquiv b' i) = (M'.sides b' i).flatMap (M.cutSides σ ι) := by
  have hb' : (b.1 (h.faceEquiv b' i).1).1 (h.faceEquiv b' i).2 = ι i.1 ((b'.1 i.1).1 i.2) :=
    eq_of_heq (Sigma.mk.inj (hb i)).2
  rw [M.sides_eq_map_walk, M'.sides_eq_map_walk, hb']
  refine (congrArg (List.map (Sigma.mk (σ i.1)))
    (walk_eq_flatMap_subdivision (h.sphere i.1) _)).trans ?_
  rw [List.map_flatMap, List.flatMap_map]
  rfl

end IsSubdivision

end TuraevViro.CombinatorialThreeManifold
