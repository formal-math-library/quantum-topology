import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Walks
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.CutSides
import Canon.Published3.CombinatorialMap.ChainComplex

/-!
# Crossing potentials are cochains

The boundaries of the cells of a `NormalSurfaces.Knottedness.PatternedComplex` are spheres with
trivalent graphs. Together they are one combinatorial map. A crossing potential of a set `X` of
darts is a function on the vertices of this map, with values in `ZMod 2`, whose official coboundary
is the indicator function of `X`.

## Main definitions and results

* `cellMap`: the combinatorial map on the boundaries of the cells.
* `isCrossingPotential_iff`: crossing potentials in terms of the coboundary.
-/

open Equiv.Perm NormalSurfaces.Knottedness

namespace Published3.Links.CrossingPotential

variable (C : PatternedComplex)

/-- The graphs on the boundaries of the cells as a combinatorial map. Its vertices are the corners
of the cells and its faces are their regions. -/
def cellMap : CombinatorialMapB (Fin C.size) (Quotient (SameCycle.setoid C.rot))
    (Quotient (SameCycle.setoid C.flip)) (Quotient (SameCycle.setoid C.next)) where
  rot := C.rot⁻¹
  flip := C.flip
  vert := Quotient.mk _
  edge := Quotient.mk _
  face := Quotient.mk _
  flip_flip := C.flip_flip
  flip_ne := C.flip_ne
  vert_surjective := Quotient.mk_surjective
  edge_surjective := Quotient.mk_surjective
  face_surjective := Quotient.mk_surjective
  vert_eq_iff _ _ := Quotient.eq.trans sameCycle_inv.symm
  edge_eq_iff d d' := Quotient.eq.trans
    (FurtherTheory.sameCycle_iff_of_involutive C.flip_flip d d')
  face_eq_iff _ _ := by
    rw [inv_inv]
    exact Quotient.eq

variable {C}

/-- **A crossing potential is a function on the vertices with a given coboundary.** The values `s`
at the tails of the darts change exactly along the edges in `X` if they come from a function on the
vertices whose official coboundary with coefficients in `ZMod 2` is one on `X` and zero elsewhere.
-/
theorem isCrossingPotential_iff (X : Finset (Fin C.size)) (s : Fin C.size → ZMod 2) :
    PatternedComplex.IsCrossingPotential X s ↔
      ∃ f : Quotient (SameCycle.setoid C.rot) → ZMod 2, (∀ d, s d = f ((cellMap C).vert d)) ∧
        ∀ d, (CombinatorialMap.coboundary (ZMod 2) (cellMap C) f).1 d = if d ∈ X then 1 else 0 := by
  have hδ (f : Quotient (SameCycle.setoid C.rot) → ZMod 2) (d : Fin C.size) :
      (CombinatorialMap.coboundary (ZMod 2) (cellMap C) f).1 d =
        f ((cellMap C).vert (C.flip d)) - f ((cellMap C).vert d) := rfl
  constructor
  · rintro ⟨hr, hf⟩
    refine ⟨Quotient.lift s fun d e h => ?_, fun _ => rfl, fun d => ?_⟩
    · obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', mul_apply, hr, ← ih ⟨n, rfl⟩]
    · exact (hδ _ d).trans (sub_eq_iff_eq_add'.mpr (hf d))
  · rintro ⟨f, hs, hf⟩
    refine ⟨fun d => ?_, fun d => ?_⟩
    · rw [hs, hs]
      exact congrArg f (Quotient.sound (SameCycle.refl _ d).apply_left)
    · rw [hs, hs, ← hf, hδ, add_sub_cancel]

end Published3.Links.CrossingPotential
