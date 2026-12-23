import Canon.Other.Proofs.Lemmas.LinkHomology.SupportedChains
import Canon.Other.Proofs.LinkHomology.Khovanov.MoveMaps

/-!
# The sign of the height

Multiplying each generator by `-1` to its height is an involution of the bracket that anticommutes
with the differential.
-/

namespace Canon.LinkHomology

open KhovanovGenerator

variable {R : Type*} [CommRing R] {D : LinkDiagram}

theorem heightSign_apply (v : KhovanovGenerator D.toUnorientedDiagram → R)
    (g : KhovanovGenerator D.toUnorientedDiagram) :
    heightSign R D v g = (-1) ^ (g.state.card + D.numNegative) * v g := rfl

theorem heightSign_heightSign (v : KhovanovGenerator D.toUnorientedDiagram → R) :
    heightSign R D (heightSign R D v) = v := by
  funext g
  rw [heightSign_apply, heightSign_apply, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

theorem raisesBidegree_heightSign : RaisesBidegree R (heightSign R D) 0 := fun g g' hg' => by
  rw [heightSign_apply, Pi.single_eq_of_ne, mul_zero]
  rintro rfl
  exact hg' ⟨(add_zero _).symm, (add_zero _).symm⟩

theorem bracketDifferential_heightSign (v : KhovanovGenerator D.toUnorientedDiagram → R) :
    bracketDifferential R D.toUnorientedDiagram 0 0 (heightSign R D v) =
      -heightSign R D (bracketDifferential R D.toUnorientedDiagram 0 0 v) := by
  refine eqOn_supportedChains (P := fun _ => True)
    (T := bracketDifferential R D.toUnorientedDiagram 0 0 ∘ₗ heightSign R D)
    (T' := -(heightSign R D ∘ₗ bracketDifferential R D.toUnorientedDiagram 0 0))
    (fun g _ => funext fun g' => ?_) (fun g hg => absurd trivial hg)
  have hs : heightSign R D (Pi.single g 1) =
      (-1 : R) ^ (g.state.card + D.numNegative) • Pi.single g 1 := by
    funext h
    by_cases hh : h = g
    · subst hh; simp [heightSign_apply]
    · simp [heightSign_apply, hh]
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, hs, map_smul, Pi.smul_apply, Pi.neg_apply,
    heightSign_apply, bracketDifferential_single, smul_eq_mul]
  rw [differentialCoeff, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · rw [h.2, Finset.card_insert_of_notMem h.1, Nat.succ_add, pow_succ]
    ring
  · simp

end Canon.LinkHomology
