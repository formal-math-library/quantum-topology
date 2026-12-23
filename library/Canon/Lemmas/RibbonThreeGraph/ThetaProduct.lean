/-
The classes in the space of 3-graphs of the graphs obtained by joining two theta graphs at a
vertex.
-/
import Canon.Lemmas.RibbonThreeGraph.SpaceWeight
import Canon.Lemmas.RibbonThreeGraph.ThetaGluing
import Mathlib.Algebra.Field.Basic
import Mathlib.GroupTheory.Perm.Sign

/-!
# The classes of the joined theta graphs

* `RibbonThreeGraph.Space.mk_thetaGluing`: the class of the graph obtained by joining two planar
  theta graphs through a permutation `σ` is minus the class of the planar theta graph if `σ` is
  a cyclic shift, and the class of the planar theta graph otherwise.
* `RibbonThreeGraph.sum_perm_fin_three_const`, `sum_perm_fin_three_shift`: sums over the six
  permutations of `Fin 3`.
-/

open FockGoncharov

namespace RibbonThreeGraph

/-- The class of the graph obtained by joining two planar theta graphs through `σ`. -/
theorem Space.mk_thetaGluing (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] (σ : Equiv.Perm (Fin 3)) :
    Space.mk 𝕜 (ofFinThree (TrivalentRibbonGraph.thetaGluing σ)) =
      (if ∃ j : Fin 3, ∀ i, σ i = i + j then (-1 : 𝕜) else 1) •
        Space.mk 𝕜 (ofFinThree TrivalentRibbonGraph.planarTheta) := by
  have h6 := Space.six_smul_mk 𝕜 (ofFinThree (TrivalentRibbonGraph.thetaGluing σ))
  change (6 : 𝕜) • _ = -(((TrivalentRibbonGraph.thetaGluing σ).penrose : ℤ) : 𝕜) • _ at h6
  rw [TrivalentRibbonGraph.penrose_thetaGluing] at h6
  have h1 : Space.mk 𝕜 (ofFinThree (TrivalentRibbonGraph.thetaGluing σ)) =
      (1 / 6 : 𝕜) • ((6 : 𝕜) • Space.mk 𝕜 (ofFinThree (TrivalentRibbonGraph.thetaGluing σ))) := by
    rw [smul_smul]
    norm_num
  rw [h1, h6, smul_smul]
  split_ifs <;> norm_num

/-- A sum of six equal terms over the permutations of `Fin 3`. -/
theorem sum_perm_fin_three_const {M : Type*} [AddCommMonoid M] (c : M) :
    ∑ _σ : Equiv.Perm (Fin 3), c = 6 • c := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rfl

/-- Three of the six permutations of `Fin 3` are cyclic shifts. -/
theorem sum_perm_fin_three_shift :
    ∑ σ : Equiv.Perm (Fin 3), (if ∃ j : Fin 3, ∀ i, σ i = i + j then (-1 : ℤ) else 1) = 0 := by
  decide +kernel

/-- The cyclic shifts of `Fin 3` are the even permutations. -/
theorem exists_forall_apply_eq_add_iff : ∀ σ : Equiv.Perm (Fin 3),
    (∃ j : Fin 3, ∀ i, σ i = i + j) ↔ Equiv.Perm.sign σ = 1 := by
  decide +kernel

end RibbonThreeGraph
