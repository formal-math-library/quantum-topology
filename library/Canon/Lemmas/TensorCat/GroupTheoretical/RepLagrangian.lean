/-
The degree-one part of the centre of Vec_G^ω is a Lagrangian subcategory.
-/
import Canon.Lemmas.TensorCat.Centralizer
import Canon.Lemmas.TensorCat.GroupTheoretical.RepEquivalence
import Canon.TensorCat.DrinfeldCenter
import Canon.TensorCat.Lagrangian

/-!
# `Rep(G)` is a Lagrangian subcategory of the centre of `Vec_G^ω`

For a finite group `G` the central objects of degree `1` form a Tannakian fusion subcategory of
the centre of `Vec_G^ω`, equivalent to `Rep(G)`, which is its own centralizer (Proposition 8.23.11
and Proposition 9.13.5 of Etingof, Gelaki, Nikshych and Ostrik).
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology

namespace TensorCat

namespace VecG

variable {k : Type u} [Field k] {G : Type} [Group G] [Finite G] {ω : mulCocycles₃ G kˣ}

/-- The central objects of degree `1` are their own centralizer. -/
theorem centralizer_centerDegreeOne :
    centralizer (centerDegreeOne k ω) = centerDegreeOne k ω := by
  funext Y
  refine propext ?_
  rw [← centralize_degreeOne_iff Y]
  exact forall_congr' fun X => imp_congr_right fun _ => centralize_comm

/-- The central objects of degree `1` form a Lagrangian subcategory of the centre. -/
theorem isLagrangianSubcategory_centerDegreeOne :
    IsLagrangianSubcategory k (centerDegreeOne k ω) where
  isMonoidal := inferInstance
  isStableUnderRetracts := ⟨fun r h => by
    rw [← centralizer_centerDegreeOne] at h ⊢
    exact centralizer_of_retract r h⟩
  prop_biprod b hb hX hY := by
    rw [← centralizer_centerDegreeOne] at hX hY ⊢
    exact centralizer_of_isBilimit (b := b.toBicone) (b.toBiconeIsBilimit.symm hb) fun j => by
      cases j
      · exact hX
      · exact hY
  isTannakian := by
    let F := centerRepFunctor (k := k) (ω := ω) (MulEquiv.ulift : ULift.{u} G ≃* G)
    exact ⟨ULift.{u} G, inferInstance, inferInstance, F.asEquivalence,
      inferInstanceAs F.Braided, inferInstanceAs (F.Linear k)⟩
  centralizer_eq := centralizer_centerDegreeOne

end VecG

end TensorCat
