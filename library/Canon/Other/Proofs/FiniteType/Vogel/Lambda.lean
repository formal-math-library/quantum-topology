import Canon.Other.Proofs.FiniteType.Jacobi.MapColour
import Canon.Other.Proofs.FiniteType.Vogel.Insertion
import Mathlib.GroupTheory.Perm.Sign

/-!
# The module of Vogel's algebra

The symmetric group of three points acts on connected diagrams on three fixed points; the
underlying module of Vogel's algebra is the part on which it acts by the sign.

## Main definitions

* `Canon.FiniteType.permutePoints`: the action of a permutation of the three points.
* `Canon.FiniteType.vogelSubmodule`: the antisymmetric elements.
* `Canon.FiniteType.tripod`: the diagram with one vertex.
-/

namespace Canon.FiniteType

namespace JacobiDiagram

theorem IsThreePointDiagram.mapColour {P : JacobiDiagram (Skeleton.circles 0) (Fin 3)}
    (hP : P.IsThreePointDiagram) (σ : Equiv.Perm (Fin 3)) :
    (P.mapColour σ).IsThreePointDiagram :=
  ⟨hP.1, σ.bijective.comp hP.2⟩

end JacobiDiagram

open JacobiDiagram

variable (R : Type*) [CommRing R]

/-- The action of a permutation `σ` of the three fixed points: the leg at the point `i` moves to
the point `σ i`.

-/
noncomputable def permutePoints (σ : Equiv.Perm (Fin 3)) :
    ThreePointSpace R →ₗ[R] ThreePointSpace R :=
  JacobiModule.lift (fun P ↦ JacobiModule.mk (P.1.mapColour σ) (P.2.mapColour σ)) <|
    linearCombination_relation_eq_zero isStablePredicate_connected_bijective _
      (fun P P' e ↦ JacobiModule.mk_eq_of_iso _ _ (e.mapColour σ))
      (by
        rintro ⟨P, hP⟩ ⟨_, hP'⟩ w rfl
        rw [JacobiModule.mk, JacobiModule.mk, ← map_add]
        refine JacobiModule.ofCombination_eq_zero ?_
        simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
        exact Or.inl (Or.inl (Or.inr ⟨P.mapColour σ, w, rfl⟩)))
      (by
        rintro ⟨P, hP⟩ ⟨_, h₁⟩ ⟨_, h₂⟩ u i w j huw he rfl rfl
        rw [JacobiModule.mk, JacobiModule.mk, JacobiModule.mk, ← map_add,
          ← map_add]
        refine JacobiModule.ofCombination_eq_zero ?_
        simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
        exact Or.inl (Or.inr ⟨P.mapColour σ, u, i, w, j, huw, he, rfl⟩))

/-- The underlying module `Λ` of Vogel's algebra: the elements of `A(3 points)conn` that every
permutation of the three points multiplies by its sign.


-/
noncomputable def vogelSubmodule : Submodule R (ThreePointSpace R) where
  carrier := {u | ∀ σ : Equiv.Perm (Fin 3),
    permutePoints R σ u = ((Equiv.Perm.sign σ : ℤ) : R) • u}
  add_mem' hu hw σ := by rw [map_add, hu σ, hw σ, smul_add]
  zero_mem' σ := by simp
  smul_mem' c u hu σ := by rw [map_smul, hu σ, smul_comm]

namespace JacobiDiagram

/-- The diagram with one internal vertex, its ends `0`, `1`, `2` joined to the three points in
this order. -/
def tripod : JacobiDiagram (Skeleton.circles 0) (Fin 3) where
  numVertices := 1
  numPoints := fun _ ↦ 0
  numLegs := 3
  colour := id
  mate
    | .inl (_, i) => .inr (.inr i)
    | .inr (.inl x) => .inr (.inl x)
    | .inr (.inr j) => .inl (0, j)
  mate_involutive := by
    rintro (⟨w, i⟩ | ⟨x, p⟩ | j)
    · exact congrArg (fun w ↦ Sum.inl (w, i)) (Subsingleton.elim _ _)
    · exact p.elim0
    · rfl
  mate_ne := by
    rintro (⟨w, i⟩ | ⟨x, p⟩ | j) h
    · exact Sum.inr_ne_inl h
    · exact p.elim0
    · exact Sum.inl_ne_inr h

theorem isThreePointDiagram_tripod : tripod.IsThreePointDiagram := by
  refine ⟨⟨⟨.inl ((0 : Fin 1), (0 : Fin 3))⟩, ?_⟩, Function.bijective_id⟩
  have h : ∀ a : tripod.Ends, tripod.Reach a (vertexEnd (0 : Fin 1) 0) := by
    rintro (⟨w, i⟩ | ⟨x, p⟩ | j)
    · obtain rfl : w = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact reach_vertexEnd _ _ _
    · exact p.elim0
    · exact (reach_mate _).trans (reach_vertexEnd (D := tripod) (0 : Fin 1) j 0)
  exact fun a b ↦ (h a).trans (h b).symm

end JacobiDiagram

/-- The tripod, one vertex joined to the three points, as an element of `A(3 points)conn`.


-/
noncomputable def tripod : ThreePointSpace R :=
  JacobiModule.mk JacobiDiagram.tripod isThreePointDiagram_tripod

end Canon.FiniteType
