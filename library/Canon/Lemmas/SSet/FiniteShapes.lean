import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.CategoryTheory.FintypeCat
import Mathlib.Logic.Small.Basic
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# A small family of finite simplicial sets

Up to isomorphism the finite simplicial sets form a small family: each is a simplicial object of
the skeleton of the category of finite types.

## Main results

* `SSet.exists_small_finiteShapes`: the family.
-/

universe w u

open CategoryTheory Simplicial

namespace SSet

/-- There is a small family of finite simplicial sets containing, up to isomorphism, every finite
simplicial set. -/
theorem exists_small_finiteShapes :
    ∃ (ι : Type) (T : ι → SSet.{u}), (∀ i, (T i).Finite) ∧
      ∀ (A : SSet.{u}) [A.Finite], ∃ i, Nonempty (A ≅ T i) := by
  let T₀ : (SimplexCategoryᵒᵖ ⥤ FintypeCat.Skeleton.{0}) → SSet.{u} := fun G =>
    G ⋙ FintypeCat.Skeleton.incl ⋙ FintypeCat.incl ⋙ CategoryTheory.uliftFunctor.{u, 0}
  refine ⟨{G // (T₀ G).Finite}, fun G => T₀ G.1, fun G => G.2, fun A _ => ?_⟩
  let e := fun d : SimplexCategoryᵒᵖ => Finite.equivFin (A.obj d)
  let G : SimplexCategoryᵒᵖ ⥤ FintypeCat.Skeleton.{0} :=
    { obj := fun d => FintypeCat.Skeleton.mk (Nat.card (A.obj d))
      map := fun {d d'} f x => ULift.up (e d' (A.map f ((e d).symm x.down)))
      map_id := fun d => by
        funext x
        refine ULift.ext _ _ ?_
        rw [A.map_id]
        exact (e d).apply_symm_apply x.down
      map_comp := fun {d d' d''} f g => by
        funext x
        refine ULift.ext _ _ ?_
        rw [A.map_comp]
        exact congrArg (fun y => e d'' (A.map g y)) ((e d').symm_apply_apply _).symm }
  let i : A ≅ T₀ G :=
    NatIso.ofComponents (fun d => ((e d).trans (Equiv.ulift.symm.trans Equiv.ulift.symm)).toIso)
      fun {d d'} f => by
        ext x
        refine congrArg ULift.up (congrArg ULift.up ?_)
        exact congrArg (fun y => e d' (A.map f y)) ((e d).symm_apply_apply x).symm
  exact ⟨⟨G, finite_of_iso i⟩, ⟨i⟩⟩

end SSet
