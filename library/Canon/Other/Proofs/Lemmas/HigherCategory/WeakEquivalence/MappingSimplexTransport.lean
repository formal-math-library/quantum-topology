import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.MappingSimplexMap
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.UliftMap

/-!
# Transport of mapping simplices which model the whole

The projection of a mapping simplex being a weak equivalence is carried along isomorphisms and to
larger universes.

## Main results

* `SSet.mappingSimplex.isWeakEquivalence_snd_preimage_iff`
* `SSet.mappingSimplex.isWeakEquivalence_snd_ulift`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

/-- A subcomplex in a larger universe. -/
def Subcomplex.uliftPart {K : SSet.{0}} (A : K.Subcomplex) :
    (uliftFunctor.{u, 0}.obj K).Subcomplex where
  obj m := {x | x.down ∈ A.obj m}
  map g _ hx := A.map g hx

namespace mappingSimplex

/-- An isomorphism carries a mapping simplex which models the whole to one which does. -/
theorem isWeakEquivalence_snd_preimage_iff {T K K' : SSet.{u}} (F : T _⦋0⦌ → K.Subcomplex)
    (e : K' ≅ K) :
    Canon.IsWeakEquivalence ((mappingSimplex fun t ↦ (F t).preimage e.hom).ι ≫ snd T K') ↔
      Canon.IsWeakEquivalence ((mappingSimplex F).ι ≫ snd T K) := by
  let F' := fun t ↦ (F t).preimage e.hom
  have hinv : ∀ m (x : K.obj m), e.hom.app m (e.inv.app m x) = x := fun m x ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id m) x
  have hinv' : ∀ m (x : K'.obj m), e.inv.app m (e.hom.app m x) = x := fun m x ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id m) x
  let φ : (mappingSimplex F' : SSet.{u}) ⟶ (mappingSimplex F : SSet.{u}) :=
    Subcomplex.lift ((mappingSimplex F').ι ≫ T ◁ e.hom) (by
      rintro m - ⟨p, rfl⟩
      exact p.2)
  let ψ : (mappingSimplex F : SSet.{u}) ⟶ (mappingSimplex F' : SSet.{u}) :=
    Subcomplex.lift ((mappingSimplex F).ι ≫ T ◁ e.inv) (by
      rintro m - ⟨p, rfl⟩ i
      change e.hom.app m (e.inv.app m p.1.2) ∈ (F _).obj m
      rw [hinv]
      exact p.2 i)
  have : IsIso φ := ⟨ψ, SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
      rw [NatTrans.comp_app_apply]
      exact Subtype.ext (Prod.ext rfl (hinv' m p.1.2)),
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
      rw [NatTrans.comp_app_apply]
      exact Subtype.ext (Prod.ext rfl (hinv m p.1.2))⟩
  have w : ((mappingSimplex F').ι ≫ snd T K') ≫ e.hom = φ ≫ (mappingSimplex F).ι ≫ snd T K :=
    rfl
  rw [← Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso e.hom), w]
  exact Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso φ)

/-- A mapping simplex which models the whole does so in a larger universe. -/
theorem isWeakEquivalence_snd_ulift {T K : SSet.{0}} (P : T _⦋0⦌ → K.Subcomplex)
    (h : Canon.IsWeakEquivalence ((mappingSimplex P).ι ≫ snd T K)) :
    Canon.IsWeakEquivalence
      ((mappingSimplex fun t : (uliftFunctor.{u, 0}.obj T) _⦋0⦌ ↦ (P t.down).uliftPart).ι ≫
        snd (uliftFunctor.{u, 0}.obj T) (uliftFunctor.{u, 0}.obj K)) := by
  let P' := fun t : (uliftFunctor.{u, 0}.obj T) _⦋0⦌ ↦ (P t.down).uliftPart
  let e : uliftFunctor.{u, 0}.obj (mappingSimplex P : SSet.{0}) ≅
      (mappingSimplex P' : SSet.{u}) :=
    { hom :=
        { app := fun m ↦ ↾fun z ↦ ⟨(⟨z.down.1.1⟩, ⟨z.down.1.2⟩), z.down.2⟩
          naturality := fun _ _ _ ↦ rfl }
      inv :=
        { app := fun m ↦ ↾fun z ↦ ⟨⟨(z.1.1.down, z.1.2.down), z.2⟩⟩
          naturality := fun _ _ _ ↦ rfl } }
  have w : uliftFunctor.{u, 0}.map ((mappingSimplex P).ι ≫ snd T K) =
      e.hom ≫ (mappingSimplex P').ι ≫ snd _ _ := rfl
  have : IsIso e.hom := e.isIso_hom
  refine (Canon.IsWeakEquivalence.comp_iff_right
    (Canon.IsWeakEquivalence.of_isIso e.hom)).1 ?_
  rw [← w]
  exact h.uliftFunctor_map

end mappingSimplex

end SSet
