import Canon.Lemmas.HigherCat.ToComponents
import Canon.Published3.SimplicialSet.InjectivelyFibrant

/-!
# Diagrams of sets are injectively fibrant

## Main results

* `Supplements.isInjectivelyFibrant_discrete`: a map to a diagram of sets extends, in exactly one
  way, along every map that is bijective on components.
-/

open CategoryTheory Simplicial HigherCat
open Published3 (IsInjectivelyFibrant)

noncomputable section

namespace Supplements

universe u

variable {K L : SSet.{u}} {S : Type u}

/-- A map to a set is determined along a weak equivalence. -/
theorem discrete_hom_ext_of_isWeakEquivalence {i : K ⟶ L} (hi : IsWeakEquivalence i)
    {f g : L ⟶ discrete.obj S} (h : i ≫ f = i ≫ g) : f = g := by
  have h' := congrArg discreteHomEquiv h
  rw [discreteHomEquiv_comp, discreteHomEquiv_comp] at h'
  exact discreteHomEquiv.injective (hi.bijective_mapπ₀.2.injective_comp_right h')

/-- A map to a set extends along a weak equivalence. -/
theorem exists_extension_discrete {i : K ⟶ L} (hi : IsWeakEquivalence i)
    (f : K ⟶ discrete.obj S) : ∃ g, i ≫ g = f := by
  let e := Equiv.ofBijective _ hi.bijective_mapπ₀
  refine ⟨discreteHomEquiv.symm (discreteHomEquiv f ∘ e.symm), discreteHomEquiv.injective ?_⟩
  rw [discreteHomEquiv_comp, Equiv.apply_symm_apply]
  exact funext fun c => congrArg (discreteHomEquiv f) (e.symm_apply_apply c)

/-- A diagram of sets is injectively fibrant. -/
theorem isInjectivelyFibrant_discrete {J : Type*} [Category* J] (V : J ⥤ Type u) :
    IsInjectivelyFibrant (V ⋙ discrete) := by
  intro A B i _ hi f
  choose g hg using fun j => exists_extension_discrete (hi j) (f.app j)
  refine ⟨{ app := g, naturality := fun j j' φ => ?_ }, NatTrans.ext (funext hg)⟩
  refine discrete_hom_ext_of_isWeakEquivalence (hi j) ?_
  rw [← i.naturality_assoc, hg, f.naturality, ← Category.assoc, hg]

end Supplements
