import Canon.Lemmas.ModularFunctor.DisjointUnion

/-!
# Renumbering the boundary circles of an extended surface

A permutation `σ` of the indices of the boundary circles of an extended surface `Y` gives the
extended surface `Y.renumber σ`, whose circle with index `i` is the circle `σ i` of `Y`.  The
identity map is a homeomorphism of extended surfaces between the two, and for a transposition
the two are not equal.  A gluing that gives `Y` gives every renumbering of it as well.
-/

namespace ExtendedSurface

/-- The extended surface whose circle with index `i` is the circle `σ i` of `Y`. -/
def renumber (Y : ExtendedSurface) (σ : Equiv.Perm Y.boundaryIndex) : ExtendedSurface :=
  { Y with
    param := fun i => Y.param (σ i)
    param_injective := fun i => Y.param_injective (σ i)
    param_isPLMap := fun i => Y.param_isPLMap (σ i)
    param_disjoint := fun _ _ h => Y.param_disjoint (σ.injective.ne h)
    iUnion_range_param :=
      (σ.surjective.iUnion_comp fun i => Set.range (Y.param i)).trans Y.iUnion_range_param
    param_orientation := fun i => Y.param_orientation (σ i) }

/-- The identity map, from a surface to a renumbering of it. -/
def renumberHomeo (Y : ExtendedSurface) (σ : Equiv.Perm Y.boundaryIndex) :
    Homeo Y (Y.renumber σ) where
  toHomeomorph := Homeomorph.refl _
  map_param i := ⟨σ.symm i, fun t => (congrArg (fun j => Y.param j t) (σ.apply_symm_apply i)).symm⟩
  isOrientationPreserving c hc := ⟨c, hc, Relation.ReflTransGen.refl⟩
  map_form := (Homeo.refl Y).map_form

/-- Renumbering by a permutation that moves some index changes the surface. -/
theorem renumber_ne (Y : ExtendedSurface) (σ : Equiv.Perm Y.boundaryIndex) (i : Y.boundaryIndex)
    (hi : σ i ≠ i) : Y.renumber σ ≠ Y := by
  intro h
  have hp := congrArg (fun S : ExtendedSurface =>
    (⟨S.carrier, S.boundaryIndex, S.param⟩ : (X : Type) × (I : Type) × (I → stdPLCircle → X))) h
  have h1 := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hp).2)).2
  obtain ⟨t⟩ := PreModularFunctor.nonempty_stdPLCircle
  exact hi (PreModularFunctor.boundaryIndex_eq_of_param_eq (congrFun (congrFun h1 i) t))

/-- A gluing that gives `Z` gives every renumbering of `Z`. -/
theorem IsGluingVia.renumber {Y Z : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex}
    {e : Z.carrier ≃ₜ Y.GluedSpace τ} (he : Y.IsGluingVia τ Z e)
    (σ : Equiv.Perm Z.boundaryIndex) : Y.IsGluingVia τ (Z.renumber σ) e :=
  ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1, fun j => he.2.2.2.2 (σ j)⟩

end ExtendedSurface
