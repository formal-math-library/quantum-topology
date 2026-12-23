import Canon.Lemmas.SatakeTheory.DeRhamLine.ActionResolution

/-!
# The modules with connection of complexes of vector spaces

On the complexes of vector spaces without action, the functor from complexes with an action to
modules with connection is that of constant connections.

## Main results

* `SatakeTheory.ActionTuple.ofComplexes_comp_resolution`
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry DerivedGeometry.Koszul

namespace SatakeTheory.ActionTuple

variable {k : Type u} [Field k] {A : Type u} [Ring A] [Algebra k A] {R : CommDGAlgCat.{u} k}
  {δ : DGDerivation R} {t : R.obj.carrier} (ht : DGDerivation.IsCoordinate δ t) {x y : A}
  (hxy : y * x = x * y + 1)

/-- The modules with connection of complexes of vector spaces are constant. -/
theorem resolution_map_ofComplexes {V W : SemifreeOperators (groundAlgebra k)} (F : V ⟶ W) :
    (resolution ht hxy).map ((ofComplexes k A).map F) = constantMap F := by
  refine (isConeMap_resolution ht hxy _).unique ?_
  have h₀ : (toComplexes k A).map ((ofComplexes k A).map F) = F :=
    (Functor.congr_hom (ofComplexes_toComplexes (A := A)) F).trans
      ((Category.id_comp _).trans (Category.comp_id F))
  have h : (extension δ).map ((ofComplexes k A).map F) = ofConstantTuple δ (constantMap F) :=
    congrArg (fun f : V ⟶ W => ofConstantTuple δ (constantMap f)) h₀
  rw [h]
  exact ⟨rfl, fun j z => (add_zero _).symm⟩

theorem ofComplexes_comp_resolution :
    ofComplexes k A ⋙ resolution ht hxy = constantConnections δ :=
  Functor.hext (fun _ => rfl) fun _ _ F => heq_of_eq (resolution_map_ofComplexes ht hxy F)

end SatakeTheory.ActionTuple
