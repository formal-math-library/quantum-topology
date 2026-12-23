import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Canon.Lemmas.DerivedGeometry.DG.TupleTensorEdges
import Canon.Lemmas.SatakeTheory.GroundLinear.Universal

/-!
# The complexes of vector spaces beneath a tuple

Over a field the members of a tuple are complexes of vector spaces, so isomorphic to semifree
ones.  This is a functor from the operator category of the action to that of the complexes of
vector spaces, which keeps tensor products.

## Main definitions and results

* `SatakeTheory.ActionTuple.toComplexes k A`, with `SatakeTheory.ActionTuple.ofComplexes_toComplexes`
-/

noncomputable section

universe u

open CategoryTheory InfinityCat DerivedGeometry DerivedGeometry.Koszul

namespace SatakeTheory

variable {k : Type u} [Field k] {A : Type u} [Ring A] [Algebra k A]

namespace ActionEntry

/-- The underlying complex of vector spaces of a member, as a semifree complex. -/
def underlying (e : ActionEntry k A) : SemifreeModule (groundAlgebra k).obj :=
  match e with
  | .inl V => V
  | .inr K => (exists_iso_semifree (total k K)).choose

/-- It is isomorphic to the member. -/
def underlyingIso (e : ActionEntry k A) : e.toDGModule ≅ e.underlying.toDGModule :=
  match e with
  | .inl V => Iso.refl V.toDGModule
  | .inr K => (exists_iso_semifree (total k K)).choose_spec.some

end ActionEntry

namespace ActionTuple

/-- A tuple is isomorphic to the tuple of underlying complexes. -/
def toComplexesIso (X : ActionTuple k A) : X.toModuleTuple ≅ SemifreeOperators.toModuleTuple
    (R := groundAlgebra k) ⟨X.index, fun a => (X.obj a).underlying⟩ :=
  familyIso fun a => (X.obj a).underlyingIso

variable (k A) in
/-- The functor to tuples of complexes of vector spaces. -/
def toComplexes : ActionTuple k A ⥤ SemifreeOperators (groundAlgebra k) where
  obj X := ⟨X.index, fun a => (X.obj a).underlying⟩
  map {X Y} F := ⟨X.toComplexesIso.inv ≫ F.1 ≫ Y.toComplexesIso.hom, groundAlgebra_hom_ext _ _⟩
  map_id X := Subtype.ext ((congrArg (X.toComplexesIso.inv ≫ ·) (Category.id_comp _)).trans
    X.toComplexesIso.inv_hom_id)
  map_comp {X Y Z} F G := Subtype.ext (by
    change X.toComplexesIso.inv ≫ (F.1 ≫ G.1) ≫ Z.toComplexesIso.hom =
      (X.toComplexesIso.inv ≫ F.1 ≫ Y.toComplexesIso.hom) ≫
        Y.toComplexesIso.inv ≫ G.1 ≫ Z.toComplexesIso.hom
    simp only [Category.assoc, Iso.hom_inv_id_assoc])

/-- The functor keeps the complexes of vector spaces. -/
theorem ofComplexes_toComplexes :
    ofComplexes k A ⋙ toComplexes k A = 𝟭 (SemifreeOperators (groundAlgebra k)) := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun X Y F => heq_of_eq (Subtype.ext ?_)
  have h : ∀ X : SemifreeOperators (groundAlgebra k),
      ((ofComplexes k A).obj X).toComplexesIso = Iso.refl X.toModuleTuple := fun X =>
    Iso.ext familyHom_id
  change ((ofComplexes k A).obj X).toComplexesIso.inv ≫ F.1 ≫
    ((ofComplexes k A).obj Y).toComplexesIso.hom = F.1
  rw [h, h]
  exact (Category.id_comp _).trans (Category.comp_id F.1)

/-- The functor keeps the positions. -/
theorem toComplexes_toFinPtd :
    toComplexes k A ⋙ SemifreeOperators.toFinPtd (groundAlgebra k) = toFinPtd k A :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ F => heq_of_eq
    ((Category.id_comp _).trans (Category.comp_id F.1.indexHom))

end ActionTuple

end SatakeTheory
