/-
A basis of the spaces of morphisms of the pointed category of a bicharacter.
-/
import Canon.Lemmas.TensorCat.PointedPivotal

/-!
# A basis of the spaces of morphisms of a pointed category

In the pointed category of a bicharacter over a field, the space of morphisms between two
objects is a line when their degrees agree and zero otherwise.

* `TensorCat.Pointed.homBasis x y`: the basis of the morphisms `x ⟶ y`, indexed by the proofs
  that the degrees agree: the morphism of scalar `1` when they do, no vector otherwise.
* `TensorCat.Pointed.scalar_homBasis`: its vectors have the scalar `1`.
-/

universe v u

namespace TensorCat

namespace Pointed

open CategoryTheory

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] {c : Bicharacter G k}

open Classical in
/-- The basis of the space of morphisms between two objects of the pointed category, indexed
by the proofs that their degrees agree: the morphism of scalar `1` when they do; when they
do not the space is zero and the basis has no vector. -/
noncomputable def homBasis (x y : Pointed c) : Module.Basis (PLift (x.deg = y.deg)) k (x ⟶ y) :=
  if h : x.deg = y.deg then
    ((Module.Basis.singleton Unit k).map (homEquiv h).symm).reindex
      ⟨fun _ => ⟨h⟩, fun _ => (), fun _ => rfl, fun _ => rfl⟩
  else
    haveI : IsEmpty (PLift (x.deg = y.deg)) := ⟨fun p => h p.down⟩
    haveI : Subsingleton (x ⟶ y) :=
      ⟨fun f g => (eq_zero_of_deg_ne f h).trans (eq_zero_of_deg_ne g h).symm⟩
    Module.Basis.empty _

/-- The vectors of `homBasis` have the scalar `1`. -/
theorem scalar_homBasis (x y : Pointed c) (i : PLift (x.deg = y.deg)) :
    scalar (homBasis x y i) = 1 := by
  unfold homBasis
  rw [dif_pos i.down, Module.Basis.reindex_apply, Module.Basis.map_apply,
    Module.Basis.singleton_apply]
  rfl

end Pointed

end TensorCat
