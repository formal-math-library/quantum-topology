/-
A pivotal structure on a fusion category over an algebraically closed field is spherical as
soon as the two dimensions of every simple object agree.
-/
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.TensorCat.PivotalCyclic
import Canon.Lemmas.TensorCat.PivotalTrace

/-!
# Spherical structures on a fusion category, through dimensions

Let `C` be a fusion category over an algebraically closed field `k`, with a pivotal structure.
Both traces are cyclic and additive, every object is a finite direct sum of simple objects, and
an endomorphism of a simple object is a scalar.  So the two traces of an endomorphism are
determined by the two dimensions of the simple objects:

* `TensorCat.isSpherical_of_forall_simple_leftTrace_id_eq`: if the left and the right trace of
  the identity agree on every simple object, they agree on every endomorphism;
* `TensorCat.isSpherical_iff_forall_leftTrace_id_eq`: the pivotal structure is spherical exactly
  when the two dimensions of every object agree.
-/

universe w v u

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]

/-- A pivotal structure on a fusion category over an algebraically closed field whose left and
right trace agree on the identity of every simple object is spherical: the two traces agree on
every endomorphism. -/
theorem isSpherical_of_forall_simple_leftTrace_id_eq (hC : IsFusion k C)
    (h : ∀ X : C, Simple X →
      PivotalCategoryB.leftTrace (𝟙 X) = PivotalCategoryB.rightTrace (𝟙 X)) :
    IsSpherical C := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hS := isSplitSemisimple_out k hC
  refine ⟨fun {Z} f => ?_⟩
  obtain ⟨D⟩ := hS.decomp Z
  rw [D.cyclic_eq_sum (fun _ g => PivotalCategoryB.leftTrace g)
      PivotalCategoryB.leftTrace_zero (fun _ => PivotalCategoryB.leftTrace_add)
      (fun _ _ => PivotalCategoryB.leftTrace_comp_comm) f,
    D.cyclic_eq_sum (fun _ g => PivotalCategoryB.rightTrace g)
      PivotalCategoryB.rightTrace_zero (fun _ => PivotalCategoryB.rightTrace_add)
      (fun _ _ => PivotalCategoryB.rightTrace_comp_comm) f]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨c, hc⟩ := hS.scalar (D.idx j) (D.ι j ≫ f ≫ D.π j)
  rw [hc, PivotalCategoryB.leftTrace_smul, PivotalCategoryB.rightTrace_smul,
    h _ inferInstance]

/-- A pivotal structure on a fusion category over an algebraically closed field is spherical
exactly when the left and the right trace of the identity of every object agree, that is, when
every object has the same dimension on both sides. -/
theorem isSpherical_iff_forall_leftTrace_id_eq (hC : IsFusion k C) :
    IsSpherical C ↔
      ∀ X : C, PivotalCategoryB.leftTrace (𝟙 X) = PivotalCategoryB.rightTrace (𝟙 X) :=
  ⟨fun h X => h.leftTrace_eq_rightTrace (𝟙 X),
    fun h => isSpherical_of_forall_simple_leftTrace_id_eq k hC fun X _ => h X⟩

end TensorCat
