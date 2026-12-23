import Canon.Lemmas.Semisimple.AdditiveExtension
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.TensorCat.Simples
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Linear functors on a fusion category are determined by their values on the simple objects

Let `C` be a fusion category over an algebraically closed field `k`.  Every object of `C` is a
finite direct sum of the chosen representatives `a.out` of the classes of simple objects, and a
morphism between two representatives is zero or a scalar multiple of an identity.  A family of
isomorphisms `T a.out ≅ T' a.out` between the values of two additive `k`-linear functors is
therefore natural with respect to the morphisms between the representatives, and it extends to
an isomorphism of functors (`CategoryTheory.Semisimple.exists_natIso_of_additive`).

* `TensorCat.exists_iso_of_forall_out_iso`: the isomorphism of functors with prescribed
  components at the representatives, for functors with values in any `k`-linear category.
* `TensorCat.nonempty_iso_of_forall_out_iso`: two additive `k`-linear endofunctors of `C` that
  agree up to isomorphism on the representatives are isomorphic.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple

universe w v' u' v u

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C]

/-- Isomorphisms between the values of two additive `k`-linear functors at the chosen simple
objects of a fusion category are the components of an isomorphism between the functors. -/
theorem exists_iso_of_forall_out_iso {D : Type u'} [Category.{v'} D] [Preadditive D]
    [Linear k D] (T T' : C ⥤ D) [T.Additive] [T'.Additive] [Functor.Linear k T]
    [Functor.Linear k T'] (φ : ∀ a : SimpleClass C, T.obj a.out ≅ T'.obj a.out) :
    ∃ τ : T ≅ T', ∀ a : SimpleClass C, τ.hom.app a.out = (φ a).hom := by
  have := IsLocallyFinite.hasKernels k C
  refine exists_natIso_of_additive (X := fun a : SimpleClass C => a.out)
    (nonempty_decomposition_out k) T T' φ ?_
  intro a a' u
  by_cases ha : a = a'
  · subst ha
    obtain ⟨c, rfl⟩ := exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end k a.out) u
    rw [Functor.map_smul, Functor.map_smul, T.map_id, T'.map_id, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, Category.comp_id]
  · rw [SimpleClass.homOrthogonal_out.eq_zero ha u, T.map_zero, T'.map_zero, zero_comp,
      comp_zero]

/-- Two additive `k`-linear endofunctors of a fusion category that agree, up to isomorphism,
on the chosen simple objects are isomorphic. -/
theorem nonempty_iso_of_forall_out_iso (T T' : C ⥤ C) [T.Additive] [T'.Additive]
    [Functor.Linear k T] [Functor.Linear k T']
    (h : ∀ a : SimpleClass C, Nonempty (T.obj a.out ≅ T'.obj a.out)) : Nonempty (T ≅ T') :=
  (exists_iso_of_forall_out_iso k T T' fun a => (h a).some).elim fun τ _ => ⟨τ⟩

end TensorCat
