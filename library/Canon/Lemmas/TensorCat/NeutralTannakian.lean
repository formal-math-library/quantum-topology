/-
Tannakian fusion categories are the neutral Tannakian ones.
-/
import Canon.CategoryTheory.Monoidal.FibreFunctor
import Canon.CategoryTheory.Monoidal.Fusion.Tannakian.Symmetric
import Canon.Lemmas.CategoryTheory.FibreFunctor.Neutral
import Canon.Lemmas.CategoryTheory.FibreFunctor.Semisimple
import Canon.Lemmas.CategoryTheory.FibreFunctor.Symmetry
import Canon.Lemmas.FurtherProofs.EmergentFermions.Deligne.FibreRepresentation
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.SplitSimple

/-!
# Tannakian fusion categories and fibre functors

A braided fusion category over an algebraically closed field of characteristic zero is the category
of representations of a finite group exactly when it is neutral Tannakian: its Hopf algebra of
matrix coefficients is commutative of finite dimension, so it consists of the functions on a finite
group.

## Main results

* `CategoryTheory.isTannakian_iff_exists_isNeutralTannakian`.
-/

open TensorCat CategoryTheory.FibreFunctor CategoryTheory.Semisimple
  FurtherProofs.EmergentFermions

universe v u

namespace CategoryTheory

open MonoidalCategory

/-- **A fusion category is Tannakian exactly when some functor makes it neutral Tannakian.** -/
theorem isTannakian_iff_exists_isNeutralTannakian (k : Type v) [Field k] [IsAlgClosed k]
    [CharZero k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [IsFusion k C] :
    IsTannakian k C ↔ ∃ (ω : C ⥤ ModuleCat.{v} k) (_ : ω.Braided), ω.IsNeutralTannakian k := by
  have hC := fun X : C => exists_bicone_simple k X
  let r : RigidCategory C := IsMultitensor.rigidCategory k C
  constructor
  · rintro ⟨G, _, _, e, _, _⟩
    have : e.functor.Additive := Functor.additive_of_preserves_binary_products _
    let ω : C ⥤ ModuleCat.{v} k := (e.functor ⋙ Action.forget _ _) ⋙ (ModuleCat.isFG k).ι
    have := preservesFiniteLimits_of_semisimple ω hC
    have := preservesFiniteColimits_of_semisimple ω hC
    exact ⟨ω, inferInstance,
      { symmetry := symmetry_of_map_braiding ω fun A B => Functor.LaxBraided.braided A B
        monoidalPreadditive := IsMultitensor.monoidalPreadditiveB k
        monoidalLinear := IsMultitensor.monoidalLinear
        exists_dual := fun X => ⟨Xᘁ, ⟨inferInstance⟩⟩
        bijective_smul_id_unit := bijective_smul_id_unit_of_faithful ω
        additive := inferInstance
        linear := inferInstance
        preservesFiniteLimits := inferInstance
        preservesFiniteColimits := inferInstance
        faithful := inferInstance
        finite := fun X => ((e.functor ⋙ Action.forget _ _).obj X).property }⟩
  · rintro ⟨ω, _, h⟩
    have := h.additive
    have := h.linear
    have := h.faithful
    have := h.preservesFiniteLimits
    have := h.preservesFiniteColimits
    have := h.finite
    have := SimpleClass.finite_of_isFiniteAbelian k C
    obtain ⟨m, ⟨i⟩⟩ := Finite.exists_equiv_fin (SimpleClass C)
    have := finite_coendCoalgebra ω (fun j => (i.symm j).out) fun X => by
      obtain ⟨D⟩ := nonempty_decomposition_out k X
      exact ⟨D.n, fun j => i (D.idx j), fun j => D.π j ≫ eqToHom (by simp),
        fun j => eqToHom (by simp) ≫ D.ι j, by simpa using D.total⟩
    obtain ⟨G, _, _, _, _, E, _, _, _, _, _⟩ :=
      exists_braided_equivalence ω (𝟙 (𝟭 C)) (Category.comp_id _)
    exact ⟨G, inferInstance, inferInstance, E.asEquivalence, ‹E.Braided›, ‹E.Linear k›⟩

end CategoryTheory
