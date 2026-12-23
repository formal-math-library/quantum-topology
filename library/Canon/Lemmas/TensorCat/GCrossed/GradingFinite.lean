/-
The gradings of a fusion category by a finite group are finitely many.
-/
import Canon.Lemmas.TensorCat.GradingFPdim

/-!
# The gradings of a fusion category by a finite group are finitely many

Let `C` be a fusion category over an algebraically closed field `k` and `G` a group.  A simple
object of `C` is homogeneous for every grading `γ` of `C` by `G`, so `γ` gives a degree to the
representative of each class of simple objects.  These degrees determine the grading: an
object is homogeneous of degree `g` if and only if every simple object with a non-zero morphism
to it has degree `g`.

* `TensorCat.Grading.exists_degree`: a grading gives a degree to every class of simple objects;
* `TensorCat.Grading.eq_of_degree`: two gradings that give the same degrees to the classes of
  simple objects are equal;
* `TensorCat.Grading.finite`: for a finite group `G` the gradings of `C` by `G` are finitely
  many.

This is the first step in counting the braided `G`-crossed structures on a fixed fusion
category.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w w' v u

namespace Grading

section Ext

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C]

/-- Two gradings with the same homogeneous objects are equal. -/
theorem eq_of_component_eq {γ γ' : Grading G C} (h : γ.component = γ'.component) : γ = γ' := by
  cases γ
  cases γ'
  cases h
  rfl

end Ext

variable (k : Type w) [Field k] [IsAlgClosed k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C]

omit [IsAlgClosed k] in
include k in
/-- A grading of a fusion category gives a degree to the representative of every class of
simple objects. -/
theorem exists_degree (γ : Grading G C) :
    ∃ deg : SimpleClass C → G, ∀ a, γ.component (deg a) a.out := by
  let _ := IsLocallyFinite.toAbelian k C
  exact ⟨fun a => (γ.exists_component_of_simple a.out).choose,
    fun a => (γ.exists_component_of_simple a.out).choose_spec⟩

omit [IsAlgClosed k] in
include k in
/-- If two gradings of a fusion category give the same degrees to the representatives of the
classes of simple objects, every homogeneous object of the first is homogeneous of the same
degree for the second. -/
theorem component_of_degree {γ γ' : Grading G C} {deg : SimpleClass C → G}
    (h : ∀ a, γ.component (deg a) a.out) (h' : ∀ a, γ'.component (deg a) a.out) {g : G}
    {X : C} (hX : γ.component g X) : γ'.component g X := by
  obtain ⟨n, g', Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ'.exists_decomposition X
  refine γ'.of_iso e.symm (γ'.biproduct_mem g b hb fun i => ?_)
  by_cases hi : IsZero (Y i)
  · exact γ'.of_isZero g hi
  · -- the summand `Y i` is homogeneous of degree `g` for the first grading
    have hYi : γ.component g (Y i) :=
      γ.of_retract (b.ι i ≫ e.inv) (e.hom ≫ b.π i)
        (by rw [Category.assoc, Iso.inv_hom_id_assoc, b.ι_π, dif_pos rfl, eqToHom_refl]) hX
    -- a simple object maps to it by a non-zero morphism
    obtain ⟨a, ha⟩ := exists_finrank_out_ne_zero k hi
    have := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero ha)
    obtain ⟨f, hf⟩ := exists_ne (0 : a.out ⟶ Y i)
    have h1 : deg a = g := γ.eq_of_hom_ne_zero (h a) hYi hf
    have h2 : deg a = g' i := γ'.eq_of_hom_ne_zero (h' a) (hY i) hf
    rw [← h1, h2]
    exact hY i

omit [IsAlgClosed k] in
include k in
/-- Two gradings of a fusion category that give the same degrees to the representatives of the
classes of simple objects are equal. -/
theorem eq_of_degree {γ γ' : Grading G C} {deg : SimpleClass C → G}
    (h : ∀ a, γ.component (deg a) a.out) (h' : ∀ a, γ'.component (deg a) a.out) : γ = γ' := by
  refine eq_of_component_eq ?_
  funext g
  ext X
  exact ⟨fun hX => component_of_degree k h h' hX, fun hX => component_of_degree k h' h hX⟩

omit [IsAlgClosed k] in
include k in
/-- **The gradings of a fusion category by a finite group are finitely many**: a grading is
determined by the degrees of the representatives of the finitely many classes of simple
objects. -/
theorem finite [Finite G] : Finite (Grading G C) := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  refine Finite.of_injective
    (fun γ : Grading G C => (exists_degree k γ).choose) fun γ γ' hγ => ?_
  have h := (exists_degree k γ).choose_spec
  have h' := (exists_degree k γ').choose_spec
  simp only at hγ
  rw [hγ] at h
  exact eq_of_degree k h h'

end Grading

end TensorCat
