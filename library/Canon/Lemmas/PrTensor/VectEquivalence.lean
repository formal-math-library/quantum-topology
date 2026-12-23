/-
Categories that are equivalent to the category of vector spaces: between any two of their
non-zero objects there is a non-zero morphism, which fails for the modules over a product of
two fields.
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Ideal.Span

/-!
# An invariant of the category of vector spaces

* `PrTensorLemmas.exists_hom_ne_zero_moduleCat`: between two non-zero vector spaces there is a
  non-zero linear map.
* `PrTensorLemmas.exists_hom_ne_zero_of_equivalence_moduleCat`: the same in every preadditive
  category that is equivalent to the category of vector spaces by an additive functor.
* `PrTensorLemmas.exists_not_isZero_forall_hom_eq_zero_moduleCat_prod`: over the product of a
  field with itself there are two non-zero modules without non-zero linear maps from the first
  to the second.
* `PrTensorLemmas.not_exists_additive_equivalence_moduleCat_prod`: so the modules over
  `k × k` are not equivalent to the vector spaces over `k` by an additive functor.
-/

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits

universe u

variable (k : Type u) [Field k]

/-- Between two non-zero vector spaces there is a non-zero linear map. -/
theorem exists_hom_ne_zero_moduleCat (V W : ModuleCat.{u} k) (hV : ¬ IsZero V)
    (hW : ¬ IsZero W) : ∃ f : V ⟶ W, f ≠ 0 := by
  have hV' : ∃ v : V, v ≠ 0 := by
    by_contra h
    have h' : ∀ a : V, a = 0 := fun a => by_contra fun ha => h ⟨a, ha⟩
    exact hV (@ModuleCat.isZero_of_subsingleton _ _ V ⟨fun a b => (h' a).trans (h' b).symm⟩)
  have hW' : ∃ w : W, w ≠ 0 := by
    by_contra h
    have h' : ∀ a : W, a = 0 := fun a => by_contra fun ha => h ⟨a, ha⟩
    exact hW (@ModuleCat.isZero_of_subsingleton _ _ W ⟨fun a b => (h' a).trans (h' b).symm⟩)
  obtain ⟨v, hv⟩ := hV'
  obtain ⟨w, hw⟩ := hW'
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.toSpanSingleton k V v)
    (LinearMap.ker_toSpanSingleton k hv)
  refine ⟨ModuleCat.ofHom ((LinearMap.toSpanSingleton k W w).comp g), fun h => hw ?_⟩
  have h1 : g v = 1 := by
    have := congrArg (fun φ : k →ₗ[k] k => φ 1) hg
    simpa using this
  have h2 := congrArg (fun φ : V ⟶ W => φ.hom v) h
  simpa [h1] using h2

variable {k} in
/-- In a preadditive category that is equivalent to the category of vector spaces by an
additive functor there is a non-zero morphism between any two non-zero objects. -/
theorem exists_hom_ne_zero_of_equivalence_moduleCat {C : Type*} [Category C] [Preadditive C]
    (e : ModuleCat.{u} k ≌ C) [e.functor.Additive] (x y : C) (hx : ¬ IsZero x)
    (hy : ¬ IsZero y) : ∃ f : x ⟶ y, f ≠ 0 := by
  have hx' : ¬ IsZero (e.inverse.obj x) := fun h =>
    hx ((e.functor.map_isZero h).of_iso (e.counitIso.app x).symm)
  have hy' : ¬ IsZero (e.inverse.obj y) := fun h =>
    hy ((e.functor.map_isZero h).of_iso (e.counitIso.app y).symm)
  obtain ⟨g, hg⟩ := exists_hom_ne_zero_moduleCat k _ _ hx' hy'
  refine ⟨e.counitIso.inv.app x ≫ e.functor.map g ≫ e.counitIso.hom.app y, fun h => hg ?_⟩
  have h1 : e.functor.map g = 0 := by
    have h2 := congrArg (fun φ => e.counitIso.hom.app x ≫ φ ≫ e.counitIso.inv.app y) h
    simpa using h2
  exact e.functor.map_injective (h1.trans (e.functor.map_zero _ _).symm)

/-- Over the product of a field with itself there are two non-zero modules, the two factors,
without non-zero linear maps from the first to the second. -/
theorem exists_not_isZero_forall_hom_eq_zero_moduleCat_prod :
    ∃ x y : ModuleCat.{u} (k × k), ¬ IsZero x ∧ ¬ IsZero y ∧ ∀ f : x ⟶ y, f = 0 := by
  let I₁ : Ideal (k × k) := Ideal.span {((1 : k), (0 : k))}
  let I₂ : Ideal (k × k) := Ideal.span {((0 : k), (1 : k))}
  have h₁ : ∀ z : I₁, (((1 : k), (0 : k)) : k × k) • z = z := by
    rintro ⟨z, hz⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    ext <;> simp
  have h₂ : ∀ z : I₂, (((1 : k), (0 : k)) : k × k) • z = 0 := by
    rintro ⟨z, hz⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    ext <;> simp
  refine ⟨ModuleCat.of (k × k) I₁, ModuleCat.of (k × k) I₂, fun h => ?_, fun h => ?_,
    fun f => ?_⟩
  · have h0 := (IsZero.iff_id_eq_zero _).1 h
    have h1 := congrArg (fun φ : ModuleCat.of (k × k) I₁ ⟶ ModuleCat.of (k × k) I₁ =>
      φ.hom ⟨((1 : k), (0 : k)), Ideal.subset_span rfl⟩) h0
    have h2 := congrArg (fun z : I₁ => (z : k × k).1) h1
    simp at h2
  · have h0 := (IsZero.iff_id_eq_zero _).1 h
    have h1 := congrArg (fun φ : ModuleCat.of (k × k) I₂ ⟶ ModuleCat.of (k × k) I₂ =>
      φ.hom ⟨((0 : k), (1 : k)), Ideal.subset_span rfl⟩) h0
    have h2 := congrArg (fun z : I₂ => (z : k × k).2) h1
    simp at h2
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    have h3 : f.hom z = f.hom ((((1 : k), (0 : k)) : k × k) • z) := by rw [h₁ z]
    rw [h3, map_smul, h₂]
    rfl

/-- The modules over the product of a field `k` with itself are not equivalent to the vector
spaces over `k` by an additive functor. -/
theorem not_exists_additive_equivalence_moduleCat_prod :
    ¬ ∃ e : ModuleCat.{u} k ≌ ModuleCat.{u} (k × k), e.functor.Additive := by
  rintro ⟨e, he⟩
  obtain ⟨x, y, hx, hy, h⟩ := exists_not_isZero_forall_hom_eq_zero_moduleCat_prod k
  obtain ⟨f, hf⟩ := exists_hom_ne_zero_of_equivalence_moduleCat e x y hx hy
  exact hf (h f)

end PrTensorLemmas
