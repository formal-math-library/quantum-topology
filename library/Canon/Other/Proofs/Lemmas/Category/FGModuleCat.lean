import Canon.Other.Proofs.Category.Semisimple
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Finite-dimensional vector spaces as a semisimple rigid category

The category `FGModuleCat k` of finite-dimensional vector spaces over a field is semisimple and
rigid, with one simple object up to isomorphism, the field itself.
-/

universe u

namespace Canon.FGModuleCat

open CategoryTheory Limits MonoidalCategory

variable (k : Type u) [Field k]

/-- Finite-dimensional vector spaces form a rigid category: left duals come from right duals by
the symmetry. -/
@[instance_reducible]
noncomputable def rigidCategory : RigidCategory (FGModuleCat.{u} k) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

variable {k}

theorem mono_iff_injective {V W : FGModuleCat.{u} k} (f : V ⟶ W) :
    Mono f ↔ Function.Injective f.hom.hom := by
  rw [← ModuleCat.mono_iff_injective]
  exact ⟨fun _ => inferInstanceAs (Mono ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map f)),
    fun h => (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).mono_of_mono_map h⟩

variable (k) in
/-- The field, as an object of the category of finite-dimensional vector spaces over it, is
simple. -/
theorem simple_self : Simple (FGModuleCat.of k k) := by
  refine ⟨fun {Y} f hf => ?_⟩
  have hinj := (mono_iff_injective f).mp hf
  refine ⟨fun h hz => ?_, fun hne => ?_⟩
  · have : 𝟙 (FGModuleCat.of k k) = 0 := by
      rw [← IsIso.inv_hom_id f]
      simp [hz]
    have h1 := congrArg (fun g => g.hom.hom (1 : k)) this
    exact one_ne_zero h1
  · have hsurj : Function.Surjective f.hom.hom := by
      obtain ⟨y, hy⟩ : ∃ y, f.hom.hom y ≠ (0 : k) := by
        by_contra! h
        exact hne (by ext y; exact h y)
      intro c
      refine ⟨((c : k) * (f.hom.hom y : k)⁻¹) • y, ?_⟩
      rw [map_smul]
      exact inv_mul_cancel_right₀ hy c
    exact (LinearEquiv.ofBijective f.hom.hom ⟨hinj, hsurj⟩).toFGModuleCatIso.isIso_hom

/-- A finite-dimensional vector space is a finite direct sum of copies of the field. -/
theorem isSemisimpleObject (V : FGModuleCat.{u} k) : IsSemisimpleObject V := by
  classical
  let n := Module.finrank k V
  let b : Bicone fun _ : Fin n => FGModuleCat.of k k :=
    { pt := FGModuleCat.of k (Fin n → k)
      π := fun i => FGModuleCat.ofHom (LinearMap.proj i)
      ι := fun i => FGModuleCat.ofHom (LinearMap.single k (fun _ : Fin n => k) i)
      ι_π := fun i j => by
        rcases eq_or_ne i j with rfl | h
        · simp only [dite_true, eqToHom_refl]
          ext
          exact Pi.single_eq_same (M := fun _ : Fin n => k) i 1
        · rw [dif_neg h]
          ext
          exact Pi.single_eq_of_ne (M := fun _ : Fin n => k) h.symm 1 }
  refine ⟨n, _, fun _ => simple_self k, b, ⟨isBilimitOfTotal b ?_⟩,
    ⟨(Module.finBasis k V).equivFun.toFGModuleCatIso⟩⟩
  change (∑ j, FGModuleCat.ofHom (LinearMap.proj j) ≫
    FGModuleCat.ofHom (LinearMap.single k (fun _ : Fin n => k) j)) = 𝟙 _
  apply (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map_injective
  rw [Functor.map_sum]
  refine ModuleCat.hom_ext ?_
  rw [ModuleCat.hom_sum]
  refine LinearMap.ext fun x => funext fun i => ?_
  rw [LinearMap.sum_apply, Finset.sum_apply]
  refine (Finset.sum_eq_single i (fun j _ hj => ?_) (fun hi => absurd (Finset.mem_univ i) hi)).trans
    ?_
  · exact Pi.single_eq_of_ne (M := fun _ : Fin n => k) hj.symm (x j)
  · exact Pi.single_eq_same (M := fun _ : Fin n => k) i (x i)

instance : IsSemisimpleCategory (FGModuleCat.{u} k) where
  isSemisimpleObject := isSemisimpleObject

/-- A simple finite-dimensional vector space is a line. -/
theorem nonempty_iso_self (V : FGModuleCat.{u} k) [Simple V] :
    Nonempty (V ≅ FGModuleCat.of k k) := by
  have := simple_self k
  obtain ⟨v, hv⟩ : ∃ v : V, v ≠ 0 := by
    by_contra! h
    exact id_nonzero V (by ext x; exact h x)
  let f : FGModuleCat.of k k ⟶ V := FGModuleCat.ofHom (LinearMap.toSpanSingleton k V v)
  have hf : f ≠ 0 := fun h => hv <|
    (one_smul k v).symm.trans (congrArg (fun g => g.hom.hom (1 : k)) h)
  have := isIso_of_hom_simple hf
  exact ⟨(asIso f).symm⟩

theorem simpleClass_eq (s : SimpleClass (FGModuleCat.{u} k)) :
    s = @SimpleClass.mk _ _ _ (FGModuleCat.of k k) (simple_self k) := by
  have := simple_self k
  rw [← SimpleClass.mk_rep s, SimpleClass.mk_eq_mk_iff]
  exact nonempty_iso_self s.rep

theorem finrank_end_unit :
    Module.finrank k (𝟙_ (FGModuleCat.{u} k) ⟶ 𝟙_ (FGModuleCat.{u} k)) = 1 := by
  refine Eq.trans (LinearEquiv.finrank_eq (?_ : (𝟙_ (FGModuleCat.{u} k) ⟶ 𝟙_ (FGModuleCat.{u} k))
    ≃ₗ[k] (k →ₗ[k] k))) ((Module.finrank_linearMap k k k k).trans (by simp))
  exact InducedCategory.homLinearEquiv.trans ModuleCat.homLinearEquiv

end Canon.FGModuleCat
