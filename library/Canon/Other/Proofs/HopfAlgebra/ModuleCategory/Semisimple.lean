import Canon.Other.Proofs.Category.Fusion.Basic
import Canon.Other.Proofs.HopfAlgebra.ModuleCategory.Abelian
import Canon.Other.Proofs.Lemmas.Category.FiniteCategory.FiniteSimpleClass
import Canon.Other.Proofs.Lemmas.Category.RegularSemisimple
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Modules over a semisimple Hopf algebra of finite dimension

The finite-dimensional modules over a semisimple Hopf algebra of finite dimension form a fusion
category.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon.FinDimModule

noncomputable section

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H]

section Bialgebra

variable [Bialgebra k H]

instance (X Y : FinDimModule k H) : Module.Finite k (X ⟶ Y) :=
  Module.Finite.of_injective ((forget k H).mapLinearMap k) fun _ _ w => hom_ext w

/-- Over a semisimple algebra every morphism of modules has a generalised inverse. -/
theorem exists_generalisedInverse [IsSemisimpleRing H] {X Y : FinDimModule k H} (f : X ⟶ Y) :
    ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  let L : X →ₗ[H] Y :=
    { toFun := f.hom.hom.hom
      map_add' := map_add _
      map_smul' := fun h x => comm_apply f h x }
  obtain ⟨r, hr⟩ := IsSemisimpleModule.extension_property L.range.subtype
    L.range.injective_subtype LinearMap.id
  obtain ⟨s, hs⟩ := IsSemisimpleModule.lifting_property L.rangeRestrict
    L.surjective_rangeRestrict LinearMap.id
  let G : Y →ₗ[H] X := s ∘ₗ r
  refine ⟨⟨FGModuleCat.ofHom (G.restrictScalars k),
    fun h => LinearMap.ext fun y => G.map_smul h y⟩,
    hom_ext (FGModuleCat.hom_ext (LinearMap.ext fun x => ?_))⟩
  show L (s (r (L x))) = L x
  have e₁ : r (L x) = L.rangeRestrict x := LinearMap.congr_fun hr (L.rangeRestrict x)
  rw [e₁]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (L.rangeRestrict x))

variable [FiniteDimensional k H]

/-- Finite-dimensional modules over a semisimple algebra form a semisimple category. -/
theorem isSemisimpleCategory [IsSemisimpleRing H] : IsSemisimpleCategory (FinDimModule k H) :=
  isSemisimpleCategory_of_generalisedInverse k fun f => exists_generalisedInverse f

variable (k H) in
/-- The regular module, on the coordinates of a basis. -/
def regular : FinDimModule k H :=
  ⟨FGModuleCat.of k (Fin (Module.finrank k H) → k),
    ((Module.finBasis k H).equivFun.conjAlgEquiv k).toAlgHom.comp (Algebra.lmul k H)⟩

/-- A vector in a module gives a morphism from the regular module. -/
def fromRegular (X : FinDimModule k H) (x : X) : regular k H ⟶ X :=
  ⟨FGModuleCat.ofHom
    ((X.action.toLinearMap.flip x) ∘ₗ (Module.finBasis k H).equivFun.symm.toLinearMap),
    fun h => LinearMap.ext fun w => by
      show X.action ((Module.finBasis k H).equivFun.symm ((Module.finBasis k H).equivFun
          (h * (Module.finBasis k H).equivFun.symm w))) x =
        X.action h (X.action ((Module.finBasis k H).equivFun.symm w) x)
      rw [LinearEquiv.symm_apply_apply, map_mul]
      rfl⟩

/-- A semisimple algebra of finite dimension has finitely many classes of simple modules. -/
theorem finite_simpleClass [IsSemisimpleRing H] : Finite (SimpleClass (FinDimModule k H)) := by
  have := isSemisimpleCategory (k := k) (H := H)
  refine finite_simpleClass_of_family (fun _ : Unit => regular k H) fun X _ => ?_
  obtain ⟨x, hx⟩ : ∃ x : X, x ≠ 0 := by
    by_contra! h
    exact id_nonzero X (hom_ext (FGModuleCat.hom_ext (LinearMap.ext h)))
  refine ⟨(), fromRegular X x, fun e => hx ?_⟩
  have h := congrArg (fun m : regular k H ⟶ X => m.hom.hom.hom
    ((Module.finBasis k H).equivFun 1)) e
  change X.action ((Module.finBasis k H).equivFun.symm ((Module.finBasis k H).equivFun 1))
    x = 0 at h
  simpa using h

end Bialgebra

variable [HopfAlgebra k H]

variable (k H) in
/-- The trivial module has only scalars as endomorphisms. -/
theorem finrank_end_unit :
    Module.finrank k (𝟙_ (FinDimModule k H) ⟶ 𝟙_ (FinDimModule k H)) = 1 := by
  refine (finrank_eq_one_iff_of_nonzero' (𝟙 (𝟙_ (FinDimModule k H))) ?_).2 fun f => ?_
  · intro h
    exact one_ne_zero (α := k) (congrArg
      (fun m : 𝟙_ (FinDimModule k H) ⟶ 𝟙_ (FinDimModule k H) => m.hom.hom.hom (1 : k)) h)
  · exact ⟨f.hom.hom.hom (1 : k),
      hom_ext (FGModuleCat.hom_ext (LinearMap.ext_ring (mul_one _)))⟩

/-- The finite-dimensional modules over a semisimple Hopf algebra of finite dimension form a
fusion category, for any choice of left duals. -/
theorem isFusionCategory [FiniteDimensional k H] [IsSemisimpleRing H]
    [RigidCategory (FinDimModule k H)] : IsFusionCategory k (FinDimModule k H) :=
  { toIsMultifusionCategory :=
      { toIsSemisimpleCategory := isSemisimpleCategory
        finiteDimensional_hom := fun _ _ => inferInstance
        finite_simpleClass := finite_simpleClass }
    finrank_end_unit := finrank_end_unit k H }

end

end Canon.FinDimModule
