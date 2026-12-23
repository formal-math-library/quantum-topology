/-
The objects at which transformations of exact functors are invertible.
-/
import Mathlib.CategoryTheory.Abelian.Subcategory

/-!
# The objects at which transformations are invertible

For a family of transformations `α i : F i ⟶ G i` of functors out of one category, the objects at
which all of them are invertible are closed under the limits and colimits that the functors keep.
If the functors are exact, these objects form an abelian subcategory closed under kernels,
cokernels and finite products.

## Main definitions and results

* `StatementNotions.EquivariantSheaf.isoLocus`: the objects.
* the instances of `ObjectProperty.IsClosedUnderKernels`, `IsClosedUnderCokernels`,
  `IsClosedUnderFiniteProducts` and `ContainsZero`.
-/

open CategoryTheory Limits

namespace StatementNotions.EquivariantSheaf

variable {I : Type*} {C : Type*} [Category* C] {D : I → Type*} [∀ i, Category* (D i)]
  {F G : ∀ i, C ⥤ D i} (α : ∀ i, F i ⟶ G i)

/-- The objects at which all the transformations are invertible. -/
def isoLocus : ObjectProperty C := fun M => ∀ i, IsIso ((α i).app M)

instance : (isoLocus α).IsClosedUnderIsomorphisms where
  of_iso {M N} e h i := by
    have := h i
    have h' : (α i).app N = (F i).map e.inv ≫ (α i).app M ≫ (G i).map e.hom := by
      rw [← (α i).naturality, ← Functor.map_comp_assoc, e.inv_hom_id, CategoryTheory.Functor.map_id,
        Category.id_comp]
    rw [h']
    infer_instance

/-- They are closed under the limits that the functors keep. -/
instance isClosedUnderLimitsOfShape_isoLocus (J : Type*) [Category* J]
    [∀ i, PreservesLimitsOfShape J (F i)] [∀ i, PreservesLimitsOfShape J (G i)] :
    (isoLocus α).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro M ⟨p⟩ i
    have := fun j => p.prop_diag_obj j i
    let β : p.diag ⋙ F i ≅ p.diag ⋙ G i :=
      NatIso.ofComponents (fun j => asIso ((α i).app (p.diag.obj j)))
        fun f => (α i).naturality (p.diag.map f)
    let hF := isLimitOfPreserves (F i) p.isLimit
    let hG := isLimitOfPreserves (G i) p.isLimit
    have h : (α i).app M = (IsLimit.conePointsIsoOfNatIso hF hG β).hom := hG.hom_ext fun j => by
      rw [IsLimit.conePointsIsoOfNatIso_hom_comp]
      exact ((α i).naturality (p.π.app j)).symm
    rw [h]
    infer_instance

/-- They are closed under the colimits that the functors keep. -/
instance isClosedUnderColimitsOfShape_isoLocus (J : Type*) [Category* J]
    [∀ i, PreservesColimitsOfShape J (F i)] [∀ i, PreservesColimitsOfShape J (G i)] :
    (isoLocus α).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro M ⟨p⟩ i
    have := fun j => p.prop_diag_obj j i
    let β : p.diag ⋙ F i ≅ p.diag ⋙ G i :=
      NatIso.ofComponents (fun j => asIso ((α i).app (p.diag.obj j)))
        fun f => (α i).naturality (p.diag.map f)
    let hF := isColimitOfPreserves (F i) p.isColimit
    let hG := isColimitOfPreserves (G i) p.isColimit
    have h : (α i).app M = (IsColimit.coconePointsIsoOfNatIso hF hG β).hom := hF.hom_ext fun j => by
      rw [IsColimit.comp_coconePointsIsoOfNatIso_hom]
      exact (α i).naturality (p.ι.app j)
    rw [h]
    infer_instance

instance [∀ i, PreservesFiniteProducts (F i)] [∀ i, PreservesFiniteProducts (G i)] :
    (isoLocus α).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape _ _ := inferInstance

instance [HasZeroMorphisms C] [∀ i, PreservesFiniteLimits (F i)]
    [∀ i, PreservesFiniteLimits (G i)] : (isoLocus α).IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨f, k, hk, hf⟩
    refine (isoLocus α).prop_of_isLimit hk ?_
    rintro (_ | _)
    exacts [hf.1, hf.2]

instance [HasZeroMorphisms C] [∀ i, PreservesFiniteColimits (F i)]
    [∀ i, PreservesFiniteColimits (G i)] : (isoLocus α).IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨f, k, hk, hf⟩
    refine (isoLocus α).prop_of_isColimit hk ?_
    rintro (_ | _)
    exacts [hf.1, hf.2]

/-- A zero object is among them. -/
instance [HasZeroMorphisms C] [HasZeroObject C] [∀ i, HasZeroMorphisms (D i)]
    [∀ i, (F i).PreservesZeroMorphisms] [∀ i, (G i).PreservesZeroMorphisms] :
    (isoLocus α).ContainsZero where
  exists_zero := ⟨_, isZero_zero C, fun i => ⟨0, ((F i).map_isZero (isZero_zero C)).eq_of_src _ _,
    ((G i).map_isZero (isZero_zero C)).eq_of_src _ _⟩⟩

end StatementNotions.EquivariantSheaf
