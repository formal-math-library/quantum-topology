/-
An exact module category with trivial internal endomorphisms is the regular one.
-/
import Canon.Lemmas.Ostrik.Main
import Canon.Lemmas.DrinfeldCenter.Factorization
import Canon.Lemmas.TensorCat.ModuleEndRegular
import Canon.Lemmas.TensorCat.SelfConjugate

/-!
# Module categories with trivial algebra of internal endomorphisms

Let `m` generate a module category `M` over `C` and let `ih` be internal Homs out of `m`. When
the lineators at `m` and the unit `𝟙 ⟶ Hom(m, m)` are isomorphisms, so are the coevaluations
`X ⟶ Hom(m, X ⊙ₗ m)`, hence `X ↦ X ⊙ₗ m` is an equivalence of module categories from the
regular module category.

* `TensorCat.Ostrik.isIso_coev`: the coevaluations are isomorphisms.
* `TensorCat.Ostrik.isEquivalence_actionRight`: `X ↦ X ⊙ₗ m` is an equivalence.
* `TensorCat.isTensorEquivalent_mop_moduleEnd_of_isIso_unit`: the dual category with the
  reversed tensor product is then `C` itself.
-/

universe w v u v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

namespace TensorCat

namespace Ostrik

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] {m : M} (ih : ∀ n : M, InternalHom C m n)

/-- The coevaluation is the unit of the internal endomorphisms followed by the lineator. -/
theorem coev_eq_unit_tau (X : C) : coev ih X = (ρ_ X).inv ≫ X ◁ (ih m).unit ≫ tau ih X m := by
  apply (ih (X ⊙ₗ m)).hom_ext_ev
  rw [coev_ev, comp_actionHomLeft, comp_actionHomLeft, Category.assoc, Category.assoc, tau_ev,
    whiskerLeft_actionHomLeft, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    ← actionHomRight_comp, InternalHom.unit_ev, ← rightUnitor_actionHom, inv_hom_actionHomLeft]

/-- The coevaluations are isomorphisms when the lineators at `m` and the unit of the internal
endomorphisms are. -/
theorem isIso_coev (hiso : ∀ X : C, IsIso (tau ih X m)) (hunit : IsIso (ih m).unit) (X : C) :
    IsIso (coev ih X) := by
  have := hiso X
  rw [coev_eq_unit_tau]
  infer_instance

/-- If `m` generates and the coevaluations are isomorphisms, the functor `X ↦ X ⊙ₗ m` is an
equivalence. -/
theorem isEquivalence_actionRight [IsIdempotentComplete C] (hcoev : ∀ X : C, IsIso (coev ih X))
    (hgen : ∀ n : M, ∃ (X : C) (i : n ⟶ X ⊙ₗ m) (r : X ⊙ₗ m ⟶ n), i ≫ r = 𝟙 n) :
    (actionRight C m).IsEquivalence := by
  have key : ∀ (X Y : C) (f : X ⟶ Y),
      (ih (Y ⊙ₗ m)).homEquiv X (f ⊵ₗ m) = f ≫ coev ih Y := fun X Y f => by
    apply (ih (Y ⊙ₗ m)).hom_ext_ev
    rw [InternalHom.homEquiv_actionHomLeft_comp_ev, comp_actionHomLeft, Category.assoc, coev_ev,
      Category.comp_id]
  have hfaith : (actionRight C m).Faithful := ⟨fun {X Y} f g h => by
    have := hcoev Y
    have h' : f ⊵ₗ m = g ⊵ₗ m := h
    rw [← cancel_mono (coev ih Y), ← key, ← key, h']⟩
  have hfull : (actionRight C m).Full := ⟨fun {X Y} φ => by
    have := hcoev Y
    refine ⟨(ih (Y ⊙ₗ m)).homEquiv X φ ≫ inv (coev ih Y),
      ((ih (Y ⊙ₗ m)).homEquiv X).injective ?_⟩
    exact (key X Y _).trans (by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id])⟩
  have hess : (actionRight C m).EssSurj := by
    refine ⟨fun n => ?_⟩
    obtain ⟨X, i, r, hir⟩ := hgen n
    have := isStableUnderRetracts_essImage (actionRight C m)
    exact (actionRight C m).essImage.prop_of_retract ⟨i, r, hir⟩
      ((actionRight C m).obj_mem_essImage X)
  exact { }

end Ostrik

/-- If `m` is a simple object of an exact module category over a fusion category `C`, whose dual
category with the reversed tensor product is a fusion category, and the unit of the internal
endomorphisms of `m` is an isomorphism, then that dual category is tensor equivalent to `C`. -/
theorem isTensorEquivalent_mop_moduleEnd_of_isIso_unit (k : Type w) [Field k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]
    {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
    [IsExactModuleCategory k C M] [IsTensor k (ModuleEnd k C M)ᴹᵒᵖ] {m : M} (hm : Simple m)
    (ih : ∀ n : M, InternalHom C m n) (hunit : IsIso (ih m).unit) :
    IsTensorEquivalent k C (ModuleEnd k C M)ᴹᵒᵖ := by
  have hgen := Ostrik.exists_retract_action_of_simple k
    (Ostrik.isSemisimple_of_isExactModuleCategory k C M)
    (Ostrik.bijective_algebraMap_end_unit_moduleEnd k (C := C) (M := M)) m hm
  obtain ⟨hrigid⟩ := (inferInstance : IsMultitensor k C).rigid
  have habel : Abelian C := IsLocallyFinite.toAbelian k C
  have hcoev := Ostrik.isIso_coev ih (fun X => Ostrik.isIso_tau ih X (Xᘁ) m) hunit
  have hE : (actionRight C m).IsEquivalence := Ostrik.isEquivalence_actionRight ih hcoev hgen
  have hadd : (actionRight C m).Additive :=
    ⟨fun {_ _ f g} => ActionLinear.add_actionHomLeft (k := k) f g m⟩
  have hlin : (actionRight C m).Linear k :=
    ⟨fun {_ _} f r => ActionLinear.smul_actionHomLeft r f m⟩
  have hmp : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  have hml : MonoidalLinear k C := IsMultitensor.monoidalLinear
  have hR : ∀ X : C, PreservesFiniteColimits (tensorRight X) := preservesFiniteColimits_tensorRight
  let _ : (actionRight C m).LeftLinear C := actionRightLinear C m
  exact (isTensorEquivalent_mop_moduleEnd_self C).trans
    (isTensorEquivalent_mop_moduleEnd_of_equivalence (k := k) (actionRight C m)).symm

end TensorCat
