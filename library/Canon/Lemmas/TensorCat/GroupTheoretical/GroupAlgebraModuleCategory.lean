/-
The modules over a twisted group algebra form an indecomposable right module category.
-/
import Canon.CategoryTheory.Monoidal.Action.Linear
import Canon.Lemmas.CategoryTheory.Monoidal.TransitiveIndecomposable
import Canon.Lemmas.TensorCat.GroupTheoretical.GroupAlgebraSemisimple
import Canon.Lemmas.TensorCat.VecGForgetAction
import Mathlib.CategoryTheory.Monoidal.Action.Opposites

/-!
# The right module category of a twisted group algebra

For a twisted group algebra `A` of a subgroup in `Vec_G^ω` over a field, the action of
`Vec_G^ω` on left `A`-modules by tensoring on the right is bilinear and exact, and the
category is indecomposable: the free modules on one-dimensional objects detect zero objects
and are permuted transitively by the `δ_g`.

* `TensorCat.RightAction.isLinearRightAction`: bilinearity.
* `TensorCat.RightAction.IsTwistedGroupAlgebra.preservesFiniteLimits_actionLeft`,
  `TensorCat.RightAction.IsTwistedGroupAlgebra.preservesFiniteColimits_actionLeft`: exactness.
* `TensorCat.RightAction.IsTwistedGroupAlgebra.isIndecomposable`: indecomposability.
-/

universe u v

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalRightAction

namespace TensorCat

namespace RightAction

open VecG FreeLeftModule

variable {k : Type u} [Field k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- The action of `Vec_G^ω` on the modules over one of its algebras is bilinear. -/
theorem isLinearRightAction (A : VecG k ω) [MonObj A] :
    IsLinearRightAction k (VecG k ω) (CategoryTheory.Mod (VecG k ω) A) where
  add_actionHomLeft f g _ :=
    CategoryTheory.Mod.hom_ext _ _ (MonoidalPreadditive.add_whiskerRight f.hom g.hom)
  smul_actionHomLeft r _ _ f a := FreeLeftModule.smul_actionHomLeft r f a
  actionHomRight_add _ _ _ f g :=
    CategoryTheory.Mod.hom_ext _ _ (MonoidalPreadditive.whiskerLeft_add f g)
  actionHomRight_smul r m _ _ f :=
    CategoryTheory.Mod.hom_ext _ _ (MonoidalLinear.whiskerLeft_smul m.X r f)

/-- An additive functor from a semisimple locally finite category to a locally finite one
preserves finite limits and finite colimits. -/
theorem preservesFinite_of_isLocallyFinite (k : Type*) [Field k] {C : Type*} [Category C]
    [Preadditive C] [Linear k C] [IsLocallyFinite k C] [IsSemisimple C] {D : Type*} [Category D]
    [Preadditive D] [Linear k D] [IsLocallyFinite k D] (F : C ⥤ D) [F.Additive] :
    PreservesFiniteLimits F ∧ PreservesFiniteColimits F := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := D)
  subst ha
  exact ⟨preservesFiniteLimits_of_isSemisimple k F, preservesFiniteColimits_of_isSemisimple k F⟩

namespace IsTwistedGroupAlgebra

variable {A : VecG k ω} [MonObj A] {L : Subgroup G} {ψ : L → L → kˣ} {e : L ≃ A.ι}

/-- Acting on a module is a left exact functor of the acting object. -/
theorem preservesFiniteLimits_actionLeft [Finite G] (hA : IsTwistedGroupAlgebra A L ψ e)
    (m : CategoryTheory.Mod (VecG k ω) A) :
    PreservesFiniteLimits (actionLeft (VecG k ω) m) := by
  have := isLinearRightAction (k := k) A
  have : (actionLeft (VecG k ω) m).Additive :=
    ⟨fun {_ _ f g} => IsLinearRightAction.actionHomRight_add (k := k) m f g⟩
  have := hA.isLocallyFinite
  exact (preservesFinite_of_isLocallyFinite k _).1

/-- Acting on a module is a right exact functor of the acting object. -/
theorem preservesFiniteColimits_actionLeft [Finite G] (hA : IsTwistedGroupAlgebra A L ψ e)
    (m : CategoryTheory.Mod (VecG k ω) A) :
    PreservesFiniteColimits (actionLeft (VecG k ω) m) := by
  have := isLinearRightAction (k := k) A
  have : (actionLeft (VecG k ω) m).Additive :=
    ⟨fun {_ _ f g} => IsLinearRightAction.actionHomRight_add (k := k) m f g⟩
  have := hA.isLocallyFinite
  exact (preservesFinite_of_isLocallyFinite k _).2

/-- A module receiving only zero morphisms from the free modules on lines is zero. -/
theorem isZero_of_forall_free (hA : IsTwistedGroupAlgebra A L ψ e)
    (m : CategoryTheory.Mod (VecG k ω) A)
    (h : ∀ (g : G) (f : free A (single k ω g) ⟶ m), f = 0) : IsZero m := by
  obtain ⟨n, c, b, ⟨hb⟩, ⟨φ⟩⟩ := hA.exists_decomposition m
  refine IsZero.of_iso ?_ φ
  rw [IsZero.iff_id_eq_zero, ← IsBilimit.total hb]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [(cancel_mono φ.inv).1 ((h (c i) (b.ι i ≫ φ.inv)).trans zero_comp.symm), comp_zero]

/-- The free modules on `δ_g` and `δ_h` differ by the action of `δ_{g⁻¹h}`. -/
theorem nonempty_action_free_iso (g h : G) :
    Nonempty (free A (single k ω g) ⊙ᵣ single k ω (g⁻¹ * h) ≅ free A (single k ω h)) :=
  ⟨(αᵣ (CategoryTheory.Mod.regular A) (single k ω g) (single k ω (g⁻¹ * h))).symm ≪≫
    (actionLeft (VecG k ω) (CategoryTheory.Mod.regular A)).mapIso
      (singleTensorIso g (g⁻¹ * h) ≪≫ eqToIso (by rw [mul_inv_cancel_left]))⟩

/-- The modules over a twisted group algebra form an indecomposable module category. -/
theorem isIndecomposable (hA : IsTwistedGroupAlgebra A L ψ e) :
    letI := MonoidalLeftAction.monoidalOppositeLeftAction (VecG k ω)
      (CategoryTheory.Mod (VecG k ω) A)
    IsIndecomposableModuleCategory (VecG k ω)ᴹᵒᵖ (CategoryTheory.Mod (VecG k ω) A) := by
  let := MonoidalLeftAction.monoidalOppositeLeftAction (VecG k ω)
    (CategoryTheory.Mod (VecG k ω) A)
  have := CategoryTheory.Mod.hasFiniteBiproducts (C := VecG k ω) (A := A)
  have := hasZeroObject_of_hasFiniteBiproducts (CategoryTheory.Mod (VecG k ω) A)
  open ZeroObject in
  refine isIndecomposableModuleCategory_of_transitive (fun g : G => free A (single k ω g))
    (0 : CategoryTheory.Mod (VecG k ω) A) (isZero_zero _) (fun g => hA.id_free_ne_zero _)
    (fun g p hp => ?_) hA.isZero_of_forall_free (fun c => ?_)
    (fun g h => ⟨MonoidalOpposite.mop (single k ω (g⁻¹ * h)), nonempty_action_free_iso g h⟩)
  · obtain ⟨r, rfl⟩ := hA.exists_eq_smul_id (single k ω g) p
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, ← sub_eq_zero,
      ← sub_smul] at hp
    rcases smul_eq_zero.1 hp with hr | h0
    · rcases mul_eq_zero.1 (show r * (r - 1) = 0 by linear_combination hr) with h0 | h1
      · exact Or.inl (by rw [h0, zero_smul])
      · exact Or.inr (by rw [sub_eq_zero.1 h1, one_smul])
    · exact absurd h0 (hA.id_free_ne_zero _)
  · change IsZero ((0 : CategoryTheory.Mod (VecG k ω) A) ⊙ᵣ MonoidalOpposite.unmop c)
    rw [IsZero.iff_id_eq_zero]
    refine CategoryTheory.Mod.hom_ext _ _ ?_
    have h := congrArg (fun f => CategoryTheory.Mod.Hom.hom f)
      ((IsZero.iff_id_eq_zero _).1 (isZero_zero (CategoryTheory.Mod (VecG k ω) A)))
    change 𝟙 (_ ⊗ MonoidalOpposite.unmop c) = 0
    rw [← MonoidalCategory.id_whiskerRight]
    exact (congrArg (· ▷ MonoidalOpposite.unmop c) h).trans MonoidalPreadditive.zero_whiskerRight

end IsTwistedGroupAlgebra

end RightAction

end TensorCat
