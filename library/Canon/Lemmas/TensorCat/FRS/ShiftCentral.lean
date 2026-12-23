/-
Maps out of shifted regular bimodules as central morphisms.
-/
import Canon.Lemmas.TensorCat.FRS.Bridge
import Canon.Lemmas.TensorCat.FRS.CentralHom

/-!
# Maps out of the shifted regular bimodule as central morphisms

The bimodule maps `U ⊗ A ⊗ V ⟶ A` whose crossings are `c_{A,U}` and `c_{V,A}` are the same as
the central morphisms `U ⊗ V ⟶ A` for the crossing `TensorCat.oppositeCrossing A U V`.

* `TensorCat.inductionMultiplicity_eq_trace_averageMap`: hence the induction multiplicity is the
  trace of the averaging on `U ⊗ V ⟶ A`.
-/

universe w v u

open CategoryTheory MonoidalCategory MonObj BraidedCategory

attribute [local instance] Bimod.bimodPreadditive Bimod.bimodLinear

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The crossing of `A` past `U ⊗ V` over `U` and under `V`. -/
def oppositeCrossing (A U V : C) : A ⊗ (U ⊗ V) ⟶ (U ⊗ V) ⊗ A :=
  (α_ A U V).inv ≫ (β_ A U).hom ▷ V ≫ (α_ U A V).hom ≫ U ◁ (β_ V A).inv ≫ (α_ U V A).inv

variable {A : C} [MonObj A]

/-- The crossing past `U ⊗ V` is compatible with the multiplication. -/
theorem oppositeCrossing_mul (U V : C) :
    μ[A] ▷ (U ⊗ V) ≫ oppositeCrossing A U V =
      (α_ A A (U ⊗ V)).hom ≫ A ◁ oppositeCrossing A U V ≫ (α_ A (U ⊗ V) A).inv ≫
        oppositeCrossing A U V ▷ A ≫ (α_ (U ⊗ V) A A).hom ≫ (U ⊗ V) ◁ μ[A] := by
  dsimp only [oppositeCrossing]
  calc _ = 𝟙 _ ⊗≫ (μ[A] ▷ U ≫ (β_ A U).hom) ▷ V ⊗≫ U ◁ (β_ V A).inv ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (β_ (A ⊗ A) U).hom ▷ V ⊗≫ U ◁ (μ[A] ▷ V ≫ (β_ V A).inv) ⊗≫ 𝟙 _ := by
      rw [braiding_naturality_left]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (β_ A U).hom ▷ V ⊗≫ ((β_ A U).hom ▷ (A ⊗ V) ≫
          (U ⊗ A) ◁ (β_ V A).inv) ⊗≫ U ◁ ((β_ V A).inv ▷ A) ⊗≫ (U ⊗ V) ◁ μ[A] ⊗≫ 𝟙 _ := by
      rw [braiding_inv_naturality_left, braiding_tensor_left_hom, braiding_tensor_right_inv]
      monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- The bimodule map out of the shifted regular bimodule given by a central morphism. -/
def shiftOfCentral (U V : C) (f : U ⊗ V ⟶ A)
    (hf : A ◁ f ≫ μ[A] = oppositeCrossing A U V ≫ f ▷ A ≫ μ[A]) :
    Bimod.shift (Center.revObj U) (Center.ofBraidedObj V) (Bimod.regular (Mon.mk A)) ⟶
      Bimod.regular (Mon.mk A) where
  hom := U ◁ (β_ V A).inv ≫ (α_ U V A).inv ≫ f ▷ A ≫ μ[A]
  left_act_hom := by
    change ((α_ A U (A ⊗ V)).inv ≫ (β_ A U).hom ▷ (A ⊗ V) ≫ (α_ U A (A ⊗ V)).hom ≫
        U ◁ ((α_ A A V).inv ≫ μ[A] ▷ V)) ≫ U ◁ (β_ V A).inv ≫ (α_ U V A).inv ≫ f ▷ A ≫ μ[A] =
      A ◁ (U ◁ (β_ V A).inv ≫ (α_ U V A).inv ≫ f ▷ A ≫ μ[A]) ≫ μ[A]
    have hμ := oppositeCrossing_mul (A := A) U V
    have h1 : U ◁ (β_ V A).inv ≫ (α_ U V A).inv ≫ f ▷ A ≫ μ[A] =
        (α_ U A V).inv ≫ (β_ A U).inv ▷ V ≫ (α_ A U V).hom ≫ A ◁ f ≫ μ[A] := by
      rw [hf, oppositeCrossing]; simp
    rw [h1]
    calc _ = 𝟙 _ ⊗≫ (β_ A U).hom ▷ A ▷ V ⊗≫ (U ◁ μ[A] ≫ (β_ A U).inv) ▷ V ⊗≫
          A ◁ f ⊗≫ μ[A] := by monoidal
      _ = 𝟙 _ ⊗≫ ((β_ A U).hom ≫ (β_ A U).inv) ▷ A ▷ V ⊗≫ A ◁ (β_ A U).inv ▷ V ⊗≫
            (μ[A] ▷ (U ⊗ V) ≫ A ◁ f) ≫ μ[A] := by
        rw [braiding_inv_naturality_right, braiding_tensor_left_inv]; monoidal
      _ = 𝟙 _ ⊗≫ A ◁ (β_ A U).inv ▷ V ⊗≫ (A ⊗ A) ◁ f ⊗≫ (μ[A] ▷ A ≫ μ[A]) := by
        rw [Iso.hom_inv_id, ← whisker_exchange]; monoidal
      _ = _ := by rw [MonObj.mul_assoc]; monoidal
  right_act_hom := by
    change ((α_ U (A ⊗ V) A).hom ≫ U ◁ ((α_ A V A).hom ≫ A ◁ (β_ V A).hom ≫
        (α_ A A V).inv ≫ μ[A] ▷ V)) ≫ U ◁ (β_ V A).inv ≫ (α_ U V A).inv ≫ f ▷ A ≫ μ[A] =
      (U ◁ (β_ V A).inv ≫ (α_ U V A).inv ≫ f ▷ A ≫ μ[A]) ▷ A ≫ μ[A]
    calc _ = 𝟙 _ ⊗≫ U ◁ A ◁ (β_ V A).hom ⊗≫ U ◁ (μ[A] ▷ V ≫ (β_ V A).inv) ⊗≫
          f ▷ A ⊗≫ μ[A] := by monoidal
      _ = 𝟙 _ ⊗≫ U ◁ A ◁ ((β_ V A).hom ≫ (β_ V A).inv) ⊗≫ U ◁ (β_ V A).inv ▷ A ⊗≫
            ((U ⊗ V) ◁ μ[A] ≫ f ▷ A) ⊗≫ μ[A] := by
        rw [braiding_inv_naturality_left, braiding_tensor_right_inv]; monoidal
      _ = 𝟙 _ ⊗≫ U ◁ (β_ V A).inv ▷ A ⊗≫ f ▷ (A ⊗ A) ⊗≫ (A ◁ μ[A] ≫ μ[A]) := by
        rw [Iso.hom_inv_id, whisker_exchange]; monoidal
      _ = _ := by rw [MonObj.mul_assoc_flip]; monoidal

theorem restrictShift_shiftOfCentral (U V : C) (f : U ⊗ V ⟶ A)
    (hf : A ◁ f ≫ μ[A] = oppositeCrossing A U V ≫ f ▷ A ≫ μ[A]) :
    Bimod.restrictShift (shiftOfCentral U V f hf) = f := by
  change U ◁ ((λ_ V).inv ≫ η[A] ▷ V) ≫ U ◁ (β_ V A).inv ≫ (α_ U V A).inv ≫ f ▷ A ≫ μ[A] = f
  have h : η[A] ▷ V ≫ (β_ V A).inv = (λ_ V).hom ≫ (ρ_ V).inv ≫ V ◁ η[A] := by
    rw [braiding_inv_naturality_left]; simp
  calc _ = 𝟙 _ ⊗≫ U ◁ (η[A] ▷ V ≫ (β_ V A).inv) ⊗≫ f ▷ A ≫ μ[A] := by monoidal
    _ = 𝟙 _ ⊗≫ ((U ⊗ V) ◁ η[A] ≫ f ▷ A) ≫ μ[A] := by rw [h]; monoidal
    _ = 𝟙 _ ⊗≫ f ▷ 𝟙_ C ⊗≫ (A ◁ η[A] ≫ μ[A]) := by rw [whisker_exchange]; monoidal
    _ = _ := by rw [MonObj.mul_one]; monoidal

section Linear

variable (k : Type w) [Field k] [Preadditive C] [MonoidalPreadditive C] [Linear k C]
  [MonoidalLinear k C]

/-- Maps out of the shifted regular bimodule are the central morphisms. -/
theorem nonempty_shift_linearEquiv_centralHom (U V : C) :
    Nonempty ((Bimod.shift (Center.revObj U) (Center.ofBraidedObj V) (Bimod.regular (Mon.mk A)) ⟶
      Bimod.regular (Mon.mk A)) ≃ₗ[k] centralHom k (oppositeCrossing A U V)) :=
  ⟨{ toFun := fun Φ => ⟨Bimod.restrictShift Φ,
        (Bimod.restrictShift_central Φ).trans (by simp [oppositeCrossing])⟩
     map_add' := fun _ _ => Subtype.ext (Preadditive.comp_add ..)
     map_smul' := fun _ _ => Subtype.ext (Linear.comp_smul ..)
     invFun := fun f => shiftOfCentral U V f.1 f.2
     left_inv := fun Φ => Bimod.eq_of_restrictShift_eq _ _ (restrictShift_shiftOfCentral ..)
     right_inv := fun f => Subtype.ext (restrictShift_shiftOfCentral ..) }⟩

/-- The induction multiplicity with left crossing `c_{A,U}` and right crossing `c_{V,A}` is the
trace of the averaging on `U ⊗ V ⟶ A`, for a central copairing that splits the multiplication. -/
theorem inductionMultiplicity_eq_trace_averageMap (U V : C) [Module.Finite k (U ⊗ V ⟶ A)]
    {b : 𝟙_ C ⟶ A ⊗ A} (hb : b ≫ μ[A] = η[A])
    (hc : copairingComul b = (ρ_ A).inv ≫ A ◁ b ≫ (α_ A A A).inv ≫ μ[A] ▷ A) :
    (inductionMultiplicity k true false A U V : k) =
      LinearMap.trace k (U ⊗ V ⟶ A) (averageMap k (oppositeCrossing A U V) b) := by
  obtain ⟨e⟩ := nonempty_shift_linearEquiv_centralHom (A := A) k U V
  rw [trace_averageMap k hb hc (oppositeCrossing_mul U V), inductionMultiplicity_eq_finrank_shift]
  exact congrArg Nat.cast e.finrank_eq

end Linear

end TensorCat
