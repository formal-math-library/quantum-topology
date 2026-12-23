import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.MainEquivalence.LinearFunctions.VectorMultiples

/-!
# Vectors and functions on the dual

Let `F` be a monoidal functor, for example restriction of representations to a subgroup, and let
`V'` have a dual `W`.  A map `f : F V ⟶ F V'` is a function that is linear in `W ⊗ V`.  If this
function is linear in another object, after a product with a function of `L`, then so is `f`.

## Main definitions

* `MainEquivalence.dualFunction F W f`: the function of a map.

## Main results

* `MainEquivalence.map_comp_vectorMul_dualFunction`: a map is the sum of its coordinates.
* `MainEquivalence.exists_map_comp_vectorMul_eq`: maps from their functions.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace MainEquivalence

variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal] {V V' : C} (W : C) [ExactPairing V' W]

/-- A map to an object with a dual `W`, as a function that is linear in `W`. -/
def dualFunction (f : F.obj V ⟶ F.obj V') : F.obj (W ⊗ V) ⟶ 𝟙_ D :=
  δ F W V ≫ F.obj W ◁ f ≫ μ F W V' ≫ F.map (ε_ V' W) ≫ η F

variable {F W}

/-- A map is the sum of its coordinates. -/
theorem map_comp_vectorMul_dualFunction (f : F.obj V ⟶ F.obj V') :
    F.map ((λ_ V).inv ≫ η_ V' W ▷ V ≫ (α_ V' W V).hom) ≫ vectorMul F (𝟙 _) (dualFunction F W f) =
      f := by
  have h₁ : F.map (λ_ V).inv ≫ δ F _ V = (λ_ (F.obj V)).inv ≫ ε F ▷ F.obj V := by simp
  have h₂ : F.map (η_ V' W ▷ V) ≫ δ F _ V = δ F _ V ≫ F.map (η_ V' W) ▷ F.obj V := by simp
  rw [vectorMul, id_tensorHom, dualFunction]
  simp only [Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← Functor.OplaxMonoidal.associativity_assoc, reassoc_of% h₂, reassoc_of% h₁,
    ← associator_naturality_right_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
    ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc,
    Functor.Monoidal.map_evaluation_coevaluation_assoc]
  simp

/-- **Maps from their functions**: if the function of `f`, times a function of `L`, is linear in
`T`, then so is `f`, times the function of `L`. -/
theorem exists_map_comp_vectorMul_eq {L T : C} {f : F.obj V ⟶ F.obj V'} {τ : F.obj L ⟶ 𝟙_ D}
    {t : F.obj T ⟶ 𝟙_ D} {g : (W ⊗ V) ⊗ L ⟶ T}
    (hg : F.map g ≫ t = functionMul F (dualFunction F W f) τ) :
    ∃ g' : V ⊗ L ⟶ V' ⊗ T, F.map g' ≫ vectorMul F (𝟙 _) t = vectorMul F f τ := by
  refine ⟨((λ_ V).inv ≫ η_ V' W ▷ V ≫ (α_ V' W V).hom) ▷ L ≫ (α_ _ _ _).hom ≫ V' ◁ g, ?_⟩
  rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc, map_whiskerLeft_comp_vectorMul, hg,
    map_associator_comp_vectorMul, map_whiskerRight_comp_vectorMul,
    map_comp_vectorMul_dualFunction]

end MainEquivalence

end
