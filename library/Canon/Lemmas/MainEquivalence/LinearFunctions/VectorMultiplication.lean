import Canon.Lemmas.MainEquivalence.LinearFunctions.Detection
import Canon.Lemmas.MainEquivalence.LinearFunctions.Multiplication

/-!
# Products of vectors and functions

Let `F` be a monoidal functor, for example pullback of sheaves along an affine map `Z ⟶ Y`.  A map
`F X ⟶ M` is a vector in `M` over `Z`, linear in `X`.  Its product with a function that is linear
in `Y` is linear in `X ⊗ Y`.

## Main definitions

* `MainEquivalence.vectorMul F a b`: the product of a vector and a function.

## Main results

* `MainEquivalence.map_vectorMul`, `MainEquivalence.app_comp_vectorMul`: products under monoidal
  functors and transformations.
-/

noncomputable section

universe v v' v'' u u' u''

open CategoryTheory MonoidalCategory BraidRep Functor.LaxMonoidal Functor.OplaxMonoidal

namespace MainEquivalence

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v'} D]
  [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] {X Y : C} {M : D}

/-- **The product** of a vector `a` in `M`, linear in `X`, and a function `b`, linear in `Y`. -/
def vectorMul (a : F.obj X ⟶ M) (b : F.obj Y ⟶ 𝟙_ D) : F.obj (X ⊗ Y) ⟶ M :=
  δ F X Y ≫ (a ⊗ₘ b) ≫ (ρ_ M).hom

variable {F} {a : F.obj X ⟶ M} {b : F.obj Y ⟶ 𝟙_ D}

/-- Products of vectors and functions are natural in the first factor. -/
theorem map_whiskerRight_comp_vectorMul {X' : C} (p : X' ⟶ X) :
    F.map (p ▷ Y) ≫ vectorMul F a b = vectorMul F (F.map p ≫ a) b := by
  simp [vectorMul, tensorHom_def]

/-- Products of vectors and functions are natural in the second factor. -/
theorem map_whiskerLeft_comp_vectorMul {Y' : C} (q : Y' ⟶ Y) :
    F.map (X ◁ q) ≫ vectorMul F a b = vectorMul F a (F.map q ≫ b) := by
  simp [vectorMul, tensorHom_def']

/-- Maps of vectors come out of products. -/
theorem vectorMul_comp {M' : D} (f : M ⟶ M') : vectorMul F a b ≫ f = vectorMul F (a ≫ f) b := by
  simp [vectorMul, tensorHom_def']

/-- Products of functions are products of vectors in the unit and functions. -/
theorem vectorMul_eq_functionMul {a : F.obj X ⟶ 𝟙_ D} : vectorMul F a b = functionMul F a b := by
  rw [vectorMul, functionMul, unitors_equal]

/-- Products under a monoidal functor. -/
theorem map_vectorMul {E : Type u''} [Category.{v''} E] [MonoidalCategory E] (G : D ⥤ E)
    [G.Monoidal] : G.map (vectorMul F a b) = vectorMul (F ⋙ G) (G.map a) (G.map b ≫ η G) := by
  have h : G.map (ρ_ M).hom = δ G _ _ ≫ G.obj M ◁ η G ≫ (ρ_ _).hom := by simp
  rw [vectorMul, vectorMul, G.map_comp, G.map_comp, h, ← δ_natural_assoc, comp_δ, Category.assoc,
    ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]

/-- Products under a monoidal transformation. -/
theorem app_comp_vectorMul {F' : C ⥤ D} [F'.Monoidal] (e : F' ⟶ F) [NatTrans.IsMonoidal e] :
    e.app (X ⊗ Y) ≫ vectorMul F a b = vectorMul F' (e.app X ≫ a) (e.app Y ≫ b) := by
  have h : μ F' X Y ≫ e.app (X ⊗ Y) = (e.app X ⊗ₘ e.app Y) ≫ μ F X Y :=
    NatTrans.IsMonoidal.tensor X Y
  rw [vectorMul, vectorMul, ← cancel_epi (μ F' X Y), reassoc_of% h, ← tensorHom_comp_tensorHom]
  simp

/-- Products for a composite of functors. -/
theorem comp_vectorMul {E : Type u''} [Category.{v''} E] [MonoidalCategory E] {G : D ⥤ E}
    [G.Monoidal] {M : E} (a : (F ⋙ G).obj X ⟶ M) (b : (F ⋙ G).obj Y ⟶ 𝟙_ E) :
    vectorMul (F ⋙ G) a b = G.map (δ F X Y) ≫ vectorMul G (X := F.obj X) (Y := F.obj Y) a b := by
  simp only [vectorMul, comp_δ, Category.assoc]

end MainEquivalence

end
