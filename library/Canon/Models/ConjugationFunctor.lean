import Canon.CategoryTheory.Bicategory.HomotopyFixedPoint.CalabiYau


universe w v u

namespace ConjugationFunctor

open CategoryTheory

variable {C : Type u} [Category.{v} C]

@[simps]
def conjFunctor (θ : ∀ X : C, X ≅ X) : C ⥤ C where
  obj X := X
  map {X Y} f := (θ X).inv ≫ f ≫ (θ Y).hom
  map_id X := by simp
  map_comp f g := by simp

def conjIso (θ : ∀ X : C, X ≅ X) : 𝟭 C ≅ conjFunctor θ :=
  NatIso.ofComponents θ (fun f => (Iso.hom_inv_id_assoc (θ _) (f ≫ (θ _).hom)).symm)

instance isEquivalence_conjFunctor (θ : ∀ X : C, X ≅ X) : (conjFunctor θ).IsEquivalence :=
  Functor.isEquivalence_of_iso (conjIso θ)

instance additive_conjFunctor [Preadditive C] (θ : ∀ X : C, X ≅ X) :
    (conjFunctor θ).Additive where
  map_add {X Y f g} := by
    simp only [conjFunctor_map, Preadditive.add_comp, Preadditive.comp_add]
    rfl

instance linear_conjFunctor {K : Type w} [Field K] [Preadditive C] [Linear K C]
    (θ : ∀ X : C, X ≅ X) : (conjFunctor θ).Linear K where
  map_smul {X Y} f r := by
    simp only [conjFunctor_map, Linear.smul_comp, Linear.comp_smul]
    rfl

theorem isCalabiYauFunctor_conj {K : Type w} [Field K] (D : CalabiYauCategory.{w, v} K)
    (θ : ∀ X : D.carrier, X ≅ X) : CalabiYauCategory.IsCalabiYauFunctor D D (conjFunctor θ) := by
  refine ⟨inferInstance, inferInstance, fun X f => ?_⟩
  change D.trace X ((θ X).inv ≫ f ≫ (θ X).hom) = D.trace X f
  rw [D.trace_comp_comm, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end ConjugationFunctor
