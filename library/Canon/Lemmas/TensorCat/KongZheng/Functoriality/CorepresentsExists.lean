/-
Corepresenting objects for a right action of a finite rigid category.
-/
import Canon.Lemmas.TensorCat.Finite.AdjointFunctor
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.Corepresenting
import Canon.TensorCat.LinearFunctor

/-!
# Existence of corepresenting objects

* `TensorCat.exists_corepresents`: for a right action of a finite rigid category, right exact in the
  acting variable, every functor `X ↦ Hom (m, m' ⊙ᵣ X)` is corepresented: by the right dual of an
  object representing `Z ↦ Hom (m ⊙ᵣ Z, m')`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalRightAction

universe w v u

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [RigidCategory B] [IsFiniteAbelian k B]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
  [HasFiniteColimits M]

/-- Every functor `X ↦ Hom (m, m' ⊙ᵣ X)` is corepresented. -/
theorem exists_corepresents (hfin : ∀ x y : M, Module.Finite k (x ⟶ y)) {m : M}
    (hm : IsRightExactLinear k ((MonoidalRightAction.curriedAction B M).flip.obj m)) (m' : M) :
    ∃ (Ω : B) (ω : m ⟶ m' ⊙ᵣ Ω), Corepresents ω := by
  have := hm.isLeftAdjoint hfin
  let adj := Adjunction.ofIsLeftAdjoint ((MonoidalRightAction.curriedAction B M).flip.obj m)
  let R : B := (Functor.rightAdjoint ((MonoidalRightAction.curriedAction B M).flip.obj m)).obj m'
  let ev : m ⊙ᵣ R ⟶ m' := adj.counit.app m'
  have hev : ∀ Z : B, Function.Bijective fun g : Z ⟶ R => m ⊴ᵣ g ≫ ev := fun Z => by
    have : (fun g : Z ⟶ R => m ⊴ᵣ g ≫ ev) = (adj.homEquiv Z m').symm :=
      funext fun g => (adj.homEquiv_counit Z m' g).symm
    rw [this]
    exact (adj.homEquiv Z m').symm.bijective
  refine ⟨Rᘁ, actionRightHomEquiv Rᘁ R m m' ev, fun X => ?_⟩
  let e₁ : ((ᘁX : B) ⟶ R) ≃ (Rᘁ ⊗ (ᘁX : B) ⟶ 𝟙_ B) :=
    ((Iso.refl _).homCongr (ρ_ R).symm).trans (tensorLeftHomEquiv (ᘁX : B) R Rᘁ (𝟙_ B)).symm
  let e₂ : (Rᘁ ⟶ X) ≃ (Rᘁ ⊗ (ᘁX : B) ⟶ 𝟙_ B) :=
    ((Iso.refl _).homCongr (λ_ X).symm).trans (tensorRightHomEquiv Rᘁ (ᘁX : B) X (𝟙_ B)).symm
  have he₁ : ∀ g : (ᘁX : B) ⟶ R, e₁ g = Rᘁ ◁ g ≫ ε_ R Rᘁ := fun g => by
    simp [e₁, Iso.homCongr, tensorLeftHomEquiv, unitors_equal]
  have he₂ : ∀ g : Rᘁ ⟶ X, e₂ g = g ▷ (ᘁX : B) ≫ ε_ (ᘁX : B) X := fun g => by
    simp [e₂, Iso.homCongr, tensorRightHomEquiv, ← unitors_equal]
  let e : (Rᘁ ⟶ X) ≃ (m ⟶ m' ⊙ᵣ X) :=
    (e₂.trans e₁.symm).trans <| (Equiv.ofBijective _ (hev _)).trans
      (actionRightHomEquiv X (ᘁX : B) m m')
  have he : (fun g : Rᘁ ⟶ X => actionRightHomEquiv Rᘁ R m m' ev ≫ m' ⊴ᵣ g) = e := by
    funext g
    obtain ⟨g', hg'⟩ := e₁.surjective (e₂ g)
    have h : Rᘁ ◁ g' ≫ ε_ R Rᘁ = g ▷ (ᘁX : B) ≫ ε_ (ᘁX : B) X := by rw [← he₁, hg', he₂]
    apply (actionRightHomEquiv X (ᘁX : B) m m').symm.injective
    simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.ofBijective_apply, ← hg']
    rw [actionRightHomEquiv_symm_apply, MonoidalRightAction.comp_actionHomLeft, Category.assoc,
      actionRightCounit_mate g g' h, ← MonoidalRightAction.action_exchange_assoc]
    congr 1
    rw [← actionRightHomEquiv_symm_apply, Equiv.symm_apply_apply]
  rw [he]
  exact e.bijective

end TensorCat
