import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Equivalence
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.FunctorBicategory
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorFunctor

/-!
# Invariance of equivalences of bicategories

A pseudofunctor which is connected to an equivalence of bicategories by a strong transformation
with invertible components is one too. In particular this holds for equivalent symmetric monoidal
homomorphisms.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace Canon

open CategoryTheory Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- Equivalence of bicategories is invariant under strong transformations with invertible
components. -/
theorem IsBiequivalence.of_strongTrans {F G : B ⥤ᵖ C} (hF : IsBiequivalence F)
    (θ : F.StrongTrans G) (hθ : ∀ a, IsInternalEquivalence (θ.app a)) : IsBiequivalence G where
  essSurj c := by
    obtain ⟨b, f, f', ⟨η⟩, ⟨ε⟩⟩ := hF.essSurj c
    obtain ⟨g, ⟨η'⟩, ⟨ε'⟩⟩ := hθ b
    exact ⟨b, g ≫ f, f' ≫ θ.app b,
      ⟨ε'.symm ≪≫ whiskerLeftIso g ((λ_ _).symm ≪≫ whiskerRightIso η (θ.app b) ≪≫
        α_ f f' _) ≪≫ (α_ g f _).symm⟩,
      ⟨α_ f' _ (g ≫ f) ≪≫ whiskerLeftIso f' ((α_ _ g f).symm ≪≫ whiskerRightIso η'.symm f ≪≫
        λ_ f) ≪≫ ε⟩⟩
  isEquivalence_mapFunctor a b := by
    obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := hθ a
    obtain ⟨g', ⟨η'⟩, ⟨ε'⟩⟩ := hθ b
    have := hF.isEquivalence_mapFunctor a b
    have := HomFunctor.isEquivalence_postcomp (F.obj a) (f := θ.app b) ⟨η', ε'⟩
    have := HomFunctor.isEquivalence_precomp (f := θ.app a) ⟨η, ε⟩ (G.obj b)
    let e : F.mapFunctor a b ⋙ postcomp (F.obj a) (θ.app b) ≅
        G.mapFunctor a b ⋙ precomp (G.obj b) (θ.app a) :=
      NatIso.ofComponents (fun f => θ.naturality f) fun η => θ.naturality_naturality η
    have := Functor.isEquivalence_of_iso e
    exact Functor.isEquivalence_of_comp_right (G.mapFunctor a b) (precomp (G.obj b) (θ.app a))

variable [SymmetricMonoidalBicategoryData B] [SymmetricMonoidalBicategory C]
  {H K : SymmetricMonoidalHomomorphism B C}

/-- Equivalent homomorphisms are equivalences together. -/
theorem SymmetricMonoidalHomomorphism.IsEquivalence.of_areEquivalentObjects
    (hH : H.IsEquivalence) (h : AreEquivalentObjects H K) : K.IsEquivalence := by
  obtain ⟨θ, κ, ⟨u⟩, ⟨c⟩⟩ := h
  exact IsBiequivalence.of_strongTrans hH θ.toStrongTrans fun a => ⟨κ.app a,
    ⟨⟨u.hom.app a, u.inv.app a,
      congrArg (fun m : SymmetricMonoidalModification _ _ => m.app a) u.hom_inv_id,
      congrArg (fun m : SymmetricMonoidalModification _ _ => m.app a) u.inv_hom_id⟩⟩,
    ⟨⟨c.hom.app a, c.inv.app a,
      congrArg (fun m : SymmetricMonoidalModification _ _ => m.app a) c.hom_inv_id,
      congrArg (fun m : SymmetricMonoidalModification _ _ => m.app a) c.inv_hom_id⟩⟩⟩

end Canon
