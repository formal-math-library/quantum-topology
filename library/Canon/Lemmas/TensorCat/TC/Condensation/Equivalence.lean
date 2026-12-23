import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Functors with a quasi-inverse up to epimorphisms

A functor between abelian categories that preserves cokernels is an equivalence if there is a
functor back such that both composites have natural epimorphisms to the identity functors that are
compatible.
-/

open CategoryTheory Limits

namespace TensorCat.Condensation

universe v₁ v₂ u₁ u₂

variable {P : Type u₁} [Category.{v₁} P] [Abelian P] {Q : Type u₂} [Category.{v₂} Q] [Abelian Q]

/-- A functor that preserves cokernels is an equivalence if there is a functor back such that both
composites have natural epimorphisms to the identity functors, compatible with the functor. -/
theorem isEquivalence_of_epi {F : P ⥤ Q} [F.Additive] [PreservesFiniteColimits F] {G : Q ⥤ P}
    (θ : F ⋙ G ⟶ 𝟭 P) (ε : G ⋙ F ⟶ 𝟭 Q) (hθ : ∀ p, Epi (θ.app p)) (hε : ∀ q, Epi (ε.app q))
    (h : ∀ p, F.map (θ.app p) = ε.app (F.obj p)) : F.IsEquivalence := by
  have hF : F.Faithful := ⟨fun {p p' f g} e => by
    have := hθ p
    rw [← cancel_epi (θ.app p)]
    refine (θ.naturality f).symm.trans (Eq.trans ?_ (θ.naturality g))
    exact congrArg (fun a => G.map a ≫ θ.app p') e⟩
  have hF' : F.Full := ⟨fun {p p'} g => by
    have := hθ p
    have := hε (F.obj p)
    let k : G.obj (F.obj p) ⟶ p' := G.map g ≫ θ.app p'
    have hk : F.map k = F.map (θ.app p) ≫ g := by
      rw [F.map_comp, h, h]
      exact ε.naturality g
    have hk' : kernel.ι (θ.app p) ≫ k = 0 := F.map_injective (by
      rw [F.map_comp, hk, ← F.map_comp_assoc, kernel.condition, F.map_zero, zero_comp, F.map_zero])
    refine ⟨Abelian.epiDesc (θ.app p) k hk', ?_⟩
    have := hε (F.obj p)
    have : Epi (F.map (θ.app p)) := (h p).symm ▸ this
    rw [← cancel_epi (F.map (θ.app p)), ← F.map_comp, Abelian.comp_epiDesc, hk]⟩
  refine { essSurj := ⟨fun q => ?_⟩ }
  have := hε q
  have := hε (kernel (ε.app q))
  obtain ⟨g, hg⟩ := F.map_surjective (ε.app (kernel (ε.app q)) ≫ kernel.ι (ε.app q))
  have hc := isCokernelEpiComp
    (Abelian.epiIsCokernelOfKernel (f := ε.app q) _ (kernelIsKernel (ε.app q))) (ε.app _) hg
  exact ⟨cokernel g, ⟨PreservesCokernel.iso F g ≪≫
    (cokernelIsCokernel (F.map g)).coconePointUniqueUpToIso hc⟩⟩

end TensorCat.Condensation
