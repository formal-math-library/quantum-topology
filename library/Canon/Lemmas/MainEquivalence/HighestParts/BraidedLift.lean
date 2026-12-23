import Canon.Lemmas.ModularExtension.Mext.EquivalenceFormal

/-!
# Braided functors lift along fully faithful ones

A braided functor whose values are, up to isomorphisms, in the image of a fully faithful braided
functor comes from a braided functor.

## Main result

* `CategoryTheory.Functor.exists_braided_lift`: the lift.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor

open MonoidalCategory TensorCat.FormalEquivalence

/-- **Braided functors lift along fully faithful ones.** -/
theorem exists_braided_lift {𝒞 : Type u₁} [Category.{v₁} 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞]
    {𝒟 : Type u₂} [Category.{v₂} 𝒟] [MonoidalCategory 𝒟] [BraidedCategory 𝒟] {ℰ : Type u₃}
    [Category.{v₃} ℰ] [MonoidalCategory ℰ] [BraidedCategory ℰ] (I : 𝒟 ⥤ ℰ) [I.Braided] [I.Full]
    [I.Faithful] (T : 𝒞 ⥤ ℰ) [T.Braided] (h : ∀ V, I.essImage (T.obj V)) :
    ∃ (F : 𝒞 ⥤ 𝒟) (_ : F.Braided) (e : F ⋙ I ≅ T), NatTrans.IsMonoidal e.hom := by
  let F := essImage.liftFunctor T I h
  let e : F ⋙ I ≅ T := essImage.liftFunctorCompIso T I h
  have hI := FullyFaithful.ofFullyFaithful I
  let : F.Monoidal := monoidalOfIso hI e.symm
  have hε : I.map (LaxMonoidal.ε F) = _ := map_ε_monoidalOfIso hI e.symm
  have hμ (X Y) : I.map (LaxMonoidal.μ F X Y) = _ := map_μ_monoidalOfIso hI e.symm X Y
  refine ⟨F, { braided X Y := I.map_injective ?_ }, e,
    { unit := by simp [hε], tensor X Y := by simp [hμ] }⟩
  have := e.inv.naturality (β_ X Y).hom
  dsimp at this
  simp [hμ, ← this]

end CategoryTheory.Functor
