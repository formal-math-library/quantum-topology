import Canon.Lemmas.Published5.StringNet.InsertionNear

/-!
# A composite of a graph on a surface with graphs on annuli in a collar

Below the middle height of a collar the composite is the graph on the annulus of this collar,
squeezed downwards.

## Main results

* `Published5.StringNet.Collars.insertion_agreeOutside_lowerGraph`: the composite in a collar.
-/

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open scoped Manifold

universe s v u

namespace Published5.StringNet.Collars

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {A : Type} [Fintype A] (c : Collars σ A) {V W : A → CircleValue C}

/-- **Below the middle height of a collar** the composite is the graph on the annulus. -/
theorem insertion_agreeOutside_lowerGraph (Γ : GraphWithLegs σ c.interior (c.value V))
    (F : ∀ a, AnnulusGraph (V a) (W a)) (a : A) :
    (collarInsertion Γ F).AgreeOutside (mapData (c.map a) (lowerGraph (F a)).toGraphData)
      (c.map a '' {y | y.2 < 1 / 2})ᶜ :=
  AgreeOutside.trans (agreeOutside_mono (fun x hx => by
      rintro ⟨y, hy, rfl⟩
      exact (c.height_of_mem_pushedGraph Γ hx).1.not_gt hy)
    (c.meetAtLegs Γ F).join_agreeOutside_right)
    (agreeOutside_mono (compl_subset_compl.2 (image_subset_range _ _))
      (familyUnion_agreeOutside (fun a => imageGraph (c.isSurfaceEmbedding a)
        (fun y _ => mem_range_self y) (lowerGraph (F a))) c.disjoint a))

end Published5.StringNet.Collars
