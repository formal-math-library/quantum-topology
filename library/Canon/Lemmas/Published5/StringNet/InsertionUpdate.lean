import Canon.Lemmas.Published5.StringNet.InsertionClass

/-!
# Another graph on one of the annuli of a composite

A composite of a graph on a surface with graphs on annuli changes only on one collar, when the graph
on the annulus of this collar is replaced.

## Main results

* `Published5.StringNet.Collars.insertion_update_agreeOutside`: the two composites.
-/

open CategoryTheory MonoidalCategory Set Function
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open scoped Manifold

universe s v u

namespace Published5.StringNet.Collars

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {A : Type} [Fintype A] (c : Collars σ A) {V W : A → CircleValue C}

/-- **Another graph on one of the annuli** changes the composite only where this graph changes. -/
theorem insertion_update_agreeOutside [DecidableEq A] (Γ : GraphWithLegs σ c.interior (c.value V))
    (F : ∀ a, AnnulusGraph (V a) (W a)) (a : A) (N : AnnulusGraph (V a) (W a))
    (hN : (F a).AgreeOutside N.toGraphData {y | y.2 ∈ Icc (-1 : ℝ) (1 / 2)}) :
    (collarInsertion Γ F).AgreeOutside (collarInsertion Γ (update F a N)).toGraphData
      (c.map a '' {y | y.2 ∈ Icc (-1 : ℝ) (1 / 8)}) := by
  have := σ.t2Space
  set K : Set S := c.map a '' {y | y.2 ∈ Icc (-1 : ℝ) (1 / 8)} with hK
  have hKc : IsClosed K := by
    have h : {y : Cylinder | y.2 ∈ Icc (-1 : ℝ) (1 / 8)} = univ ×ˢ Icc (-1 : ℝ) (1 / 8) := by
      ext y
      exact ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩
    rw [hK, h]
    exact ((isCompact_univ.prod isCompact_Icc).image (c.isSurfaceEmbedding a).continuous).isClosed
  have hdis : Disjoint K (c.pushedGraph Γ).support := disjoint_left.2 fun x hx hx' => by
    obtain ⟨y, hy, rfl⟩ := hx
    linarith [(c.height_of_mem_pushedGraph Γ hx').1, hy.2]
  have hocc : ∀ {N N' : AnnulusGraph (V a) (W a)},
      N.AgreeOutside N'.toGraphData {y | y.2 ∈ Icc (-1 : ℝ) (1 / 2)} →
      (c.collarGraph (update F a N)).OccursOutside
        (c.collarGraph (update F a N')).toGraphData K := fun {N N'} h =>
    familyUnion_occursOutside _ c.disjoint fun b => by
      refine OccursOutside.trans ?_ (occursOutside_familyUnion (fun b => imageGraph
        (c.isSurfaceEmbedding b) (fun y _ => mem_range_self y) (lowerGraph (update F a N' b)))
          c.disjoint b _)
      by_cases hb : b = a
      · subst hb
        simp only [update_self]
        refine (agreeOutside_mono (image_mono ?_) (agreeOutside_image (agreeOutside_image
          (φ := heightMap squeezeDown) h))).1
        rintro _ ⟨y, hy, rfl⟩
        refine ⟨le_min hy.1 ?_, (min_le_right _ _).trans ?_⟩ <;> linarith [hy.1, hy.2]
      · simp only [update_of_ne hb]
        exact (agreeOutside_self (imageGraph (c.isSurfaceEmbedding b) (mapsTo_univ _ univ)
          (lowerGraph (F b))) _).1
  have := (c.meetAtLegs Γ F).join_congr (c.meetAtLegs Γ (update F a N))
    isClosed_empty hKc (agreeOutside_self _ _)
      ⟨by simpa using hocc hN, by simpa using hocc ⟨hN.2, hN.1⟩⟩
      (empty_disjoint _) (by rwa [union_self])
  rwa [empty_union] at this

end Published5.StringNet.Collars
