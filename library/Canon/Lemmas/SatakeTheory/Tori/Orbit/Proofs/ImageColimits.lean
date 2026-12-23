import Canon.Bridge.Proofs.InfinityCat.SectionsFullyFaithfulFibrewise
import Canon.Lemmas.SatakeTheory.Tori.Orbit.PartColimits
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.ImageClosed
import Canon.Lemmas.SatakeTheory.Tori.Orbit.SectionColimits
import Canon.Lemmas.SatakeTheory.Tori.Orbit.SplitSections

/-!
# Colimits of objects with sections in a given image

Two families are embedded in the sections of colours.  The objects of the first one with sections
that come from the second one are closed under small colimits if colours have parts that both
families see compatibly with colimits.

See more: Lurie, *Higher topos theory*, Section 5.1.2.

## Main results

* `SatakeTheory.ColourEmbedding.preservesSmallColimits_map`: the embedding and colimits.
* `SatakeTheory.ColourEmbedding.map_mem_fibrewiseImage_iff`: sections in the image.
* `SatakeTheory.ColourEmbedding.isClosedUnderSmallColimits_map`: the objects with these sections.
-/

universe u v w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement

noncomputable section

namespace SatakeTheory.ColourEmbedding

variable {E₁ E₂ R : SSet.{w}} {r : R ⟶ nerve FactorisationOperad.{w}}
  {q₁ : E₁ ⟶ nerve PlainOperator.{w}} {q₂ : E₂ ⟶ nerve PlainOperator.{w}} {col₁ : E₁ ⟶ R}
  {col₂ : E₂ ⟶ R} (Y₁ : ColourEmbedding q₁ r col₁) (Y₂ : ColourEmbedding q₂ r col₂)
  {s : (nerve PlainOperator.{w}) _⦋0⦌}

/-- **The embedding in the sections of colours preserves small colimits** on a fibre, if the
universal colours do and transports of colours along changes of the new labels do. -/
theorem preservesSmallColimits_map [InnerFibration q₂] (hr : IsCoCartesianFibration r)
    (h₂ : LabelColimits.{v} q₂ s)
    (hfib : ∀ d : (fibre (nerveMap LabelledOperator.proj) s : SSet.{w}) _⦋0⦌,
      SSet.IsCocomplete.{v} (fibre (pullback.snd r (nerveMap LabelledOperator.colours))
        ((fibre (nerveMap LabelledOperator.proj) s).ι.app _ d) : SSet.{w}))
    (hF : ∀ {a b : (fibre (nerveMap LabelledOperator.proj) s : SSet.{w}) _⦋0⦌} (f : Edge a b),
      ∃ F, IsAssociatedFunctor (pullback.snd r (nerveMap LabelledOperator.colours))
        (f.map (fibre (nerveMap LabelledOperator.proj) s).ι) F ∧ SSet.PreservesSmallColimits.{v} F)
    (hρ : ∀ d : (fibre (nerveMap LabelledOperator.proj) s : SSet.{w}) _⦋0⦌,
      SSet.PreservesSmallColimits.{v} (fibreMap Y₂.adjoint Y₂.isOver.2.1
        ((fibre (nerveMap LabelledOperator.proj) s).ι.app _ d))) :
    SSet.PreservesSmallColimits.{v} (fibreMap Y₂.map Y₂.map_proj s) := by
  have := quasicategory_fibre q₂ s
  refine SectionFamily.preservesSmallColimits_of_fibreValue
    (.of_isPullback (IsPullback.of_hasPullback _ _) hr) hfib hF fun d => ?_
  have h := Y₂.preservesSmallColimits_map_fibreValue d h₂ (W := 𝟙 _)
    (by rw [Category.comp_id]; exact hρ d)
  rwa [Category.comp_id] at h

variable {Y₁ Y₂} in
/-- An object has its section in the image when a section of the second family is equivalent to it,
in the fibre. -/
theorem map_mem_fibrewiseImage_iff [InnerFibration q₂] (hr : IsCoCartesianFibration r)
    (x : (fibre q₁ s : SSet.{w}) _⦋0⦌) :
    Y₁.map.app _ x.1 ∈ fibrewiseImage (SectionFamily.proj _ _) Y₂.map ↔
      ∃ (y : (fibre q₂ s : SSet.{w}) _⦋0⦌) (e : Edge ((fibreMap Y₂.map Y₂.map_proj s).app _ y)
        ((fibreMap Y₁.map Y₁.map_proj s).app _ x)), IsInvertibleEdge e := by
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective s
  have := quasicategory_colourSectionsOver hr X
  constructor
  · rintro ⟨s', y', b, hy, ⟨i⟩⟩
    obtain rfl : s' = nerveEquiv.symm X := ((vertex_mem_fibre_iff _ _ _).1 y'.2).symm.trans
      ((congrArg ((SectionFamily.proj _ _).app _) hy).trans ((vertex_mem_fibre_iff _ _ _).1 x.2))
    obtain rfl : y' = (fibreMap Y₁.map Y₁.map_proj _).app _ x := Subtype.ext hy
    exact ⟨b, exists_isInvertibleEdge_of_iso i⟩
  · rintro ⟨y, e, he⟩
    exact ⟨_, _, y, rfl, nonempty_hoIso_of_edge e he⟩

/-- **Objects with sections from the second family are closed under small colimits**, if colours
have parts. -/
theorem isClosedUnderSmallColimits_map [InnerFibration q₁] [InnerFibration q₂]
    (hr : IsCoCartesianFibration r) (hs : SSet.IsCocomplete.{v} (fibre q₂ s : SSet.{w}))
    (hff : InfinityCat.IsFullyFaithful (fibreMap Y₂.map Y₂.map_proj s))
    (hc : SSet.PreservesSmallColimits.{v} (fibreMap Y₂.map Y₂.map_proj s))
    (h₁ : LabelColimits.{v} q₁ s) (h₂ : LabelColimits.{v} q₂ s)
    (h : ∀ d, HasParts.{u, v} Y₁ Y₂ ((fibre (nerveMap LabelledOperator.proj) s).ι.app _ d)) :
    IsClosedUnderSmallColimits.{v} (fibre q₁ s : SSet.{w})
      {x | Y₁.map.app _ x.1 ∈ fibrewiseImage (SectionFamily.proj _ _) Y₂.map} := by
  have := quasicategory_fibre q₁ s
  have := quasicategory_fibre q₂ s
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective s
  have := quasicategory_colourSectionsOver hr X
  choose ι Z P h hP using h
  have : ∀ d i, Quasicategory (Z d i).obj := fun d i => (Z d i).property
  refine (congrArg (IsClosedUnderSmallColimits.{v} _) (Set.ext fun x => ?_)).mp
    (Tori.isClosedUnderSmallColimits_image (a := InfinityCat.fibreMap Y₁.map Y₁.map_proj _) hff hs
      hc (W := fun i : Σ d, ι d => SectionFamily.fibreValue i.1 ≫ P i.1 i.2)
      (fun e he => SectionFamily.isInvertibleEdge_of_fibreValue
        (.of_isPullback (IsPullback.of_hasPullback _ _) hr) e fun d => hP d _ fun i => he ⟨d, i⟩)
      (fun i => Y₂.preservesSmallColimits_map_fibreValue i.1 h₂ (h i.1 i.2).2)
      fun i => Y₁.preservesSmallColimits_map_fibreValue i.1 h₁ (h i.1 i.2).1)
  exact (map_mem_fibrewiseImage_iff hr x).symm

end SatakeTheory.ColourEmbedding

end
