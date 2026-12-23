/-
Pointwise left Kan extensions of restrictions, on nerves.
-/
import Canon.Bridge.Proofs.InfinityCat.CommaSlice.Colimit
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.Transport
import Canon.Lemmas.Links3.Proofs.Quasicategory.NerveSlice
import Canon.Lemmas.SSet.UliftUniverse

/-!
# Pointwise left Kan extensions of restrictions

A map `G` between infinity-categories is compared with its restriction along `f`, by the constant
transformation.  It is a pointwise left Kan extension when it carries the tautological cone on the
slice over each vertex, restricted along `f`, to a colimit cocone.  For the nerve of a functor the
slices are the nerves of the comma categories, and the cones are given by their prisms.

## Main results

* `Published3.Links.PointwiseExtension.isPointwiseLeftKanExtension_restrict_iff`: the criterion.
* `Published3.Links.PointwiseExtension.isPointwiseLeftKanExtension_nerve_iff`: the criterion on
  nerves, by comma categories.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits SSet
open CartesianMonoidalCategory (fst snd lift)
open InfinityFoundations (sliceOverCone IsPointwiseLeftKanExtension)
open InfinityCat (IsColimitCocone)
open InfinityCat.MapEdge (cls)

universe u

noncomputable section

namespace Published3.Links.PointwiseExtension

variable {C D E : SSet.{u}} [Quasicategory D] [Quasicategory E] (f : C ⟶ D) (G : D ⟶ E)

/-- **Extensions of restrictions.** A map is a pointwise left Kan extension of its restriction, by
the constant transformation, exactly when it carries the tautological cones on the slices to colimit
cocones. -/
theorem isPointwiseLeftKanExtension_restrict_iff :
    IsPointwiseLeftKanExtension f (f ≫ G) G (fst _ _ ≫ f ≫ G) ↔
      ∀ d : D _⦋0⦌, IsColimitCocone
        (pullback.snd f (Export.sliceOverVertexForget d) ▷ Δ[1] ≫ sliceOverCone d ≫ G)
          (G.app _ d) := by
  have hc₀ : ∀ d : D _⦋0⦌, ι₀ ≫ pullback.snd f (Export.sliceOverVertexForget d) ▷ Δ[1] ≫
      sliceOverCone d ≫ G = pullback.fst f _ ≫ f ≫ G := fun d => by
    rw [ι₀_comp_assoc, ← Category.assoc ι₀, InfinityCat.KanExtensions.ι₀_sliceOverCone,
      ← Category.assoc, ← pullback.condition, Category.assoc]
  have hc₁ : ∀ d : D _⦋0⦌, ι₁ ≫ pullback.snd f (Export.sliceOverVertexForget d) ▷ Δ[1] ≫
      sliceOverCone d ≫ G = SSet.const (G.app _ d) := fun d => by
    rw [ι₁_comp_assoc, ← Category.assoc ι₁, InfinityCat.KanExtensions.ι₁_sliceOverCone,
      const_comp, comp_const]
  have ha : ∀ d : D _⦋0⦌, pullback.fst f (Export.sliceOverVertexForget d) ▷ Δ[1] ≫
      fst _ _ ≫ f ≫ G = fst _ _ ≫ pullback.fst f _ ≫ f ≫ G := fun d => by
    rw [CartesianMonoidalCategory.whiskerRight_fst_assoc]
  constructor
  · rintro ⟨-, -, H⟩ d
    obtain ⟨σ, h₂, h₀, hk⟩ := H d
    have hk₀ := (InfinityCat.KanExtensions.ι₀_δ_one σ).trans
      (congrArg (ι₀ ≫ ·) (h₂.trans (ha d)))
    rw [ι₀_fst_assoc] at hk₀
    have e := (InfinityCat.MapEdge.cls_comp_cls_iff _ _ _ (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)
      (hc₀ d) (hc₁ d) hk₀ hk.1).2 ⟨σ, h₂.trans (ha d), h₀, rfl⟩
    rw [InfinityCat.MapEdge.cls_fst, Category.id_comp] at e
    refine InfinityCat.KanExtensions.isColimitCocone_of_cls_comp hk hk₀ hk.1 (hc₀ d) (hc₁ d)
      (Edge.id _) (InfinityCat.isInvertibleEdge_id _) ?_
    rw [InfinityCat.constCls_id, Category.comp_id, e]
  · intro H
    refine ⟨ι₀_fst_assoc _ _, ι₁_fst_assoc _ _, fun d => ?_⟩
    obtain ⟨σ, h₂, h₀, h₁⟩ := (InfinityCat.MapEdge.cls_comp_cls_iff _ _ _ (ι₀_fst_assoc _ _)
      (ι₁_fst_assoc _ _) (hc₀ d) (hc₁ d) (hc₀ d) (hc₁ d)).1
        (by rw [InfinityCat.MapEdge.cls_fst, Category.id_comp])
    exact ⟨σ, h₂.trans (ha d).symm, h₀, by rw [h₁]; exact H d⟩

section Nerve

variable {K L : Type} [SmallCategory K] [SmallCategory L] (j : K ⥤ L)
  (H : SSet.uliftFunctor.{u, 0}.obj (nerve L) ⟶ E)

/-- The image of the tautological cone on a slice of a nerve is a colimit cocone exactly when that
of the prism of the comma category is one. -/
theorem isColimitCocone_slice_iff (l : L) (z : E _⦋0⦌) :
    IsColimitCocone (pullback.snd (SSet.uliftFunctor.{u, 0}.map (nerveMap j))
        (Export.sliceOverVertexForget (NerveSlice.vertex.{u} l)) ▷ Δ[1] ≫
          sliceOverCone (NerveSlice.vertex.{u} l) ≫ H) z ↔
      IsColimitCylinder (Canon.nerveCylinder _ ≫
        SSet.uliftFunctor.{u, 0}.map (nerveMap (Canon.NerveSection.commaProj j l)) ≫ H) z := by
  let i := Export.SliceOverVertexBridge.iso (NerveSlice.vertex.{u} l)
  have hp : IsPullback (SSet.uliftFunctor.{u, 0}.map (nerveMap (CostructuredArrow.proj j l)))
      (NerveSlice.toOverVertex j l ≫ i.inv) (SSet.uliftFunctor.{u, 0}.map (nerveMap j))
      (Export.sliceOverVertexForget (NerveSlice.vertex.{u} l)) :=
    (NerveSlice.isPullback_toOverVertex j l).of_iso (Iso.refl _) (Iso.refl _) i.symm (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp [i, InfinityCat.sliceOverVertexForget_eq])
  have he : hp.isoPullback.hom ▷ Δ[1] ≫ pullback.snd (SSet.uliftFunctor.{u, 0}.map (nerveMap j))
      (Export.sliceOverVertexForget (NerveSlice.vertex.{u} l)) ▷ Δ[1] ≫
        sliceOverCone (NerveSlice.vertex.{u} l) ≫ H = Canon.nerveCylinder _ ≫
          SSet.uliftFunctor.{u, 0}.map (nerveMap (Canon.NerveSection.commaProj j l)) ≫ H := by
    rw [← comp_whiskerRight_assoc, hp.isoPullback_hom_snd,
      InfinityCat.KanExtensions.sliceOverCone_eq, Category.assoc, ← comp_whiskerRight_assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id, ← Category.assoc,
      NerveSlice.toOverVertex_toConst, Category.assoc]
  rw [InfinityCat.isColimitCocone_iff_isColimitCylinder, ← he]
  exact (Canon.RelativeExtension.isColimitCylinder_precomp_isIso_iff hp.isoPullback.hom).symm

/-- **Extensions on nerves.** A map on the nerve of a category is a pointwise left Kan extension of
its restriction along a functor, by the constant transformation, exactly when it carries the prisms
of the comma categories to colimit cocones. -/
theorem isPointwiseLeftKanExtension_nerve_iff :
    IsPointwiseLeftKanExtension (SSet.uliftFunctor.{u, 0}.map (nerveMap j))
        (SSet.uliftFunctor.{u, 0}.map (nerveMap j) ≫ H) H
        (fst _ _ ≫ SSet.uliftFunctor.{u, 0}.map (nerveMap j) ≫ H) ↔
      ∀ l : L, IsColimitCylinder (Canon.nerveCylinder _ ≫
        SSet.uliftFunctor.{u, 0}.map (nerveMap (Canon.NerveSection.commaProj j l)) ≫ H)
          (H.app _ (NerveSlice.vertex.{u} l)) := by
  rw [isPointwiseLeftKanExtension_restrict_iff]
  refine ⟨fun h l => (isColimitCocone_slice_iff j H l _).1 (h _), fun h d => ?_⟩
  obtain ⟨l, rfl⟩ : ∃ l, d = NerveSlice.vertex.{u} l :=
    ⟨d.down.obj 0, ULift.ext _ _ (ComposableArrows.ext₀ rfl)⟩
  exact (isColimitCocone_slice_iff j H l _).2 (h l)

end Nerve

end Published3.Links.PointwiseExtension

end
