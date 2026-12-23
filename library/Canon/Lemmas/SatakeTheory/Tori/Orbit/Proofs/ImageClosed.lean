import Canon.Bridge.Proofs.InfinityCat.IndCompletion.DetectingCriterion
import Canon.Lemmas.DerivedGeometry.AlgebraPushouts
import Canon.Lemmas.FoundationalLemmas.PrL.Components
import Canon.Lemmas.InfinityCat.LeftAdjointImageTransfer
import Canon.Lemmas.InfinityCat.LocalObjects.Restriction
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousEquivalence

/-!
# Objects with values in the image of a fully faithful functor

Let `b : B ⟶ F` be fully faithful and let it preserve small colimits.  The objects that a second
functor `a : A ⟶ F` carries into the image of `b` are closed under small colimits as soon as these
are preserved by the composites of both functors with a jointly conservative family of functors out
of `F`.  Neither `a` nor the functors of the family have to preserve colimits.

## Main results

* `SatakeTheory.Tori.isClosedUnderSmallColimits_image`
-/

universe w v u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open SSet hiding fullSubcomplex IsFullyFaithful quasicategory_fullSubcomplex

namespace SatakeTheory.Tori

variable {A B F : SSet.{u}} [Quasicategory A] [Quasicategory B] [Quasicategory F] {a : A ⟶ F}
  {b : B ⟶ F}

/-- **The objects with values in the image of a fully faithful functor are closed under small
colimits**, if these are seen by a jointly conservative family of functors. -/
theorem isClosedUnderSmallColimits_image (hb : IsFullyFaithful b) (hB : SSet.IsCocomplete.{w} B)
    (hbc : SSet.PreservesSmallColimits.{w} b) {ι : Type v} {Z : ι → SSet.{u}}
    [∀ i, Quasicategory (Z i)] (W : ∀ i, F ⟶ Z i) (hW : ∀ {x y : F _⦋0⦌} (e : Edge x y),
      (∀ i, IsInvertibleEdge (e.map (W i))) → IsInvertibleEdge e)
    (hbW : ∀ i, SSet.PreservesSmallColimits.{w} (b ≫ W i))
    (haW : ∀ i, SSet.PreservesSmallColimits.{w} (a ≫ W i)) :
    IsClosedUnderSmallColimits.{w} A
      {x | ∃ (y : B _⦋0⦌) (e : Edge (b.app _ y) (a.app _ x)), IsInvertibleEdge e} := by
  intro K hK p c hp hc
  let Q : Set (F _⦋0⦌) := {d | ∃ (y : B _⦋0⦌) (e : Edge (b.app _ y) d), IsInvertibleEdge e}
  let i := (fullSubcomplex F Q).ι
  have := quasicategory_fullSubcomplex Q
  obtain ⟨g, hg, hge⟩ := exists_isEquivalence_lift hb
  obtain ⟨-, -, G, hgG, hGg⟩ := id hge
  have hG : IsEquivalence G := ⟨inferInstance, inferInstance, g, hGg.symm, hgG.symm⟩
  have pres {X : SSet.{u}} [Quasicategory X] (V : F ⟶ X)
      (h : SSet.PreservesSmallColimits.{w} (b ≫ V)) : PreservesColimitsOfShape K (i ≫ V) := by
    have e : AreNaturallyEquivalent (G ≫ b ≫ V) (i ≫ V) := by
      have := hGg.comp_right (i ≫ V)
      rwa [Category.assoc, ← Category.assoc g, hg, Category.id_comp] at this
    refine (preservesSmallColimits_iff _).1
      ((FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent e).1
        ((preservesSmallColimits_iff _).2 fun L hL => ?_)) K hK
    exact fun k x hk => (preservesSmallColimits_iff _).1 h L hL _ _
      (preservesColimitsOfShape_of_isEquivalence hG L k x hk)
  let q : K ⟶ (fullSubcomplex F Q : SSet.{u}) :=
    Subcomplex.lift (p ≫ a) (range_le_fullSubcomplex _ hp)
  obtain ⟨h, z, h₀, hh⟩ := hge.hasColimitsOfShape (hasColimitsOfShape_of_isCocomplete hB hK) q
  have hc' := isColimitCocone_of_sset hc
  have hi : IsColimitCocone (h ≫ i) (i.app _ z) := by
    have := pres (𝟙 F) (by rwa [Category.comp_id])
    rw [Category.comp_id] at this
    exact this h z hh
  have h₀' : ι₀ ≫ coconeCylinder c ≫ a = ι₀ ≫ h ≫ i := by
    rw [← Category.assoc, ι₀_coconeCylinder, ← Category.assoc, h₀]
    rfl
  have h₁ := ι₁_comp_comp_eq_const a (ι₁_coconeCylinder c)
  obtain ⟨hz, ⟨e⟩⟩ := hi.exists_edge_coconeVertexOf h₀' h₁
  have he : IsInvertibleEdge (e.map (altSlice.forget _)) := hW _ fun j => by
    refine (isColimitCocone_comp_iff_isInvertibleEdge hz h₀' h₁ e (W j) ?_).1 ?_
    · rw [Category.assoc]
      exact pres (W j) (hbW j) h z hh
    · rw [Category.assoc]
      exact (preservesSmallColimits_iff _).1 (haW j) K hK _ _ hc'
  obtain ⟨y, d, hd⟩ := (vertex_mem_fullSubcomplex_iff _).1 z.2
  exact ⟨y, exists_invertible_composite_edge hd (isInvertibleEdge_of_edge_eq
    (f := e.map (altSlice.forget _)) (f' := (e.map (altSlice.forget _)).ofEq
      (SSet.yonedaEquiv_const _) (SSet.yonedaEquiv_const _)) rfl he)⟩

end SatakeTheory.Tori
