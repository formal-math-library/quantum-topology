import Canon.PrTensor.FramedFieldTheory.Proofs.Part.Markings
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equifibered

/-!
# Coverings of simplicial sets

A covering of a simplicial set is a map whose naturality squares are all pullbacks of sets, that is,
an equifibered natural transformation. For the simplices that are marked by a functor, the map that
forgets the marks is one exactly when every simplicial operator carries the marks bijectively.

## Main results

* `Published3.Links.SimplicialCovering.isCovering_iff`: coverings.
* `Published3.Links.SimplicialCovering.isTransported_iff`: marked simplices.
-/

universe u v w

open BraidedDualizability.FramedPart CategoryTheory Limits

namespace Published3.Links.SimplicialCovering

/-- **Coverings of simplicial sets** are the equifibered natural transformations. -/
theorem isCovering_iff {M Z : SSet.{u}} (p : M ⟶ Z) : IsCovering p ↔ NatTrans.Equifibered p := by
  refine forall₃_congr fun d d' θ => ?_
  rw [Types.isPullback_iff]
  constructor
  · refine fun h => ⟨p.naturality θ, fun s t hst => ?_, fun x z hxz => ?_⟩
    · exact (h _ _ (NatTrans.naturality_apply p θ t)).unique hst.symm ⟨rfl, rfl⟩
    · exact (h z x hxz).exists.imp fun _ => And.symm
  · rintro ⟨-, h₁, h₂⟩ z x hxz
    obtain ⟨s, hs, hs'⟩ := h₂ x z hxz
    exact ⟨s, ⟨hs', hs⟩, fun t ht => h₁ _ _ ⟨ht.2.trans hs.symm, ht.1.trans hs'.symm⟩⟩

/-- **Marked simplices.** Every simplicial operator carries the marks bijectively exactly when the
maps that forget the marks are equifibered. -/
theorem isTransported_iff {J : Type w} [Category.{v} J] {Z : J ⥤ SSet.{u}}
    (F : (simplices Z).Elements ⥤ Type u) :
    IsTransported F ↔ ∀ j, NatTrans.Equifibered ((markingsProj F).app j) := by
  simp only [← isCovering_iff]
  refine ⟨isCovering_markingsProj, fun h j d d' θ z => ?_⟩
  have hx (u) : ((markingsProj F).app j).app d' ⟨(simplices Z).map (Prod.mkHom (𝟙 j) θ) z, u⟩ =
      (Z.obj j).map θ z :=
    congrArg (fun t => (Z.obj j).map θ t)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Z.map_id j) d) z)
  constructor
  · intro u u' hu
    have := (h j θ z _ (hx _)).unique (y₁ := ⟨z, u⟩) (y₂ := ⟨z, u'⟩) ⟨rfl, congrArg _ hu⟩ ⟨rfl, rfl⟩
    exact eq_of_heq (Sigma.mk.inj_iff.1 this).2
  · intro u
    obtain ⟨⟨w, t⟩, rfl, ht⟩ := (h j θ z ⟨_, u⟩ (hx u)).exists
    exact ⟨t, eq_of_heq (Sigma.mk.inj_iff.1 ht).2⟩

end Published3.Links.SimplicialCovering
