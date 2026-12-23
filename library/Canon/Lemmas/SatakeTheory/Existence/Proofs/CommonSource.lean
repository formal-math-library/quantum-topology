import Canon.Lemmas.InfinityCat.LocalFibrewiseInvertible
import Canon.Lemmas.InfinityCat.NerveHoFunctor
import Canon.Lemmas.InfinityCat.RelativeAdjoint.LinearOfMates
import Canon.Lemmas.SatakeTheory.Existence.Proofs.UniqueSections
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Transport

/-!
# Sections that are universal out of one object

Two sections of a coCartesian fibration over the nerve of a category are naturally equivalent on a
class of objects, if one object maps naturally to them along arrows that both sections carry to
coCartesian edges, and the values there are isomorphic.

See more: Lurie, *Higher topos theory*, Corollary 3.2.2.13.

## Main results

* `SatakeTheory.areNaturallyEquivalentOver_const_of_iso`: constant maps.
* `SatakeTheory.areNaturallyEquivalentOver_of_common_source`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {O D : Type u} [Category.{0} O] [Category.{0} D] {Y : SSet.{u}} {q : Y ⟶ nerve O}

/-- Isomorphic objects over one vertex are equivalent as constant maps. -/
theorem areNaturallyEquivalentOver_const_of_iso [InnerFibration q] [Quasicategory Y] (C : SSet.{u})
    {x y : Y _⦋0⦌} {S : O}
    (i : HomotopyCategory.mk (V := (truncation 2).obj Y) x ≅ HomotopyCategory.mk y)
    (hi : (indexFunctor q).IsHomLift (𝟙 S) i.hom) :
    AreNaturallyEquivalentOver q (SSet.const x : C ⟶ Y) (SSet.const y) := by
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq i.hom
  have hl : (indexFunctor q).IsHomLift (𝟙 S) (HomotopyCategory.homMk e.toTruncated) := he ▸ hi
  have hq := app_edge_of_isHomLift q e (𝟙 S)
  have hie : InfinityCat.IsInvertibleEdge e := (isInvertibleEdge_iff_isIso_class e).2 (by
    rw [he]
    infer_instance)
  obtain ⟨h₀, h₁⟩ := SSet.yonedaEquiv_symm_edge_app e
  have hc : SSet.yonedaEquiv.symm e.edge ≫ q = SSet.const (ComposableArrows.mk₀ S) := by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hq, ← nerve.σ₀_mk₀_eq]
    exact congrArg (fun k : ⦋1⦌ ⟶ ⦋0⦌ => (nerve O).map k.op (ComposableArrows.mk₀ S))
      (Subsingleton.elim _ _)
  have hx : q.app _ x = ComposableArrows.mk₀ S := by
    rw [← h₀, ← NatTrans.comp_app_apply, hc]
    rfl
  refine areNaturallyEquivalentOver_of_transformation (snd C Δ[1] ≫ SSet.yonedaEquiv.symm e.edge)
    ?_ ?_ ?_ fun k => isInvertibleEdge_of_edge_eq (f := e) ?_ hie
  · rw [← Category.assoc, ι₀_snd, SSet.const_comp, h₀]
  · rw [← Category.assoc, ι₁_snd, SSet.const_comp, h₁]
  · rw [Category.assoc, hc, SSet.const_comp, hx]
    exact (SSet.comp_const _ _).trans (SSet.comp_const _ _).symm
  · simp [← Category.assoc]

/-- **Sections that are universal out of one object agree** where their values there do. -/
theorem areNaturallyEquivalentOver_of_common_source (hq : IsCoCartesianFibration q) {o : O}
    {F : D ⥤ O} (α : (Functor.const D).obj o ⟶ F) {K L : nerve O ⟶ Y} (hK : K ≫ q = 𝟙 _)
    (hL : L ≫ q = 𝟙 _) (hKα : ∀ d, IsCoCartesianEdge q (K.app _ (ComposableArrows.mk₁ (α.app d))))
    (hLα : ∀ d, IsCoCartesianEdge q (L.app _ (ComposableArrows.mk₁ (α.app d))))
    (i : (nerveHoFunctor K).obj o ≅ (nerveHoFunctor L).obj o)
    (hi : (indexFunctor q).IsHomLift (𝟙 o) i.hom) :
    AreNaturallyEquivalentOver q (nerveMap F ≫ K) (nerveMap F ≫ L) := by
  have := hq.1
  have := quasicategory_of_innerFibration q
  have key {M : nerve O ⟶ Y} (hM : M ≫ q = 𝟙 _)
      (h : ∀ d, IsCoCartesianEdge q (M.app _ (ComposableArrows.mk₁ (α.app d)))) :
      IsTransportOf q α (𝟙 (nerve D)) (SSet.const (M.app _ (nerveEquiv.symm o)))
        (nerveMap F ≫ M) := by
    refine ⟨nerveHomotopy α ≫ M, ?_, ?_, ?_, fun k => ?_⟩
    · rw [Category.assoc, hM, Category.comp_id, id_whiskerRight, Category.id_comp]
    · rw [← Category.assoc, ι₀_nerveHomotopy, nerveMap_const]
      exact SSet.const_comp _ _
    · rw [← Category.assoc, ι₁_nerveHomotopy]
    · obtain ⟨d, rfl⟩ := nerveEquiv.symm.surjective k
      rw [← Category.assoc, SSet.yonedaEquiv_comp, component_nerveHomotopy]
      exact h d
  exact (key hK hKα).equivalent hq (key hL hLα) (areNaturallyEquivalentOver_const_of_iso _ i hi)

end SatakeTheory

end
