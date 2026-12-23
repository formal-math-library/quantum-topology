import Canon.Bridge.Proofs.Diagram.ClosureLinkPresentation
import Canon.Lemmas.Links2.Proofs.Tangle.BottomClosure
import Canon.Lyubashenko.Proofs.IntegralInvariant

/-!
# Lyubashenko's number of the closure of a bottom tangle

A bottom tangle is cut out of the framed link that is its closure, up to isotopy and the choice of
directions. So the number `τ(L, Λ)` of the closure is the composite of the morphism that the tangle
induces with the power of `Λ`.

## Main results

* `Lyubashenko.Contraction.linkVal_eq_of_toUnorientedDiagram`
* `Lyubashenko.Contraction.linkVal_eq_zv_of_isBottomTangle`
* `Lyubashenko.Contraction.isSphereLinkValue_iff_of_isClosureLink`
-/

open CategoryTheory MonoidalCategory
open Autonomous TangleB.RibbonCat
open Canon Canon.SlicedTangle TensorCat Diagram.Sliced
open scoped Manifold
open Metric

noncomputable section

namespace Lyubashenko.Contraction

universe w v u

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

section Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [Limits.HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F}

/-- A diagram of a link without directions has the contraction of the link. -/
theorem linkVal_eq_of_toUnorientedDiagram (hj : IsRightDualCoend F j) (hα : IsReversalFixed j α)
    {L : SpatialFramedLink} {d : SlicedTangle Unit (NoCoupon Unit) [] []}
    (h : d.linkDiagram.toUnorientedDiagram.RepresentsFramed L) :
    linkVal j α L = zv j α (evs d.slices) [] := by
  obtain ⟨r, hr⟩ := SlicedTangle.exists_representsFramed_reverseComponents h
  rw [← linkVal_eq_of_representsFramed hj hα hr]
  exact linkVal_congr hj hα ⟨r, SpatialFramedLink.isIsotopic_refl _⟩

/-- The contraction of the closure of a bottom tangle: little arcs below the tangle. -/
theorem linkVal_eq_zv_of_isBottomTangle (hj : IsRightDualCoend F j) (hα : IsReversalFixed j α)
    {T : List (List Diagram.Elementary)} {m : ℕ} (hT : IsBottomTangle T m) {L : SpatialFramedLink}
    (h : (hT.toDiagram.framedClosure 0).linkDiagram.toUnorientedDiagram.RepresentsFramed L) :
    linkVal j α L =
      zv j α (List.replicate m (.cup 0 false) ++ evs hT.toDiagram.diagram.slices) [] := by
  rw [linkVal_eq_of_toUnorientedDiagram hj hα h, zv_evs_eq_of_equivalent hj
    (Published2.Links.BottomClosure.equivalent_framedClosure_zero hT)]
  rw [show (Published2.Links.BottomClosure.diagram hT).slices = _ from
    Published2.Links.BottomClosure.toSlices_bottomClosure hT, evs_append]
  have e : ∀ n, evs (Published2.Links.BottomClosure.cups n) = List.replicate n (.cup 0 false) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Published2.Links.BottomClosure.cups_succ, evs_append, ih, List.replicate_succ']
      rfl
  rw [e]

end Diagram

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {Λ : 𝟙_ C ⟶ F}

/-- **The number of the closure of a bottom tangle.** The bottom tangle is a tangle cut out of some
framed link, and the values at `Λ` of its closure are those of the morphism `Φ` that it induces. -/
theorem isSphereLinkValue_iff_of_isClosureLink (hθ : IsRibbon θ) (hF : IsDualCoend (𝟭 C) F i)
    (hΛ : letI := toOtherRibbonCategory θ hθ; IsReversalFixed (toRightCoendLeg i) Λ)
    {T : List (List Diagram.Elementary)} {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (hL : IsClosureLink T m L) {W : List (WordCat.Slab sig)} {h : WordCat.IsPath (cutWord m) W []}
    (hW : W.map evOfSlab = evs hL.1.toDiagram.diagram.slices)
    {K₀ : Knot.FramedLink (ℝ × ℝ × ℝ) m}
    {hf : IsCutTangle (TangleB.FramedHom.stacking.wordClass W h) K₀}
    {Φ : BraidRep.tensorPow F m ⟶ 𝟙_ C} (hΦ : IsInducedMorphism hθ (𝟭 C) hF hf Φ) (z : k) :
    IsSphereLinkValue k hθ hF Λ L z ↔ powPoint Λ m ≫ Φ = z • 𝟙 (𝟙_ C) := by
  let _ := toOtherRibbonCategory θ hθ
  obtain ⟨⟨l, g⟩, G, e, hiso, hl, hg, hrep, -⟩ := hL.exists_framedClosure 0
  obtain rfl : l = Knot.Link.ofPeriodOne G.toLink e := hl
  obtain rfl : g = fun i => G.framingNumber (e i) := funext hg
  have hval : linkVal (toRightCoendLeg i) Λ G = powPoint Λ m ≫ Φ := by
    rw [linkVal_eq_zv_of_isBottomTangle (isRightDualCoend_toRightCoendLeg hF) hΛ hL.1 hrep, ← hW]
    refine zv_cutCups hF m (valid_evOfSlab h) (fun a ha => mate_of_isCutTangle hf h rfl ha)
      fun X => ?_
    rw [Category.assoc, show (lineIso (cutColours m X)).hom ≫
        zv (toRightCoendLeg i) Λ (W.map evOfSlab) (cutColours m X) = _ from
      zv_evOfSlab hθ (fun _ => rfl) _ Λ h hf.1 (cutColours_map_snd m X) (hf.admits_cutColours X),
      ← cTangleMorphism_eq_cval hθ hf X]
    exact ((hΦ X).trans (Category.comp_id _)).symm
  have hnum : ∀ {K : Knot.FramedLink (ℝ × ℝ × ℝ) m}, K.PresentsSphereLink L →
      linkVal (toRightCoendLeg i) Λ (periodOne K) = powPoint Λ m ≫ Φ := fun {K} hK => by
    rw [← hval]
    refine linkVal_congr (isRightDualCoend_toRightCoendLeg hF) hΛ
      ((Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere (Equiv.refl (Fin m)) e).2 ?_)
    simp only [Pi.zero_apply, add_zero] at hiso
    exact hK.exists_isotopicB.symm.trans hiso
  constructor
  · rintro ⟨K, hK, f, hf, Ψ, hΨ, hz⟩
    rw [← hz, linkNumber_eq_linkVal hθ hF hΛ hΨ]
    exact (hnum hK).symm
  · intro hz
    obtain ⟨K, f, hK, hf⟩ :=
      exists_presentsSphereLink_isCutTangle_of_opening exists_cutTangle_opening L
    obtain ⟨Ψ, hΨ, -⟩ := hf.existsUnique_isInducedMorphism hθ hF
    exact ⟨K, hK, f, hf, Ψ, hΨ, (linkNumber_eq_linkVal hθ hF hΛ hΨ).trans ((hnum hK).trans hz)⟩

end Lyubashenko.Contraction
