import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.SideDisc
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion
import Canon.Other.Proofs.Lemmas.Topology.ExtensionThroughFolding

/-!
# Lifting discs to side discs of a plane domain

A map of a compact plane domain that is one-to-one inside and has finite fibres lifts a disc whose
inside and open upper half avoid the image of the frontier, and whose lower half lies in it, to a
side disc of the domain.

## Main results

* `Canon.exists_isSideDisc_lift`
-/

noncomputable section

open Set Metric Topology
open scoped Real

namespace Canon

/-- A disc in the range of a map of a compact plane domain, one-to-one inside and with finite
fibres, lifts to a side disc if its inside and open upper half avoid the image of the frontier. -/
theorem exists_isSideDisc_lift {Y : Type*} [TopologicalSpace Y] [T2Space Y] {Ω : Set ℂ}
    (hΩ : IsCompact Ω) {f : ℂ → Y} (hf : ContinuousOn f Ω) {A B : Set Y}
    (hint : BijOn f (interior Ω) A) (hfr : MapsTo f (frontier Ω) B) (hAB : Disjoint A B)
    (hfin : ∀ y, (Ω ∩ f ⁻¹' {y}).Finite) {g : ℂ → Y} (hg : IsDiscMap g)
    (hball : MapsTo g (ball 0 1) A)
    (hupper : ∀ r ∈ Ioo (0 : ℝ) 1, g (Circle.exp (π * r)) ∈ A)
    (hlower : ∀ r ∈ Icc (0 : ℝ) 1, g (Circle.exp (π * (1 + r))) ∈ B) :
    ∃ L, IsSideDisc Ω L ∧ ∀ w ∈ closedBall (0 : ℂ) 1, L w ∈ Ω ∧ f (L w) = g w := by
  classical
  have : CompactSpace Ω := isCompact_iff_compactSpace.1 hΩ
  have hfrΩ := hΩ.isClosed.frontier_subset
  have hnot : ∀ a ∈ Ω, f a ∈ A → a ∈ interior Ω := fun a ha hA => by
    by_contra hi
    exact disjoint_left.1 hAB hA (hfr ⟨subset_closure ha, hi⟩)
  obtain ⟨ψ, hψ, hfψ⟩ := exists_continuous_lift_of_finite_fibres
    (A := Ω) (B := closedBall (0 : ℂ) 1) (f := fun a => f a) (g := fun b => g b)
    (D := Subtype.val ⁻¹' interior Ω) (E := Subtype.val ⁻¹' ball 0 1)
    (continuousOn_iff_continuous_domRestrict.1 hf)
    (continuousOn_iff_continuous_domRestrict.1 hg.1)
    (fun y => ((hfin y).preimage Subtype.val_injective.injOn).subset fun a ha => ⟨a.2, ha⟩)
    (fun a ha a' e => Subtype.ext (hint.injOn
      (hnot _ a'.2 (e.symm ▸ hint.mapsTo ha)) ha e))
    (Subtype.dense_iff.2 (by
      rw [Subtype.image_preimage_coe, inter_eq_right.2 ball_subset_closedBall,
        closure_ball (0 : ℂ) one_ne_zero]))
    (fun b hb => by
      obtain ⟨a, ha, e⟩ := hint.surjOn (hball hb)
      exact ⟨⟨a, interior_subset ha⟩, ha, e⟩)
    fun b N hN => by
      obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
      refine ⟨ball b ε, hεN, ball_mem_nhds b hε, IsInducing.subtypeVal.isPreconnected_image.1 ?_⟩
      have : Subtype.val '' (ball b ε ∩ Subtype.val ⁻¹' ball (0 : ℂ) 1) =
          ball (b : ℂ) ε ∩ ball 0 1 := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact hy
        · exact fun hx => ⟨⟨x, ball_subset_closedBall hx.2⟩, hx, rfl⟩
      rw [this]
      exact ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  set L : ℂ → ℂ := fun w => if hw : w ∈ closedBall (0 : ℂ) 1 then ψ ⟨w, hw⟩ else 0
  have hL : ∀ w (hw : w ∈ closedBall (0 : ℂ) 1), L w = ψ ⟨w, hw⟩ := fun w hw => dif_pos hw
  have hLf : ∀ w ∈ closedBall (0 : ℂ) 1, L w ∈ Ω ∧ f (L w) = g w := fun w hw => by
    rw [hL w hw]
    exact ⟨(ψ _).2, hfψ _⟩
  refine ⟨L, ⟨?_, fun a ha b hb e => hg.2 ha hb ?_, fun w hw => ?_, fun r hr => ?_,
    fun r hr => ?_⟩, hLf⟩
  · exact continuousOn_iff_continuous_domRestrict.2
      ((continuous_subtype_val.comp hψ).congr fun w => (hL w w.2).symm)
  · rw [← (hLf a ha).2, ← (hLf b hb).2, e]
  · obtain ⟨h1, h2⟩ := hLf w (ball_subset_closedBall hw)
    exact hnot _ h1 (h2 ▸ hball hw)
  · obtain ⟨h1, h2⟩ := hLf _ (exp_mem_closedBall (π * r))
    exact hnot _ h1 (h2 ▸ hupper r hr)
  · obtain ⟨h1, h2⟩ := hLf _ (exp_mem_closedBall (π * (1 + r)))
    exact ⟨subset_closure h1, fun hi => disjoint_left.1 hAB (h2 ▸ hint.mapsTo hi) (hlower r hr)⟩

end Canon

end
