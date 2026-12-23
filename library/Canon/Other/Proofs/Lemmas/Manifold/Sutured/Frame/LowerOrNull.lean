import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.CutMeasure
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.PosRegions
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Screen

/-!
# Children are lower, or the class dies off the discs of index zero

Let a frame be in position for a sheet that is injective on fundamental groups in the open piece.
Unless the class of the sheet dies off the discs of index zero, at every small width each child has
a frame with the pieces of the discs that is lower in the leading entries of the measure: if all
other entries stay, each region beside a positive disc has one part beside a positive part, and
these are main parts. When the class does die, the frames of the children are still not higher.

## Main results

* `Canon.Sutured.Frame.IsFrameOfChild.leading_eq`
* `Canon.Sutured.Frame.IsPositioned.eventually_lower_or_null`
* `Canon.Sutured.Frame.IsPositioned.eventually_leading_childFrame`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

/-- The leading entries of a frame of a child are fixed by the frame that is cut. -/
theorem IsFrameOfChild.leading_eq {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {O : Set N} {P P' : Piece N} {F : Frame O P}
    {F₁ F₂ : Frame O P'} (h₁ : F.IsFrameOfChild F₁) (h₂ : F.IsFrameOfChild F₂) :
    F₁.leading = F₂.leading := by
  obtain ⟨hd₁, ⟨e₁, hi₁, he₁, hr₁⟩, hs₁⟩ := h₁
  obtain ⟨hd₂, ⟨e₂, hi₂, he₂, hr₂⟩, hs₂⟩ := h₂
  let σ : Fin F₁.card ≃ Fin F₂.card := (Equiv.ofInjective e₁ hi₁).trans
    ((Equiv.setCongr (hr₁.trans hr₂.symm)).trans (Equiv.ofInjective e₂ hi₂).symm)
  have hσ : ∀ j, e₂ (σ j) = e₁ j := fun j => Equiv.apply_ofInjective_symm hi₂ _
  have hcore : ∀ j, F₂.core (σ j) = F₁.core j := fun j => by
    rw [(he₂ _).1, hσ, (he₁ j).1]
  have hlabel : ∀ j, F₂.label (σ j) = F₁.label j := fun j => by
    rw [(he₂ _).2, hσ, (he₁ j).2]
  have hmap : Finset.univ.val.map F₁.label = Finset.univ.val.map F₂.label := by
    rw [← Finset.map_univ_equiv σ, Finset.map_val, Multiset.map_map]
    exact Multiset.map_congr rfl fun j _ => (hlabel j).symm
  have hdiscs : F₁.discs = F₂.discs := by simp only [discs, hs₁, hs₂]
  have hall : ∀ y, (∀ i, F₁.core i y < 0) ↔ ∀ i, F₂.core i y < 0 := fun y => by
    refine ⟨fun h i => ?_, fun h j => hcore j ▸ h (σ j)⟩
    obtain ⟨j, rfl⟩ := σ.surjective i
    exact hcore j ▸ h j
  have hex : ∀ D : Set N, (∃ i, (D ∩ {y | F₁.core i y = 0}).Nonempty) ↔
      ∃ i, (D ∩ {y | F₂.core i y = 0}).Nonempty := fun D => by
    refine ⟨fun ⟨j, h⟩ => ⟨σ j, by rwa [hcore]⟩, fun ⟨i, h⟩ => ?_⟩
    obtain ⟨j, rfl⟩ := σ.surjective i
    exact ⟨j, by rwa [← hcore]⟩
  have hsq : F₁.squares = F₂.squares := by simp only [squares, hdiscs, hex]
  have hfree : F₁.freeDiscs = F₂.freeDiscs := by simp only [freeDiscs, hdiscs, hsq]
  have hpos : F₁.posDiscs = F₂.posDiscs := by simp only [posDiscs, hfree]
  have hreg : F₁.regions = F₂.regions := by simp only [regions, hall, hd₁, hd₂]
  simp only [leading, collarIndex, total, posRegions, hmap, hsq, hfree, hpos, hreg]

namespace IsPositioned

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]
  {O : Set N} {P : Piece N} {φ : N → ℂ} {F : Frame O P}
  (hφ : P.IsSheet φ) (hpos : F.IsPositioned φ)
  (hinc : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
    (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
      C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a))
include hφ hpos hinc

/-- At small width each child has a frame on the cores and the pieces of the discs in it that is
lower in the leading entries, or equal in them while the class dies off the discs of index zero. -/
theorem eventually_lower_or_null :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P', P.IsChildOfWidth φ ε P' → ∃ F' : Frame O P',
      F'.disc = F.disc ∧
      discSet P' F'.core F'.disc = P'.side ∩ discSet P F.core F.disc ∧
      (∃ e : Fin F'.card → Fin F.card, Injective e ∧
        (∀ j, F'.core j = F.core (e j) ∧ F'.label j = F.label (e j)) ∧
        range e = {i | ({x | 0 ≤ F.core i x} ∩ P'.side).Nonempty}) ∧
      (LeadingLT O F'.leading F.leading ∨ F'.leading = F.leading ∧ F.IsNullOffBands φ) := by
  filter_upwards [hpos.eventually_lower_or_balanced hφ hinc] with ε hε P' hc
  obtain ⟨F', hdisc, hdiscSet, hcore, hF'⟩ := hε P' hc
  refine ⟨F', hdisc, hdiscSet, hcore, ?_⟩
  obtain ⟨e, -, he, -⟩ := hcore
  rcases hF' with hlt | ⟨hall, hlabel, hcollar, htotal, hcard, hle, hpart, -⟩
  · exact .inl hlt
  have hR' : F'.regionSet ⊆ F.regionSet := fun y ⟨hy, hk, hd⟩ => by
    refine ⟨(hc.side_subset (show y ∈ P'.side from hy.le)).1, fun i => ?_, hdisc ▸ hd⟩
    obtain ⟨j, hj⟩ := hall i
    exact hj ▸ hk j
  have hopen : ∀ y ∈ F.regionSet, 0 < P'.height y → y ∈ F'.regionSet := fun y hy h0 =>
    ⟨h0, fun j => (he j).1 ▸ hy.2.1 (e j), hdisc.symm ▸ hy.2.2⟩
  have hne : ∀ y, 0 < P'.height y → φ y ≠ 1 := fun y hy h =>
    (hc.side_subset (show y ∈ P'.side from hy.le)).2
      ⟨(hc.side_subset (show y ∈ P'.side from hy.le)).1.le, h⟩
  rcases (ncard_posRegions_le_of_parts hR' hopen hpart).lt_or_eq with hlt | heq
  · left
    have hbound := F'.ncard_posRegions_le
    simp only [leading, LeadingLT, Prod.lex_def]
    exact .inr ⟨hlabel, .inr ⟨hcollar, .inr ⟨htotal, .inr ⟨by omega, by omega⟩⟩⟩⟩
  exact .inr ⟨by simp only [leading, hlabel, hcollar, htotal, hcard, heq],
    isNullOffBands_of_parts hR' hopen hpart heq hφ hpos.off_cores hne⟩

/-- In position, at small width, no frame of a child made from the frame is higher in the leading
entries, and each is lower unless the class dies off the discs of index zero. -/
theorem eventually_leading_childFrame :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P', P.IsChildOfWidth φ ε P' → ∀ F' : Frame O P',
      F.IsFrameOfChild F' → Relation.ReflGen (LeadingLT O) F'.leading F.leading ∧
        (¬ F.IsNullOffBands φ → LeadingLT O F'.leading F.leading) := by
  filter_upwards [hpos.eventually_lower_or_null hφ hinc] with ε hε P' hc F' hF'
  obtain ⟨F₀, hd, hs, he, h⟩ := hε P' hc
  rw [IsFrameOfChild.leading_eq hF' (⟨hd, he, hs⟩ : F.IsFrameOfChild F₀)]
  rcases h with h | ⟨h, hnull⟩
  · exact ⟨.single h, fun _ => h⟩
  · exact ⟨h ▸ .refl, fun hn => absurd hnull hn⟩

end IsPositioned

end Canon.Sutured.Frame

end
