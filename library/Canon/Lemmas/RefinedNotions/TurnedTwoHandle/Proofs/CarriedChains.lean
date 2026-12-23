/-
Chains of steps off a tube, in the manifold and after surgery.
-/
import Canon.FloerAnalysis.TurnedTwoHandle
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.TubeStep
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.CarriedSteps
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.SurgeredSteps

/-!
# Chains of steps off a tube

A chain of bends and isotopies off the tube of a knot is one of the manifold and of the manifold
after surgery on the knot. Natural maps from the one to the other agree along the chain. Both
manifolds have the opposite orientations here, as for two-handles that are turned around.

## Main results

* `RefinedNotions.areJoined_of_eqvGen`: the maps of the sides at the two ends of a chain agree.
-/

noncomputable section

open CategoryTheory Set Function Metric Canon FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality BasedSurface
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff Topology

universe u v w

namespace RefinedNotions

variable {X X₀ : BasedThreeManifold} {L : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube L}

/-- The side in the manifold with the opposite orientation. -/
def turnedSide (U : BasedSide X) : BasedSide (reversed X) :=
  ⟨U.carrier, U.exists_isSplittingSet, U.mem_frontier⟩

variable {C : Type u} [Category.{v} C] {B : BendTheory C}
  {R₀ : StepReading.{u, v, w} (reversed X₀) B} {R : StepReading.{u, v, w} (reversed X) B}
  {Rel : ∀ ⦃F : BasedSurface⦄, B.Pair F → B.Pair F → Prop} {N : BendHoms B Rel} {U V : BasedSide X}
  {i₀ j₀ : R₀.Index} {i j : R.Index} {gU : Diffeo (R₀.surface i₀) (R.surface i)}
  {gV : Diffeo (R₀.surface j₀) (R.surface j)}

/-- **Steps off a tube** join the maps of the sides. -/
theorem areJoined_of_isTubeStep (E : DualTube X X₀ T) (hR : R₀.IsStrong ∨ R.IsStrong)
    {f : X.carrier → ℝ} (h : IsTubeStep f T U V) (hi : R.side i = turnedSide U)
    (hj : R.side j = turnedSide V) (hU : IsCarriedSide R₀ R E.toBase Rel gU)
    (hV : IsCarriedSide R₀ R E.toBase Rel gV) : hU.AreJoined hV N := by
  have hU₀ : (R₀.side i₀).carrier = E.toBase ⁻¹' U.carrier := hU.carrier_eq.trans (hi ▸ rfl)
  have hV₀ : (R₀.side j₀).carrier = E.toBase ⁻¹' V.carrier := hV.carrier_eq.trans (hj ▸ rfl)
  obtain ⟨-, -, ⟨ψ, hψ, hd⟩ | ⟨A, Ψ, -, hA, hΨ, hUV⟩⟩ := h
  · obtain ⟨ψ₀, hs, ha, hψ₀⟩ := DualTube.exists_bend E hψ (hd.mono_right (subset_insert _ _))
    have hw : X.basepoint ∉ ψ.source := fun h => disjoint_left.1 hd h (mem_insert _ _)
    have hK : ∀ y ∈ ψ.source, y ∉ T.closedTube := fun y hy h =>
      disjoint_left.1 hd hy (mem_insert_of_mem _ h)
    refine areJoined_of_isBendIn (Y₀ := reversed X₀) (Y := reversed X) hR hU hV (ψ₀ := ψ₀) (ψ := ψ)
      (hU₀ ▸ hV₀ ▸ hψ₀) (hi ▸ hj ▸ hψ) (fun h => hw ?_) hw hs ha (fun y hy => ?_) fun y hy => ?_
    · rw [← E.toBase_basepoint]
      exact hs.subset h
    · exact (E.contMDiffAt_toBase y (DualTube.notMem_core E
        (hK _ (hs.subset hy)))).continuousAt.continuousWithinAt
    · exact (DualTube.contMDiffAt_symm E fun h => hK y hy
        (DualTube.range_subset_closedTube T h)).continuousAt.continuousWithinAt
  · obtain ⟨Ψ₀, hΨ₀, hb⟩ := DualTube.exists_isotopy E hA hΨ
    refine areJoined_of_isIsotopicToId hU hV (IsIsotopyOn.isIsotopicToId (X := reversed X₀) hΨ₀ 1)
      (IsIsotopyOn.isIsotopicToId (X := reversed X) hΨ 1) ?_ (hi ▸ hj ▸ hUV) (hb 1)
    rw [hU₀, hV₀]
    show Ψ₀ 1 '' (E.toBase ⁻¹' U.carrier) = E.toBase ⁻¹' V.carrier
    rw [← hUV]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, hx, (hb 1 x).symm⟩
    · rintro ⟨x, hx, h⟩
      refine ⟨E.toBase.symm x, ?_, E.toBase.injective ((hb 1 _).trans ?_)⟩
      · rwa [mem_preimage, E.toBase.apply_symm_apply]
      · rwa [E.toBase.apply_symm_apply]

/-- **Chains of steps off a tube** join the maps of the sides. -/
theorem areJoined_of_eqvGen (E : DualTube X X₀ T) (hR : R₀.IsStrong ∨ R.IsStrong)
    {f : X.carrier → ℝ} (hex : ∀ W : BasedSide X, W.IsBelow f T.closedTube →
      ∃ (k₀ : R₀.Index) (k : R.Index) (g : Diffeo (R₀.surface k₀) (R.surface k)),
        R.side k = turnedSide W ∧ IsCarriedSide R₀ R E.toBase Rel g)
    (h : Relation.EqvGen (IsTubeStep f T) U V) (hi : R.side i = turnedSide U)
    (hj : R.side j = turnedSide V) (hU : IsCarriedSide R₀ R E.toBase Rel gU)
    (hV : IsCarriedSide R₀ R E.toBase Rel gV) : hU.AreJoined hV N := by
  let P : BasedSide X → Prop := fun W => ∃ (k₀ : R₀.Index) (k : R.Index)
    (g : Diffeo (R₀.surface k₀) (R.surface k)),
      R.side k = turnedSide W ∧ IsCarriedSide R₀ R E.toBase Rel g
  suffices key : (P U ↔ P V) ∧ ∀ {i₀ j₀ : R₀.Index} {i j : R.Index}
      {gU : Diffeo (R₀.surface i₀) (R.surface i)} {gV : Diffeo (R₀.surface j₀) (R.surface j)}
      (_ : R.side i = turnedSide U) (_ : R.side j = turnedSide V)
      (hU : IsCarriedSide R₀ R E.toBase Rel gU) (hV : IsCarriedSide R₀ R E.toBase Rel gV),
        hU.AreJoined hV N from key.2 hi hj hU hV
  clear hi hj hU hV
  induction h with
  | rel U V h => exact ⟨iff_of_true (hex U h.1) (hex V h.2.1), areJoined_of_isTubeStep E hR h⟩
  | refl U =>
    refine ⟨.rfl, fun {i₀ j₀ i j gU gV} hi hj hU hV => ?_⟩
    refine areJoined_of_isIsotopicToId hU hV (BasedDiffeomorphism.isIsotopicToId_id _)
      (BasedDiffeomorphism.isIsotopicToId_id _) ((image_id _).trans ?_)
      ((image_id _).trans (hi ▸ hj ▸ rfl)) fun _ => rfl
    rw [hU.carrier_eq, hV.carrier_eq, hi, hj]
  | symm U V _ ih => exact ⟨ih.1.symm, fun hi hj hU hV => (ih.2 hj hi hV hU).symm⟩
  | trans U V W _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun hi hk hU hW => ?_⟩
    obtain ⟨V₀, j, g, hj, hV⟩ := ih.1.1 ⟨_, _, _, hi, hU⟩
    exact (ih.2 hi hj hU hV).trans (ih'.2 hj hk hV hW)

end RefinedNotions

end
