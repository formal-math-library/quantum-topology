/-
Two parallel circles over the longitude of the thickened torus, turned over.
-/
import Canon.Lemmas.Virtual.StablePairs
import Canon.Lemmas.Virtual.TwoMeridiansCoherent
import Canon.Lemmas.Virtual.UnorientedMoves
import Canon.Lemmas.Skein.BigonRotation
import Canon.Lemmas.Surface.TorusOrientation

/-!
# Turning a link in the thickened torus over

The exchange of the two circle factors of the torus, times the reversal of the interval, turns the
thickened torus over and preserves its orientation.  It carries two parallel meridians over a
longitude to a meridian over two parallel longitudes.

* `Virtual.Witnesses.torusTurnOver`: this diffeomorphism.
* `Virtual.Witnesses.flippedMeridiansPair`: the image of the two parallel circles over the
  longitude.
* `Virtual.Witnesses.not_stablyEquivalent_flippedMeridiansPair`: the two pairs are not stably
  equivalent by moves which keep the lower boundary below, as no circle of the second lies under
  all the others.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Virtual

/-- If under every curve of the family some other curve can be lowered to the lower boundary
without meeting it, the family is not coherently over-linked. -/
theorem not_isCoherentlyOverLinked_of_lowered {S : Type*} [TopologicalSpace S] {ι : Type*}
    {L : ι → ℝ → S × unitInterval}
    (h : ∀ i, ∃ j, j ≠ i ∧ Continuous (L j) ∧ Function.Periodic (L j) (2 * Real.pi) ∧
      ∀ (t : ℝ) (s : unitInterval), s ≤ (L j t).2 → ((L j t).1, s) ∉ Set.range (L i)) :
    ¬ IsCoherentlyOverLinked L := by
  rintro ⟨i, f, hf, hf0, hf1, hw⟩
  obtain ⟨j, hji, hc, hp, hlow⟩ := h i
  exact absurd ((hw j hji).unique (windsAlong_zero_of_lowered hf hf0 hf1 hc hp hlow)) one_ne_zero

namespace Witnesses

open SurfaceLink

/-- The exchange of the factors of the torus, times the reversal of the interval. -/
def torusTurnOver :
    ((Circle × Circle) × unitInterval) ≃ₘ⟮((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1),
      ((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)⟯ ((Circle × Circle) × unitInterval) :=
  (Diffeomorph.prodComm (𝓡 1) (𝓡 1) Circle Circle ∞).prodCongr levelFlip

/-- The reversal of the unit interval reverses its orientation. -/
theorem reverses_levelFlip_icc :
    (Manifold.Orientation.icc 0 1).Reverses (Manifold.Orientation.icc 0 1) levelFlip := by
  intro z
  exact Skein.Bigon.preservesAt_flip z

/-- Turning the thickened torus over preserves its orientation. -/
theorem preserves_torusTurnOver :
    (Surface.torusOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves
      (Surface.torusOrientation.prod (Manifold.Orientation.icc 0 1)) torusTurnOver := by
  have h := Manifold.Orientation.Preserves.prodMap Surface.reverses_torusOrientation_swap
    reverses_levelFlip_icc
    ((Diffeomorph.prodComm (𝓡 1) (𝓡 1) Circle Circle ∞).mdifferentiable (by simp))
    (levelFlip.mdifferentiable (by simp))
  rw [Manifold.Orientation.neg_prod_neg] at h
  exact h

/-- The image of two parallel circles over the longitude under the turning over of the thickened
torus: the meridian at level two thirds over two parallel longitudes at level one third. -/
def flippedMeridiansPair : SurfaceLink :=
  torusPair (twoMeridiansLink.mapDiffeo torusTurnOver) fun i t => by
    show 0 < (levelFlip (twoMeridiansLink i t).2 : ℝ) ∧
      (levelFlip (twoMeridiansLink i t).2 : ℝ) < 1
    rw [levelFlip_coe]
    exact ⟨by linarith [(twoMeridiansLink_mem_interior i t).2],
      by linarith [(twoMeridiansLink_mem_interior i t).1]⟩

/-- The turning over carries the one link onto the other. -/
theorem image_carrier_twoMeridiansPair :
    torusTurnOver '' twoMeridiansPair.link.carrier = flippedMeridiansPair.link.carrier :=
  (Knot.Link.carrier_mapDiffeo _ _).symm

/-- With any directions of its components, the turned over link is not coherently over-linked:
each of its circles has another one beside or below it, which can be lowered past it. -/
theorem not_isCoherentlyOverLinked_reorient_flippedMeridiansPair
    (ε : Fin 3 → Bool) :
    ¬ (flippedMeridiansPair.reorient ε).IsCoherentlyOverLinked := by
  refine not_isCoherentlyOverLinked_of_lowered (ι := Fin 3) fun i => ?_
  have hcont : ∀ j : Fin 3, Continuous ((flippedMeridiansPair.reorient ε).link j) := fun j =>
    ((flippedMeridiansPair.reorient ε).link.contMDiff' j).continuous
  have hper := (flippedMeridiansPair.reorient ε).link.periodic'
  fin_cases i
  · refine ⟨(1 : Fin 3), by decide, hcont _, hper _, fun t s hs => ?_⟩
    rintro ⟨u, hu⟩
    have h2 : levelFlip third = s := congrArg Prod.snd hu
    have h3 : (s : ℝ) ≤ (levelFlip twoThirds : ℝ) := hs
    rw [← h2, levelFlip_coe, levelFlip_coe] at h3
    have h4 : (third : ℝ) < twoThirds := third_lt_twoThirds
    linarith
  · refine ⟨(2 : Fin 3), by decide, hcont _, hper _, fun t s _ => ?_⟩
    rintro ⟨u, hu⟩
    have h2 : (1 : Circle) = -1 := congrArg (fun p => p.1.1) hu
    exact circle_one_ne_neg_one h2
  · refine ⟨(1 : Fin 3), by decide, hcont _, hper _, fun t s _ => ?_⟩
    rintro ⟨u, hu⟩
    have h2 : (-1 : Circle) = 1 := congrArg (fun p => p.1.1) hu
    exact circle_one_ne_neg_one h2.symm

/-- The link and the turned over link are not stably equivalent by moves which keep the lower
boundary below. -/
theorem not_stablyEquivalent_flippedMeridiansPair :
    ¬ StablyEquivalent flippedMeridiansPair twoMeridiansPair := by
  intro h
  obtain ⟨ε, hε⟩ := h.exists_orientedStablyEquivalent
  exact not_isCoherentlyOverLinked_reorient_flippedMeridiansPair ε
    (hε.isCoherentlyOverLinked_iff.2 isCoherentlyOverLinked_twoMeridiansPair)

end Witnesses

end Virtual
