/-
The Lagrangians of matchings for the potentials of the slices.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Nested.Lagrangian
import Canon.Lemmas.SymplecticKhovanov.Potential.FlatModel
import Canon.Lemmas.SymplecticKhovanov.Potential.MatchingPath

/-!
# Lagrangians of matchings for the potentials of the slices

A Moser map of the fibre carries the Lagrangian of a crossingless matching for the flat form, up to
isotopy, to those for an asymptotically homogeneous potential.  So these are compact exact
Lagrangians as well, products of two-spheres, and unique up to isotopy.

## Main results

* `KahlerPotential.exists_isFlatModel_matching`
* `KahlerPotential.isCompactExactLagrangian_of_isMatching`
* `KahlerPotential.isSpherePower_of_isMatching`
* `KahlerPotential.areHamiltonianIsotopic_of_isMatching`
* the same for the nested matching: `KahlerPotential.isCompactExactLagrangian_of_isNested`,
  `KahlerPotential.isSpherePower_of_isNested`, `KahlerPotential.areHamiltonianIsotopic_of_isNested`.
-/

open Function Set SymplecticKhovanov SeidelSmith SeidelSmith.Transport
open FurtherTheory.SymplecticKhovanov FurtherProofs.SeidelSmith
open scoped ContDiff

namespace KahlerPotential

variable {n : ℕ} {α : ℝ} {φ : ℕ → ℂ → ℝ} {δ : Fin n → ℝ → ℂ} {t : Fin (2 * n) → ℝ}
  {L L' : Set (Slice n)}

/-- Only crossingless matchings have Lagrangians. -/
theorem isCrossinglessMatching_of_isMatching
    (hL : KahlerPotential.IsMatchingLagrangian φ n δ L) : IsCrossinglessMatching δ := by
  cases n with
  | zero => exact ⟨fun k => k.elim0, fun k => k.elim0⟩
  | succ n => exact hL.1

/-- One map of the fibre carries a flat Lagrangian of the matching, up to isotopy, to all those for
the potential. -/
theorem exists_isFlatModel_matching (hn : 1 ≤ n) (hφ : IsSlicePotential n α φ)
    (hδ : IsCrossinglessMatching δ) :
    ∃ g g', IsFlatModel (slicePotential n φ) (fibre n (endpoints δ)) g g' ∧
      ∀ L, KahlerPotential.IsMatchingLagrangian φ n δ L →
        AreExactIsotopic (2 * n) (fibre n (endpoints δ)) (matchingCycle n δ) (g' '' L) := by
  have hμ := injective_endpoints hδ
  have hG := isTameFamily_fibreEquation hn
  obtain ⟨g, g', hg, h0⟩ := hφ.exists_isMoserFamily hn hG (P := ℝ) (b := fun _ => endpoints δ)
    contDiff_const isClosed_univ fun _ _ => hμ
  have h1 := hg.isFlatModel hG (p := (1, 0)) ⟨trivial, trivial⟩ hμ
  rw [slicePotential_summandPath_one, level_fibreEquation hn] at h1
  refine ⟨g (1, 0), g' (1, 0), h1, fun L hL => ?_⟩
  obtain ⟨f, hf, rfl⟩ := hφ.exists_isPotentialPath_matchingCycle hL
  simp only [← level_fibreEquation hn] at hf ⊢
  have h2 := (hg.comp (contDiff_prodMk_left (0 : ℝ)) (S' := Icc 0 1) fun _ _ =>
    ⟨trivial, trivial⟩).isExactPath hG (fun _ _ => hμ) one_ne_zero hf
  have h3 : ∀ y, g' (0, 0) y = y := fun y => by rw [← h0 0 (g' (0, 0) y), hg.right_inverse]
  simp only [comp_apply, h3, h0, image_id'] at h2
  exact ⟨_, h2, by rw [image_image]⟩

/-- **The Lagrangians of matchings are compact exact Lagrangians.** -/
theorem isCompactExactLagrangian_of_isMatching (hn : 1 ≤ n) (hφ : IsSlicePotential n α φ)
    (hL : KahlerPotential.IsMatchingLagrangian φ n δ L) :
    IsCompactExactLagrangian (slicePotential n φ) (fibre n (endpoints δ)) L := by
  have hδ := isCrossinglessMatching_of_isMatching hL
  obtain ⟨g, g', hg, hm⟩ := exists_isFlatModel_matching hn hφ hδ
  exact (hg.isCompactExactLagrangian_iff hφ.contDiff_slicePotential).2
    ((hm L hL).isCompactExactLagrangian (isRegularFibre_endpoints hn hδ).isSymplecticSubmanifold
      fun _ hy => finrank_tangent_fibre hn (injective_endpoints hδ) hy)

/-- **The Lagrangians of matchings are products of spheres.** -/
theorem isSpherePower_of_isMatching (hφ : IsSlicePotential n α φ)
    (hL : KahlerPotential.IsMatchingLagrangian φ n δ L) : IsSpherePower n L := by
  obtain ⟨f, hf, rfl⟩ := hφ.exists_isPotentialPath_matchingCycle hL
  obtain ⟨ρ, hρ, h⟩ := SeidelSmith.exists_leftInverse hf.isCompact hf.isSubmanifold
    (isClosed_Icc (a := (0 : ℝ)) (b := 1)) hf.contDiff hf.injOn fun s hs y hy v hv h => by
      refine hf.injective_fderiv s hs y hy v (Submodule.subset_span hv) ?_
      rwa [← fderiv_section (hf.contDiff.differentiable (by simp) (s, y)) v] at h
  exact isSpherePower_image (isSpherePower_matchingCycle (isCrossinglessMatching_of_isMatching hL))
    (hf.contDiff.comp (contDiff_prodMk_right 1)) (hρ.comp (contDiff_prodMk_right 1))
      (h 1 (right_mem_Icc.2 zero_le_one))

/-- **The Lagrangians of matchings are unique up to isotopy.** -/
theorem areHamiltonianIsotopic_of_isMatching (hn : 1 ≤ n) (hφ : IsSlicePotential n α φ)
    (hL : KahlerPotential.IsMatchingLagrangian φ n δ L)
    (hL' : KahlerPotential.IsMatchingLagrangian φ n δ L') :
    AreHamiltonianIsotopic (slicePotential n φ) (fibre n (endpoints δ)) L L' := by
  have hδ := isCrossinglessMatching_of_isMatching hL
  have hY := isRegularFibre_endpoints hn hδ
  obtain ⟨g, g', hg, hm⟩ := exists_isFlatModel_matching hn hφ hδ
  exact (hg.areHamiltonianIsotopic_iff hφ.contDiff_slicePotential).2
    (((hm L hL).symm hY).trans hY (hm L' hL') |>.areHamiltonianIsotopic hY)

/-- **The Lagrangians of nested matchings are compact exact Lagrangians.** -/
theorem isCompactExactLagrangian_of_isNested (hn : 1 ≤ n) (hφ : IsSlicePotential n α φ)
    (hL : KahlerPotential.IsNestedMatchingLagrangian φ n t L) :
    IsCompactExactLagrangian (slicePotential n φ) (fibre n fun k => (t k : ℂ)) L :=
  fibre_endpoints_nestedArcs t ▸ isCompactExactLagrangian_of_isMatching hn hφ hL.2

/-- **The Lagrangians of nested matchings are products of spheres.** -/
theorem isSpherePower_of_isNested (hφ : IsSlicePotential n α φ)
    (hL : KahlerPotential.IsNestedMatchingLagrangian φ n t L) : IsSpherePower n L :=
  isSpherePower_of_isMatching hφ hL.2

/-- **The Lagrangians of nested matchings are unique up to isotopy.** -/
theorem areHamiltonianIsotopic_of_isNested (hn : 1 ≤ n) (hφ : IsSlicePotential n α φ)
    (hL : KahlerPotential.IsNestedMatchingLagrangian φ n t L)
    (hL' : KahlerPotential.IsNestedMatchingLagrangian φ n t L') :
    AreHamiltonianIsotopic (slicePotential n φ) (fibre n fun k => (t k : ℂ)) L L' :=
  fibre_endpoints_nestedArcs t ▸ areHamiltonianIsotopic_of_isMatching hn hφ hL.2 hL'.2

end KahlerPotential
