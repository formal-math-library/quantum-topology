/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LowDimensionalTopology.FHT.TorusValue
import Canon.Lemmas.KTheory.FHT.AlcoveConclusion
import Canon.Lemmas.KTheory.FHT.Dimension
import Canon.Lemmas.KTheory.FHT.ThetaData
import Canon.Lemmas.KTheory.FHT.WeylSigns

/-!
# The twisted group of a level as the Verlinde ring

For a twisting of a shifted level with an isomorphism over the multiplication, and spinors in the
degree of the dimension, the data over the alcove exist and the push-forwards from the identity
have their values on the maximal torus.  So Pontryagin products are unique and the twisted group is
the Verlinde ring.

## Main results

* `LowDimensionalTopology.FHT.exists_ringEquiv_of_hasLevel`: the conclusion for any simple factors.
-/

noncomputable section

open Module Set LieAlgebra LieAlgebra.IsKilling QuantumGroup Verlinde.AlcoveComplex LieStrata
  KTheory KTheory.CompactOperatorBundle KTheory.ConjugationTwisting
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxHeartbeats 80000

namespace LowDimensionalTopology.FHT

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {L : Type} [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ}
  {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L]
  {b : (rootSystem H).Base} {r : ℕ} {N : Fin r → ℕ} {C : ∀ j, CartanDatum (Fin (N j))}
  {e : (Σ j, Fin (N j)) ≃ ↥b.support} {k : Fin r → ℕ} {K : Type} [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K] {P : Type} [TopologicalSpace P]
  [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) K P}

set_option maxHeartbeats 1000000 in
-- the parts over the alcove and of the group are compared by unfolding
/-- **The twisted group of a shifted level is the Verlinde ring.** -/
theorem exists_ringEquiv_of_hasLevel (h : IsAdaptedDecomposition G φ H b C e)
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    (hτ : HasLevel φ H C e τ (fun j => (k j : ℤ) + (C j).dualCoxeterNumber))
    (μ : MultiplicationIso τ) (S : SpinOrientation G (finrank ℂ L)) :
    (∀ u v : τ.TwistedKDegree (finrank ℂ L), ∃! w, IsTubeProduct τ μ S u v w) ∧
        ∃ Φ : Verlinde.productRing C k ≃+ τ.TwistedKDegree (finrank ℂ L),
          (∀ u v, IsTubeProduct τ μ S (Φ u) (Φ v) (Φ (u * v))) ∧
          ∀ (x : ∀ j, {x // x ∈ Verlinde.levelWeights (C j) (k j)}) (m : ℕ)
            (V : G →* Matrix (Fin m) (Fin m) ℂ)
            (V' : G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype →* Matrix (Fin m) (Fin m) ℂ)
            (lam : Dual ℂ H),
            (∀ j i, lam ((rootSystem H).coroot (e ⟨j, i⟩ : H.root)) = ((x j).1 i : ℂ)) →
            (∀ (g : G) (h : G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype),
              (h : Matrix n n ℂ) = ((g : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) → V' h = V g) →
            IsHighestWeightRepresentation H b φ V' lam →
            ∀ y, IsPushforwardOfSplitClass τ S V y ↔ y = Φ (Verlinde.levelClass C k x) := by
  have : CompactSpace (Conjugation G) := inferInstanceAs (CompactSpace G)
  have : LocallyCompactSpace (Conjugation G) := inferInstanceAs (LocallyCompactSpace G)
  obtain ⟨C', m, hm, hC, h'⟩ := h.exists_isMultiple
  refine conclusion_of_isMultiple hm ?_
  have hdual : ∀ j, (C j).dualCoxeterNumber = (C' j).dualCoxeterNumber := fun j =>
    ((hm j).dualCoxeterNumber_eq).symm
  have hτ' : HasLevel φ H C' e τ (fun j => (k j : ℤ) + (C' j).dualCoxeterNumber) := by
    rw [hasLevel_iff_of_isMultiple hm]
    simpa only [← hdual] using hτ
  obtain ⟨B, θ, hF, hpt⟩ := h'.exists_isFactorFrame hG
  have hlev : HasLevel φ H C' e τ (shiftedLevelInt C' k) := by
    have he : (fun j => (k j : ℤ) + (C' j).dualCoxeterNumber) = shiftedLevelInt C' k :=
      funext fun j => by simp [shiftedLevelInt, shiftedLevel]
    rwa [← he]
  have hpos : ∀ j, 0 < shiftedLevelInt C' k j := fun j => by
    simp only [shiftedLevelInt, shiftedLevel, CartanDatum.dualCoxeterNumber]
    omega
  obtain ⟨ℓ, hℓ, hk⟩ := hF.exists_monodromies hpt hlev
  obtain ⟨Λ, hΛ, hΛ₀⟩ := hF.toIsCompactFrame.exists_cartanField τ
  obtain ⟨m₀, hm₀, hm₀pos⟩ := exists_finrank_eq_card_support_add H b
  have hcard : ∑ j, Fintype.card (Fin (N j)) = b.support.card := by
    rw [← Fintype.card_sigma, Fintype.card_congr e, Fintype.card_coe]
  have hd : ∑ j, Fintype.card (Fin (N j)) ≤ finrank ℂ L := by omega
  have hde : Even (finrank ℂ L + ∑ j, Fintype.card (Fin (N j))) :=
    ⟨b.support.card + m₀, by omega⟩
  have hlt : 0 < ∑ j, Fintype.card (Fin (N j)) →
      ∑ j, Fintype.card (Fin (N j)) < finrank ℂ L := fun hp => by
    have := hm₀pos (Finset.card_pos.1 (hcard ▸ hp))
    omega
  obtain ⟨P', _, _, τ', Fm, hb, sg, ec, p, Θ, hnf, hcoord, hΘ⟩ :=
    hF.exists_thetaData hΛ hΛ₀ hℓ hk hC hpos hd hde hlt
  have ha : ∀ y, toMatrix G (hF.toIsCompactFrame.torusElement y) = NormedSpace.exp (∑ x, y x •
      ((2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot (e x : H.root) : H))) :=
    fun y => (hF.toIsCompactFrame.toMatrix_torusElement y).trans (hpt y)
  have hne : ∀ j, shiftedLevelInt C' k j ≠ 0 := fun j => (hpos j).ne'
  obtain ⟨hsame, hother⟩ := hlev.monodromy_eq ha hℓ
  have hind := linearIndependent_levelTranslations hC hne hsame hother
  obtain ⟨r₀, p₀, π, s, hr, hπc, hinj, hs⟩ :=
    MultiplicationIso.exists_isFrameSection hG h' hne hlev μ
  have := locallyPathConnectedSpace_group (G := G)
  have := simplyConnectedSpace_group hG.simplyConnectedSpace
  obtain ⟨δ, hδ, hvalue⟩ := exists_restrictClass_pushforwardFromOne hF hb hΛ hΛ₀ hℓ hk hind hC hnf
    hd hde hs hr hπc hinj (fun _ hχ => monoidHom_circle_eq_one hχ) S
  exact exists_ringEquiv_of_alcoveData hF hb hΛ hΛ₀ hC h' hG hpt hτ' hd hde hnf hcoord Θ hΘ
    (hF.actsWithSigns_alcoveClass hb hΛ hΛ₀ hnf hde) hδ hvalue

end LowDimensionalTopology.FHT

end
