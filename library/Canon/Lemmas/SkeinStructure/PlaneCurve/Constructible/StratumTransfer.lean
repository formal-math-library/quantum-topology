/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.AdaptedCoord
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.NestedSum

/-!
# The strata of the punctual Hilbert scheme in coordinates

The stratum of the ideals of colength `l` with `r` generators is a subspace of `C^{[l ≤ l]}`, a
space of pairs of equal points of a Grassmannian of `R/𝔪^l`.  For `N ≥ l` it is homeomorphic to
the same piece in the Grassmannian of `R/𝔪^N`, hence to `generatorPiece B l r` for every basis `B`.

## Main results

* `SkeinStructure.Constructible.eulerCharacteristic_generatorStratum`: the stratum has the Euler
  characteristic of the piece.
-/

open Set Topology AlgebraicTopology Module
open _root_.PlaneCurve

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

attribute [local instance] Module.Grassmannian.classicalTopology

noncomputable section

namespace SkeinStructure.Constructible

variable {f : convergentSeries} {l N D D' : ℕ}

/-- The two ideals of a nested pair of equal colengths have the same image in a truncation. -/
theorem truncate_snd_eq_fst {p : Ideal (LocalRing f) × Ideal (LocalRing f)}
    (hp : p ∈ nestedPairs f l 0) (hN : l ≤ N) : truncate f N p.2 = truncate f N p.1 := by
  have := finite_truncation f N
  have h1 := pow_le_fst hp (by simpa using hN)
  have h2 := pow_le_snd hp (by simpa using hN)
  refine Submodule.eq_of_le_of_finrank_eq ((truncate_le_truncate_iff h1).2 hp.1) ?_
  have e1 := (truncate f N p.1).finrank_quotient_add_finrank
  have e2 := (truncate f N p.2).finrank_quotient_add_finrank
  rw [Module.finrank_eq_of_rank_eq ((rank_quotient_truncate h1).trans hp.2.2.1)] at e1
  rw [Module.finrank_eq_of_rank_eq ((rank_quotient_truncate h2).trans hp.2.2.2)] at e2
  omega

/-- The Euler characteristic of a piece does not depend on the basis of the truncation. -/
theorem eulerCharacteristic_generatorPiece_basis (B : Basis (Fin D) ℂ (Truncation f N))
    (B' : Basis (Fin D') ℂ (Truncation f N)) (r : ℕ) :
    eulerCharacteristic ↥(generatorPiece B l r) = eulerCharacteristic ↥(generatorPiece B' l r) :=
  (eulerCharacteristic_eq_of_homeomorph
    ((isClosedEmbedding_grassmannianCoord B).isEmbedding.homeomorphImage _)).symm.trans
    (eulerCharacteristic_eq_of_homeomorph
      ((isClosedEmbedding_grassmannianCoord B').isEmbedding.homeomorphImage _))

/-- The Euler characteristic of a piece does not depend on the exponent. -/
theorem eulerCharacteristic_generatorPiece_exponent (hN : l ≤ N)
    (b : Basis (Fin D') ℂ (Truncation f l)) (B : Basis (Fin D) ℂ (Truncation f N)) (r : ℕ) :
    eulerCharacteristic ↥(generatorPiece b l r) = eulerCharacteristic ↥(generatorPiece B l r) := by
  have := finite_truncation f N
  obtain ⟨π, hπ, hπx⟩ := exists_truncation_projection f hN
  obtain ⟨E, k, e, B', hB⟩ := exists_adapted_basis π hπ b
  rw [eulerCharacteristic_generatorPiece_basis B B']
  have key : ∀ {I : Ideal (LocalRing f)}, maximalIdeal f ^ l ≤ I →
      ∀ (W : Grassmannian ℂ (Truncation f N) l) (W₀ : Grassmannian ℂ (Truncation f l) l),
      truncate f N I = W.toSubmodule → truncate f l I = W₀.toSubmodule →
      grassmannianCoord B' W = extendCoord e (grassmannianCoord b W₀) := by
    intro I hI W W₀ hW hW₀
    have hp := isProjector_toMatrix_grassmannianCoord b W₀
    refine grassmannianCoord_eq_extendCoord b π B' hB hp.1 hp.2.1 fun v => ?_
    rw [← hp.2.2, ← hW, ← hW₀]
    obtain ⟨x, rfl⟩ := toTruncation_surjective f N v
    rw [hπx, toTruncation_mem_truncate_iff ((Ideal.pow_le_pow_right hN).trans hI),
      toTruncation_mem_truncate_iff hI]
  have himage : generatorPiece B' l r = extendCoord e '' generatorPiece b l r := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨W, ⟨I, hI, hIW, hk⟩, rfl⟩
      have hpow := maximalIdeal_pow_le_of_rank_eq hI.2.2.1
      obtain ⟨W₀, hW₀⟩ := Grassmannian.exists_toSubmodule_eq (truncate f l I)
        ((rank_quotient_truncate hpow).trans hI.2.2.1)
      exact ⟨_, ⟨W₀, ⟨I, hI, hW₀.symm, hk⟩, rfl⟩, (key hpow W W₀ hIW hW₀.symm).symm⟩
    · rintro _ ⟨_, ⟨W₀, ⟨I, hI, hIW, hk⟩, rfl⟩, rfl⟩
      have hpow := maximalIdeal_pow_le_of_rank_eq hI.2.2.1
      obtain ⟨W, hW⟩ := Grassmannian.exists_toSubmodule_eq (truncate f N I)
        ((rank_quotient_truncate ((Ideal.pow_le_pow_right hN).trans hpow)).trans hI.2.2.1)
      exact ⟨W, ⟨I, hI, hW.symm, hk⟩, key hpow W W₀ hW.symm hIW⟩
  rw [himage]
  exact eulerCharacteristic_eq_of_homeomorph
    ((Function.LeftInverse.isEmbedding (restrictCoord_extendCoord e) (continuous_restrictCoord e)
      (continuous_extendCoord e)).homeomorphImage _)

/-- **The strata in coordinates.**  The stratum of the ideals of colength `l` with `r` generators
has the Euler characteristic of its piece in the coordinates of any basis of `R/𝔪^N`, `N ≥ l`. -/
theorem eulerCharacteristic_generatorStratum (hN : l ≤ N)
    (B : Basis (Fin D) ℂ (Truncation f N)) (r : ℕ) :
    eulerCharacteristic (generatorStratum f l r) = eulerCharacteristic ↥(generatorPiece B l r) := by
  have := finite_truncation f l
  let b := Module.finBasis ℂ (Truncation f l)
  rw [← eulerCharacteristic_generatorPiece_exponent hN b B r]
  have himage : (fun W : nestedHilbertSpace f l 0 => grassmannianPairCoord b W.1) ''
      generatorStratum f l r = (fun y => Sum.elim y y) '' generatorPiece b l r := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨W, ⟨p, hp, hW, hk⟩, rfl⟩
      obtain ⟨q, hq, hq1, hq2⟩ := W.2
      have hp' : (p.1, p.1) ∈ nestedPairs f l 0 :=
        ⟨le_rfl, Ideal.mul_le_right, hp.2.2.1, by simpa using hp.2.2.1⟩
      refine ⟨_, ⟨W.1.1, ⟨p.1, hp', hW, hk⟩, rfl⟩, ?_⟩
      have h : W.1.2 = W.1.1 := Grassmannian.ext
        (hq2.symm.trans ((truncate_snd_eq_fst hq le_rfl).trans hq1))
      show _ = Sum.elim _ _
      rw [h]
    · rintro _ ⟨_, ⟨W, ⟨I, hI, hIW, hk⟩, rfl⟩, rfl⟩
      exact ⟨⟨(W, W), (I, I), hI, hIW, hIW⟩, ⟨(I, I), hI, hIW, hk⟩, rfl⟩
  have hemb : IsEmbedding fun W : nestedHilbertSpace f l 0 => grassmannianPairCoord b W.1 :=
    (isClosedEmbedding_grassmannianPairCoord b).isEmbedding.comp IsEmbedding.subtypeVal
  have hdiag : IsEmbedding fun y : Fin (finrank ℂ (Truncation f l)) ×
      Fin (finrank ℂ (Truncation f l)) × Bool → ℝ => Sum.elim y y :=
    Function.LeftInverse.isEmbedding (f := fun z => z ∘ Sum.inl) (fun _ => rfl)
      (by fun_prop) (continuous_pi fun t => by rcases t with t | t <;> exact continuous_apply t)
  rw [eulerCharacteristic_eq_of_homeomorph (hemb.homeomorphImage (generatorStratum f l r)), himage]
  exact (eulerCharacteristic_eq_of_homeomorph (hdiag.homeomorphImage _)).symm

end SkeinStructure.Constructible

end
