/-
Quantum Frobenius of a quiver intertwines the two chosen actions.
-/
import Canon.QuantumGroup.QuantumQuiver.FrobeniusEmbedding
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.LoopEquivariant
import Canon.Lemmas.ChainFactorization.Quiver.FramedEmbedding

/-!
# Equivariance of the quantum Frobenius embedding

* `ShortProofs.QuiverReduction.act_eq_of_isStandardAction`: a standard action is determined.
* `ShortProofs.QuiverReduction.isFrobeniusEquivariant_frobeniusEmbedding`: the embedding
  intertwines the chosen actions, given the laws of quantum Frobenius for the vertices.
-/

noncomputable section

open QuantumGroup SourceTargetQuiver QuiverFrobenius ReductiveDatum

namespace ShortProofs.QuiverReduction

variable {q : ℂˣ} {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [LinearOrder Q.I₁]
  {d : Q.I₀ → ℕ}

/-- Two standard actions on `D_q(Mat(Q, d))°` agree. -/
theorem act_eq_of_isStandardAction
    {ρ ρ' : QuantumGlModuleAlgebra q d (DetLocalizedQuantumQuiverAlgebra q Q d)}
    (hρ : IsStandardAction (DetLocalizedQuantumQuiverAlgebra.gen q Q d) ρ)
    (hρ' : IsStandardAction (DetLocalizedQuantumQuiverAlgebra.gen q Q d) ρ') (w : Q.I₀)
    (h : VertexUq d q w) (a : DetLocalizedQuantumQuiverAlgebra q Q d) :
    (ρ.atVertex w).act h a = (ρ'.atVertex w).act h a := by
  have e : actionHom (ρ.atVertex w) = actionHom (ρ'.atVertex w) :=
    DetLocalizedQuantumQuiverAlgebra.algHom_ext fun x i j =>
      WithConv.ext <| LinearMap.ext fun u => by
        simp only [actionHom_apply, act_gen_eq w hρ, act_gen_eq w hρ']
  rw [← actionHom_apply, e, actionHom_apply]

/-- **Equivariance of the embedding for the chosen actions.** -/
theorem isFrobeniusEquivariant_frobeniusEmbedding [Fintype Q.I₀] [Fintype Q.I₁] {ℓ : ℕ}
    (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
    (hgl : ∀ w, (gl (d w)).IsQuantumFrobenius q ((gl (d w)).quantumFrobenius q)) :
    IsRestrictedEquivariant (FramedCoordinateRing.action Q d)
      (DetLocalizedQuantumQuiverAlgebra.action Q d q) (frobeniusEmbedding Q d hℓ hℓ1 hq) := by
  obtain ⟨ρ, hρ⟩ := exists_standardAction_localized (q := q) (Q := Q) (d := d)
  have hc := frobMatrix_mem_center hℓ hℓ1 hq
    (isLoopCentral_reflectionCoeff (Q := Q) (d := d) hq hℓ hℓ1)
  have hu := isUnit_powerMatrices_factors (Q := Q) (d := d) hℓ hℓ1 hq
  let L := DetLocalizedQuantumQuiverAlgebra.localizationEquiv q Q d
  let F := framedLift (powerMatrices Q d q ℓ) hc (fun e => (hu e).1) (fun e => (hu e).2)
  have hF : frobeniusEmbedding Q d hℓ hℓ1 hq = L.toAlgHom.comp F := by
    refine Localization.algHom_ext (A := MvPolynomial (Q.Entry d) ℂ)
      (Submonoid.powers (framedDeterminant ℂ Q d)) ?_
    ext g
    exact (frobeniusEmbedding_gen hℓ hℓ1 hq g.1 g.2.1 g.2.2).trans (congrArg L
      ((framedLift_toFramed _ hc (fun e => (hu e).1) (fun e => (hu e).2)
        (QuiverCoordinateRing.gen ℂ Q d g.1 g.2.1 g.2.2)).trans
        (centralLift_gen _ hc g.1 g.2.1 g.2.2)).symm)
  have h : IsRestrictedEquivariant (FramedCoordinateRing.action Q d) (ρ.congr L)
      (L.toAlgHom.comp F) := by
    refine IsRestrictedEquivariant.congr ?_ _
    refine isRestrictedEquivariant_framed framedAction_toFramed _ _ ?_
    rw [framedLift_comp_toFramed]
    exact isRestrictedEquivariant_frobMatrix hℓ hℓ1 hq hρ hgl isNaturalAction_naturalAction _
      (centralLift_gen _ _)
  intro v u z
  rw [hF, act_eq_of_isStandardAction
    (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q)
    (hρ.congr L (DetLocalizedQuantumQuiverAlgebra.localizationEquiv_gen q Q d))]
  exact h v u z

end ShortProofs.QuiverReduction
