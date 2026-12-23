import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Adjoint
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Regular.TorusCentralizer
import Canon.Lemmas.SatakeTheory.Parabolic.Connected
import Canon.Lemmas.StatementNotions.AzumayaFibre.FibreRep
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Infinitesimal stabilisers of good representations

The stabiliser of a good representation of a surface group is the centre of the group.  In
characteristic zero this holds for the Lie algebras as well: a tangent vector that the
representation fixes generates a subgroup, which fixes the representation, so that its points are
central.

## Main results

* `StatementNotions.AzumayaFibre.hasCentralStabilizer_of_isGood`: only the centre of the Lie algebra
  fixes a good representation.
-/

open Coalgebra TensorProduct WithConv HopfAlgebra ChainFactorization ClassicalCharacterVariety

noncomputable section

namespace StatementNotions.AzumayaFibre

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FiniteType ℂ H]

/-- Central points act trivially on the Lie algebra. -/
theorem adjoint_eq_self {g : AffineGroup.Points ℂ H ℂ} (hg : g ∈ Subgroup.center _)
    (η : PointDerivation ℂ H) : PointDerivation.adjoint g.hom η = η := by
  have : IsReduced H := isReduced_of_charZero (k := ℂ)
  refine PointDerivation.ext fun f => congrArg (PointDerivation.toForm ℂ H η) (sub_eq_zero.1 ?_)
  refine OpenOrbit.eq_zero_of_forall_point (k := ℂ) _ fun h => ?_
  rw [map_sub, sub_eq_zero]
  refine (apply_conj (toConv g.hom) (toConv h) f).symm.trans ?_
  have e : g * AffineGroup.Points.of h * g⁻¹ = AffineGroup.Points.of h := by
    rw [← Subgroup.mem_center_iff.1 hg, mul_inv_cancel_right]
  exact congrArg (fun p => AffineGroup.Points.hom p f) e

/-- **The infinitesimal stabiliser of a good representation** is central. -/
theorem hasCentralStabilizer_of_isGood {g : ℕ} {ρ : Representation H g} (hρ : ρ.IsGood) :
    HasCentralStabilizer fun i => (ρ.1 i).hom := by
  intro ξ hξ η
  let J := generatedIdeal (Submodule.span ℂ {ξ})
  have : J.IsHopfIdeal ℂ := isHopfIdeal_generatedIdeal _
  have h1 (p : H →ₐ[ℂ] ℂ) (hp : ∀ a ∈ J, p a = 0) : PointDerivation.adjoint p η = η := by
    have h2 (i) : ρ.1 i * AffineGroup.Points.of p * (ρ.1 i)⁻¹ = AffineGroup.Points.of p := by
      refine AffineGroup.Points.ext fun f => ?_
      have h3 : pointConjugation (ρ.1 i).hom f - f ∈ J :=
        FurtherTheory.pointConjugation_sub_mem_generatedIdeal (s := Submodule.span ℂ {ξ})
          (fun ζ hζ => by
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hζ
            rw [map_smul, hξ i]) f
      have h4 := hp _ h3
      rw [map_sub, sub_eq_zero] at h4
      exact (apply_conj (toConv (ρ.1 i).hom) (toConv p) f).trans h4
    have h4 : Representation.conj (AffineGroup.Points.of p) ρ = ρ := by
      refine Subtype.ext (funext fun i => ?_)
      have h5 := mul_inv_eq_iff_eq_mul.1 (h2 i)
      exact mul_inv_eq_iff_eq_mul.2 h5.symm
    exact adjoint_eq_self ((hρ.2 _).1 h4) η
  refine PointDerivation.ext fun f => ?_
  have h2 : TensorProduct.lid ℂ H ((PointDerivation.toForm ℂ H η).rTensor H
      (conjugationCoaction ℂ H f)) - algebraMap ℂ H (PointDerivation.toForm ℂ H η f) ∈ J := by
    refine SatakeTheory.Parabolic.mem_of_forall_point (k := ℂ) J fun p hp => ?_
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_eq_zero]
    refine (toForm_convAction_adjointComodule (toConv p.toLinearMap) η f).symm.trans ?_
    rw [convAction_adjointComodule_point, h1 p hp]
  have h3 := toForm_eq_zero_of_mem_generatedIdeal _ h2 (Submodule.mem_span_singleton_self ξ)
  rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, PointDerivation.toForm_one, smul_zero,
    sub_zero] at h3
  refine (congrArg (fun ζ => PointDerivation.toForm ℂ H ζ f)
    (lieAction_adjointComodule ξ η)).symm.trans ?_
  rw [RightComodule.lieAction_apply, toForm_convAction_adjointComodule, map_zero]
  exact h3

end StatementNotions.AzumayaFibre

end
