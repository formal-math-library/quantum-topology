/-
The embedding of the symmetric functions over the field of rational functions in `s` and `v`.
-/
import Canon.Lemmas.SkeinStructure.AnnulusBridge.Bridge
import Canon.Lemmas.SkeinStructure.AnnulusClosure.Hecke
import Canon.Lemmas.SkeinStructure.Independence.FractionField
import Canon.Lemmas.SkeinStructure.Independence.SchurEmbedding

/-!
# The symmetric functions in `C⁺` over `ℚ(s, v)`

The solid torus lies over the planar annulus with closed braids over closed braids, so over the
field of rational functions in `s` and `v` the symmetric functions embed in the skein of the
solid torus with image `C⁺`, every Schur function going to its closed idempotent.

## Main results

* `SkeinStructure.exists_schurEmbedding_parameters`: the embedding.
-/

noncomputable section

namespace SkeinStructure

open Homfly Homfly.FramedAnnulus MvPolynomial

/-- Over `ℚ(s, v)` the symmetric functions embed in the skein of the solid torus with image `C⁺`,
each Schur function going to the closed idempotent of its diagram. -/
theorem exists_schurEmbedding_parameters {K : Type} [Field K]
    [Algebra (MvPolynomial (Fin 2) ℚ) K] [IsFractionRing (MvPolynomial (Fin 2) ℚ) K]
    (s v : Kˣ) (hs : (s : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (X 0))
    (hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (X 1)) :
    ∃ ι : MvPolynomial ℕ K →ₐ[K] AnnulusAlgebra v s, Function.Injective ι ∧
      ι.range = positiveSubalgebra v s ∧
      ∀ μ, IsIdempotentClosure v s μ (ι (SymmetricFunction.schur K μ)) := by
  have := charZero_of_algebra_mvPolynomial K
  obtain ⟨hst, k, hsk, hvk⟩ := exists_subfield_transcendental_parameters hs hv
  have hz : (s : K) - ↑s⁻¹ ≠ 0 := fun h0 => zpow_parameter_ne_one hs (n := 2) two_ne_zero (by
    rw [zpow_ofNat, pow_two]
    nth_rewrite 2 [Units.ext (sub_eq_zero.1 h0)]
    exact mul_inv_cancel s)
  obtain ⟨τ, hτ, htr, hblock⟩ := AnnulusClosure.exists_closureMap (v := v) (s := s)
  obtain ⟨L, hL⟩ := BandBridge.exists_annulusMap (v := v) hz
  exact exists_schurEmbedding τ hτ htr hblock L hL hst hsk hvk

end SkeinStructure
