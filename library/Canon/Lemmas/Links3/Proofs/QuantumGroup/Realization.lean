/-
The realizations of the Cartan matrices of `𝔰𝔩₂` and of its affine Lie algebra.
-/
import Canon.QuantumGroup.InvariantForm.Witnesses

/-!
# The realizations of two Cartan matrices

The realization `QuantumGroup.Realization.sl2` of the Cartan matrix `(2)` lives on `ℂ`, and the
realization `QuantumGroup.Realization.affineA1` of the affine matrix `A₁⁽¹⁾` on `ℂ³`. Up to linear
isomorphism they are the only realizations of these matrices.

## Main results

* `Published3.Links.Realization.existsUnique_sl2_equiv`
* `Published3.Links.Realization.exists_affineA1_equiv`
-/

namespace Published3.Links.Realization

open QuantumGroup

variable {h : Type*} [AddCommGroup h] [Module ℂ h]

/-- Every realization of the Cartan matrix `(2)` is the one on `ℂ` with the simple coroot `1` and
the simple root `x ↦ 2 x`, by exactly one linear isomorphism. -/
theorem existsUnique_sl2_equiv (R : Realization (CartanDatum.typeA 1) h) :
    ∃! e : ℂ ≃ₗ[ℂ] h, (∀ i, e (Realization.sl2.coroot i) = R.coroot i) ∧
      ∀ i x, R.root i (e x) = Realization.sl2.root i x := by
  obtain ⟨e, he⟩ := Realization.exists_linearEquiv Realization.sl2 R
  refine ⟨e, he, fun e' he' => LinearEquiv.toLinearMap_injective (LinearMap.ext_ring ?_)⟩
  exact (he'.1 0).trans (he.1 0).symm

/-- Every realization of the affine Cartan matrix `A₁⁽¹⁾` is linearly isomorphic to the one on `ℂ³`
whose simple coroots are the first two basis vectors. -/
theorem exists_affineA1_equiv (R : Realization CartanDatum.affineA1 h) :
    ∃ e : (Fin 3 → ℂ) ≃ₗ[ℂ] h, (∀ i, e (Realization.affineA1.coroot i) = R.coroot i) ∧
      ∀ i x, R.root i (e x) = Realization.affineA1.root i x :=
  Realization.exists_linearEquiv Realization.affineA1 R

end Published3.Links.Realization
