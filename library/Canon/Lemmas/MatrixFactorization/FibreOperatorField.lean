/-
Operators that descend along a projection are given by fields on the target.
-/
import Canon.MatrixFactorization.Equivariant.FibreOperator

/-!
# The field of an operator that descends along a projection

Forms on the target with values in the invariant forms on the fibre are invariant forms on the
source. On them an operator that descends along a projection is the action of exactly one field on
the target, and this field has the degree of the operator.

## Main results

* `MatrixFactorization.BorelSpace.Projection.IsFibreOperator.existsUnique_field`: the field.
-/

namespace MatrixFactorization.BorelSpace.Projection

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
  {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n ℓ} {P : Projection S' S}
  {W W' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {ρ : Representation ℂ (EquivGroup G n (ℓ + 1)) W}
  {ρ' : Representation ℂ (EquivGroup G n (ℓ + 1)) W'} {σ : W →ₗ[ℂ] W} {σ' : W' →ₗ[ℂ] W'} {p : ℤ}
  {Q : (Finset (Root n (ℓ + 1)) → S'.Point → W) → Finset (Root n (ℓ + 1)) → S'.Point → W'}

/-- **An operator that descends along a projection is a field on the target**: there is exactly one
field between the representations on invariant forms on the fibre whose action is the operator, and
it is homogeneous of the same degree. -/
theorem IsFibreOperator.existsUnique_field (hQ : P.IsFibreOperator ρ ρ' σ σ' p Q)
    (hσ : ∀ w, σ (σ w) = w) (hσρ : ∀ h w, σ (ρ h w) = ρ h (σ w))
    (hσρ' : ∀ h w, σ' (ρ' h w) = ρ' h (σ' w)) :
    ∃! g : S.Field (P.fibreModule ρ) (P.fibreModule ρ'),
      S.IsHomogeneous (P.fibreRep ρ) (P.fibreSign ρ σ hσρ) (P.fibreRep ρ') (P.fibreSign ρ' σ' hσρ')
          p g ∧ ∀ m ∈ S.cochains (P.fibreModule ρ),
        P.flattenFibre ρ' (S.act (P.fibreSign ρ σ hσρ) (P.fibreSign ρ' σ' hσρ') g m) =
          Q (P.flattenFibre ρ m) := by
  refine ⟨pushField hQ, ⟨isHomogeneous_pushField hσρ hσρ' hQ, fun m hm =>
    flatten_act_pushField hσρ hσρ' hσ hQ hm⟩, fun g ⟨_, hg⟩ => ?_⟩
  funext T x
  ext1 w
  have h := (hg _ (const_mem_cochains w)).trans
    (flatten_act_pushField hσρ hσρ' hσ hQ (const_mem_cochains w)).symm
  rw [← act_single_const (σ := P.fibreSign ρ σ hσρ) (σ' := P.fibreSign ρ' σ' hσρ'),
    P.flattenFibre_injective ρ' h, act_single_const]

end MatrixFactorization.BorelSpace.Projection
