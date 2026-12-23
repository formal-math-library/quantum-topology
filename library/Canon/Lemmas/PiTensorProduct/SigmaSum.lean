import Canon.Lemmas.PiTensorProduct.PairContraction

/-!
# Products of vectors over a disjoint union of fibres

## Main results

* `PiTensorProduct.apply_sigmaProd_sum`: a bilinear function of two products of vectors is the
  value of a linear map on the product over all fibres if this holds for products of vectors of the
  factors.
-/

universe w v

namespace PiTensorProduct

open Module
open scoped TensorProduct

variable {k : Type w} [Field k] {P Q : Type*} {κ : P ⊕ Q → Type*} {V : (Σ p, κ p) → Type v}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

variable (k V) in
/-- A product over all fibres as a product of two products. -/
noncomputable def sigmaSumEquiv : (⨂[k] i, V i) ≃ₗ[k]
    (⨂[k] i : Σ p, κ (.inl p), V ⟨.inl i.1, i.2⟩) ⊗[k]
      (⨂[k] i : Σ p, κ (.inr p), V ⟨.inr i.1, i.2⟩) :=
  (reindex k V (Equiv.sumSigmaDistrib κ)).trans
    (tmulEquivDep k fun x => V ((Equiv.sumSigmaDistrib κ).symm x)).symm

theorem sigmaSumEquiv_tprod (ψ : ∀ i, V i) : sigmaSumEquiv k V (⨂ₜ[k] i, ψ i) =
    (⨂ₜ[k] i : Σ p, κ (.inl p), ψ ⟨.inl i.1, i.2⟩) ⊗ₜ[k]
      (⨂ₜ[k] i : Σ p, κ (.inr p), ψ ⟨.inr i.1, i.2⟩) := by
  refine (congrArg (tmulEquivDep k fun x => V ((Equiv.sumSigmaDistrib κ).symm x)).symm
    (reindex_tprod _ _)).trans ?_
  exact tmulEquivDep_symm_apply k (fun x => V ((Equiv.sumSigmaDistrib κ).symm x)) _

variable [Fintype P] [Fintype Q] [∀ p, Finite (κ p)]

/-- The pairing with a product of functionals, for a product of vectors over both families. -/
theorem dualDistrib_sigmaSumEquiv_symm (φ : ∀ i, Dual k (V i))
    (a : ⨂[k] i : Σ p, κ (.inl p), V ⟨.inl i.1, i.2⟩)
    (b : ⨂[k] i : Σ p, κ (.inr p), V ⟨.inr i.1, i.2⟩) :
    dualDistrib (⨂ₜ[k] i, φ i) ((sigmaSumEquiv k V).symm (a ⊗ₜ b)) =
      dualDistrib (⨂ₜ[k] i : Σ p, κ (.inl p), φ ⟨.inl i.1, i.2⟩) a *
        dualDistrib (⨂ₜ[k] i : Σ p, κ (.inr p), φ ⟨.inr i.1, i.2⟩) b := by
  have := fun p => Fintype.ofFinite (κ p)
  induction a using PiTensorProduct.induction_on with
  | add a a' ha ha' => rw [TensorProduct.add_tmul, map_add, map_add, map_add, add_mul, ha, ha']
  | smul_tprod r ψ =>
    induction b using PiTensorProduct.induction_on with
    | add b b' hb hb' => rw [TensorProduct.tmul_add, map_add, map_add, map_add, mul_add, hb, hb']
    | smul_tprod s χ =>
      let ω : ∀ i, V i := fun i => match i with
        | ⟨.inl p, f⟩ => ψ ⟨p, f⟩
        | ⟨.inr p, f⟩ => χ ⟨p, f⟩
      have hω : (sigmaSumEquiv k V).symm ((⨂ₜ[k] i, ψ i) ⊗ₜ (⨂ₜ[k] i, χ i)) = ⨂ₜ[k] i, ω i :=
        (sigmaSumEquiv k V).symm_apply_eq.2 (sigmaSumEquiv_tprod ω).symm
      rw [TensorProduct.smul_tmul_smul, map_smul, map_smul, map_smul, map_smul, hω,
        dualDistrib_apply, dualDistrib_apply, dualDistrib_apply, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, mul_mul_mul_comm]
      refine congrArg _ (Eq.trans
        (Equiv.prod_comp (Equiv.sumSigmaDistrib κ).symm fun i => φ i (ω i)).symm ?_)
      exact Fintype.prod_sum_type _

variable [∀ i, FiniteDimensional k (V i)]

/-- A bilinear function of two products of vectors over the fibres is the value of a linear map on
the product over all fibres if this holds for products of vectors of the factors. -/
theorem apply_sigmaProd_sum {W : Type*} [AddCommGroup W] [Module k W]
    (x : ∀ p, ⨂[k] f : κ p, V ⟨p, f⟩) (F : (⨂[k] i, V i) →ₗ[k] W)
    (G : (⨂[k] i : Σ p, κ (.inl p), V ⟨.inl i.1, i.2⟩) →ₗ[k]
      (⨂[k] i : Σ p, κ (.inr p), V ⟨.inr i.1, i.2⟩) →ₗ[k] W)
    (h : ∀ ψ : ∀ i, V i, F (⨂ₜ[k] i, ψ i) =
      G (⨂ₜ[k] i : Σ p, κ (.inl p), ψ ⟨.inl i.1, i.2⟩)
        (⨂ₜ[k] i : Σ p, κ (.inr p), ψ ⟨.inr i.1, i.2⟩)) :
    F (sigmaProd x) = G (sigmaProd (V := fun i : Σ p, κ (.inl p) => V ⟨.inl i.1, i.2⟩)
        fun p => x (.inl p))
      (sigmaProd (V := fun i : Σ p, κ (.inr p) => V ⟨.inr i.1, i.2⟩) fun p => x (.inr p)) := by
  have hF : F = TensorProduct.lift G ∘ₗ (sigmaSumEquiv k V).toLinearMap :=
    PiTensorProduct.ext (MultilinearMap.ext fun ψ => (h ψ).trans
      (congrArg (TensorProduct.lift G) (sigmaSumEquiv_tprod ψ)).symm)
  have hx : sigmaProd x = (sigmaSumEquiv k V).symm
      (sigmaProd (V := fun i : Σ p, κ (.inl p) => V ⟨.inl i.1, i.2⟩) (fun p => x (.inl p)) ⊗ₜ
        sigmaProd (V := fun i : Σ p, κ (.inr p) => V ⟨.inr i.1, i.2⟩) fun p => x (.inr p)) := by
    refine ext_of_pairing fun φ => (ofPairing_spec _ _).trans ?_
    rw [dualDistrib_sigmaSumEquiv_symm, sigmaProd, ofPairing_spec, sigmaProd, ofPairing_spec]
    exact Fintype.prod_sum_type _
  rw [hF, hx]
  exact congrArg (TensorProduct.lift G) ((sigmaSumEquiv k V).apply_symm_apply _)

end PiTensorProduct
