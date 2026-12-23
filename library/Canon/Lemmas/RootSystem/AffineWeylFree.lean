import Canon.Lemmas.RootSystem.AffineWeylNormalForm
import Canon.Lemmas.RootSystem.AlcoveFree

/-!
# The affine Weyl group acts freely on the weights of the Weyl alcove

Let `C` be the Cartan datum of a simple Lie algebra and `ℓ` a natural number.  An element of the
affine Weyl group `C.affineWeylGroup ℓ` that carries a weight of the Weyl alcove `C.alcove ℓ` to
a weight of the alcove, by the dot action, is the identity
(`IsSimple.eq_one_of_dotAction_mem_alcove`).  So an element of the affine Weyl group is
determined by the image of one weight of the alcove (`IsSimple.eq_of_dotAction_eq`): the alcove
meets every orbit of the dot action at most once, and the weights of the alcove have trivial
stabilizers.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- An element of the affine Weyl group `W_ℓ` that carries a weight of the Weyl alcove at `ℓ`
into the alcove, by the dot action, is the identity. -/
theorem IsSimple.eq_one_of_dotAction_mem_alcove (hC : C.IsSimple) {ℓ : ℕ} {z : I → ℤ}
    (hz : z ∈ C.alcove ℓ) {w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)} (hw : w ∈ C.affineWeylGroup ℓ)
    (h : C.dotAction w z ∈ C.alcove ℓ) : w = 1 := by
  obtain ⟨v, hv, c, hwx⟩ := C.exists_forall_apply_eq_of_mem_affineWeylGroup ℓ hw
  have hy : C.dotAction w z + C.rho = v (z + C.rho) + C.toWeight ((ℓ : ℤ) • c) := by
    rw [dotAction, sub_add_cancel, hwx, toWeight_smul]
  obtain ⟨rfl, h0⟩ := hC.eq_one_and_toWeight_eq_zero_of_mem_alcove hv (c := (ℓ : ℤ) • c)
    (fun i => ⟨c i * C.d i, by rw [Pi.smul_apply, smul_eq_mul, mul_assoc]⟩) hy hz h
  ext x : 1
  rw [hwx, ← toWeight_smul, h0, add_zero]
  rfl

/-- An element of the affine Weyl group `W_ℓ` is determined by the image of a weight of the
Weyl alcove at `ℓ` under the dot action. -/
theorem IsSimple.eq_of_dotAction_eq (hC : C.IsSimple) {ℓ : ℕ} {z : I → ℤ}
    (hz : z ∈ C.alcove ℓ) {w w' : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)} (hw : w ∈ C.affineWeylGroup ℓ)
    (hw' : w' ∈ C.affineWeylGroup ℓ) (h : C.dotAction w z = C.dotAction w' z) : w = w' := by
  have h1 : w'⁻¹ * w = 1 := by
    refine hC.eq_one_of_dotAction_mem_alcove C hz (mul_mem (inv_mem hw') hw) ?_
    have h2 : C.dotAction (w'⁻¹ * w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)) z = z := by
      have h3 : w (z + C.rho) = w' (z + C.rho) := by
        have := congrArg (· + C.rho) h
        simpa [CartanDatum.dotAction] using this
      show w'⁻¹ (w (z + C.rho)) - C.rho = z
      rw [h3]
      have h4 : w'⁻¹ (w' (z + C.rho)) = z + C.rho := w'.symm_apply_apply _
      rw [h4, add_sub_cancel_right]
    rw [h2]
    exact hz
  exact (inv_mul_eq_one.mp h1).symm

end CartanDatum

end QuantumGroup
