import Canon.Lemmas.Links3.Proofs.QuantumGroup.PositiveHalf
import Canon.Other.Proofs.Lemmas.QuantumGroup.HalfAlgebra.Pairing
import Canon.Published3.QuantumGroup.PositiveHalfForm

/-!
# The bilinear form on the positive half of a quantum group

The proofs use the form `Canon.RootDatum.TriangularModel.Pos.pairing` on the algebra presented by
the quantum Serre relations, for which left multiplication by a generator is adjoint to a skew
derivation. Under the isomorphism with the official positive half it is the official form, for every
Cartan datum, field and parameter.

## Main results

* `der_positiveHalfEquiv`: the skew derivations agree.
* `form_positiveHalfEquiv`: the forms agree.
-/

noncomputable section

namespace Published3.Links.PositiveHalfForm

open Canon.RootDatum.TriangularModel Finsupp Published3.QuantumGroup

variable {I : Type*} (D : Canon.CartanDatum I) {k : Type*} [Field k] (q : kˣ)

/-- **The skew derivations.** The left skew derivation of the proofs, with `θ_l ↦ δ_il`, is the
official skew derivation `_i r`. -/
theorem der_positiveHalfEquiv (i : I) (x : Pos D q) :
    PositiveHalf.der k q (RootDatum.cartanDatum D) i (positiveHalfEquiv D q x) =
      positiveHalfEquiv D q (Pos.leftDeriv D q i x) := by
  classical
  obtain ⟨y, rfl⟩ := (positiveHalfEquiv D q).symm.surjective x
  rw [AlgEquiv.apply_symm_apply]
  induction y using PositiveHalf.induction_left with
  | one =>
    rw [map_one (positiveHalfEquiv D q).symm, Pos.leftDeriv_one, map_zero]
    change PositiveHalf.derHom k q _ i 1 0 1 = 0
    simp
  | smul c y hy => simp only [map_smul, hy]
  | add y z hy hz => simp only [map_add, hy, hz]
  | theta_mul j y hy =>
    have h : (positiveHalfEquiv D q).symm (PositiveHalf.theta k q (RootDatum.cartanDatum D) j) =
        theta D q j := by rw [← positiveHalfEquiv_theta, AlgEquiv.symm_apply_apply]
    rw [PositiveHalf.der_theta_mul, hy, map_mul, h, Pos.leftDeriv_mul, Pos.leftDeriv_theta,
      Pos.twist_theta, map_add, smul_mul_assoc, map_smul, map_mul, map_mul,
      positiveHalfEquiv_theta]
    congr 1
    · split_ifs <;> simp
    · rw [Canon.CartanDatum.form_single, one_mul, one_mul]
      rfl

/-- **The bilinear form** of the proofs on the algebra presented by the quantum Serre relations is
the official form on the positive half. -/
theorem form_positiveHalfEquiv (x y : Pos D q) :
    PositiveHalf.form k q (RootDatum.cartanDatum D) (positiveHalfEquiv D q x)
      (positiveHalfEquiv D q y) = Pos.pairing D q x y := by
  set e := positiveHalfEquiv D q
  let B : LinearMap.BilinForm k (PositiveHalf k q (RootDatum.cartanDatum D)) :=
    (Pos.pairing D q).compl₁₂ e.symm.toLinearMap e.symm.toLinearMap
  have hB : ∀ a b, B a b = Pos.pairing D q (e.symm a) (e.symm b) := fun a b => rfl
  have h : PositiveHalf.form k q (RootDatum.cartanDatum D) = B := by
    refine PositiveHalf.existsUnique_form.unique
      PositiveHalf.existsUnique_form.exists.choose_spec ⟨fun a b => ?_, ?_, ?_⟩
    · rw [hB, hB, Pos.pairing_comm]
    · rw [hB, map_one, Pos.pairing_one_left, map_one]
    · intro i a b
      have h1 : e.symm (PositiveHalf.theta k q (RootDatum.cartanDatum D) i) = theta D q i := by
        rw [← positiveHalfEquiv_theta, AlgEquiv.symm_apply_apply]
      obtain ⟨b, rfl⟩ := e.surjective b
      rw [hB, hB, map_mul, h1, Pos.pairing_theta_mul, der_positiveHalfEquiv,
        AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]
  rw [h, hB, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]

end Published3.Links.PositiveHalfForm
