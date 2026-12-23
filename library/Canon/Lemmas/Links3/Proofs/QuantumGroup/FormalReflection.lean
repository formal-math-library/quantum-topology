/-
The symmetries of the classical limit over the simple reflections.
-/
import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalQuantumGroup
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.ClassicalEnveloping
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.ClassicalSymmetry
import Canon.Published3.QuantumGroup.ReflectionAutomorphism

/-!
# Lifts of the simple reflections to the classical limit

The proofs about the formal quantum group let the automorphism
`exp (ad e_i) exp (-ad f_i) exp (ad e_i)` act on the classical limit, an algebra with generators and
relations. The isomorphism with the enveloping algebra carries it to the official automorphism.

## Main results

* `Published3.Links.FormalReflection.envelopingEquiv_symmetry`
-/

noncomputable section

namespace Published3.Links.FormalReflection

open Canon.FormalQuantumGroup QuantumGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]

section Exp

variable {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B] (φ : A ≃ₐ[k] B) {x : A} {y : B}
  (hxy : φ x = y) (hy : ∀ b, ∃ n, (LieAlgebra.ad k B y ^ n) b = 0) (a : A)

include hxy in
omit [CharZero k] [Algebra ℚ k] in
private theorem map_ad_pow (n : ℕ) :
    φ ((Canon.ExpAdjoint.adjoint k x ^ n) a) = (LieAlgebra.ad k B y ^ n) (φ a) := by
  rw [Classical.ad_pow_eq_adjoint, ← hxy]
  exact Canon.ExpAdjoint.map_adjoint_pow φ.toAlgHom x a n

omit [CharZero k] in
private theorem invFact_eq (n : ℕ) : Canon.ExpAdjoint.invFact k n = (n.factorial : k)⁻¹ := by
  simp [Canon.ExpAdjoint.invFact]

include hxy in
/-- An isomorphism carries the exponential of an inner derivation to the official one. -/
private theorem map_expAd : φ (Canon.ExpAdjoint.expAd k x a) = expAd k y hy (φ a) := by
  obtain ⟨N, hN⟩ := hy (φ a)
  have h : (Canon.ExpAdjoint.adjoint k x ^ N) a = 0 := φ.injective <| by
    rw [map_ad_pow φ hxy, hN, map_zero]
  rw [Canon.ExpAdjoint.expAd_eq_sum h, expAd_apply k hy hN, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, map_ad_pow φ hxy, invFact_eq]

include hxy in
/-- An isomorphism carries the exponential for the negative of the element to the inverse. -/
private theorem map_expAd_neg :
    φ (Canon.ExpAdjoint.expAd k (-x) a) = (expAd k y hy).symm (φ a) := by
  obtain ⟨N, hN⟩ := hy (φ a)
  have h : (Canon.ExpAdjoint.adjoint k x ^ N) a = 0 := φ.injective <| by
    rw [map_ad_pow φ hxy, hN, map_zero]
  rw [Canon.ExpAdjoint.expAd_eq_sum (N := N) (by rw [Canon.ExpAdjoint.ad_neg_pow, h, smul_zero]),
    expAd_symm_apply k hy hN, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, Canon.ExpAdjoint.ad_neg_pow, map_smul, map_ad_pow φ hxy, invFact_eq, smul_smul,
    mul_comm]

end Exp

variable {I : Type*} [DecidableEq I] (C : CartanDatum I)

/-- **The symmetry over a simple reflection is the official automorphism** of the enveloping
algebra. -/
theorem envelopingEquiv_symmetry (i : I) (x : Classical C.toOther.a k) :
    Classical.envelopingEquiv C.toOther k (Classical.symmetry C.toOther k i x) =
      reflectionAutomorphism k C i (Classical.envelopingEquiv C.toOther k x) := by
  have hE := Classical.envelopingEquiv_E C.toOther k i
  have hF := Classical.envelopingEquiv_F C.toOther k i
  rw [Classical.symmetry_apply]
  refine (map_expAd _ hE (ChevalleySerre.exists_ad_serreE_pow_eq_zero k C i) _).trans ?_
  refine congrArg (expAdE k C i) ?_
  refine (map_expAd_neg _ hF (ChevalleySerre.exists_ad_serreF_pow_eq_zero k C i) _).trans ?_
  exact congrArg (expAdF k C i).symm
    (map_expAd _ hE (ChevalleySerre.exists_ad_serreE_pow_eq_zero k C i) _)

end Published3.Links.FormalReflection

end
