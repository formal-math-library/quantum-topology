import Canon.Lemmas.Soergel.PolynomialAction

/-!
# Homogeneous polynomials in operators of degree two

A homogeneous polynomial in commuting operators that raise the degree by two, such as the
multiplications by the variables from one side of a graded bimodule, raises the degree by its own
degree.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- A homogeneous polynomial in commuting operators that raise the degree by two raises the degree
by its own degree. -/
theorem polyAct_mem {V : Type} [AddCommGroup V] [Module k V] (x : Fin n → V →ₗ[k] V)
    (hx : ∀ i j, x i ∘ₗ x j = x j ∘ₗ x i) (P : ℤ → Submodule k V)
    (hP : ∀ i a v, v ∈ P a → x i v ∈ P (a + 2)) {a p : ℤ} {f : MvPolynomial (Fin n) k}
    (hf : f ∈ polyPiece k n p) {v : V} (hv : v ∈ P a) : polyAct x hx f v ∈ P (a + p) := by
  have key (e : Fin n →₀ ℕ) (c : k) : polyAct x hx (MvPolynomial.monomial e c) v ∈
      P (a + Finsupp.weight (fun _ => (2 : ℤ)) e) := by
    refine MvPolynomial.induction_on_monomial (motive := fun f => ∀ p, f ∈ polyPiece k n p →
      polyAct x hx f v ∈ P (a + p)) (fun c p hp => ?_) (fun f i ih p hp => ?_) e c _
      (MvPolynomial.isWeightedHomogeneous_monomial _ _ _ rfl)
    · rcases eq_or_ne c 0 with rfl | hc
      · simp
      · have h : (0 : ℤ) = p := by
          simpa using hp (d := 0) (by simpa using hc)
        rw [← h, add_zero, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
          Module.algebraMap_end_apply]
        exact Submodule.smul_mem _ c hv
    · have h := ih (p - 2) fun d hd => by
        have h := hp (d := d + Finsupp.single i 1) (by rwa [MvPolynomial.coeff_mul_X])
        rw [map_add, Finsupp.weight_single] at h
        simpa using eq_sub_of_add_eq h
      rw [mul_comm, polyAct_X_mul]
      have h' := hP i _ _ h
      rwa [add_assoc, sub_add_cancel] at h'
  rw [f.as_sum, map_sum, LinearMap.sum_apply]
  refine sum_mem fun e he => ?_
  rw [← hf (MvPolynomial.mem_support_iff.mp he)]
  exact key e _

end BimoduleComplex

end Soergel
