import Canon.Lemmas.TwistedAlexander.Group
import Canon.Lemmas.GroupHomology.LowDegree
import Canon.Lemmas.TwistedAlexander.Regular
import Canon.Lemmas.RingTheory.ModuleOrder
import Canon.Lemmas.RingTheory.ModuleOrderTransport
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Twisted Alexander polynomials of degree zero for the cosets of a subgroup

Let `H` be a subgroup of `π`, not necessarily normal, and let `π` act on `R[π/H]` by left
multiplication on the cosets. If `d` divides every value of `φ` on `H` and is itself such a
value, then `H₀(π; R[π/H][t^{±1}]) = R[t^{±1}] / (t^d - 1)`, so that `t^d - 1` is a twisted
Alexander polynomial of degree zero: the weight that sends the coset `x` with coefficient `q` to
`t^{-φ(s(x))} q`, for a section `s` of `π → π/H`, is invariant modulo `t^d - 1`, and every coset
is a translate of the coset of `1`.
-/

open scoped LaurentPolynomial TensorProduct

open LaurentPolynomial

namespace TwistedAlexanderB

variable {π : Type} [Group π] {R : Type} [CommRing R]

/-- Powers of `t` whose exponents are congruent modulo `n` agree modulo `t ^ n - 1`, over any
commutative ring. -/
theorem T_sub_T_mem_span_singleton {n k l : ℤ} (h : n ∣ k - l) :
    (T k - T l : R[T;T⁻¹]) ∈ Ideal.span {(T n - 1 : R[T;T⁻¹])} := by
  obtain ⟨m, hm⟩ := h
  have hnat : ∀ j : ℕ, (T n - 1 : R[T;T⁻¹]) ∣ T (n * (j : ℤ)) - 1 := by
    intro j
    have h := sub_dvd_pow_sub_pow (T n : R[T;T⁻¹]) 1 j
    rwa [one_pow, T_pow, mul_comm] at h
  have hdvd : (T n - 1 : R[T;T⁻¹]) ∣ T (n * m) - 1 := by
    obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg m
    · exact hnat j
    · have h : (T (n * -(j : ℤ)) - 1 : R[T;T⁻¹])
          = -(T (n * -(j : ℤ))) * (T (n * (j : ℤ)) - 1) := by
        rw [mul_sub, neg_mul, ← T_add, mul_neg, neg_add_cancel, T_zero]
        ring
      rw [h]
      exact (hnat j).mul_left _
  have h2 : (T k - T l : R[T;T⁻¹]) = T l * (T (n * m) - 1) := by
    rw [mul_sub, ← T_add, ← hm, mul_one]
    congr 2
    ring
  rw [h2]
  exact Ideal.mem_span_singleton.mpr (hdvd.mul_left _)

variable (φ : π →* Multiplicative ℤ) (H : Subgroup π)

/-- The action on the pure tensor of a Laurent polynomial and a coset. -/
theorem coefficientRep_ofMulAction_tmul_single (g : π) (p : R[T;T⁻¹]) (x : π ⧸ H) :
    coefficientRep φ (Representation.ofMulAction R π (π ⧸ H)) g
        (p ⊗ₜ[R] MonoidAlgebra.single x 1)
      = (T (Multiplicative.toAdd (φ g)) * p) ⊗ₜ[R] MonoidAlgebra.single (g • x) 1 := by
  simp [coefficientRep, TensorProduct.smul_tmul']

/-- The weight of a vector of `R[π/H][t^{±1}]` with respect to a section of `π → π/H`: the coset
`x` with coefficient `q` has weight `t^{-φ(s(x))} q`. -/
noncomputable def cosetWeight :
    R[T;T⁻¹] ⊗[R] MonoidAlgebra R (π ⧸ H) →ₗ[R[T;T⁻¹]] R[T;T⁻¹] :=
  (Finsupp.linearCombination R[T;T⁻¹]
    fun x : π ⧸ H => (T (-Multiplicative.toAdd (φ x.out)) : R[T;T⁻¹])) ∘ₗ
    (tensorFinsuppEquiv R (π ⧸ H)).toLinearMap

/-- The weight of the pure tensor of a Laurent polynomial `p` and the coset `x` is `p t^{-φ(s(x))}`,
where `s(x)` is the chosen representative of `x`. -/
theorem cosetWeight_tmul_single (p : R[T;T⁻¹]) (x : π ⧸ H) :
    cosetWeight φ H (p ⊗ₜ[R] MonoidAlgebra.single x 1)
      = p * T (-Multiplicative.toAdd (φ x.out)) := by
  simp [cosetWeight, tensorFinsuppEquiv_tmul_single]

variable {φ H}

/-- The weight changes by a multiple of `t^d - 1` under the action of `π`, when `d` divides the
values of `φ` on `H`. -/
theorem mkQ_cosetWeight_coefficientRep {d : ℤ}
    (hd : ∀ h ∈ H, d ∣ Multiplicative.toAdd (φ h)) (g : π) :
    (Ideal.span {(T d - 1 : R[T;T⁻¹])}).mkQ ∘ₗ cosetWeight φ H ∘ₗ
        coefficientRep φ (Representation.ofMulAction R π (π ⧸ H)) g
      = (Ideal.span {(T d - 1 : R[T;T⁻¹])}).mkQ ∘ₗ cosetWeight φ H := by
  apply tensor_monoidAlgebra_hom_ext
  intro p x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    coefficientRep_ofMulAction_tmul_single, cosetWeight_tmul_single, cosetWeight_tmul_single,
    ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have e : (T (Multiplicative.toAdd (φ g)) * p * T (-Multiplicative.toAdd (φ (g • x).out))
      - p * T (-Multiplicative.toAdd (φ x.out)) : R[T;T⁻¹])
      = p * (T (Multiplicative.toAdd (φ g) - Multiplicative.toAdd (φ (g • x).out))
          - T (-Multiplicative.toAdd (φ x.out))) := by
    rw [sub_eq_add_neg (Multiplicative.toAdd (φ g)), T_add]
    ring
  rw [e]
  refine Ideal.mul_mem_left _ _ (T_sub_T_mem_span_singleton ?_)
  have hk : ((g • x).out)⁻¹ * (g * x.out) ∈ H := by
    rw [← QuotientGroup.eq, QuotientGroup.out_eq', ← smul_eq_mul, ← MulAction.Quotient.smul_mk,
      QuotientGroup.out_eq']
  have h := hd _ hk
  rw [map_mul φ, map_mul φ, map_inv φ, toAdd_mul, toAdd_mul, toAdd_inv] at h
  convert h using 1
  ring

variable (φ H) in
/-- The map `p ↦ p ⊗ [1]` from `R[t^{±1}]` to `R[π/H][t^{±1}]`, where `[1]` is the coset of
`1`. -/
noncomputable def cosetBase : R[T;T⁻¹] →ₗ[R[T;T⁻¹]] R[T;T⁻¹] ⊗[R] MonoidAlgebra R (π ⧸ H) :=
  (TensorProduct.AlgebraTensorModule.mk R R[T;T⁻¹] R[T;T⁻¹] (MonoidAlgebra R (π ⧸ H))).flip
    (MonoidAlgebra.single (QuotientGroup.mk 1) 1)

/-- The map `cosetBase` sends `p` to the pure tensor of `p` and the coset of `1`. -/
theorem cosetBase_apply (p : R[T;T⁻¹]) :
    cosetBase H p = p ⊗ₜ[R] MonoidAlgebra.single (QuotientGroup.mk 1 : π ⧸ H) (1 : R) :=
  rfl

/-- Every pure tensor of a Laurent polynomial and a coset is a translate of a pure tensor with
the coset of `1`, so that the two have the same class in the zeroth homology. -/
theorem H0π_cosetBase_cosetWeight :
    (groupHomology.H0π (Rep.of (coefficientRep φ (Representation.ofMulAction R π (π ⧸ H))))).hom
        ∘ₗ cosetBase H ∘ₗ cosetWeight φ H
      = (groupHomology.H0π
        (Rep.of (coefficientRep φ (Representation.ofMulAction R π (π ⧸ H))))).hom := by
  apply tensor_monoidAlgebra_hom_ext
  intro p x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, cosetWeight_tmul_single, cosetBase_apply]
  have h1 := groupHomology.H0π_ρ_apply
    (Rep.of (coefficientRep φ (Representation.ofMulAction R π (π ⧸ H)))) x.out
    ((p * T (-Multiplicative.toAdd (φ x.out))) ⊗ₜ[R]
      MonoidAlgebra.single (QuotientGroup.mk 1 : π ⧸ H) (1 : R))
  have h2 : (Rep.of (coefficientRep φ (Representation.ofMulAction R π (π ⧸ H)))).ρ x.out
      ((p * T (-Multiplicative.toAdd (φ x.out))) ⊗ₜ[R]
        MonoidAlgebra.single (QuotientGroup.mk 1 : π ⧸ H) (1 : R))
      = p ⊗ₜ[R] MonoidAlgebra.single x (1 : R) := by
    change coefficientRep φ (Representation.ofMulAction R π (π ⧸ H)) x.out _ = _
    rw [coefficientRep_ofMulAction_tmul_single, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one,
      QuotientGroup.out_eq', mul_comm p, ← mul_assoc, ← T_add, add_neg_cancel, T_zero, one_mul]
  rw [h2] at h1
  exact h1.symm

/-- The zeroth twisted homology with coefficients in the cosets of a subgroup `H`: if `d` divides
every value of `φ` on `H` and is itself such a value, then
`H₀(π; R[π/H][t^{±1}]) = R[t^{±1}] / (t^d - 1)`. -/
noncomputable def zerothModuleCosetEquiv {d : ℤ}
    (hd : ∀ h ∈ H, d ∣ Multiplicative.toAdd (φ h))
    (hex : ∃ k ∈ H, Multiplicative.toAdd (φ k) = d) :
    (R[T;T⁻¹] ⧸ Ideal.span {(T d - 1 : R[T;T⁻¹])}) ≃ₗ[R[T;T⁻¹]]
      groupHomology (Rep.of (coefficientRep φ (Representation.ofMulAction R π (π ⧸ H)))) 0 :=
  LinearEquiv.ofLinearMap
    ((Ideal.span {(T d - 1 : R[T;T⁻¹])}).liftQ
      ((groupHomology.H0π
        (Rep.of (coefficientRep φ (Representation.ofMulAction R π (π ⧸ H))))).hom ∘ₗ cosetBase H)
      (by
        intro r hr
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hr
        obtain ⟨k, hk, hkd⟩ := hex
        rw [LinearMap.mem_ker, LinearMap.comp_apply, cosetBase_apply]
        have h1 := groupHomology.H0π_ρ_apply
          (Rep.of (coefficientRep φ (Representation.ofMulAction R π (π ⧸ H)))) k
          (c ⊗ₜ[R] MonoidAlgebra.single (QuotientGroup.mk 1 : π ⧸ H) (1 : R))
        have h2 : (Rep.of (coefficientRep φ (Representation.ofMulAction R π (π ⧸ H)))).ρ k
            (c ⊗ₜ[R] MonoidAlgebra.single (QuotientGroup.mk 1 : π ⧸ H) (1 : R))
            = (T d * c) ⊗ₜ[R] MonoidAlgebra.single (QuotientGroup.mk 1 : π ⧸ H) (1 : R) := by
          have hk1 : (QuotientGroup.mk k : π ⧸ H) = QuotientGroup.mk 1 :=
            QuotientGroup.eq.mpr (by rw [mul_one]; exact H.inv_mem hk)
          change coefficientRep φ (Representation.ofMulAction R π (π ⧸ H)) k _ = _
          rw [coefficientRep_ofMulAction_tmul_single, hkd, MulAction.Quotient.smul_mk,
            smul_eq_mul, mul_one, hk1]
        rw [h2] at h1
        have e : c * (T d - 1) = T d * c - c := by ring
        rw [e, TensorProduct.sub_tmul, map_sub, h1, sub_self]))
    (groupHomology.H0Lift (Rep.of (coefficientRep φ (Representation.ofMulAction R π (π ⧸ H))))
      ((Ideal.span {(T d - 1 : R[T;T⁻¹])}).mkQ ∘ₗ cosetWeight φ H)
      (fun g => mkQ_cosetWeight_coefficientRep hd g))
    (by
      refine LinearMap.ext fun y => ?_
      induction y using groupHomology.H0_induction_on with
      | h t =>
        rw [LinearMap.comp_apply, groupHomology.H0Lift_H0π, LinearMap.comp_apply,
          Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.id_apply]
        exact LinearMap.congr_fun (H0π_cosetBase_cosetWeight (φ := φ) (H := H)) t)
    (by
      refine LinearMap.ext fun y => ?_
      obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective _ y
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply,
        LinearMap.comp_apply, LinearMap.id_apply]
      erw [groupHomology.H0Lift_H0π]
      rw [LinearMap.comp_apply, cosetBase_apply, cosetWeight_tmul_single, Submodule.mkQ_apply,
        ← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
      have e : r * T (-Multiplicative.toAdd (φ (QuotientGroup.mk 1 : π ⧸ H).out)) - r
          = r * (T (-Multiplicative.toAdd (φ (QuotientGroup.mk 1 : π ⧸ H).out)) - T 0) := by
        rw [T_zero]
        ring
      rw [e]
      refine Ideal.mul_mem_left _ _ (T_sub_T_mem_span_singleton ?_)
      have hk : (QuotientGroup.mk 1 : π ⧸ H).out ∈ H := by
        have h := QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk 1 : π ⧸ H))
        rw [mul_one] at h
        exact (Subgroup.inv_mem_iff H).mp h
      rw [sub_zero]
      exact (dvd_neg).mpr (hd _ hk))

/-- Friedl–Vidussi, Lemma 2.8 (1), for the cosets of a subgroup `H` that need not be normal: if
`d` divides every value of `φ` on `H` and is itself such a value, then `t^d - 1` is a twisted
Alexander polynomial of degree zero for the permutation representation of `π` on `R[π/H]`. -/
theorem isGroupPolynomial_zero_ofMulAction_quotient {d : ℤ}
    (hd : ∀ h ∈ H, d ∣ Multiplicative.toAdd (φ h))
    (hex : ∃ k ∈ H, Multiplicative.toAdd (φ k) = d) :
    TwistedAlexanderB.IsGroupPolynomial φ (Representation.ofMulAction R π (π ⧸ H)) 0 (T d - 1) :=
  Module.IsOrderB.map_linearEquiv (zerothModuleCosetEquiv hd hex)
    (Module.isOrder_quotient_span_singleton _)

end TwistedAlexanderB
