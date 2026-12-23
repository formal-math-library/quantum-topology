/-
The relations of the quasi-R-matrix with the generators at a unit of a commutative ring.
-/
import Canon.Lemmas.QuantumGroup.QuasiRFamily.Unique

/-!
# `Δ(u) Θ = Θ Δ̄(u)` at a unit of a commutative ring

Lusztig's integral form `U_A` has a basis over `A = ℤ[X, X⁻¹]` that is linearly independent over
`ℚ(X)`, so the tensor square of `U_A` embeds in that of the generic quantum group and an identity
between sums of tensors of elements of `U_A` can be specialised at every unit `ζ` of every
commutative ring.  Applied to the defining identities of the quasi-R-matrix, with the denominators
cleared, this gives `Δ(u) Θ = Θ Δ̄(u)` for `u = E_i^(1)` and `u = F_i^(1)` at `ζ`, in each degree.

* `RestrictedUq.sum_ofLusztigForm_tmul_congr_of_mem`: the specialisation of such identities.
* `RestrictedUq.IsQuasiRMatrix.mul_add_mul_eq`: the specialisation of relations between two
  components of the quasi-R-matrix.
* `RestrictedUq.IsQuasiRMatrix.comul_E_mul`, `RestrictedUq.IsQuasiRMatrix.comul_F_mul`: the
  relations at `ζ`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace RestrictedUq

variable {I : Type*} [Fintype I] {C : CartanDatum I} {B : Type*} [CommRing B] {ζ : Bˣ}

/-- Two ways of writing an element of the tensor square of the generic quantum group as a sum of
tensors of elements of the integral form have the same specialisation at every unit of every
commutative ring. -/
theorem sum_ofLusztigForm_tmul_congr_of_mem {α β : Type*} [Fintype α] [Fintype β]
    (x y : α → Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C))
    (x' y' : β → Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C))
    (h : ∑ s, (x s).1 ⊗ₜ[RatFunc ℚ] (y s).1 = ∑ s, (x' s).1 ⊗ₜ[RatFunc ℚ] (y' s).1) :
    ∑ s, ofLusztigForm (RootDatum.rootLattice C) B ζ (x s) ⊗ₜ[B]
        ofLusztigForm (RootDatum.rootLattice C) B ζ (y s) =
      ∑ s, ofLusztigForm (RootDatum.rootLattice C) B ζ (x' s) ⊗ₜ[B]
        ofLusztigForm (RootDatum.rootLattice C) B ζ (y' s) := by
  classical
  obtain ⟨ι, b, hb, hspan⟩ :=
    FurtherNotions.QuasiRFamily.exists_linearIndependent_span_eq_lusztigForm
      (FurtherNotions.QuasiRFamily.linearIndependent_root_rootLattice (C := C))
  have : IsScalarTower (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)
      (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) :=
    Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
  let j : Subalgebra.toSubmodule (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) →+
      RestrictedUq (RootDatum.rootLattice C) B ζ :=
    (ofLusztigForm (RootDatum.rootLattice C) B ζ).toAddMonoidHom.comp
      { toFun := fun u => ⟨u.1, u.2⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have key := sum_tmul_congr_of_linearIndependent hb hb (specializationHom B ζ) hspan hspan j j
    (fun a u => ofLusztigForm_smul (RootDatum.rootLattice C) B ζ a ⟨u.1, u.2⟩)
    (fun a u => ofLusztigForm_smul (RootDatum.rootLattice C) B ζ a ⟨u.1, u.2⟩)
    (fun s => ⟨(x ((Fintype.equivFin α).symm s)).1, (x _).2⟩)
    (fun s => ⟨(y ((Fintype.equivFin α).symm s)).1, (y _).2⟩)
    (fun s => ⟨(x' ((Fintype.equivFin β).symm s)).1, (x' _).2⟩)
    (fun s => ⟨(y' ((Fintype.equivFin β).symm s)).1, (y' _).2⟩)
    (((Fintype.equivFin α).symm.sum_comp fun s => (x s).1 ⊗ₜ[RatFunc ℚ] (y s).1).trans
      (h.trans ((Fintype.equivFin β).symm.sum_comp
        fun s => (x' s).1 ⊗ₜ[RatFunc ℚ] (y' s).1).symm))
  exact ((Fintype.equivFin α).symm.sum_comp fun s =>
      ofLusztigForm (RootDatum.rootLattice C) B ζ (x s) ⊗ₜ[B]
        ofLusztigForm (RootDatum.rootLattice C) B ζ (y s)).symm.trans
    (key.trans ((Fintype.equivFin β).symm.sum_comp fun s =>
      ofLusztigForm (RootDatum.rootLattice C) B ζ (x' s) ⊗ₜ[B]
        ofLusztigForm (RootDatum.rootLattice C) B ζ (y' s)))

/-- An identity `(a ⊗ a') Θ + (b ⊗ b') Θ' = Θ (c ⊗ c') + Θ' (d ⊗ d')` in the tensor square of the
generic quantum group, with all the elements in the integral form, holds at every unit. -/
theorem specialize_mul_add_mul_eq
    (a a' b b' c c' d d' : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) {n n' : ℕ}
    (x y : Fin n → Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C))
    (x' y' : Fin n' → Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C))
    (h : (a.1 ⊗ₜ[RatFunc ℚ] a'.1) * ∑ s, (x s).1 ⊗ₜ[RatFunc ℚ] (y s).1 +
        (b.1 ⊗ₜ[RatFunc ℚ] b'.1) * ∑ s, (x' s).1 ⊗ₜ[RatFunc ℚ] (y' s).1 =
      (∑ s, (x s).1 ⊗ₜ[RatFunc ℚ] (y s).1) * (c.1 ⊗ₜ[RatFunc ℚ] c'.1) +
        (∑ s, (x' s).1 ⊗ₜ[RatFunc ℚ] (y' s).1) * (d.1 ⊗ₜ[RatFunc ℚ] d'.1)) :
    (ofLusztigForm (RootDatum.rootLattice C) B ζ a ⊗ₜ[B]
          ofLusztigForm (RootDatum.rootLattice C) B ζ a') *
        ∑ s, ofLusztigForm (RootDatum.rootLattice C) B ζ (x s) ⊗ₜ[B]
          ofLusztigForm (RootDatum.rootLattice C) B ζ (y s) +
      (ofLusztigForm (RootDatum.rootLattice C) B ζ b ⊗ₜ[B]
          ofLusztigForm (RootDatum.rootLattice C) B ζ b') *
        ∑ s, ofLusztigForm (RootDatum.rootLattice C) B ζ (x' s) ⊗ₜ[B]
          ofLusztigForm (RootDatum.rootLattice C) B ζ (y' s) =
      (∑ s, ofLusztigForm (RootDatum.rootLattice C) B ζ (x s) ⊗ₜ[B]
          ofLusztigForm (RootDatum.rootLattice C) B ζ (y s)) *
        (ofLusztigForm (RootDatum.rootLattice C) B ζ c ⊗ₜ[B]
          ofLusztigForm (RootDatum.rootLattice C) B ζ c') +
      (∑ s, ofLusztigForm (RootDatum.rootLattice C) B ζ (x' s) ⊗ₜ[B]
          ofLusztigForm (RootDatum.rootLattice C) B ζ (y' s)) *
        (ofLusztigForm (RootDatum.rootLattice C) B ζ d ⊗ₜ[B]
          ofLusztigForm (RootDatum.rootLattice C) B ζ d') := by
  simp only [Finset.mul_sum, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul] at h
  simp only [Finset.mul_sum, Finset.sum_mul, tmul_mul_tmul]
  have key := sum_ofLusztigForm_tmul_congr_of_mem (B := B) (ζ := ζ)
    (Sum.elim (fun s => a * x s) (fun s => b * x' s))
    (Sum.elim (fun s => a' * y s) (fun s => b' * y' s))
    (Sum.elim (fun s => x s * c) (fun s => x' s * d))
    (Sum.elim (fun s => y s * c') (fun s => y' s * d'))
    (by simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Subalgebra.coe_mul] using h)
  simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_mul] using key

variable {Θ : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice C) B ζ ⊗[B]
    RestrictedUq (RootDatum.rootLattice C) B ζ}

/-- A relation `(a ⊗ a') Θ_ν + (b ⊗ b') Θ_μ = Θ_ν (a ⊗ a') + Θ_μ (c ⊗ c')` between two components
of the quasi-R-matrix over `ℚ(X)` and elements of the integral form holds at `ζ`: the denominators
of the components are units there. -/
theorem IsQuasiRMatrix.mul_add_mul_eq (h : IsQuasiRMatrix C B ζ Θ) (ν μ : I →₀ ℤ)
    (a a' b b' c c' : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C))
    (hrel : ∀ Θ₀, Uq.IsQuasiRMatrix (RatFunc ℚ) (genericParameter ℚ) C Θ₀ →
      (a.1 ⊗ₜ[RatFunc ℚ] a'.1) * Θ₀ ν + (b.1 ⊗ₜ[RatFunc ℚ] b'.1) * Θ₀ μ =
        Θ₀ ν * (a.1 ⊗ₜ[RatFunc ℚ] a'.1) + Θ₀ μ * (c.1 ⊗ₜ[RatFunc ℚ] c'.1)) :
    (ofLusztigForm _ B ζ a ⊗ₜ[B] ofLusztigForm _ B ζ a') * Θ ν +
        (ofLusztigForm _ B ζ b ⊗ₜ[B] ofLusztigForm _ B ζ b') * Θ μ =
      Θ ν * (ofLusztigForm _ B ζ a ⊗ₜ[B] ofLusztigForm _ B ζ a') +
        Θ μ * (ofLusztigForm _ B ζ c ⊗ₜ[B] ofLusztigForm _ B ζ c') := by
  obtain ⟨Θ₀, h₀, hΘ⟩ := h.exists_isSpecialization_smul
  obtain ⟨d, hd, n, x, y, -, h1, h2⟩ := hΘ ν
  obtain ⟨e, he, n', x', y', -, h1', h2'⟩ := hΘ μ
  have key := specialize_mul_add_mul_eq (B := B) (ζ := ζ) (e • a) a' (d • b) b' (e • a) a' (d • c) c'
    x y x' y' (by
      have hs (f : laurentSubalgebra ℤ ℚ) (u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) :
        (f • u).1 = (f : RatFunc ℚ) • u.1 := rfl
      simp only [← h1, ← h1', hs, ← TensorProduct.smul_tmul', smul_mul_smul_comm,
        mul_comm (e : RatFunc ℚ), ← smul_add, hrel Θ₀ h₀])
  change specializationHom B ζ d • Θ ν = ∑ s, ofLusztigForm _ B ζ (x s) ⊗ₜ[B] ofLusztigForm _ B ζ (y s)
    at h2
  change specializationHom B ζ e • Θ μ =
    ∑ s, ofLusztigForm _ B ζ (x' s) ⊗ₜ[B] ofLusztigForm _ B ζ (y' s) at h2'
  refine (hd.mul he).smul_left_cancel.1 ?_
  simpa only [← h2, ← h2', ofLusztigForm_smul, ← TensorProduct.smul_tmul', smul_mul_smul_comm,
    mul_comm (specializationHom B ζ e), ← smul_add] using key

/-- `Δ(E_i) Θ = Θ Δ̄(E_i)` at `ζ`, in degree `ν`. -/
theorem IsQuasiRMatrix.comul_E_mul (h : IsQuasiRMatrix C B ζ Θ) (ν : I →₀ ℤ) (i : I) :
    (E _ B ζ i 1 ⊗ₜ[B] 1) * Θ ν +
        (K _ B ζ ((RootDatum.rootLattice C).root i) ⊗ₜ[B] E _ B ζ i 1) *
          Θ (ν - (RootDatum.rootLattice C).root i) =
      Θ ν * (E _ B ζ i 1 ⊗ₜ[B] 1) + Θ (ν - (RootDatum.rootLattice C).root i) *
        (K _ B ζ (-(RootDatum.rootLattice C).root i) ⊗ₜ[B] E _ B ζ i 1) := by
  let e : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C) :=
    ⟨dividedPowerB ((genericParameter ℚ) ^ C.d i)
      (Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) 1,
      Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, 1, rfl⟩))⟩
  have he : e.1 = Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i :=
    dividedPower_one _ _
  have key := h.mul_add_mul_eq ν (ν - (RootDatum.rootLattice C).root i) e 1
    ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) _ ((RootDatum.rootLattice C).root i),
      Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)⟩ e
    ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) _ (-(RootDatum.rootLattice C).root i),
      Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)⟩ e fun Θ₀ h₀ => by
        rw [he, OneMemClass.coe_one]
        exact h₀.comul_E_mul ν i
  rw [map_one] at key
  exact key

/-- `Δ(F_i) Θ = Θ Δ̄(F_i)` at `ζ`, in degree `ν`. -/
theorem IsQuasiRMatrix.comul_F_mul (h : IsQuasiRMatrix C B ζ Θ) (ν : I →₀ ℤ) (i : I) :
    (1 ⊗ₜ[B] F _ B ζ i 1) * Θ ν +
        (F _ B ζ i 1 ⊗ₜ[B] K _ B ζ (-(RootDatum.rootLattice C).root i)) *
          Θ (ν - (RootDatum.rootLattice C).root i) =
      Θ ν * (1 ⊗ₜ[B] F _ B ζ i 1) + Θ (ν - (RootDatum.rootLattice C).root i) *
        (F _ B ζ i 1 ⊗ₜ[B] K _ B ζ ((RootDatum.rootLattice C).root i)) := by
  let f : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C) :=
    ⟨dividedPowerB ((genericParameter ℚ) ^ C.d i)
      (Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) 1,
      Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, 1, rfl⟩))⟩
  have hf : f.1 = Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i :=
    dividedPower_one _ _
  have key := h.mul_add_mul_eq ν (ν - (RootDatum.rootLattice C).root i) 1 f f
    ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) _ (-(RootDatum.rootLattice C).root i),
      Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)⟩ f
    ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) _ ((RootDatum.rootLattice C).root i),
      Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)⟩ fun Θ₀ h₀ => by
        rw [hf, OneMemClass.coe_one]
        exact h₀.comul_F_mul ν i
  rw [map_one] at key
  exact key

end RestrictedUq

end QuantumGroup
