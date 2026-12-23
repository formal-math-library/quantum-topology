/-
Nilpotent Higgs fields on a curve and derivations of the bundle.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.Basic
import Canon.Lemmas.MainEquivalence.Connected.KernelFlag

/-!
# Derivations of a bundle against a nilpotent Higgs field

Let the lattices of a bundle on a curve have derivations `D + A x`, where `D` is one derivation of
the generic fibre over a derivation of the field, such as a derivation of the constants.  Then the
functions `A x` are a cocycle for the Kodaira–Spencer class of the bundle in that direction.  It is
orthogonal to every nilpotent Higgs field: in frames adapted to the kernels of the powers of a
nilpotent endomorphism derivations have no trace against it.

## Main results

* `CurveField.IsLatticeFamily.exists_forall_mul_trace_add_mem`
* `CurveField.IsLatticeFamily.finsum_placeResidue_trace_smul_eq_zero`
-/

open AlgebraicSet KaehlerDifferential Module

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {V : Type*} [AddCommGroup V] [Module k V]
  [Module K V] [IsScalarTower k K V] {L : Place k K → Submodule k V} {δ : Derivation ℤ K K}
  {D : V →+ V} {A : Place k K → Module.End K V} {N : Module.End K V}

/-- The traces of the corrections against a nilpotent endomorphism with poles have no more poles
than it, up to one function. -/
theorem IsLatticeFamily.exists_forall_mul_trace_add_mem (hL : IsLatticeFamily L)
    (hD : ∀ (f : K) v, D (f • v) = δ f • v + f • D v) (hA : ∀ x, ∀ v ∈ L x, D v + A x v ∈ L x)
    (hN : IsNilpotent N) :
    ∃ f : K, ∀ x (u : K), (∀ v ∈ L x, u • N v ∈ L x) →
      u * (LinearMap.trace K V (A x * N) + f) ∈ x.ring := by
  have : FiniteDimensional K V := .of_basis hL.exists_generic.choose
  obtain ⟨n, b, hb⟩ := Module.End.exists_basis_ker_pow hN
  -- a derivation of the generic fibre that keeps the kernels of the powers
  let D' (v : V) : V := ∑ i, δ (b.repr v i) • b i
  have hD' (m : ℕ) (v : V) (hv : (N ^ m) v = 0) : (N ^ m) (D' v) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul]
    by_cases hi : (N ^ m) (b i) = 0
    · rw [hi, smul_zero]
    · rw [hb m v i hv hi, map_zero, zero_smul]
  let E : Module.End K V :=
    { toFun := fun v ↦ D v - D' v
      map_add' := fun v w ↦ by
        simp only [D', map_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun f v ↦ by
        have h : D' (f • v) = δ f • v + f • D' v := by
          conv_rhs => rw [← b.sum_repr v]
          simp only [D', map_smul, Finsupp.smul_apply, smul_eq_mul, Derivation.leibniz, add_smul,
            Finset.sum_add_distrib, Finset.smul_sum, smul_smul, Basis.repr_sum_self]
          rw [add_comm]
          simp only [mul_comm]
        rw [hD, h, RingHom.id_apply, smul_sub]
        abel }
  refine ⟨LinearMap.trace K V (E * N), fun x u hNL ↦ ?_⟩
  rcases eq_or_ne u 0 with rfl | hu
  · rw [zero_mul]
    exact zero_mem _
  have hpow (m : ℕ) (v : V) : ((u • N) ^ m) v = 0 ↔ (N ^ m) v = 0 := by
    rw [smul_pow, LinearMap.smul_apply, smul_eq_zero, or_iff_right (pow_ne_zero m hu)]
  have hN' : IsNilpotent (u • N) := hN.smul u
  obtain ⟨c, hc⟩ := hL.exists_basis x
  have hr (f : K) : f ∈ x.ring ↔ f ∈ (algebraMap x.ring K).range :=
    ⟨fun hf => ⟨⟨f, hf⟩, rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩
  obtain ⟨p, b', hb', h'⟩ := Module.End.exists_lattice_basis_ker_pow (R := x.ring) c hN'
    fun v hv ↦ by
      simp only [← hr] at hv ⊢
      exact mem_basisLattice.1 (hc ▸ hNL v (hc ▸ hv))
  have hL' (v : V) : v ∈ L x ↔ ∀ i, b'.repr v i ∈ x.ring := by
    simp only [hc, mem_basisLattice, hr]
    exact (hb' v).symm
  have htr : u * (LinearMap.trace K V (A x * N) + LinearMap.trace K V (E * N)) =
      LinearMap.trace K V ((A x + E) * (u • N)) := by
    rw [mul_smul_comm, map_smul, add_mul, map_add, smul_eq_mul]
  rw [htr, LinearMap.trace_eq_matrix_trace K b', Matrix.trace]
  refine sum_mem fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hi : b' i ∈ L x := (hL' _).2 fun j ↦ by
    rw [b'.repr_self, Finsupp.single_apply]
    split
    · exact one_mem x.ring
    · exact zero_mem x.ring
  have hex : ∃ m, ((u • N) ^ m) (b' i) = 0 := hN'.imp fun m hm ↦ by rw [hm]; rfl
  classical
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := Nat.exists_eq_succ_of_ne_zero fun h ↦
    b'.ne_zero i (by simpa [h] using Nat.find_spec hex)
  have h₀ : ((u • N) ^ m) ((u • N) (b' i)) = 0 := by
    rw [← Module.End.mul_apply, ← pow_succ, ← hm]
    exact Nat.find_spec hex
  have h₁ : b'.repr (D' ((u • N) (b' i))) i = 0 :=
    h' m _ i ((hpow m _).2 (hD' m _ ((hpow m _).1 h₀))) (Nat.find_min hex (by omega))
  have h₂ : ((A x + E) * (u • N)) (b' i) =
      (D ((u • N) (b' i)) + A x ((u • N) (b' i))) - D' ((u • N) (b' i)) := by
    change A x ((u • N) (b' i)) + (D ((u • N) (b' i)) - D' ((u • N) (b' i))) = _
    abel
  rw [h₂, map_sub, Finsupp.sub_apply, h₁, sub_zero]
  exact (hL' _).1 (hA x _ (hNL _ hi)) i

variable [IsAlgClosed k] [IsCurveField k K] [CharZero k]

/-- **Nilpotent Higgs fields are orthogonal to the classes of derivations.** -/
theorem IsLatticeFamily.finsum_placeResidue_trace_smul_eq_zero (hL : IsLatticeFamily L)
    (hD : ∀ (f : K) v, D (f • v) = δ f • v + f • D v) (hA : ∀ x, ∀ v ∈ L x, D v + A x v ∈ L x)
    (hN : IsNilpotent N) {η : Ω[K⁄k]}
    (hη : ∀ x, ∃ u : K, u ≠ 0 ∧ (∀ v ∈ L x, u • N v ∈ L x) ∧ u⁻¹ • η ∈ regularForms x) :
    ∑ᶠ x, placeResidue x (LinearMap.trace K V (A x * N) • η) = 0 := by
  obtain ⟨f, hf⟩ := hL.exists_forall_mul_trace_add_mem hD hA hN
  have h (x : Place k K) : placeResidue x (LinearMap.trace K V (A x * N) • η) =
      placeResidue x (-(f • η)) := by
    obtain ⟨u, hu, hNL, hreg⟩ := hη x
    rw [← sub_eq_zero, ← map_sub, sub_neg_eq_add, ← add_smul]
    have h' := smul_mem_regularForms (hf x u hNL) hreg
    rw [smul_smul, mul_right_comm, mul_inv_cancel₀ hu, one_mul] at h'
    exact placeResidue_eq_zero h'
  simp only [h]
  exact finsum_placeResidue_eq_zero _

end CurveField
