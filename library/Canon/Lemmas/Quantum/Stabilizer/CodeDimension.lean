import Canon.Lemmas.Quantum.Stabilizer.BitSpace
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Trace

/-!
# The dimension of the code space of a stabilizer group

The average of the elements of a stabilizer group projects onto its code space. All of them but
the identity have trace `0`, so the dimension of the code space times the order of the group is
`2 ^ n` for `n` qubits. With `r` the dimension of the subspace of bit patterns of the group the
order is `2 ^ r`, so the code space has dimension `2 ^ (n - r)`.
-/

namespace Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {S : Subgroup (unitary (QubitSpace ι →L[ℂ] QubitSpace ι))}
  {P P' : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)}

/-- Flipping a bit where a pattern is set changes the sign: such signs cancel in the sum over all
bit strings. -/
theorem sum_bitSign_dotProduct {z : ι → ZMod 2} (hz : z ≠ 0) :
    ∑ s : ι → ZMod 2, bitSign (z ⬝ᵥ s) = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  have h1 : z i = 1 := (bit_eq_zero_or_one (z i)).resolve_left hi
  have h2 : ∑ s : ι → ZMod 2, bitSign (z ⬝ᵥ s) =
      ∑ s : ι → ZMod 2, bitSign (z ⬝ᵥ (s + Pi.single i 1)) :=
    (Fintype.sum_equiv (Equiv.addRight (Pi.single i 1)) _ _ fun s => rfl).symm
  simp only [dotProduct_add, dotProduct_single_one, h1, bitSign_add, bitSign_one, mul_neg_one,
    Finset.sum_neg_distrib] at h2
  linear_combination h2 / 2

/-- A Pauli operator whose bits are not all `0` has trace zero. -/
theorem trace_eq_zero_of_pauliBits_ne_zero (hP : P ∈ pauliGroup ι)
    (h : pauliBits P.1 ≠ 0) :
    LinearMap.trace ℂ (QubitSpace ι) (P.1 : QubitSpace ι →ₗ[ℂ] QubitSpace ι) = 0 := by
  obtain ⟨a, ha⟩ := exists_eq_I_pow_smul_pauliBits hP
  rw [LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun (ι → ZMod 2) ℂ).toBasis,
    Matrix.trace]
  have hdiag : ∀ s : ι → ZMod 2, Matrix.diag (LinearMap.toMatrix
      (EuclideanSpace.basisFun (ι → ZMod 2) ℂ).toBasis
      (EuclideanSpace.basisFun (ι → ZMod 2) ℂ).toBasis
      (P.1 : QubitSpace ι →ₗ[ℂ] QubitSpace ι)) s =
      if (fun i => (pauliBits P.1 i).1) = 0 then
        Complex.I ^ a * bitSign ((fun i => (pauliBits P.1 i).2) ⬝ᵥ s) else 0 := by
    intro s
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    change (P.1 (EuclideanSpace.single s (1 : ℂ))).ofLp s = _
    conv_lhs => rw [ha, smul_pauliString_single, PiLp.single_apply]
    simp only [left_eq_add]
  rw [Finset.sum_congr rfl fun s _ => hdiag s]
  by_cases h1 : (fun i => (pauliBits P.1 i).1) = 0
  · simp only [h1, if_true]
    rw [← Finset.mul_sum, sum_bitSign_dotProduct
      fun h2 => h (funext fun i => Prod.ext (congrFun h1 i) (congrFun h2 i)), mul_zero]
  · simp [h1]

/-- The order of a stabilizer group is two to the dimension of its subspace of bit patterns. -/
theorem IsStabilizerGroup.card_eq_two_pow (hS : IsStabilizerGroup S) :
    Nat.card S = 2 ^ Module.finrank (ZMod 2) (bitsSubmodule S hS.le_pauliGroup) := by
  classical
  have e : S ≃ bitsSubmodule S hS.le_pauliGroup :=
    Equiv.ofBijective (fun s => ⟨pauliBits s.1.1, s, s.2, rfl⟩)
      ⟨fun s t h => Subtype.ext (hS.injOn_pauliBits s.2 t.2 (congrArg Subtype.val h)), fun v => by
        obtain ⟨s, hs, hsv⟩ := v.2
        exact ⟨⟨s, hs⟩, Subtype.ext hsv⟩⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2),
    ZMod.card]

/-- The code space of a stabilizer group has dimension `2 ^ (n - r)` for `n` qubits, where `r` is
the dimension of the subspace of bit patterns of the group. -/
theorem IsStabilizerGroup.finrank_codeSpace
    (hS : IsStabilizerGroup S) :
    Module.finrank ℂ (stabilizerCodeSpace S) *
      2 ^ Module.finrank (ZMod 2) (bitsSubmodule S hS.le_pauliGroup) = 2 ^ Fintype.card ι := by
  classical
  have hfin : Finite S := by
    refine Nat.finite_of_card_ne_zero ?_
    rw [hS.card_eq_two_pow]
    positivity
  have : Fintype S := Fintype.ofFinite S
  have hmem : ∀ ψ, ψ ∈ stabilizerCodeSpace S ↔
      ∀ s ∈ S, s.1.1 ψ = ψ := fun ψ => by
    simp [stabilizerCodeSpace, Submodule.mem_iInf]
  let f : QubitSpace ι →ₗ[ℂ] QubitSpace ι := (Fintype.card S : ℂ)⁻¹ •
    ∑ s : S, (s.1.1 : QubitSpace ι →ₗ[ℂ] QubitSpace ι)
  have hcard : (Fintype.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have happ : ∀ ψ, f ψ = (Fintype.card S : ℂ)⁻¹ • ∑ s : S, s.1.1 ψ := fun ψ => by
    simp [f]
  have hproj : LinearMap.IsProj (stabilizerCodeSpace S) f := by
    refine ⟨fun ψ => (hmem _).mpr fun t ht => ?_, fun ψ hψ => ?_⟩
    · rw [happ, map_smul, map_sum]
      congr 1
      exact Fintype.sum_equiv (Equiv.mulLeft (⟨t, ht⟩ : S)) _
        (fun s : S => s.1.1 ψ) fun s => rfl
    · have hfix : ∀ s ∈ (Finset.univ : Finset S), s.1.1 ψ = ψ :=
        fun s _ => (hmem ψ).mp hψ _ s.2
      rw [happ, Finset.sum_congr rfl hfix, Finset.sum_const,
        Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  have htr := hproj.trace
  rw [map_smul, map_sum, Finset.sum_eq_single (1 : S), smul_eq_mul] at htr
  · have h1 : LinearMap.trace ℂ (QubitSpace ι)
        ((1 : S).1.1 : QubitSpace ι →ₗ[ℂ] QubitSpace ι) =
        ((2 ^ Fintype.card ι : ℕ) : ℂ) := by
      rw [OneMemClass.coe_one, Submonoid.coe_one, ContinuousLinearMap.toLinearMap_one,
        LinearMap.trace_one]
      congr 1
      rw [finrank_euclideanSpace, Fintype.card_fun, ZMod.card]
    rw [h1, inv_mul_eq_iff_eq_mul₀ hcard, ← Nat.cast_mul, Nat.cast_inj] at htr
    rw [← hS.card_eq_two_pow, Nat.card_eq_fintype_card, mul_comm]
    exact htr.symm
  · intro s _ hs
    refine trace_eq_zero_of_pauliBits_ne_zero (hS.le_pauliGroup s.2) fun h => hs ?_
    exact Subtype.ext (hS.eq_one_of_pauliBits_eq_zero s.2 h)
  · exact fun h => absurd (Finset.mem_univ _) h

/-- A stabilizer code with a code space of dimension `2 ^ k` on `n` qubits has a subspace of bit
patterns of dimension `n - k`. -/
theorem IsStabilizerGroup.finrank_bitsSubmodule_add
    (hS : IsStabilizerGroup S) {k : ℕ}
    (hk : Module.finrank ℂ (stabilizerCodeSpace S) = 2 ^ k) :
    k + Module.finrank (ZMod 2) (bitsSubmodule S hS.le_pauliGroup) = Fintype.card ι := by
  have h := hS.finrank_codeSpace
  rw [hk, ← pow_add] at h
  exact Nat.pow_right_injective le_rfl h

end Quantum
