/-
The poles of the currents `x^±_k(u)` of a Yangian module give poles of `ξ_i(u)^{±1}`.
-/
import Canon.Lemmas.QuantumGroup.GTL.InverseUnit
import Canon.Lemmas.QuantumGroup.GTL.Tensor.NonCongruent
import Canon.Lemmas.QuantumGroup.GTL.Tensor.TensorPoles

/-!
# Poles of the currents at different nodes

If `u₀` is a pole of `x^±_k(u)` on a finite-dimensional module and the nodes `i`, `k` are equal or
joined, then `u₀ ± ħ d_i a_ik / 2` are poles of `ξ_i(u)` or of its inverse.  This is a lemma of
Gautam and Toledano Laredo, who use it for the poles of tensor products.  For nodes that are not
joined `a_ik` vanishes and nothing is claimed.

The exchange relation moves `ξ_i(w)` past the leading coefficient `M` of `x^±_k(u)` at `u₀` and
multiplies it by `(w - u₀ ± b) / (w - u₀ ∓ b)`, `b = ħ d_i a_ik / 2`.  So `M = 0` if `ξ_i(w)` is
defined and invertible at `w = u₀ + b` or at `w = u₀ - b`.

## Main results

* `QuantumGroup.Yangian.CurrentPoles.add_shift_mem_poles`
-/

noncomputable section

namespace QuantumGroup.Yangian.CurrentPoles

open GTL

variable {I : Type*} [Fintype I] {C : CartanDatum I} {ħ : ℂ} {V : Type*} [AddCommGroup V]
  [Module ℂ V] [Module (Yangian C ħ) V] [IsScalarTower ℂ (Yangian C ħ) V] [FiniteDimensional ℂ V]

/-- **A pole `u₀` of `x^±_k(u)` makes `u₀ + b` and `u₀ - b` poles of `ξ_i(u)` or of its inverse**,
where `b = ħ d_i a_ik / 2` is not zero. -/
theorem add_shift_mem_poles (hħ : ħ ≠ 0) {i k : I} (hik : C.cartan i k ≠ 0) {s : Bool} {u₀ : ℂ}
    (hu : u₀ ∈ xPoles C ħ V s k) (t : Bool) : u₀ + sgn t * (ħ * C.pairing i k / 2) ∈
      xiPoles C ħ V i ∪ RationalSeries.poles (xiInvOp C ħ V i) := by
  by_contra hw
  obtain ⟨hwξ, hwinv⟩ := not_or.1 hw
  have hunit := (isUnit_xiField_iff_notMem_poles hħ i hwξ).2 hwinv
  set w := u₀ + sgn t * (ħ * C.pairing i k / 2) with hwdef
  obtain ⟨P, K, h, hP⟩ := exists_isPoleBound
    (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] Module.End ℂ V)
  have hwP : w ∉ P i := fun hwi => hwξ <| by
    have h1 := (hP i).subset (Finset.mem_coe.2 hwi)
    obtain ⟨r, hr⟩ := Set.mem_iUnion.1 h1
    rw [xiPoles, RationalSeries.poles_const_smul hħ]
    exact h.poles_xSeq_subset_poles_xiSeq r i hr
  rw [xiField_eq_xiVal h i hwP] at hunit
  rw [xPoles, RationalSeries.poles_const_smul hħ] at hu
  have huP : u₀ ∈ P k := (h s k).poles_subset hu
  set M := xPart (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] Module.End ℂ V) P K s k u₀
  have hM : ∀ n l, K ≤ l + n → M l = 0 := by
    intro n
    induction n with
    | zero => exact fun l hl => part_eq_zero fun _ => by omega
    | succ n ih =>
      intro l hl
      have hl1 : M (l + 1) = 0 := ih (l + 1) (by omega)
      have hb : sgn s * shift C ħ i k ≠ 0 := by
        refine mul_ne_zero (by cases s <;> simp [sgn]) (div_ne_zero (mul_ne_zero hħ ?_) two_ne_zero)
        rw [CartanDatum.pairing]
        exact_mod_cast mul_ne_zero (Nat.cast_ne_zero.2 (C.d_pos i).ne') hik
      have key := h.xiVal_mul_xPart s i k hwP huP l
      change _ * (_ • M l - M (l + 1)) = (_ • M l - M (l + 1)) * _ at key
      have hwu : w - u₀ = sgn t * shift C ħ i k := by
        rw [hwdef, shift]
        ring
      rw [hl1, sub_zero, sub_zero, hwu, mul_smul_comm, smul_mul_assoc] at key
      by_cases hts : t = s
      · subst hts
        rw [sub_self, zero_smul, eq_comm, smul_eq_zero] at key
        exact hunit.mul_left_eq_zero.1
          (key.resolve_left fun h0 => hb (by linear_combination h0 / 2))
      · have hsgn : sgn t = -sgn s := by
          cases s <;> cases t <;> simp_all [sgn]
        rw [hsgn, neg_mul, neg_add_cancel, zero_smul, smul_eq_zero] at key
        exact hunit.mul_right_eq_zero.1
          (key.resolve_left fun h0 => hb (by linear_combination -h0 / 2))
  exact (h s k).notMem_poles (fun l => hM K l (by omega)) hu

end QuantumGroup.Yangian.CurrentPoles

end
