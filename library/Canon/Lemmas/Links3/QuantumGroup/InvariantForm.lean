import Canon.Lemmas.QuantumInvariant.WeightForm
import Canon.QuantumGroup.InvariantForm
import Canon.RootSystem.NormalizedForm

/-!
# Invariant forms of a realization and the normalized form

On the real span of the simple roots an invariant form of a realization of a Cartan datum is a
multiple of the normalized form, by the least symmetrizer.  If that is one, as for `𝔰𝔩₂`, the two
are equal.

## Main results

* `Published3.Links.InvariantForm.form_sum_root`
* `Published3.Links.InvariantForm.form_sum_root_of_iInf_eq_one`
-/

namespace Published3.Links.InvariantForm

open QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {h : Type*} [AddCommGroup h]
  [Module ℂ h] {Rz : Realization C h}

/-- On the real span of the simple roots an invariant form is the normalized form times the least
symmetrizer. -/
theorem form_sum_root (B : Rz.InvariantForm) (x y : I → ℝ) :
    B.form (∑ i, (x i : ℂ) • Rz.root i) (∑ i, (y i : ℂ) • Rz.root i) =
      ((⨅ k, C.d k : ℕ) : ℂ) * (C.normalizedForm x y : ℂ) := by
  rw [CartanDatum.normalizedForm, Matrix.toBilin'_apply]
  push_cast
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, B.form_root,
    Rz.root_coroot, smul_eq_mul, Finset.mul_sum, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : Nonempty I := ⟨i⟩
  have hm : ((⨅ k, C.d k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 C.iInf_d_pos.ne'
  push_cast
  field_simp

/-- If the least symmetrizer is one, the two forms are equal there. -/
theorem form_sum_root_of_iInf_eq_one (hC : ⨅ k, C.d k = 1) (B : Rz.InvariantForm) (x y : I → ℝ) :
    B.form (∑ i, (x i : ℂ) • Rz.root i) (∑ i, (y i : ℂ) • Rz.root i) =
      (C.normalizedForm x y : ℂ) := by
  rw [form_sum_root, hC, Nat.cast_one, one_mul]

end Published3.Links.InvariantForm
