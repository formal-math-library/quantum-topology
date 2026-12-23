/-
Data of the braiding whose bicharacter passes to the weights modulo ℓ can be rewritten with a
root of ℓ-th power one.
-/
import Canon.QuantumGroup.LusztigRepBraiding
import Mathlib.Data.Complex.Basic

/-!
# Normalising the root of `q`

If `q^B` is trivial between `ℓ Λ` and `Λ`, for `ℓ` the order of `q`, then dividing the form and
the denominator by their common divisor `c` and raising the root to the power `c` gives data with
the same bicharacter whose root has `ℓ`-th power one.

* `ShortProofs.exists_qRoot_pow_eq_one`: such data.
-/

open QuantumGroup

namespace ShortProofs

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- If the bicharacter of `D` passes to the weights modulo `ℓ`, some data with the same
bicharacter and sign have a root of `ℓ`-th power one. -/
theorem exists_qRoot_pow_eq_one (D : RibbonDatum G ℂ q)
    (h : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) :
    ∃ D' : RibbonDatum G ℂ q, D'.qRoot ^ orderOf q = 1 ∧
      (∀ x y, D'.bicharacter x y = D.bicharacter x y) ∧ D'.parity = D.parity := by
  classical
  -- the subgroup of exponents spanned by the denominator and the values of the form
  let S : AddSubgroup ℤ :=
    AddSubgroup.closure ({D.denom} ∪ Set.range fun p : Λ × Λ => D.form p.1 p.2)
  obtain ⟨c, hc⟩ := Int.subgroup_cyclic S
  have hmem : c ∈ S := hc ▸ AddSubgroup.subset_closure rfl
  have hdvd : ∀ n ∈ S, c ∣ n := fun n hn => by
    rw [hc, AddSubgroup.mem_closure_singleton] at hn
    obtain ⟨k, rfl⟩ := hn
    exact ⟨k, by rw [smul_eq_mul, mul_comm]⟩
  have hd : c ∣ D.denom := hdvd _ (AddSubgroup.subset_closure (Or.inl rfl))
  have hf : ∀ x y, c ∣ D.form x y := fun x y =>
    hdvd _ (AddSubgroup.subset_closure (Or.inr ⟨(x, y), rfl⟩))
  have hc0 : c ≠ 0 := fun h0 => D.denom_ne_zero (by simpa [h0] using hd)
  have hS : ∀ n ∈ S, D.qRoot ^ ((orderOf q : ℤ) * n) = 1 := fun n hn => by
    induction hn using AddSubgroup.closure_induction with
    | mem m hm =>
      rcases hm with hm | ⟨⟨x, y⟩, rfl⟩
      · rw [Set.mem_singleton_iff] at hm
        rw [hm, mul_comm, zpow_mul, D.qRoot_zpow, zpow_natCast, pow_orderOf_eq_one]
      · have h1 := h x y
        rwa [RibbonDatum.bicharacter, map_nsmul, AddMonoidHom.nsmul_apply, nsmul_eq_mul] at h1
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add, zpow_add, ha, hb, mul_one]
    | neg a _ ha => rw [mul_neg, zpow_neg, ha, inv_one]
  refine ⟨{ denom := D.denom / c
            denom_ne_zero := fun h0 => D.denom_ne_zero (by
              rw [← Int.ediv_mul_cancel hd, h0, zero_mul])
            form := AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => D.form x y / c)
                (fun y y' => by rw [map_add]; exact Int.add_ediv_of_dvd_left (hf x y)))
              (fun x x' => AddMonoidHom.ext fun y => by
                simp only [AddMonoidHom.mk'_apply, map_add, AddMonoidHom.add_apply]
                exact Int.add_ediv_of_dvd_left (hf x y))
            form_symm := fun x y => by simp [D.form_symm x y]
            form_root := fun x i => by
              simp only [AddMonoidHom.mk'_apply, D.form_root]
              exact Int.mul_ediv_assoc' _ hd
            qRoot := D.qRoot ^ c
            qRoot_zpow := by rw [← zpow_mul, Int.mul_ediv_cancel' hd, D.qRoot_zpow]
            parity := D.parity
            parity_root := D.parity_root }, ?_, fun x y => ?_, rfl⟩
  · rw [← zpow_natCast, ← zpow_mul, mul_comm]
    exact hS c hmem
  · simp only [RibbonDatum.bicharacter, AddMonoidHom.mk'_apply]
    rw [← zpow_mul, Int.mul_ediv_cancel' (hf x y)]

end ShortProofs
