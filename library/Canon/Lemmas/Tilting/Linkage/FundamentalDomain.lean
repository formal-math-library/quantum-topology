/-
Uniqueness in the fundamental domain of the linkage relation: a dominant weight below a weight
of the Weyl alcove and linked to it is that weight.
-/
import Canon.Lemmas.RootSystem.Voronoi
import Canon.Lemmas.Tilting.Linkage.Separation
import Canon.Lemmas.Tilting.Representation

/-!
# The Weyl alcove meets a linkage class below one of its weights once

Let `C` be the Cartan datum of a simple Lie algebra and `ℓ` a natural number.  Two weights `x`,
`y` are linked at `ℓ` when `y + ρ = w (x + ρ) + γ` for an element `w` of the Weyl group and an
element `γ = ∑ i, c i • α_i` of the root lattice with `ℓ ∣ c i * d i`
(`QuantumGroup.CartanDatum.IsLinkedAt`).

* `QuantumGroup.CartanDatum.IsLinkedAt.eq_of_mem_alcove`: a dominant weight `y` that is linked
  to a weight `x` of the Weyl alcove at `ℓ` and lies below it is `x`, in both cases of the
  alcove.

The proof compares square lengths.  The alcove lies in the Voronoi cell of the lattice of
translations (`QuantumGroup.CartanDatum.IsSimple.zero_le_two_mul_form_add_rootNorm`), so
`w⁻¹ (y + ρ) = x + ρ + w⁻¹ γ` is at least as long as `x + ρ`; the Weyl group preserves lengths;
and `y + ρ = x + ρ - β`, with `β` a sum of simple roots and `y + ρ` strictly dominant, is
shorter than `x + ρ` unless `β = 0`.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- **Uniqueness in the fundamental domain.**  A dominant weight that is linked to a weight `x`
of the Weyl alcove and lies below it is `x`.  Both cases of the alcove: bounded by the highest
short root when `ℓ` is prime to the lacing number, and by the highest root at `ℓ / d` when the
lacing number `d` divides `ℓ`.

The proof compares square lengths: for `λ = x + ρ` and `μ = y + ρ = w λ + γ`, with `γ` in the
lattice of translations, the weight `w⁻¹ μ = λ + w⁻¹ γ` is at least as long as `λ`, because the
alcove lies in the Voronoi cell of the lattice, while `μ = λ - β` with `β` a sum of simple
roots and `μ` strictly dominant is at most as long as `λ`, with equality only for `β = 0`. -/
theorem IsLinkedAt.eq_of_mem_alcove (hC : C.IsSimple) {ℓ : ℕ} {x y : I → ℤ}
    (h : C.IsLinkedAt ℓ x y) (hx : x ∈ C.alcove ℓ) (hy : C.IsDominant y)
    (hyx : x - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot)) : y = x := by
  obtain ⟨w, hw, c, hc, hwc⟩ := h
  obtain ⟨β, hβ, hxy⟩ := C.mem_closure_range_simpleRoot_iff.mp hyx
  have hfin : C.IsFiniteType := hC.1
  have hw' : w⁻¹ ∈ C.weylGroup := inv_mem hw
  obtain ⟨c', hc', hwc'⟩ := C.exists_apply_toWeight_eq_of_dvd hw' hc
  obtain ⟨ν, hν, hdef⟩ := C.exists_apply_sub_toWeight hw' (y + C.rho) 0
  rw [toWeight_zero, sub_zero] at hν
  rw [defect_zero, defect] at hdef
  -- `w⁻¹ (y + ρ) = x + ρ + γ'` with `γ'` in the lattice of translations
  have h1 : w⁻¹ (y + C.rho) = x + C.rho + C.toWeight c' := by
    rw [hwc, map_add, hwc', ← LinearEquiv.mul_apply, inv_mul_cancel]
    rfl
  have h2 : c' = -(β + ν) := by
    apply hfin.toWeight_injective
    rw [toWeight_neg, toWeight_add, ← hxy]
    have h3 : x + C.rho + C.toWeight c' = y + C.rho - C.toWeight ν := h1.symm.trans hν
    linear_combination (exp := 1) h3
  have hV := hC.zero_le_two_mul_form_add_rootNorm hx hc'
  have hxρ : x + C.rho = y + C.rho + C.toWeight β := by
    rw [← hxy]
    abel
  have h3 : 2 * C.form c' (x + C.rho) + C.rootNorm c' =
      -(2 * C.form β (y + C.rho) + C.rootNorm β) := by
    have h5 : C.form ν (C.toWeight β) = C.form β (C.toWeight ν) := C.form_toWeight_comm ν β
    have h6 : C.form β (C.toWeight β) = C.rootNorm β := rfl
    rw [form_add_right] at hdef
    rw [h2, hxρ]
    simp only [rootNorm_neg, rootNorm_add, form_neg_left, form_add_left, form_add_right, h5, h6]
    linarith
  have h4 : 0 ≤ C.form β (y + C.rho) :=
    C.form_nonneg hβ fun i => add_nonneg (hy i) zero_le_one
  have h5 := hfin.rootNorm_nonneg β
  have h6 : β = 0 := hfin.eq_zero_of_rootNorm_eq_zero (by linarith)
  rw [h6, toWeight_zero, sub_eq_zero] at hxy
  exact hxy.symm

end CartanDatum

end QuantumGroup
