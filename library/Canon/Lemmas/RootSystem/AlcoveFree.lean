/-
The Weyl alcove meets every orbit of the group of the linkage relation at most once, freely.
-/
import Canon.Lemmas.RootSystem.Voronoi

/-!
# The Weyl alcove is a free fundamental domain

Let `C` be the Cartan datum of a simple Lie algebra and `ℓ` a natural number.  The group of the
linkage relation at `ℓ` consists of the maps `z ↦ w z + ∑ i, c i • α_i` of the weight lattice,
with `w` in the Weyl group and `ℓ ∣ c i * d i` for all `i`; its lattice of translations is stable
under the Weyl group (`exists_apply_toWeight_eq_of_dvd`).

If such a map sends `x + ρ` to `y + ρ` for two weights `x`, `y` of the Weyl alcove `C.alcove ℓ`,
then it is the identity: `w = 1` and the translation is zero
(`IsSimple.eq_one_and_toWeight_eq_zero_of_mem_alcove`).  Indeed `x + ρ` and `y + ρ` are both
shortest in their classes modulo the lattice of translations, strictly
(`IsSimple.two_mul_form_add_rootNorm_pos`), so the translation is zero; and two strictly
dominant weights conjugate under the Weyl group are equal, by an element that is the identity.
This covers both cases of the alcove.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- **The Weyl alcove is a free fundamental domain.**  Let `x`, `y` be weights of the Weyl
alcove at `ℓ` of the Cartan datum of a simple Lie algebra.  If `y + ρ = w (x + ρ) + ∑ i, c i • α_i`
for an element `w` of the Weyl group and integers `c i` with `ℓ ∣ c i * d i`, then `w = 1` and
the translation is zero; in particular `y = x`. -/
theorem IsSimple.eq_one_and_toWeight_eq_zero_of_mem_alcove (hC : C.IsSimple) {ℓ : ℕ}
    {x y : I → ℤ} {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ C.weylGroup) {c : I → ℤ}
    (hc : ∀ i, (ℓ : ℤ) ∣ c i * (C.d i : ℤ)) (h : y + C.rho = w (x + C.rho) + C.toWeight c)
    (hx : x ∈ C.alcove ℓ) (hy : y ∈ C.alcove ℓ) : w = 1 ∧ C.toWeight c = 0 := by
  have hfin := hC.1
  have hX : ∀ i, 0 < (x + C.rho) i := fun i =>
    add_pos_of_nonneg_of_pos (C.isDominant_of_mem_alcove hx i) one_pos
  have hY : ∀ i, 0 < (y + C.rho) i := fun i =>
    add_pos_of_nonneg_of_pos (C.isDominant_of_mem_alcove hy i) one_pos
  -- `w (x + ρ) = x + ρ - ν'` with `ν'` of defect zero
  obtain ⟨ν', hν', hd'⟩ := C.exists_apply_sub_toWeight hw (x + C.rho) 0
  rw [toWeight_zero, sub_zero] at hν'
  rw [defect_zero] at hd'
  have hYX : y + C.rho = x + C.rho - C.toWeight (ν' - c) := by
    rw [h, hν', toWeight_sub]
    abel
  -- the translation transported by `w⁻¹`
  obtain ⟨c', hc', hcw⟩ := C.exists_apply_toWeight_eq_of_dvd (inv_mem hw) hc
  obtain ⟨ν'', hν'', hd''⟩ := C.exists_apply_sub_toWeight (inv_mem hw) (x + C.rho) (ν' - c)
  have hc'ν : c' = -ν'' := by
    apply hfin.toWeight_injective
    have h1 : w⁻¹ (y + C.rho) = x + C.rho + C.toWeight c' := by
      rw [h, map_add, hcw]
      congr 1
      exact w.symm_apply_apply _
    rw [← hYX, h1] at hν''
    rw [toWeight_neg]
    linear_combination hν''
  -- the two bounds on the defect of `ν' - c`
  have h1 : 0 ≤ C.defect (x + C.rho) (ν' - c) := by
    have h2 := hC.zero_le_two_mul_form_add_rootNorm hy (c := -c) fun i => by
      rw [Pi.neg_apply, neg_mul]
      exact (dvd_neg).mpr (hc i)
    rw [hYX, form_neg_left, rootNorm_neg, form_sub_right, toWeight_sub, form_sub_right] at h2
    rw [defect, form_sub_left, rootNorm_sub]
    rw [defect] at hd'
    rw [C.form_toWeight_comm ν' c]
    have h3 : C.form c (C.toWeight c) = C.rootNorm c := rfl
    linarith
  have h2 : c' = 0 := by
    by_contra hc0
    have h3 := hC.two_mul_form_add_rootNorm_pos hx hc' hc0
    rw [hc'ν, form_neg_left, rootNorm_neg] at h3
    rw [← hd'', defect] at h1
    linarith
  have hc0 : C.toWeight c = 0 := by
    rw [h2, toWeight_zero] at hcw
    have h3 : w (w⁻¹ (C.toWeight c)) = C.toWeight c := w.apply_symm_apply _
    rw [hcw, map_zero] at h3
    exact h3.symm
  refine ⟨?_, hc0⟩
  -- two strictly dominant weights conjugate under the Weyl group
  rw [hc0, add_zero] at h
  obtain ⟨μ, hμ, hwX⟩ := hfin.weylLowers (x + C.rho) (fun i => (hX i).le) w hw
  obtain ⟨μ', hμ', hwY⟩ := hfin.weylLowers (y + C.rho) (fun i => (hY i).le) w⁻¹ (inv_mem hw)
  have h3 : w⁻¹ (y + C.rho) = x + C.rho := by
    rw [h]
    exact w.symm_apply_apply _
  have h4 : C.toWeight (μ + μ') = C.toWeight 0 := by
    rw [toWeight_add, toWeight_zero]
    rw [h3, h, hwX] at hwY
    linear_combination hwY
  have h5 : μ + μ' = 0 := hfin.toWeight_injective h4
  have hμ0 : μ = 0 := by
    funext i
    have h6 := hμ i
    have h7 := hμ' i
    have h8 := congrFun h5 i
    simp only [Pi.add_apply, Pi.zero_apply] at h6 h7 h8
    simp only [Pi.zero_apply]
    omega
  rw [hμ0, toWeight_zero, sub_zero] at hwX
  exact eq_one_of_apply_eq hfin hfin.weylLowers hw hX hwX

end CartanDatum

end QuantumGroup
