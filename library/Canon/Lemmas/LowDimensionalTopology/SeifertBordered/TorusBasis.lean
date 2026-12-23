/-
Bases of boundary subgroups through the fibre.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Fibre
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Invariants

/-!
# Bases of boundary subgroups

A pair generating a conjugate of a boundary subgroup on which the circle and the fibre are
independent, with a power of the first element a power of the fibre, consists of the fibre up to
its sign and of the boundary circle up to its sign and powers of the fibre.

## Main results

* `LowDimensionalTopology.SeifertBordered.exists_periph_of_closure_eq`.
-/

namespace LowDimensionalTopology.SeifertBordered

variable {ε : Bool} {g r n : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ}

/-- **A basis of a boundary subgroup through the fibre.** -/
theorem exists_periph_of_closure_eq {j : Fin n}
    (hind : ∀ u v : ℤ, (periph j : BorderedGroup ε g n α β) ^ u * fibre ^ v = 1 → u = 0 ∧ v = 0)
    {c t y : BorderedGroup ε g n α β}
    (hgen : Subgroup.closure {c, t} =
      (peripheralSubgroup j).map (MulAut.conj y).toMonoidHom)
    {k m : ℤ} (hk : k ≠ 0) (hcm : c ^ k = fibre ^ m) :
    (c = fibre ∨ c = fibre⁻¹) ∧
      ∃ (a : ℤˣ) (b : ℤ), t = y * (periph j ^ (a : ℤ) * fibre ^ b) * y⁻¹ := by
  have hmem : ∀ z ∈ ({c, t} : Set _), ∃ p q : ℤ, z = y * (periph j ^ p * fibre ^ q) * y⁻¹ := by
    intro z hz
    have h := Subgroup.subset_closure (k := {c, t}) hz
    rw [SetLike.mem_coe, hgen] at h
    obtain ⟨u, hu, rfl⟩ := h
    obtain ⟨p, q, rfl⟩ := mem_peripheralSubgroup.1 hu
    exact ⟨p, q, rfl⟩
  obtain ⟨p, q, hc⟩ := hmem c (Or.inl rfl)
  obtain ⟨p', q', ht⟩ := hmem t (Or.inr rfl)
  have hcomm := commute_periph_fibre (ε := ε) (g := g) (α := α) (β := β) j
  have hmul : ∀ u v : ℤ, (periph j ^ p * fibre ^ q) ^ u * (periph j ^ p' * fibre ^ q') ^ v =
      periph j ^ (p * u + p' * v) * (fibre : BorderedGroup ε g n α β) ^ (q * u + q' * v) := by
    intro u v
    rw [(hcomm.zpow_zpow _ _).mul_zpow, (hcomm.zpow_zpow _ _).mul_zpow, ← zpow_mul, ← zpow_mul,
      ← zpow_mul, ← zpow_mul, zpow_add, zpow_add,
      (hcomm.zpow_zpow (p' * v) (q * u)).symm.mul_mul_mul_comm]
  -- every element of the boundary subgroup is a combination of the two
  have hspan : ∀ a b : ℤ, ∃ u v : ℤ, a = p * u + p' * v ∧ b = q * u + q' * v := by
    intro a b
    have h : y * (periph j ^ a * fibre ^ b) * y⁻¹ ∈ Subgroup.closure {c, t} := by
      rw [hgen]
      exact ⟨_, mem_peripheralSubgroup.2 ⟨a, b, rfl⟩, rfl⟩
    have hct : Commute c t := by
      rw [hc, ht]
      exact (Commute.mul_left
        (((Commute.refl _).zpow_zpow p p').mul_right (hcomm.zpow_zpow p q'))
        ((hcomm.symm.zpow_zpow q p').mul_right ((Commute.refl _).zpow_zpow q q'))).map
          (MulAut.conj y)
    obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, y * (periph j ^ a * fibre ^ b) * y⁻¹ = c ^ u * t ^ v := by
      generalize y * (periph j ^ a * fibre ^ b) * y⁻¹ = z at h
      induction h using Subgroup.closure_induction with
      | mem z hz =>
        rcases hz with rfl | rfl
        exacts [⟨1, 0, by simp⟩, ⟨0, 1, by simp⟩]
      | one => exact ⟨0, 0, by simp⟩
      | mul z z' _ _ hz hz' =>
        obtain ⟨u, v, rfl⟩ := hz
        obtain ⟨u', v', rfl⟩ := hz'
        refine ⟨u + u', v + v', ?_⟩
        rw [zpow_add, zpow_add, (hct.zpow_zpow u' v).symm.mul_mul_mul_comm]
      | inv z _ hz =>
        obtain ⟨u, v, rfl⟩ := hz
        exact ⟨-u, -v, by rw [zpow_neg, zpow_neg, (hct.zpow_zpow u v).eq, mul_inv_rev]⟩
    rw [hc, ht, conj_zpow, conj_zpow, conj_mul, mul_left_inj, mul_right_inj, hmul] at huv
    refine ⟨u, v, ?_⟩
    have h0 := hind (a - (p * u + p' * v)) (b - (q * u + q' * v)) (by
      rw [zpow_sub, zpow_sub, ((hcomm.zpow_zpow _ b).inv_left).mul_mul_mul_comm, ← mul_inv_rev,
        ← (hcomm.zpow_zpow (p * u + p' * v) (q * u + q' * v)).eq, huv, mul_inv_cancel])
    constructor <;> omega
  -- the first element has no exponent at the circle
  have hp : p = 0 := by
    have h1 : periph j ^ (p * k) * (fibre : BorderedGroup ε g n α β) ^ (q * k) =
        fibre ^ (((sign y⁻¹ : ℤˣ) : ℤ) * m) := by
      calc _ = (periph j ^ p * fibre ^ q) ^ k := by
            rw [(hcomm.zpow_zpow _ _).mul_zpow, ← zpow_mul, ← zpow_mul]
        _ = y⁻¹ * c ^ k * y⁻¹⁻¹ := by rw [hc, conj_zpow]; group
        _ = (y⁻¹ * fibre * y⁻¹⁻¹) ^ m := by rw [hcm, conj_zpow]
        _ = _ := by rw [conj_fibre_bordered, ← zpow_mul]
    have h0 := hind (p * k) (q * k - ((sign y⁻¹ : ℤˣ) : ℤ) * m) (by
      rw [zpow_sub, ← mul_assoc, h1, mul_inv_cancel])
    exact (mul_eq_zero.1 h0.1).resolve_right hk
  obtain ⟨u, v, h1, -⟩ := hspan 1 0
  obtain ⟨u', v', h2, h2'⟩ := hspan 0 1
  subst hp
  rw [zero_mul, zero_add] at h1 h2
  have hp' : IsUnit p' := IsUnit.of_mul_eq_one _ h1.symm
  have hv' : v' = 0 := (mul_eq_zero.1 h2.symm).resolve_left hp'.ne_zero
  subst hv'
  rw [mul_zero, add_zero] at h2'
  refine ⟨?_, hp'.unit, q', by rw [ht, hp'.unit_spec]⟩
  rw [hc, zpow_zero, one_mul, ← conj_zpow, conj_fibre_bordered, ← zpow_mul]
  rcases Int.units_eq_one_or (sign y) with hs | hs <;>
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h2'.symm with rfl | rfl <;> simp [hs]

end LowDimensionalTopology.SeifertBordered
