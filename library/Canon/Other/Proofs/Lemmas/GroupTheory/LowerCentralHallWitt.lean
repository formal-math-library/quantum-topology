import Canon.Other.Proofs.Lemmas.GroupTheory.LowerCentralLie

/-!
# The Hall–Witt identity in the graded group of the lower central series

The cyclic product of a triple commutator lies one term deeper than its weight, and modulo that
term a commutator depends on each entry only modulo the next term.

## Main results

* `commutatorElement_congr_lowerCentralSeries`: the commutator of two classes;
* `commutator_hallWitt`: the Jacobi identity as a cyclic product.
-/

namespace Canon

open scoped commutatorElement

variable {G : Type*} [Group G]

/-- Modulo the term after its weight, a commutator depends on each entry only modulo the next
term. -/
theorem commutatorElement_congr_lowerCentralSeries {i j : ℕ} {a a' b b' : G}
    (ha : a ∈ Subgroup.lowerCentralSeries ⊤ i) (hb : b ∈ Subgroup.lowerCentralSeries ⊤ j)
    (haa : a' * a⁻¹ ∈ Subgroup.lowerCentralSeries ⊤ (i + 1))
    (hbb : b' * b⁻¹ ∈ Subgroup.lowerCentralSeries ⊤ (j + 1)) :
    ⁅a', b'⁆ * ⁅a, b⁆⁻¹ ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup G) (i + j + 2) := by
  set K := Subgroup.lowerCentralSeries (⊤ : Subgroup G) (i + j + 2)
  have hcomm : ∀ {p q : ℕ} {x y : G}, x ∈ Subgroup.lowerCentralSeries ⊤ p →
      y ∈ Subgroup.lowerCentralSeries ⊤ q → i + j + 2 ≤ p + q + 1 →
      Commute (QuotientGroup.mk' K x) (QuotientGroup.mk' K y) := fun hx hy hle => by
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    exact commutator_mem_lowerCentralSeries hx hy hle
  obtain ⟨u, hu, rfl⟩ : ∃ u, u ∈ Subgroup.lowerCentralSeries ⊤ (i + 1) ∧ a' = u * a :=
    ⟨_, haa, by group⟩
  obtain ⟨v, hv, rfl⟩ : ∃ v, v ∈ Subgroup.lowerCentralSeries ⊤ (j + 1) ∧ b' = v * b :=
    ⟨_, hbb, by group⟩
  have hab := commutator_mem_lowerCentralSeries ha hb le_rfl
  have cub := hcomm hu hb (by omega)
  have cva := hcomm hv ha (by omega)
  have cuv := hcomm hu hv (by omega)
  have cup := hcomm hu hab (by omega)
  have cvp := hcomm hv hab (by omega)
  rw [← QuotientGroup.eq_one_iff (N := K), ← QuotientGroup.mk'_apply, map_mul, map_inv,
    map_commutatorElement, map_commutatorElement, map_mul, map_mul, mul_inv_eq_one]
  rw [map_commutatorElement] at cup cvp
  set U := QuotientGroup.mk' K u
  set V := QuotientGroup.mk' K v
  set A := QuotientGroup.mk' K a
  set B := QuotientGroup.mk' K b
  have e : ⁅U * A, V * B⁆ = U * A * V * B * A⁻¹ * U⁻¹ * B⁻¹ * V⁻¹ := by
    simp only [commutatorElement_def]; group
  calc ⁅U * A, V * B⁆ = U * A * V * B * A⁻¹ * U⁻¹ * B⁻¹ * V⁻¹ := e
    _ = U * (A * V) * B * A⁻¹ * (U⁻¹ * B⁻¹) * V⁻¹ := by group
    _ = U * (V * A) * B * A⁻¹ * (B⁻¹ * U⁻¹) * V⁻¹ := by rw [cva.symm.eq, cub.inv_inv.eq]
    _ = U * V * ⁅A, B⁆ * (V * U)⁻¹ := by simp only [commutatorElement_def]; group
    _ = ⁅A, B⁆ * (U * V) * (V * U)⁻¹ := by rw [(cup.mul_left cvp).eq]
    _ = ⁅A, B⁆ * (V * U) * (V * U)⁻¹ := by rw [cuv.eq]
    _ = ⁅A, B⁆ := mul_inv_cancel_right _ _

/-- The Jacobi identity in the graded group: the cyclic product of a triple commutator lies one
term deeper than its weight. -/
theorem commutator_hallWitt {i j l : ℕ} {a b c : G} (ha : a ∈ Subgroup.lowerCentralSeries ⊤ i)
    (hb : b ∈ Subgroup.lowerCentralSeries ⊤ j) (hc : c ∈ Subgroup.lowerCentralSeries ⊤ l) :
    ⁅⁅a, b⁆, c⁆ * ⁅⁅b, c⁆, a⁆ * ⁅⁅c, a⁆, b⁆ ∈
      Subgroup.lowerCentralSeries (⊤ : Subgroup G) (i + j + l + 3) := by
  set K := Subgroup.lowerCentralSeries (⊤ : Subgroup G) (i + j + l + 3)
  have hmove : ∀ {s q r : ℕ} {p x y : G}, p ∈ Subgroup.lowerCentralSeries ⊤ s →
      x ∈ Subgroup.lowerCentralSeries ⊤ q → y ∈ Subgroup.lowerCentralSeries ⊤ r →
      i + j + l + 3 ≤ s + q + r + 2 →
      QuotientGroup.mk' K ⁅p, x * y * x⁻¹⁆ = QuotientGroup.mk' K ⁅p, y⁆ := by
    intro s q r p x y hp hx hy hle
    have hd := commutator_mem_lowerCentralSeries hx hy le_rfl
    have h1 : QuotientGroup.mk' K ⁅p, ⁅x, y⁆⁆ = 1 := (QuotientGroup.eq_one_iff _).2
      (commutator_mem_lowerCentralSeries hp hd (by omega))
    have h2 : Commute (QuotientGroup.mk' K ⁅x, y⁆) (QuotientGroup.mk' K ⁅p, y⁆) := by
      rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
      exact commutator_mem_lowerCentralSeries hd
        (commutator_mem_lowerCentralSeries hp hy le_rfl) (by omega)
    rw [show ⁅p, x * y * x⁻¹⁆ = ⁅p, ⁅x, y⁆⁆ * (⁅x, y⁆ * ⁅p, y⁆ * ⁅x, y⁆⁻¹) by
      simp only [commutatorElement_def]; group, map_mul, map_mul, map_mul, map_inv, h1, one_mul,
      h2.eq, mul_inv_cancel_right]
  have hid : ⁅⁅a, b⁆, b * c * b⁻¹⁆ * ⁅⁅b, c⁆, c * a * c⁻¹⁆ * ⁅⁅c, a⁆, a * b * a⁻¹⁆ = 1 := by
    simp only [commutatorElement_def]; group
  rw [← QuotientGroup.eq_one_iff (N := K), ← QuotientGroup.mk'_apply, map_mul, map_mul,
    ← hmove (commutator_mem_lowerCentralSeries ha hb le_rfl) hb hc (by omega),
    ← hmove (commutator_mem_lowerCentralSeries hb hc le_rfl) hc ha (by omega),
    ← hmove (commutator_mem_lowerCentralSeries hc ha le_rfl) ha hb (by omega),
    ← map_mul, ← map_mul, hid, map_one]

end Canon
