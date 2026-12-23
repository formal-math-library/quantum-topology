/-
The weight idempotents of the finite-dimensional small quantum group.
-/
import Canon.Lemmas.StatementNotions.SmallHopf.Unimodular

/-!
# Weight idempotents of the small quantum group

The elements `K_μ` of the small quantum group have finite order, so a polynomial in them projects
every object of finite rank onto its weights that agree with a given weight modulo the order of `q`.

* `StatementNotions.SmallHopf.ext_weight`: elements that act alike on weight vectors are equal.
* `StatementNotions.SmallHopf.exists_weightIdempotent`: the idempotents.
-/

open QuantumGroup

namespace StatementNotions.SmallHopf

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The action of `K_μ` on a weight vector. -/
theorem rep_K_apply (V : FreeLusztigRep G ℂ q) (μ : Λ →+ ℤ) {y : Λ} {w : V.obj.V}
    (hw : w ∈ V.obj.weight y) : rep V (K G q μ) w = ((q ^ μ y : ℂˣ) : ℂ) • w :=
  V.obj.K_apply μ y w hw

/-- Elements that act alike on every weight vector are equal. -/
theorem ext_weight {a b : SmallHopf G q}
    (h : ∀ (V : FreeLusztigRep G ℂ q) (y : Λ), ∀ w ∈ V.obj.weight y, rep V a w = rep V b w) :
    a = b := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine (Ideal.Quotient.eq (I := kernel G q)).2 fun V ↦ ?_
  rw [Subalgebra.coe_sub, map_sub, sub_eq_zero]
  refine LinearMap.ext fun v ↦ ?_
  have hv : v ∈ ⨆ x, V.obj.weight x := V.obj.iSup_weight ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem x v hv => exact h V x v hv
  | zero => rw [map_zero, map_zero]
  | add v w _ _ hv hw => rw [map_add, map_add, hv, hw]

variable [hq : Fact (G.IsFrobeniusOrder q)]

/-- The idempotent of the weights on which `K_μ` acts as on the weight `x`. -/
theorem exists_isolate (μ : Λ →+ ℤ) (x : Λ) : ∃ p : SmallHopf G q,
    ∀ (V : FreeLusztigRep G ℂ q) (y : Λ), ∀ w ∈ V.obj.weight y,
      rep V p w = (if q ^ μ y = q ^ μ x then 1 else 0 : ℂ) • w := by
  refine ⟨(orderOf q : ℂ)⁻¹ • ∑ k ∈ Finset.range (orderOf q),
    (((q ^ (-μ x) : ℂˣ) : ℂ) • K G q μ) ^ k, fun V y w hw ↦ ?_⟩
  let z : ℂˣ := q ^ (-μ x + μ y)
  have h (k : ℕ) : rep V ((((q ^ (-μ x) : ℂˣ) : ℂ) • K G q μ) ^ k) w = (z : ℂ) ^ k • w := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply, ih, map_smul, map_smul, LinearMap.smul_apply,
        rep_K_apply V μ hw, smul_smul, smul_smul, pow_succ, mul_assoc, ← Units.val_mul, ← zpow_add]
  have hz : z = 1 ↔ q ^ μ y = q ^ μ x := by
    rw [show z = _ from zpow_add .., mul_eq_one_iff_inv_eq, zpow_neg, inv_inv, eq_comm]
  have h0 : (orderOf q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.zero_lt_one.trans hq.1.one_lt).ne'
  rw [map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply,
    Finset.sum_congr rfl fun k _ ↦ h k, ← Finset.sum_smul, smul_smul]
  congr 1
  split_ifs with hxy
  · simp [hz.2 hxy, h0]
  · have h1 : z ^ orderOf q = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, pow_orderOf_eq_one,
        one_zpow]
    have h2 := geom_sum_mul (z : ℂ) (orderOf q)
    rw [← Units.val_pow_eq_pow_val, h1, Units.val_one, sub_self] at h2
    rw [(mul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 fun h ↦ hxy (hz.1 (Units.ext h))), mul_zero]

/-- The idempotent of a weight modulo the order of `q`. -/
theorem exists_weightIdempotent (x : Λ) : ∃ p : SmallHopf G q, ∀ (V : FreeLusztigRep G ℂ q) (y : Λ),
    ∀ w ∈ V.obj.weight y,
      ((∀ μ : Λ →+ ℤ, q ^ μ y = q ^ μ x) → rep V p w = w) ∧
      ((∃ μ : Λ →+ ℤ, q ^ μ y ≠ q ^ μ x) → rep V p w = 0) := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := Λ →+ ℤ)
  choose p hp using fun μ : Λ →+ ℤ ↦ exists_isolate (G := G) (q := q) μ x
  have h (V : FreeLusztigRep G ℂ q) (y : Λ) (w) (hw : w ∈ V.obj.weight y) (l : List (Λ →+ ℤ)) :
      rep V (l.map p).prod w = (if ∀ μ ∈ l, q ^ μ y = q ^ μ x then 1 else 0 : ℂ) • w := by
    induction l with
    | nil => simp
    | cons μ l ih =>
      rw [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply, ih, map_smul, hp μ V y w hw,
        smul_smul, ite_zero_mul_ite_zero, one_mul]
      simp only [List.forall_mem_cons, and_comm]
  refine ⟨(s.toList.map p).prod, fun V y w hw ↦ ⟨fun hy ↦ ?_, fun ⟨μ, hμ⟩ ↦ ?_⟩⟩
  · rw [h V y w hw, if_pos fun μ _ ↦ hy μ, one_smul]
  · rw [h V y w hw, if_neg fun hy ↦ hμ ?_, zero_smul]
    have : μ ∈ Submodule.span ℤ (s : Set (Λ →+ ℤ)) := hs ▸ Submodule.mem_top
    clear hμ
    induction this using Submodule.span_induction with
    | mem μ hμ => exact hy μ (Finset.mem_toList.2 hμ)
    | zero => simp
    | add μ ν _ _ hμ hν =>
      rw [AddMonoidHom.add_apply, AddMonoidHom.add_apply, zpow_add, zpow_add, hμ, hν]
    | smul n μ _ hμ =>
      rw [AddMonoidHom.smul_apply, AddMonoidHom.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm n,
        mul_comm n, zpow_mul, zpow_mul, hμ]

end StatementNotions.SmallHopf
