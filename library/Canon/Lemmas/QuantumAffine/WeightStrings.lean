import Canon.Lemmas.QuantumGroup.QNumber
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.GroupTheory.OrderOfElement

/-!
# Strings of weight spaces

Two operators that raise and lower the weight by `α` and whose commutator is `[⟨μ, α^∨⟩]` on the
weight `μ`, on independent weight spaces of a finite-dimensional space: weight spaces of opposite
pairing along `α` have the same dimension and images of the lowering operator meet no highest
vector.

## Main statements

* `QuantumAffine.WeightString.finrank_reflect`.
* `QuantumAffine.WeightString.lower_eq_zero_of_raise_lower`.
* `QuantumAffine.WeightString.lower_ne_zero`.
-/

open Module QuantumGroup

namespace QuantumAffine

variable {K V P : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup P]

/-- A parameter that is not a root of unity differs from its inverse. -/
theorem sub_inv_ne_zero_of_not_isOfFinOrder {v : Kˣ} (hv : ¬ IsOfFinOrder v) :
    (v : K) - (v : K)⁻¹ ≠ 0 := fun h => hv <| by
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, Units.ext ?_⟩
  push_cast
  rw [sub_eq_zero] at h
  rw [pow_two]
  nth_rewrite 1 [h]
  exact inv_mul_cancel₀ v.ne_zero

/-- Quantum integers vanish only at zero when `v` is not a root of unity. -/
theorem qInt_ne_zero {v : Kˣ} (hv : ¬ IsOfFinOrder v) {n : ℤ} (hn : n ≠ 0) : qInt v n ≠ 0 := by
  intro h
  have h1 := sub_inv_mul_qInt v n
  rw [h, mul_zero, eq_comm, sub_eq_zero] at h1
  have := injective_zpow_iff_not_isOfFinOrder.2 hv (Units.ext h1)
  omega

/-- The recursion of the products of two quantum integers along a string. -/
theorem qInt_succ_mul_add {v : Kˣ} (hv : (v : K) - (v : K)⁻¹ ≠ 0) (N : ℤ) (p : ℕ) :
    qInt v ((p : ℤ) + 1) * qInt v (N + p) + qInt v (N + (p + 1 : ℕ) • (2 : ℤ)) =
      qInt v (((p + 1 : ℕ) : ℤ) + 1) * qInt v (N + (p + 1 : ℕ)) := by
  have hv' : (v : K) - ((v⁻¹ : Kˣ) : K) ≠ 0 := by rwa [Units.val_inv_eq_inv_val]
  refine mul_left_cancel₀ (mul_ne_zero hv' hv') ?_
  have e : ∀ a b : ℤ, ((v ^ a : Kˣ) : K) * ((v ^ b : Kˣ) : K) = ((v ^ (a + b) : Kˣ) : K) :=
    fun a b => (val_zpow_add v a b).symm
  have e1 : ((v : K) - ((v⁻¹ : Kˣ) : K)) =
      ((v ^ (1 : ℤ) : Kˣ) : K) - ((v ^ (-1 : ℤ) : Kˣ) : K) := by
    simp
  calc _ = (((v : K) - ((v⁻¹ : Kˣ) : K)) * qInt v ((p : ℤ) + 1)) *
        (((v : K) - ((v⁻¹ : Kˣ) : K)) * qInt v (N + p)) + ((v : K) - ((v⁻¹ : Kˣ) : K)) *
        (((v : K) - ((v⁻¹ : Kˣ) : K)) * qInt v (N + (p + 1 : ℕ) • (2 : ℤ))) := by ring
    _ = (((v : K) - ((v⁻¹ : Kˣ) : K)) * qInt v (((p + 1 : ℕ) : ℤ) + 1)) *
        (((v : K) - ((v⁻¹ : Kˣ) : K)) * qInt v (N + (p + 1 : ℕ))) := by
      simp only [sub_inv_mul_qInt]
      simp only [e1, sub_mul, mul_sub, e, nsmul_eq_mul]
      push_cast
      ring_nf
    _ = _ := by ring

/-- A vector of a weight space that a power of an operator kills and the operator does not. -/
theorem exists_pow_succ_eq_zero {G : End K V} {x : V} (hx : x ≠ 0) (h : ∃ n, (G ^ n) x = 0) :
    ∃ p, (G ^ p) x ≠ 0 ∧ (G ^ (p + 1)) x = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨n, hn⟩ := h
  have : ∀ p, (G ^ p) x ≠ 0 := fun p => by
    induction p with
    | zero => simpa using hx
    | succ p ih => exact hcon p ih
  exact this n hn

omit [AddCommGroup P] in
/-- In a finite-dimensional space an operator that moves independent spaces along an injective
sequence kills a power of each of their vectors. -/
theorem exists_pow_eq_zero_of_iSupIndep [FiniteDimensional K V] {W : P → Submodule K V}
    (hW : iSupIndep W) {T : End K V} {x : V} {c : ℕ → P} (hc : Function.Injective c)
    (hmem : ∀ n, (T ^ n) x ∈ W (c n)) : ∃ n, (T ^ n) x = 0 := by
  by_contra h
  push Not at h
  refine Set.infinite_univ (α := ℕ) ?_
  refine ((WellFoundedGT.finite_ne_bot_of_iSupIndep hW).preimage hc.injOn).subset fun n _ hb => ?_
  exact h n ((Submodule.eq_bot_iff _).1 hb _ (hmem n))

/-- Locally nilpotent operators `E`, `F` moving the independent weight spaces `W` by `±α`, with
the commutator of a quantum `sl₂` of parameter `v` in which the pairing with the coroot is `ev`. -/
structure WeightString (v : Kˣ) (W : P → Submodule K V) (α : P) (ev : P →+ ℤ)
    (E F : End K V) : Prop where
  /-- The weight spaces are independent. -/
  indep : iSupIndep W
  /-- The pairing of the root with its coroot. -/
  ev_root : ev α = 2
  /-- The first operator raises the weight. -/
  raise_mem : ∀ μ, ∀ x ∈ W μ, E x ∈ W (μ + α)
  /-- The second operator lowers the weight. -/
  lower_mem : ∀ μ, ∀ x ∈ W μ, F x ∈ W (μ - α)
  /-- The commutator on a weight space. -/
  comm : ∀ μ, ∀ x ∈ W μ, E (F x) - F (E x) = qInt v (ev μ) • x
  /-- A power of the raising operator kills each weight vector. -/
  raise_nilpotent : ∀ μ, ∀ x ∈ W μ, ∃ n, (E ^ n) x = 0
  /-- A power of the lowering operator kills each weight vector. -/
  lower_nilpotent : ∀ μ, ∀ x ∈ W μ, ∃ n, (F ^ n) x = 0

namespace WeightString

variable {v : Kˣ} {W : P → Submodule K V} {α : P} {ev : P →+ ℤ} {E F : End K V}
  (S : WeightString v W α ev E F)
include S

/-- The same with the roles of the operators exchanged. -/
theorem symm : WeightString v W (-α) (-ev) F E where
  indep := S.indep
  ev_root := by simp [S.ev_root]
  raise_mem μ x hx := by simpa [← sub_eq_add_neg] using S.lower_mem μ x hx
  lower_mem μ x hx := by simpa using S.raise_mem μ x hx
  comm μ x hx := by
    rw [AddMonoidHom.neg_apply, qInt_neg, neg_smul, ← S.comm μ x hx, neg_sub]
  raise_nilpotent := S.lower_nilpotent
  lower_nilpotent := S.raise_nilpotent

/-- Iterates of the raising operator. -/
theorem raise_pow_mem (n : ℕ) {μ : P} {x : V} (hx : x ∈ W μ) : (E ^ n) x ∈ W (μ + n • α) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', End.mul_apply, succ_nsmul, ← add_assoc]
    exact S.raise_mem _ _ ih

/-- Moving a power of the raising operator past the lowering one. -/
theorem raise_pow_lower (hv : (v : K) - (v : K)⁻¹ ≠ 0) (p : ℕ) {μ : P} {x : V} (hx : x ∈ W μ) :
    (E ^ (p + 1)) (F x) - F ((E ^ (p + 1)) x) =
      (qInt v ((p : ℤ) + 1) * qInt v (ev μ + p)) • (E ^ p) x := by
  induction p with
  | zero => simpa using S.comm μ x hx
  | succ p ih =>
    have hc := S.comm _ _ (S.raise_pow_mem (p + 1) hx)
    rw [map_add, map_nsmul, S.ev_root, ← End.mul_apply E (E ^ (p + 1)) x, ← pow_succ'] at hc
    have key := qInt_succ_mul_add hv (ev μ) p
    have hE : (E ^ (p + 1 + 1)) (F x) = E (F ((E ^ (p + 1)) x)) +
        (qInt v ((p : ℤ) + 1) * qInt v (ev μ + p)) • (E ^ (p + 1)) x := by
      rw [pow_succ' E (p + 1), End.mul_apply, sub_eq_iff_eq_add'.1 ih, map_add, map_smul,
        ← End.mul_apply E (E ^ p), ← pow_succ']
    rw [hE, sub_eq_iff_eq_add'.1 hc, add_assoc, add_sub_cancel_left, ← add_smul,
      add_comm (qInt v (ev μ + _)), key]

/-- A highest vector has nonnegative pairing, and its string has length the pairing. -/
theorem ev_nonneg_of_raise_eq_zero (hv : ¬ IsOfFinOrder v) {μ : P} {x : V}
    (hx : x ∈ W μ) (hx0 : x ≠ 0) (hE : E x = 0) :
    ∃ n : ℕ, ev μ = n ∧ (F ^ n) x ≠ 0 ∧ (F ^ (n + 1)) x = 0 := by
  have hv' := sub_inv_ne_zero_of_not_isOfFinOrder hv
  obtain ⟨p, hp, hp1⟩ := exists_pow_succ_eq_zero (G := F) hx0 (S.lower_nilpotent μ x hx)
  refine ⟨p, ?_, hp, hp1⟩
  have h := S.symm.raise_pow_lower hv' p hx
  rw [hE, map_zero, hp1, map_zero, sub_zero, eq_comm, smul_eq_zero] at h
  rcases mul_eq_zero.1 (h.resolve_right hp) with h | h
  · exact absurd h (qInt_ne_zero hv (by omega))
  · by_contra hne
    exact qInt_ne_zero hv (by simp; omega) h

/-- The image of the lowering operator contains no highest vector. -/
theorem lower_eq_zero_of_raise_lower (hv : ¬ IsOfFinOrder v) {μ : P}
    {x : V} (hx : x ∈ W μ) (h : E (F x) = 0) : F x = 0 := by
  have hv' := sub_inv_ne_zero_of_not_isOfFinOrder hv
  by_contra hF
  obtain ⟨n, hn, -, -⟩ := S.ev_nonneg_of_raise_eq_zero hv (S.lower_mem μ x hx) hF h
  rw [map_sub, S.ev_root] at hn
  have hx0 : x ≠ 0 := fun h0 => hF (by rw [h0, map_zero])
  obtain ⟨p, hp, hp1⟩ := exists_pow_succ_eq_zero (G := E) hx0 (S.raise_nilpotent μ x hx)
  have hz : (E ^ (p + 1)) (F x) = 0 := by rw [pow_succ, End.mul_apply, h, map_zero]
  have h' := S.raise_pow_lower hv' p hx
  rw [hz, hp1, map_zero, sub_zero, eq_comm, smul_eq_zero] at h'
  rcases mul_eq_zero.1 (h'.resolve_right hp) with h | h
  · exact qInt_ne_zero hv (by omega) h
  · exact qInt_ne_zero hv (by omega) h

/-- A weight space of dimension one with a nonzero one below it is moved down. -/
theorem lower_ne_zero (hv : ¬ IsOfFinOrder v) {μ : P} [Module.Finite K (W μ)] {a : V}
    (ha : a ∈ W μ) (ha0 : a ≠ 0) (hdim : finrank K (W μ) ≤ 1) (hne : W (μ - α) ≠ ⊥) : F a ≠ 0 := by
  intro hFa
  obtain ⟨n, hn, -, -⟩ := S.symm.ev_nonneg_of_raise_eq_zero hv ha ha0 hFa
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hmem : E u ∈ W μ := by simpa using S.raise_mem _ u hu
  have hspan : W μ = Submodule.span K {a} :=
    (Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).2 ha)
      (by rwa [finrank_span_singleton ha0])).symm
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hspan ▸ hmem)
  have hEu : E u = 0 := by
    refine S.symm.lower_eq_zero_of_raise_lower hv hu ?_
    rw [← hc, map_smul, hFa, smul_zero]
  obtain ⟨m, hm, -, -⟩ := S.ev_nonneg_of_raise_eq_zero hv hu hu0 hEu
  rw [map_sub, S.ev_root] at hm
  rw [AddMonoidHom.neg_apply] at hn
  omega

/-- A power of the lowering operator is injective on a weight space of nonnegative pairing. -/
theorem eq_zero_of_lower_pow_eq_zero (hv : ¬ IsOfFinOrder v) :
    ∀ (p : ℕ) {μ : P} {x : V} {n : ℕ}, x ∈ W μ → (E ^ p) x = 0 → ev μ = n → (F ^ n) x = 0 →
      x = 0 := by
  intro p
  induction p with
  | zero => exact fun _ h _ _ => h
  | succ p ih =>
    intro μ x n hx hp hn hF
    by_contra hx0
    by_cases hE : E x = 0
    · obtain ⟨m, hm, hm1, -⟩ := S.ev_nonneg_of_raise_eq_zero hv hx hx0 hE
      obtain rfl : m = n := by omega
      exact hm1 hF
    refine hE (ih (n := n + 2) (S.raise_mem μ x hx) ?_ ?_ ?_)
    · rw [← End.mul_apply, ← pow_succ, hp]
    · rw [map_add, S.ev_root, hn]; push_cast; ring
    · have hv' := sub_inv_ne_zero_of_not_isOfFinOrder hv
      have h1 : (F ^ (n + 1)) x = 0 := by rw [pow_succ', End.mul_apply, hF, map_zero]
      have h2 : (F ^ (n + 1 + 1)) x = 0 := by rw [pow_succ', End.mul_apply, h1, map_zero]
      have h := S.symm.raise_pow_lower hv' (n + 1) hx
      rwa [h1, smul_zero, h2, map_zero, sub_zero] at h

/-- The dimension does not grow along the reflection of a weight. -/
theorem finrank_reflect_le (hv : ¬ IsOfFinOrder v) [∀ ν, Module.Finite K (W ν)] {μ : P}
    (hμ : 0 ≤ ev μ) : finrank K (W μ) ≤ finrank K (W (μ - ev μ • α)) := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hμ
  rw [hn, natCast_zsmul]
  have hmem : ∀ x : W μ, (F ^ n) (x : V) ∈ W (μ - n • α) := fun x => by
    simpa [← sub_eq_add_neg] using S.symm.raise_pow_mem n x.2
  refine LinearMap.finrank_le_finrank_of_injective
    (f := ((F ^ n).comp (W μ).subtype).codRestrict _ hmem) ((injective_iff_map_eq_zero _).2 ?_)
  intro x hx
  obtain ⟨p, hp⟩ := S.raise_nilpotent μ _ x.2
  exact Subtype.ext (S.eq_zero_of_lower_pow_eq_zero hv p x.2 hp hn (congrArg Subtype.val hx :))

/-- **Reflection symmetry**: reflected weights have weight spaces of the same dimension. -/
theorem finrank_reflect (hv : ¬ IsOfFinOrder v) [∀ ν, Module.Finite K (W ν)] (μ : P) :
    finrank K (W (μ - ev μ • α)) = finrank K (W μ) := by
  suffices h : ∀ ν, 0 ≤ ev ν → finrank K (W (ν - ev ν • α)) = finrank K (W ν) by
    rcases le_total 0 (ev μ) with h0 | h0
    · exact h μ h0
    · have hev : ev (μ - ev μ • α) = -ev μ := by
        rw [map_sub, map_zsmul, S.ev_root, smul_eq_mul]; ring
      have h' := h (μ - ev μ • α) (by omega)
      rw [hev, neg_smul, sub_neg_eq_add, sub_add_cancel] at h'
      exact h'.symm
  intro ν hν
  refine le_antisymm ?_ (S.finrank_reflect_le hv hν)
  have hev : (-ev) (ν - ev ν • α) = ev ν := by
    rw [AddMonoidHom.neg_apply, map_sub, map_zsmul, S.ev_root, smul_eq_mul]; ring
  have h := S.symm.finrank_reflect_le hv (μ := ν - ev ν • α) (hν.trans hev.ge)
  rwa [hev, smul_neg, sub_neg_eq_add, sub_add_cancel] at h

end WeightString

end QuantumAffine
