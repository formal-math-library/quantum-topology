/-
Band sums give a short curve in every piece.
-/
import Canon.Lemmas.NormalSurfaces.Conjugacy.Sweep.Twist.Laws

/-!
# Short curves from band sums

A curve off a multicurve that is short in a marking crosses some member of the family of the
marking, hence some band sum of this member along the multicurve.  That band sum is off the
multicurve, in the piece of the curve, and crosses the family little.

## Main results

* `NormalSurfaces.Conjugacy.TwistLaws.exists_short`: the short curve.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces.Conjugacy.TwistLaws

variable {A Γ : Type*} [Group A] [MulAction A Γ] {D : CurveData A Γ} {H : ℕ} {f : ℕ → ℕ}
  {d : Γ → Γ → Γ → ℤ}

/-- Every piece off a multicurve which is short in a marking has a short curve. -/
theorem exists_short (L : TwistLaws D H f d) {N : ℕ} {C : Finset Γ} {a : A} {c : Γ} (hH : H ≤ N)
    (hC : D.IsMulti C) (ha : ∀ x ∈ C, D.len a x ≤ N) (hc : D.Off C c) :
    ∃ e, D.Linked C c e ∧ D.len a e ≤ f^[7] N := by
  obtain ⟨y, hy, hcy⟩ := L.exists_mem_family a c
  obtain ⟨Z, -, hZ, hbound, hcross⟩ := L.exists_bands hC y
  obtain ⟨z, hz, hcz⟩ : ∃ z ∈ Z, D.inter c z ≠ 0 := by
    by_contra! h
    have hb := hcross c hc.1
    rw [Finset.sum_eq_zero h, Finset.sum_eq_zero fun x hx => by rw [hc.2 x hx, zero_mul, zero_mul]]
      at hb
    exact hcy (Nat.le_zero.1 hb)
  have hzC : D.Off C z := (hZ z hz).resolve_left fun h => hcz (by
    rw [L.inter_comm]
    exact hc.2 z h)
  refine ⟨z, Relation.ReflTransGen.single ⟨hc, hzC, hcz⟩, ?_⟩
  have hH0 : H ≤ f^[0] N := hH
  have hfam : ∀ x ∈ D.family a, D.len a x ≤ f^[1] N := fun x hx =>
    (L.len_family a x hx).trans (L.mono_f hH)
  have hlenC : ∀ x ∈ C, D.len a x ≤ f^[1] N := fun x hx => (ha x hx).trans (L.le_iterate 1 N)
  have hinter : ∀ x ∈ D.family a, ∀ q, D.len a q ≤ f^[1] N → D.inter x q ≤ f^[2] N :=
    fun x hx q hq => by
      rw [Function.iterate_succ_apply']
      exact L.inter_le a x q (hfam x hx) hq
  have hup : ∀ {x k l : ℕ}, k ≤ l → x ≤ f^[k] N → x ≤ f^[l] N := fun h hx =>
    hx.trans (L.iterate_le_iterate h le_rfl)
  have hterm : ∀ x ∈ D.family a, D.inter x z ≤ f^[5] N := fun x hx => by
    have hw : D.weight C x ≤ f^[3] N := by
      refine (weight_le fun q hq => ?_).trans
        (L.mul_le (hup (k := 0) (l := 2) (Nat.zero_le _) ((L.card_le hC).trans hH)) le_rfl)
      rw [L.inter_comm]
      exact hinter x hx q (hlenC q hq)
    have hs : D.inter x y + D.weight C x ≤ f^[4] N :=
      (Nat.le_add_right _ 2).trans (L.add_le (hup (by omega) (hinter x hx y (hfam y hy))) hw)
    exact (hbound x z hz).trans (L.mul_le (hup (Nat.zero_le _) hH0) hs)
  have hweight : D.weight (D.family a) z ≤ f^[6] N := (weight_le hterm).trans
    (L.mul_le (hup (Nat.zero_le _) ((L.card_family a).trans hH : _ ≤ f^[0] N)) le_rfl)
  exact (L.len_le_weight a z).trans
    (L.mul_le (hup (k := 1) (l := 6) (by omega) (L.mono_f hH)) hweight)

end NormalSurfaces.Conjugacy.TwistLaws
