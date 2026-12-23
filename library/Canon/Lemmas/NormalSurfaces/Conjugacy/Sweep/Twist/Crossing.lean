/-
Crossings bounded by weights and twists.
-/
import Canon.Lemmas.NormalSurfaces.Conjugacy.Sweep.Twist.Laws

/-!
# Crossings bounded by weights and twists

Two curves with small weights on a multicurve and on a family which fills off it, and with small
twists along the multicurve, cross little: cut the second along the multicurve into band sums,
which are off the multicurve and so cross each other little.  For the same reason a multicurve
whose crossings with a filling family are small grows to one off which there is no curve.

## Main results

* `NormalSurfaces.Conjugacy.TwistLaws.inter_le_of_twist`: the bound.
* `NormalSurfaces.Conjugacy.TwistLaws.exists_maximal`: the growth.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces.Conjugacy.TwistLaws

variable {A Γ : Type*} [Group A] [MulAction A Γ] {D : CurveData A Γ} {H : ℕ} {f : ℕ → ℕ}
  {d : Γ → Γ → Γ → ℤ} (L : TwistLaws D H f d) {C P : Finset Γ} {M : ℕ} {x y : Γ}

include L

/-- The band sums of a curve with small weights have small weights on the family. -/
theorem weight_band_le (hP : ∀ p ∈ P, D.Off C p) {z : Γ}
    (hz : ∀ q, D.inter q z ≤ H * (D.inter q y + D.weight C q)) (hy : D.weight P y ≤ M)
    (hH : H ≤ M) : D.weight P z ≤ f^[1] M := by
  refine le_trans ?_ (L.mul_le (k := 0) hH hy)
  rw [CurveData.weight, CurveData.weight, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => (hz p).trans_eq ?_
  rw [weight_eq_zero_of_off (hP p hp), add_zero]

/-- A curve off the multicurve crosses a curve with small weights little. -/
theorem inter_le_of_off (hC : D.IsMulti C) (hP : ∀ p ∈ P, D.Off C p) (hF : D.Fills C P)
    (hH : H ≤ M) (hx : D.Off C x) (hxP : D.weight P x ≤ M) (hyC : D.weight C y ≤ M)
    (hyP : D.weight P y ≤ M) : D.inter x y ≤ f^[5] M := by
  obtain ⟨Z, hcard, hZ, hband, hbound⟩ := L.exists_bands hC y
  have hone : ∀ z ∈ Z, D.inter x z ≤ f^[2] M := by
    intro z hz
    rcases hZ z hz with hzC | hzo
    · rw [L.inter_comm, hx.2 z hzC]
      exact Nat.zero_le _
    · exact L.inter_le_of_fills hC hx hzo hF (hxP.trans (L.le_iterate 1 M))
        (L.weight_band_le hP (fun q => hband q z hz) hyP hH) (hH.trans (L.le_iterate 1 M))
  have hcard' : Z.card ≤ f^[2] M := by
    refine hcard.trans (L.mul_le (hH.trans (L.le_iterate 1 M)) ?_)
    have : _ ≤ f^[1] M := L.add_le (k := 0) hyC (Nat.zero_le _ : 0 ≤ f^[0] M)
    omega
  refine (hbound x hx.1).trans ?_
  rw [show ∑ c ∈ C, D.inter c x * D.inter c y * ((d c x y).natAbs + 1) = 0 from
    Finset.sum_eq_zero fun c hc => by rw [hx.2 c hc, zero_mul, zero_mul], add_zero]
  have hy1 : D.weight C y + 1 ≤ f^[3] M := by
    have : _ ≤ f^[1] M := L.add_le (k := 0) hyC (Nat.zero_le _ : 0 ≤ f^[0] M)
    have := L.iterate_le_iterate (show 1 ≤ 3 by omega) (le_refl M)
    omega
  refine L.mul_le (hH.trans (L.le_iterate 4 M)) (L.mul_le hy1 ?_)
  exact ((Finset.sum_le_sum hone).trans_eq (by rw [Finset.sum_const, smul_eq_mul])).trans
    (L.mul_le hcard' le_rfl)

/-- **Crossings from weights and twists.** -/
theorem inter_le_of_twist (hC : D.IsMulti C) (hP : ∀ p ∈ P, D.Off C p) (hF : D.Fills C P)
    (hH : H ≤ M) (hxC : D.weight C x ≤ M) (hxP : D.weight P x ≤ M) (hyC : D.weight C y ≤ M)
    (hyP : D.weight P y ≤ M)
    (htwist : ∀ c ∈ C, D.inter c x ≠ 0 → D.inter c y ≠ 0 → (d c x y).natAbs ≤ M) :
    D.inter x y ≤ f^[10] M := by
  by_cases hx : x ∈ C
  · exact le_trans ((Finset.single_le_sum (fun c _ => Nat.zero_le (D.inter c y)) hx).trans hyC)
      (L.le_iterate 10 M)
  obtain ⟨Z, hcard, hZ, hband, hbound⟩ := L.exists_bands hC y
  have hone : ∀ z ∈ Z, D.inter x z ≤ f^[6] M := by
    intro z hz
    rw [L.inter_comm]
    rcases hZ z hz with hzC | hzo
    · exact ((Finset.single_le_sum (fun c _ => Nat.zero_le (D.inter c x)) hzC).trans hxC).trans
        (L.le_iterate 6 M)
    · have h := L.inter_le_of_off (M := f^[1] M) (y := x) hC hP hF (hH.trans (L.le_iterate 1 M))
        hzo (L.weight_band_le hP (fun q => hband q z hz) hyP hH) (hxC.trans (L.le_iterate 1 M))
        (hxP.trans (L.le_iterate 1 M))
      rwa [← Function.iterate_add_apply] at h
  have hM1 : M + 1 ≤ f^[1] M := by
    have : _ ≤ f^[1] M := L.add_le (k := 0) (le_refl M) (Nat.zero_le _ : 0 ≤ f^[0] M)
    omega
  have hterm : ∀ c ∈ C,
      D.inter c x * D.inter c y * ((d c x y).natAbs + 1) ≤ f^[2] M := by
    intro c hc
    by_cases h : D.inter c x = 0 ∨ D.inter c y = 0
    · rcases h with h | h <;> simp [h]
    · push Not at h
      refine L.mul_le ?_ ((Nat.add_le_add_right (htwist c hc h.1 h.2) 1).trans hM1)
      exact L.mul_le (k := 0)
        ((Finset.single_le_sum (fun e _ => Nat.zero_le (D.inter e x)) hc).trans hxC)
        ((Finset.single_le_sum (fun e _ => Nat.zero_le (D.inter e y)) hc).trans hyC)
  have hZsum : ∑ z ∈ Z, D.inter x z ≤ f^[7] M :=
    ((Finset.sum_le_sum hone).trans_eq (by rw [Finset.sum_const, smul_eq_mul])).trans
      (L.mul_le ((hcard.trans (L.mul_le (hH.trans (L.le_iterate 1 M))
        ((Nat.add_le_add_right hyC 1).trans hM1))).trans (L.iterate_le_iterate (by omega) le_rfl))
        le_rfl)
  have hCsum : ∑ c ∈ C, D.inter c x * D.inter c y * ((d c x y).natAbs + 1) ≤ f^[6] M :=
    (((Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, smul_eq_mul])).trans
      (L.mul_le (((L.card_le hC).trans hH).trans (L.le_iterate 2 M)) le_rfl)).trans
      (L.iterate_le_iterate (by omega) le_rfl)
  refine (hbound x hx).trans (L.mul_le (hH.trans (L.le_iterate 9 M)) ?_)
  have h8 : (D.weight C y + 1) * ∑ z ∈ Z, D.inter x z ≤ f^[8] M :=
    L.mul_le (((Nat.add_le_add_right hyC 1).trans hM1).trans
      (L.iterate_le_iterate (by omega) le_rfl)) hZsum
  have : _ ≤ f^[9] M := L.add_le h8 (hCsum.trans (L.iterate_le_iterate (by omega) le_rfl))
  omega

/-- **Growth to a multicurve off which there is no curve.** -/
theorem exists_maximal (hC : D.IsMulti C) (hF : D.Fills C P) (hH : H ≤ M)
    (hPP : ∀ p ∈ P, ∀ q ∈ P, D.inter p q ≤ M) (hPC : ∀ p ∈ P, ∀ c ∈ C, D.inter p c ≤ M) :
    ∃ E, D.IsMulti E ∧ C ⊆ E ∧ (∀ e, ¬ D.Off E e) ∧
      ∀ p ∈ P, ∀ z ∈ E, D.inter p z ≤ f^[3 * H] M := by
  classical
  suffices h : ∀ (n : ℕ) (C : Finset Γ) (M : ℕ), H ≤ C.card + n → D.IsMulti C → D.Fills C P →
      H ≤ M → (∀ p ∈ P, ∀ q ∈ P, D.inter p q ≤ M) → (∀ p ∈ P, ∀ c ∈ C, D.inter p c ≤ M) →
      ∃ E, D.IsMulti E ∧ C ⊆ E ∧ (∀ e, ¬ D.Off E e) ∧
        ∀ p ∈ P, ∀ z ∈ E, D.inter p z ≤ f^[3 * n] M from
    h H C M (Nat.le_add_left _ _) hC hF hH hPP hPC
  intro n
  induction n with
  | zero =>
    intro C M hn hC _ _ _ hPC
    refine ⟨C, hC, subset_rfl, fun e he => ?_, hPC⟩
    have hins : D.IsMulti (insert e C) := (L.isMulti_iff _).2 fun u hu v hv => by
      rcases Finset.mem_insert.1 hu with h₁ | h₁ <;>
        rcases Finset.mem_insert.1 hv with h₂ | h₂
      · rw [h₁, h₂, L.inter_self]
      · rw [h₁, L.inter_comm]
        exact he.2 v h₂
      · rw [h₂]
        exact he.2 u h₁
      · exact (L.isMulti_iff C).1 hC u h₁ v h₂
    have := L.card_le hins
    rw [Finset.card_insert_of_notMem he.1] at this
    omega
  | succ n ih =>
    intro C M hn hC hF hH hPP hPC
    by_cases hmax : ∀ e, ¬ D.Off C e
    · exact ⟨C, hC, subset_rfl, hmax, fun p hp z hz => (hPC p hp z hz).trans (L.le_iterate _ M)⟩
    push Not at hmax
    obtain ⟨e, he⟩ := hmax
    obtain ⟨p, hp, hpe⟩ := hF e he
    -- a new curve with small crossings
    obtain ⟨z, hzo, hz⟩ : ∃ z, D.Off C z ∧ ∀ q ∈ P, D.inter q z ≤ f^[3] M := by
      by_cases hpo : D.Off C p
      · exact ⟨p, hpo, fun q hq => (hPP q hq p hp).trans (L.le_iterate 3 M)⟩
      obtain ⟨Z, -, hZ, hband, hbound⟩ := L.exists_bands hC p
      obtain ⟨z, hz, hze⟩ : ∃ z ∈ Z, D.inter e z ≠ 0 := by
        by_contra! h0
        have := hbound e he.1
        rw [Finset.sum_eq_zero h0, mul_zero, zero_add, show
          ∑ c ∈ C, D.inter c e * D.inter c p * ((d c e p).natAbs + 1) = 0 from
            Finset.sum_eq_zero fun c hc => by rw [he.2 c hc, zero_mul, zero_mul], mul_zero,
          Nat.le_zero, L.inter_comm] at this
        exact hpe this
      refine ⟨z, (hZ z hz).resolve_left fun hzC => hze (by rw [L.inter_comm]; exact he.2 z hzC),
        fun q hq => (hband q z hz).trans (L.mul_le (hH.trans (L.le_iterate 2 M)) ?_)⟩
      have hw : D.weight C q ≤ f^[1] M :=
        (weight_le fun c hc => by rw [L.inter_comm]; exact hPC q hq c hc).trans
          (L.mul_le (k := 0) ((L.card_le hC).trans hH) le_rfl)
      have : _ ≤ f^[2] M := L.add_le ((hPP q hq p hp).trans (L.le_iterate 1 M)) hw
      omega
    have hins : D.IsMulti (insert z C) := (L.isMulti_iff _).2 fun u hu v hv => by
      rcases Finset.mem_insert.1 hu with h₁ | h₁ <;>
        rcases Finset.mem_insert.1 hv with h₂ | h₂
      · rw [h₁, h₂, L.inter_self]
      · rw [h₁, L.inter_comm]
        exact hzo.2 v h₂
      · rw [h₂]
        exact hzo.2 u h₁
      · exact (L.isMulti_iff C).1 hC u h₁ v h₂
    obtain ⟨E, hE, hsub, hEmax, hEb⟩ := ih (insert z C) (f^[3] M)
      (by rw [Finset.card_insert_of_notMem hzo.1]; omega) hins
      (fun u hu => hF u ⟨fun h => hu.1 (Finset.mem_insert_of_mem h),
        fun c hc => hu.2 c (Finset.mem_insert_of_mem hc)⟩)
      (hH.trans (L.le_iterate 3 M)) (fun u hu v hv => (hPP u hu v hv).trans (L.le_iterate 3 M))
      fun u hu c hc => by
        rcases Finset.mem_insert.1 hc with rfl | hc
        exacts [hz u hu, (hPC u hu c hc).trans (L.le_iterate 3 M)]
    refine ⟨E, hE, (Finset.subset_insert z C).trans hsub, hEmax, fun u hu v hv => ?_⟩
    refine (hEb u hu v hv).trans_eq ?_
    rw [← Function.iterate_add_apply, mul_add, mul_one]

end NormalSurfaces.Conjugacy.TwistLaws
