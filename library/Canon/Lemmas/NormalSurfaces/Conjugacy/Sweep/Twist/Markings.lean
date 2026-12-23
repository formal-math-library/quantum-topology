/-
Markings with given twists.
-/
import Canon.Lemmas.NormalSurfaces.Conjugacy.Sweep.Twist.Crossing

/-!
# Markings with given twists

In a marking with short multicurve and filling family the twists of the short curves against
fixed curves across the multicurve are coordinates: any values are reached by twisting, and
markings with near values are near.  A multicurve and a family filling off it with small crossings
are short in some marking, since the multicurve grows to one off which there is no curve.

## Main definitions

* `NormalSurfaces.Conjugacy.IsTwisted`: the marking has the given twists.

## Main results

* `NormalSurfaces.Conjugacy.TwistLaws.exists_twisted`: every value is reached.
* `NormalSurfaces.Conjugacy.TwistLaws.near_of_twisted`: near values give near markings.
* `NormalSurfaces.Conjugacy.TwistLaws.exists_short_marking`: a marking with short curves.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces.Conjugacy

variable {A Γ : Type*} [Group A] [MulAction A Γ]

/-- The multicurve and the family are short in the marking, and the short curves have the twists
`t` against the curves `r`, all up to `B`. -/
def IsTwisted (D : CurveData A Γ) (d : Γ → Γ → Γ → ℤ) (L₀ : ℕ) (C P : Finset Γ) (r : Γ → Γ)
    (t : Γ → ℤ) (B : ℕ) (m : A) : Prop :=
  (∀ q ∈ C, D.len m q ≤ B) ∧ (∀ q ∈ P, D.len m q ≤ B) ∧
    ∀ c ∈ C, ∀ x, D.len m x ≤ L₀ → D.inter c x ≠ 0 → (d c x (r c) - t c).natAbs ≤ B

namespace TwistLaws

variable {D : CurveData A Γ} {H : ℕ} {f : ℕ → ℕ} {d : Γ → Γ → Γ → ℤ} (L : TwistLaws D H f d)
  {C P : Finset Γ} {r : Γ → Γ} {t t' : Γ → ℤ} {B M : ℕ} {m m' : A}

include L

/-- A short curve has small weights on the short multicurve and family. -/
theorem weight_le_of_twisted (hC : D.IsMulti C) (hH : H ≤ B) (hcard : P.card ≤ B)
    (hm : IsTwisted D d (f H) C P r t B m) {x : Γ} (hx : D.len m x ≤ f H) :
    D.weight C x ≤ f^[3] B ∧ D.weight P x ≤ f^[3] B := by
  have hx' : D.len m x ≤ f^[1] B := hx.trans (L.mono_f hH)
  have key : ∀ q, D.len m q ≤ B → D.inter q x ≤ f^[2] B := fun q hq => by
    rw [Function.iterate_succ_apply']
    exact L.inter_le m q x (hq.trans (L.le_iterate 1 B)) hx'
  exact ⟨(weight_le fun q hq => key q (hm.1 q hq)).trans
      (L.mul_le (((L.card_le hC).trans hH).trans (L.le_iterate 2 B)) le_rfl),
    (weight_le fun q hq => key q (hm.2.1 q hq)).trans
      (L.mul_le (hcard.trans (L.le_iterate 2 B)) le_rfl)⟩

/-- In a twisted marking a curve with small weights and small twists is short. -/
theorem len_le_of_twisted (hC : D.IsMulti C) (hP : ∀ p ∈ P, D.Off C p) (hF : D.Fills C P)
    (hH : H ≤ B) (hcard : P.card ≤ B) (hm : IsTwisted D d (f H) C P r t B m) {u : Γ}
    (huC : D.weight C u ≤ f^[3] B) (huP : D.weight P u ≤ f^[3] B)
    (htw : ∀ x, D.len m x ≤ f H → ∀ c ∈ C, D.inter c x ≠ 0 → D.inter c u ≠ 0 →
      (d c x u).natAbs ≤ f^[3] B) :
    D.len m u ≤ f^[15] B := by
  refine (L.len_le_weight m u).trans
    (L.mul_le ((L.mono_f hH).trans (L.iterate_le_iterate (k := 1) (by omega) le_rfl)) ?_)
  refine (weight_le (N := f^[13] B) fun x hx => ?_).trans
    (L.mul_le ((L.card_family m).trans (hH.trans (L.le_iterate 13 B))) le_rfl)
  have hx' := L.len_family m x hx
  obtain ⟨h1, h2⟩ := L.weight_le_of_twisted hC hH hcard hm hx'
  have := L.inter_le_of_twist hC hP hF (hH.trans (L.le_iterate 3 B)) h1 h2 huC huP
    (htw x hx')
  rwa [← Function.iterate_add_apply] at this

/-- **Near values give near markings.** -/
theorem near_of_twisted (hC : D.IsMulti C) (hP : ∀ p ∈ P, D.Off C p) (hF : D.Fills C P)
    (hH : H ≤ B) (hcard : P.card ≤ B) (hr : ∀ c ∈ C, D.inter c (r c) ≠ 0)
    (hm : IsTwisted D d (f H) C P r t B m) (hm' : IsTwisted D d (f H) C P r t' B m')
    (ht : ∀ c ∈ C, (t c - t' c).natAbs ≤ B) : D.Near (f^[16] B) m m' := by
  have h : D.small (f^[16] B) (m⁻¹ * (m' * m⁻¹) * m) := by
    rw [Function.iterate_succ_apply']
    refine L.small_conj_of_len m fun y hy => ?_
    have hu : D.len m' ((m' * m⁻¹) • y) ≤ f H := by
      have h := L.len_smul (m' * m⁻¹) m y
      rw [inv_mul_cancel_right] at h
      exact h.trans_le (L.len_family m y hy)
    obtain ⟨h1, h2⟩ := L.weight_le_of_twisted hC hH hcard hm' hu
    refine L.len_le_of_twisted hC hP hF hH hcard hm h1 h2 fun x hx c hc hcx hcu => ?_
    have a1 := hm.2.2 c hc x hx hcx
    have a2 := hm'.2.2 c hc _ hu hcu
    have a3 := L.twist_add hcx (hr c hc) hcu
    have a4 := L.twist_swap (hr c hc) hcu
    have a5 := ht c hc
    have b1 : _ ≤ f^[1] B := L.add_le (k := 0) (le_refl B) (le_refl B)
    have b2 : _ ≤ f^[2] B := L.add_le (le_refl (f^[1] B)) (le_refl (f^[1] B))
    have b3 : _ ≤ f^[3] B := L.add_le (le_refl (f^[2] B)) (le_refl (f^[2] B))
    omega
  show D.small _ (m⁻¹ * m')
  rwa [mul_assoc, inv_mul_cancel_right] at h

/-- **Every value is reached.** -/
theorem exists_twisted (hC : D.IsMulti C) (hP : ∀ p ∈ P, D.Off C p) (hH : H ≤ B)
    (hr : ∀ c ∈ C, D.inter c (r c) ≠ 0) (hmC : ∀ q ∈ C, D.len m q ≤ B)
    (hmP : ∀ q ∈ P, D.len m q ≤ B) (t : Γ → ℤ) :
    ∃ m', IsTwisted D d (f H) C P r t (f^[5] B) m' := by
  choose x hxm hx using L.exists_mem_family m
  obtain ⟨g, hfix, hg⟩ := L.exists_twist hC fun c => d c (x c) (r c) - t c
  have hgC : ∀ c ∈ C, g • c = c := fun c hc =>
    hfix c fun e he => (L.isMulti_iff C).1 hC e he c hc
  have hshort : ∀ q, g • q = q → D.len m q ≤ B → D.len (g * m) q ≤ f^[5] B := fun q hq hl => by
    rw [← hq, L.len_smul]
    exact hl.trans (L.le_iterate 5 B)
  refine ⟨g * m, fun q hq => hshort q (hgC q hq) (hmC q hq),
    fun q hq => hshort q (hfix q fun c hc => (hP q hq).2 c hc) (hmP q hq), fun c hc u hu hcu => ?_⟩
  obtain ⟨v, rfl⟩ : ∃ v, g • v = u := ⟨g⁻¹ • u, smul_inv_smul g u⟩
  rw [L.len_smul] at hu
  have hcv : D.inter c v ≠ 0 := by
    rwa [← L.inter_smul g c v, hgC c hc]
  have a1 := hg c hc v (r c) hcv (hr c hc)
  have a2 := L.twist_add hcv (hx c) (hr c hc)
  have a3 := L.abs_twist_le hcv (hx c)
  have hi : D.inter v (x c) ≤ f^[2] B := by
    rw [Function.iterate_succ_apply']
    exact L.inter_le m v (x c) (hu.trans (L.mono_f hH))
      ((L.len_family m _ (hxm c)).trans (L.mono_f hH))
  have b1 : D.inter v (x c) + 1 ≤ f^[3] B := by
    have : _ ≤ f^[3] B := L.add_le hi hi
    omega
  have b2 : H * (D.inter v (x c) + 1) ≤ f^[4] B := L.mul_le (hH.trans (L.le_iterate 3 B)) b1
  have b3 : _ ≤ f^[1] B := L.add_le (k := 0) hH hH
  have b4 : _ ≤ f^[5] B := L.add_le (le_refl (f^[4] B)) (le_refl (f^[4] B))
  have b5 := L.iterate_le_iterate (show 1 ≤ 4 by omega) (le_refl B)
  omega

/-- **A marking in which given curves with small crossings are short.** -/
theorem exists_short_marking (hC : D.IsMulti C) (hP : ∀ p ∈ P, D.Off C p) (hF : D.Fills C P)
    (hH : H ≤ M) (hPP : ∀ p ∈ P, ∀ q ∈ P, D.inter p q ≤ M) :
    ∃ m, (∀ q ∈ C, D.len m q ≤ f^[21 + 3 * H] M) ∧ ∀ q ∈ P, D.len m q ≤ f^[21 + 3 * H] M := by
  classical
  obtain ⟨E, hE, hsub, hmax, hEb⟩ := L.exists_maximal hC hF hH hPP fun p hp c hc => by
    rw [L.inter_comm, (hP p hp).2 c hc]
    exact Nat.zero_le _
  rw [Function.iterate_add_apply]
  set N := f^[3 * H] M
  have hN : H ≤ N := hH.trans (L.le_iterate _ M)
  have hqz : ∀ q, q ∈ C ∨ q ∈ P → ∀ z ∈ E, D.inter q z ≤ N := fun q hq z hz => hq.elim
    (fun h => ((L.isMulti_iff E).1 hE q (hsub h) z hz).trans_le (Nat.zero_le _))
    fun h => hEb q h z hz
  have hqq : ∀ q, q ∈ C ∨ q ∈ P → ∀ q', q' ∈ C ∨ q' ∈ P → D.inter q q' ≤ N := by
    rintro q (hq | hq) q' (hq' | hq')
    · exact hqz q (.inl hq) q' (hsub hq')
    · rw [(hP q' hq').2 q hq]
      exact Nat.zero_le _
    · exact hqz q (.inr hq) q' (hsub hq')
    · exact (hPP q hq q' hq').trans (L.le_iterate _ M)
  obtain ⟨m₁, hm₁⟩ := L.exists_marking_of_maximal hE hmax
  have href : ∀ c, ∃ x, D.inter c x ≠ 0 ∧
      ∀ q, q ∈ C ∨ q ∈ P → D.inter c q ≠ 0 → x ∈ C ∨ x ∈ P := by
    intro c
    by_cases h : ∃ q, (q ∈ C ∨ q ∈ P) ∧ D.inter c q ≠ 0
    · obtain ⟨q, hq, hcq⟩ := h
      exact ⟨q, hcq, fun _ _ _ => hq⟩
    · obtain ⟨x, -, hx⟩ := L.exists_mem_family m₁ c
      exact ⟨x, hx, fun q hq hcq => absurd ⟨q, hq, hcq⟩ h⟩
  choose ρ hρ hρq using href
  have hnone : ∀ p ∈ (∅ : Finset Γ), D.Off E p := fun p hp => absurd hp (Finset.notMem_empty p)
  obtain ⟨m₂, hm₂⟩ := L.exists_twisted (P := ∅) (r := ρ) (B := f^[1] N) hE hnone
    (hN.trans (L.le_iterate 1 N)) (fun c _ => hρ c)
    (fun c hc => (hm₁ c hc).trans (L.mono_f hN))
    (fun p hp => absurd hp (Finset.notMem_empty p)) (fun _ => 0)
  rw [← Function.iterate_add_apply] at hm₂
  suffices h : ∀ q, q ∈ C ∨ q ∈ P → D.len m₂ q ≤ f^[21] N from
    ⟨m₂, fun q hq => h q (.inl hq), fun q hq => h q (.inr hq)⟩
  intro q hq
  have hB : H ≤ f^[5 + 1] N := hN.trans (L.le_iterate _ N)
  have hlen := L.len_le_of_twisted (u := q) hE hnone (fun c hc => absurd hc (hmax c)) hB
    (by simp) hm₂ ?_ (by simp [CurveData.weight]) fun x hx c hc hcx hcq => ?_
  · rw [← Function.iterate_add_apply] at hlen
    exact hlen.trans (L.iterate_le_iterate (by omega) le_rfl)
  · rw [← Function.iterate_add_apply]
    exact ((weight_le fun c hc => by rw [L.inter_comm]; exact hqz q hq c hc).trans
      (L.mul_le (k := 0) ((L.card_le hE).trans hN) le_rfl)).trans
        (L.iterate_le_iterate (by omega) le_rfl)
  · rw [← Function.iterate_add_apply]
    have a1 := hm₂.2.2 c hc x hx hcx
    rw [sub_zero] at a1
    have a2 := L.twist_add hcx (hρ c) hcq
    have a3 := L.abs_twist_le (hρ c) hcq
    have hi : D.inter (ρ c) q + 1 ≤ f^[1] N := by
      have h := hqq _ (hρq c q hq hcq) q hq
      have : _ ≤ f^[1] N := L.add_le (k := 0) h (Nat.zero_le _ : 0 ≤ f^[0] N)
      omega
    have b2 : H * (D.inter (ρ c) q + 1) ≤ f^[2] N := L.mul_le (hN.trans (L.le_iterate 1 N)) hi
    have b3 := hN.trans (L.le_iterate 6 N)
    have b4 := L.iterate_le_iterate (show 2 ≤ 6 by omega) (le_refl N)
    have b5 : _ ≤ f^[7] N := L.add_le (le_refl (f^[6] N)) (le_refl (f^[6] N))
    have b6 : _ ≤ f^[8] N := L.add_le (le_refl (f^[7] N)) (le_refl (f^[7] N))
    have b7 := L.iterate_le_iterate (show 8 ≤ 3 + (5 + 1) by omega) (le_refl N)
    simp only [Nat.reduceAdd] at a1 b7 ⊢
    omega

end TwistLaws

end NormalSurfaces.Conjugacy
