/-
States with one short filling family are joined by twists.
-/
import Canon.Lemmas.NormalSurfaces.Conjugacy.Interpolate
import Canon.Lemmas.NormalSurfaces.Conjugacy.Sweep.Twist.Complete

/-!
# States with one short filling family are joined

Two states in which a multicurve and a family filling off it are short differ by their twists.
The tuple nearly keeps both vectors of twists up to signs, so it nearly keeps the vectors between
them, and markings with those twists form a chain of states.

## Main results

* `NormalSurfaces.Conjugacy.TwistLaws.joined_of_fills`: the chain.

This file contains lemmas and auxiliary definitions only.
-/

open Relation

namespace NormalSurfaces.Conjugacy

/-- A map of integral values which keeps absolute values and absolute differences up to `K` is
one sign up to `4 * K`. -/
theorem exists_sign_of_natAbs {ι : Type*} (S : Set ι) (g F : ι → ℤ) (K : ℕ)
    (h₁ : ∀ u ∈ S, (F u).natAbs ≤ (g u).natAbs + K ∧ (g u).natAbs ≤ (F u).natAbs + K)
    (h₂ : ∀ u ∈ S, ∀ v ∈ S, (F u - F v).natAbs ≤ (g u - g v).natAbs + K ∧
      (g u - g v).natAbs ≤ (F u - F v).natAbs + K) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ u ∈ S, (F u - ε * g u).natAbs ≤ 5 * K := by
  by_cases h : ∃ u ∈ S, 2 * K < (g u).natAbs
  · obtain ⟨u₀, hu₀, hbig⟩ := h
    have a1 := h₁ u₀ hu₀
    by_cases hpos : 0 ≤ F u₀ ∧ 0 ≤ g u₀ ∨ F u₀ ≤ 0 ∧ g u₀ ≤ 0
    · refine ⟨1, .inl rfl, fun u hu => ?_⟩
      have a2 := h₁ u hu
      have a3 := h₂ u hu u₀ hu₀
      rw [one_mul]
      omega
    · refine ⟨-1, .inr rfl, fun u hu => ?_⟩
      have a2 := h₁ u hu
      have a3 := h₂ u hu u₀ hu₀
      rw [neg_one_mul]
      omega
  · push Not at h
    refine ⟨1, .inl rfl, fun u hu => ?_⟩
    have a1 := h₁ u hu
    have a2 := h u hu
    rw [one_mul]
    omega

namespace TwistLaws

variable {A Γ : Type*} [Group A] [MulAction A Γ] {D : CurveData A Γ} {H : ℕ} {f : ℕ → ℕ}
  {d : Γ → Γ → Γ → ℤ} (L : TwistLaws D H f d) {C P : Finset Γ} {N : ℕ} {a b : A}

include L

/-- Every element keeps the twists across a curve up to one sign. -/
theorem exists_twist_sign (g : A) {c r : Γ} (hr : D.inter c r ≠ 0) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ u, D.inter c u ≠ 0 →
      (d (g • c) (g • u) (g • r) - ε * d c u r).natAbs ≤ 15 * H := by
  have hmove : ∀ u, D.inter c u ≠ 0 → D.inter (g • c) (g • u) ≠ 0 := fun u hu => by
    rwa [L.inter_smul]
  have hback : ∀ u v, D.inter c u ≠ 0 → D.inter c v ≠ 0 →
      (d c u v).natAbs ≤ (d (g • c) (g • u) (g • v)).natAbs + H := fun u v hu hv => by
    simpa using L.twist_smul g⁻¹ (hmove u hu) (hmove v hv)
  obtain ⟨ε, hε, h⟩ := exists_sign_of_natAbs {u | D.inter c u ≠ 0} (fun u => d c u r)
    (fun u => d (g • c) (g • u) (g • r)) (3 * H)
    (fun u hu => by
      have a1 := L.twist_smul g hu hr
      have a2 := hback u r hu hr
      omega)
    fun u hu v hv => by
      have a1 := L.twist_smul g hu hv
      have a2 := hback u v hu hv
      have a3 := L.twist_add hu hv hr
      have a4 := L.twist_add (hmove u hu) (hmove v hv) (hmove r hr)
      omega
  exact ⟨ε, hε, fun u hu => (h u hu).trans (by omega)⟩

/-- Short curves of one marking have small twists against each other. -/
theorem natAbs_twist_le_of_short {m : A} {c x y : Γ} (hH : H ≤ N) (hx : D.len m x ≤ f H)
    (hy : D.len m y ≤ f H) (hcx : D.inter c x ≠ 0) (hcy : D.inter c y ≠ 0) :
    (d c x y).natAbs ≤ f^[4] N := by
  have h2 : D.inter x y ≤ f^[2] N := by
    rw [Function.iterate_succ_apply']
    exact L.inter_le m x y (hx.trans (L.mono_f hH)) (hy.trans (L.mono_f hH))
  refine (L.abs_twist_le hcx hcy).trans (L.mul_le (hH.trans (L.le_iterate 3 N)) ?_)
  have : _ ≤ f^[3] N := L.add_le h2 (Nat.zero_le _ : 0 ≤ f^[2] N)
  omega

/-- An element which nearly keeps the twists of a marking up to signs moves it little. -/
theorem near_smul_of_twisted {g : A} {r : Γ → Γ} {ε t : Γ → ℤ} {m : A}
    (hH : H ≤ N) (hmulti : D.IsMulti C) (hgC : ∀ c ∈ C, g • c ∈ C)
    (hgC' : ∀ c ∈ C, g⁻¹ • c ∈ C) (hP : ∀ p ∈ P, D.Off C p) (hoff : ∀ p ∈ P, D.Off C (g⁻¹ • p))
    (hF : D.Fills C P) (hcard : P.card ≤ N) (hlen : ∀ p ∈ P, D.len a p ≤ N)
    (hg : D.Near N a (g * a)) (hrm : ∀ c, r c ∈ D.family a) (hr : ∀ c, D.inter c (r c) ≠ 0)
    (hε : ∀ c, ε c = 1 ∨ ε c = -1)
    (hsign : ∀ c u, D.inter c u ≠ 0 →
      (d (g • c) (g • u) (g • r c) - ε c * d c u (r c)).natAbs ≤ 15 * H)
    (hm : IsTwisted D d (f H) C P r t (f^[5] N) m)
    (hst : ∀ c ∈ C, (t (g • c) - ε c * t c).natAbs ≤ f^[6] (f^[5] N)) :
    D.Near (f^[33] (f^[5] N)) m (g * m) := by
  set B := f^[5] N with hBdef
  have hNB : N ≤ B := L.le_iterate 5 N
  have hHB : H ≤ B := hH.trans hNB
  have himage := L.isTwisted_smul (M := f^[15] B) (g := g)
    (t' := fun c' => ε (g⁻¹ • c') * t (g⁻¹ • c')) hHB (fun c _ => hr c) hm
    hgC hgC'
    (fun q hq => by
      refine L.len_le_of_twisted hmulti hP hF hHB (hcard.trans hNB) hm
        ((weight_eq_zero_of_off (hoff q hq)).trans_le (Nat.zero_le _))
        ((weight_le (N := f^[2] B) fun p hp => ?_).trans
          (L.mul_le ((hcard.trans hNB).trans (L.le_iterate 2 B)) le_rfl))
        fun x _ c hc _ hcq => absurd ((hoff q hq).2 c hc) hcq
      rw [Function.iterate_succ_apply']
      refine L.inter_le a _ _ (((hlen p hp).trans hNB).trans (L.le_iterate 1 B)) ?_
      have h := (L.len_le_of_near hg q).1
      conv_lhs at h => rw [← smul_inv_smul g q, L.len_smul]
      exact h.trans (L.mul_le (k := 0) hNB ((hlen q hq).trans hNB)))
    (L.le_iterate 15 B)
    (fun c hc => (L.twist_ref_le hHB hNB hg (hrm c) (hrm _) (hr c) (hr _)).trans
      (L.iterate_le_iterate (by omega) le_rfl))
    (fun c hc u hu hcu => by
      have a1 := hm.2.2 c hc u hu hcu
      have a2 := hsign c u hcu
      have b1 : _ ≤ f^[1] B := L.add_le (k := 0) hHB hHB
      have b2 : _ ≤ f^[2] B := L.add_le b1 b1
      have b3 : _ ≤ f^[3] B := L.add_le b2 b2
      have b4 : _ ≤ f^[4] B := L.add_le b3 b3
      have b5 : _ ≤ f^[5] B := L.add_le b4 (L.le_iterate 4 B)
      have b6 := L.iterate_le_iterate (show 5 ≤ 15 by omega) (le_refl B)
      simp only [inv_smul_smul] at a1 ⊢
      rcases hε c with he | he <;> rw [he] at a2 ⊢ <;> omega)
  rw [← Function.iterate_add_apply] at himage
  have hup : B ≤ f^[2 + 15] B := L.le_iterate _ B
  have hn := L.near_of_twisted (t := t) hmulti hP hF (hHB.trans hup)
    ((hcard.trans hNB).trans hup) (fun c _ => hr c)
    ⟨fun q hq => (hm.1 q hq).trans hup, fun q hq => (hm.2.1 q hq).trans hup,
      fun c hc x hx hcx => (hm.2.2 c hc x hx hcx).trans hup⟩ himage fun c hc => by
    have h := hst _ (hgC' c hc)
    rw [smul_inv_smul] at h
    exact h.trans (L.iterate_le_iterate (by omega) le_rfl)
  rwa [← Function.iterate_add_apply, show 16 + (2 + 15) = 33 from rfl] at hn

/-- **States with one short filling family are joined.** -/
theorem joined_of_fills {n : ℕ} {φ : Fin n → A} (hH : H ≤ N) (hC : D.IsSystem φ C)
    (ha : D.IsState φ N C a) (hb : D.IsState φ N C b) (hP : ∀ p ∈ P, D.Off C p)
    (hF : D.Fills C P) (hcard : P.card ≤ N) (hlen : ∀ p ∈ P, D.len a p ≤ N ∧ D.len b p ≤ N) :
    D.Joined φ (f^[38] N) C a b := by
  classical
  choose r hrm hr using L.exists_mem_family a
  choose β hβm hβ using L.exists_mem_family b
  set B := f^[5] N with hBdef
  have hNB : N ≤ B := L.le_iterate 5 N
  have hHB : H ≤ B := hH.trans hNB
  have htwa : IsTwisted D d (f H) C P r (fun _ => 0) B a := by
    refine ⟨fun q hq => (ha.2 q hq).trans hNB, fun q hq => (hlen q hq).1.trans hNB,
      fun c _ x hx hcx => ?_⟩
    rw [sub_zero]
    exact (L.natAbs_twist_le_of_short hH hx (L.len_family a _ (hrm c)) hcx (hr c)).trans
      (L.iterate_le_iterate (by omega) le_rfl)
  set k : Γ → ℤ := fun c => d c (β c) (r c) with hk
  have htwb : IsTwisted D d (f H) C P r k B b := by
    refine ⟨fun q hq => (hb.2 q hq).trans hNB, fun q hq => (hlen q hq).2.trans hNB,
      fun c _ x hx hcx => ?_⟩
    have a1 := L.natAbs_twist_le_of_short hH hx (L.len_family b _ (hβm c)) hcx (hβ c)
    have a2 := L.twist_add hcx (hβ c) (hr c)
    have a3 : _ ≤ f^[5] N :=
      L.add_le (le_refl (f^[4] N)) (hH.trans (L.le_iterate 4 N))
    simp only [hk]
    omega
  -- the signs of the tuple
  choose ε hε hsign using fun i c => L.exists_twist_sign (φ i) (hr c)
  have hkφ : ∀ i, ∀ c ∈ C, (k (φ i • c) - ε i c * k c).natAbs ≤ f^[5] B := by
    intro i c hc
    have hφ : ∀ u, D.inter c u ≠ 0 → D.inter (φ i • c) (φ i • u) ≠ 0 := fun u hu => by
      rwa [L.inter_smul]
    have a1 := hsign i c (β c) (hβ c)
    have a2 := (L.twist_ref_le hH le_rfl (hb.1 i) (hβm c) (hβm (φ i • c)) (hβ c) (hβ _))
    have a3 := (L.twist_ref_le hH le_rfl (ha.1 i) (hrm c) (hrm (φ i • c)) (hr c) (hr _))
    have a4 := L.twist_add (hφ _ (hβ c)) (hβ (φ i • c)) (hφ _ (hr c))
    have a5 := L.twist_add (hβ (φ i • c)) (hr (φ i • c)) (hφ _ (hr c))
    have a6 := L.twist_swap (hr (φ i • c)) (hφ _ (hr c))
    have b1 : _ ≤ f^[1] B := L.add_le (k := 0) (le_refl B) (le_refl B)
    have b2 : _ ≤ f^[2] B := L.add_le (le_refl (f^[1] B)) (le_refl (f^[1] B))
    have b3 : _ ≤ f^[3] B := L.add_le (le_refl (f^[2] B)) (le_refl (f^[2] B))
    have b4 : _ ≤ f^[4] B := L.add_le b3 b3
    have b5 : _ ≤ f^[5] B := L.add_le b4 b4
    simp only [hk, ← hBdef] at a2 a3 ⊢
    rcases hε i c with he | he <;> rw [he] at a1 ⊢ <;> omega
  obtain ⟨len, s, hs0, hsn, hstep, hsφ⟩ := exists_interpolation (ι := {c // c ∈ C}) fun c => k c
  let t : ℕ → Γ → ℤ := fun j c => if h : c ∈ C then s j ⟨c, h⟩ else 0
  choose μ hμ using fun j => L.exists_twisted (m := a) (r := r) hC.1 hP hH (fun c _ => hr c)
    ha.2 (fun q hq => (hlen q hq).1) (t j)
  have hR : f^[33] B = f^[38] N := by rw [hBdef, ← Function.iterate_add_apply]
  have h2 : 2 ≤ B :=
    le_trans (show 2 ≤ f^[1] N from (L.op_le_f (Nat.zero_le N) (Nat.zero_le N)).2.2.trans'
      le_add_self)
      (L.iterate_le_iterate (by omega) le_rfl)
  have hnear : ∀ {m m' : A} {u u' : Γ → ℤ}, IsTwisted D d (f H) C P r u B m →
      IsTwisted D d (f H) C P r u' B m' → (∀ c ∈ C, (u c - u' c).natAbs ≤ 2) →
      D.Near (f^[38] N) m m' := fun hm hm' hu => by
    rw [← hR]
    exact L.small_mono (L.near_of_twisted hC.1 hP hF hHB (hcard.trans hNB) (fun c _ => hr c)
      hm hm' fun c hc => (hu c hc).trans h2) (L.iterate_le_iterate (by omega) le_rfl)
  -- every intermediate marking is a state
  have hstate : ∀ j ≤ len, D.IsState φ (f^[38] N) C (μ j) := by
    intro j hj
    refine ⟨fun i => ?_, fun c hc => ((hμ j).1 c hc).trans (L.iterate_le_iterate (by omega) le_rfl)⟩
    have hst : ∀ c ∈ C, (t j (φ i • c) - ε i c * t j c).natAbs ≤ f^[6] B := by
      intro c hc
      have h := hsφ (fun c => ⟨φ i • c.1, hC.2 i c.1 c.2⟩) (fun c => ε i c.1) (f^[5] B)
        (fun c => hε i c.1) (fun c => hkφ i c.1 c.2) j hj ⟨c, hc⟩
      have : _ ≤ f^[6] B := L.add_le (le_refl (f^[5] B)) (Nat.zero_le _ : 0 ≤ f^[5] B)
      dsimp only at h
      simp only [t, dif_pos hc, dif_pos (hC.2 i c hc)]
      omega
    have h := L.near_smul_of_twisted hH hC.1 (hC.2 i) (fun c hc => inv_smul_mem_system hC i hc)
      hP (fun q hq => L.off_inv_smul hC i (hP q hq)) hF hcard (fun q hq => (hlen q hq).1) (ha.1 i)
      hrm hr (hε i) (hsign i) (hμ j) hst
    rwa [hR] at h
  have hmono : ∀ {m : A}, D.IsState φ N C m → D.IsState φ (f^[38] N) C m := fun h =>
    ⟨fun i => L.small_mono (h.1 i) (L.le_iterate 38 N),
      fun c hc => (h.2 c hc).trans (L.le_iterate 38 N)⟩
  have hchain : ∀ j ≤ len, D.Joined φ (f^[38] N) C a (μ j) := by
    intro j hj
    induction j with
    | zero =>
      exact ReflTransGen.single ⟨hmono ha, hstate 0 hj, hnear htwa (hμ 0) fun c hc => by
        simp [t, hc, hs0]⟩
    | succ j ih =>
      refine (ih (by omega)).tail ⟨hstate j (by omega), hstate (j + 1) hj,
        hnear (hμ j) (hμ (j + 1)) fun c hc => ?_⟩
      have := hstep j (by omega) ⟨c, hc⟩
      simp only [t, dif_pos hc]
      omega
  exact (hchain len le_rfl).tail ⟨hstate len le_rfl, hmono hb, hnear (hμ len) htwb fun c hc => by
    simp [t, hc, hsn]⟩

end TwistLaws

end NormalSurfaces.Conjugacy
