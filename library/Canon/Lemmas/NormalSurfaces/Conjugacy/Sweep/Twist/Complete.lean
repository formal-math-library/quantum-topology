/-
Completion of a filling family to a state.
-/
import Canon.Lemmas.NormalSurfaces.Conjugacy.Sweep.Twist.Markings

/-!
# Completion of a filling family to a state

A marking with short multicurve and family which has twist zero against a marking that the tuple
moves a little is moved a little itself.

## Main results

* `NormalSurfaces.Conjugacy.TwistLaws.exists_complete`: the completion.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces.Conjugacy.TwistLaws

variable {A Γ : Type*} [Group A] [MulAction A Γ] {D : CurveData A Γ} {H : ℕ} {f : ℕ → ℕ}
  {d : Γ → Γ → Γ → ℤ} (L : TwistLaws D H f d) {C P : Finset Γ} {r : Γ → Γ} {t t' : Γ → ℤ}
  {B M N : ℕ} {m a : A}

omit L in
/-- A member of the tuple carries the multicurve onto itself. -/
theorem inv_smul_mem_system {n : ℕ} {φ : Fin n → A} (h : D.IsSystem φ C) (i : Fin n) {c : Γ}
    (hc : c ∈ C) : (φ i)⁻¹ • c ∈ C := by
  classical
  have he : C.image (φ i • ·) = C :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 (h.2 i))
      (Finset.card_image_of_injective C (MulAction.injective (φ i))).ge
  obtain ⟨e, he', rfl⟩ := Finset.mem_image.1 (he.symm ▸ hc)
  rwa [inv_smul_smul]

include L

/-- A member of the tuple keeps the curves off the multicurve. -/
theorem off_inv_smul {n : ℕ} {φ : Fin n → A} (h : D.IsSystem φ C) (i : Fin n) {e : Γ}
    (he : D.Off C e) : D.Off C ((φ i)⁻¹ • e) := by
  refine ⟨fun hm => he.1 ?_, fun x hx => ?_⟩
  · simpa using h.2 i _ hm
  · rw [← L.inter_smul (φ i), smul_inv_smul]
    exact he.2 _ (h.2 i x hx)

/-- A nearly fixed marking moves the curves across a multicurve by small twists. -/
theorem twist_ref_le {g : A} (hH : H ≤ M) (hN : N ≤ M) (hg : D.Near N a (g * a)) {c x y : Γ}
    (hx : x ∈ D.family a) (hy : y ∈ D.family a) (hcx : D.inter c x ≠ 0)
    (hcy : D.inter (g • c) y ≠ 0) : (d (g • c) (g • x) y).natAbs ≤ f^[5] M := by
  have h1 : D.len a x ≤ f^[1] M := (L.len_family a x hx).trans (L.mono_f hH)
  have h2 : D.len a (g • x) ≤ f^[2] M := by
    refine (L.len_le_of_near hg _).2.trans (L.mul_le (hN.trans (L.le_iterate 1 M)) ?_)
    rwa [L.len_smul]
  have h3 : D.inter (g • x) y ≤ f^[3] M := by
    rw [Function.iterate_succ_apply']
    exact L.inter_le a _ y h2 (((L.len_family a y hy).trans (L.mono_f hH)).trans
      (L.iterate_le_iterate (k := 1) (by omega) le_rfl))
  refine (L.abs_twist_le (by rwa [L.inter_smul]) hcy).trans
    (L.mul_le (hH.trans (L.le_iterate 4 M)) ?_)
  have : _ ≤ f^[4] M := L.add_le h3 (Nat.zero_le _ : 0 ≤ f^[3] M)
  omega

/-- The image of a twisted marking under an element keeping the multicurve is twisted. -/
theorem isTwisted_smul {g : A} (hH : H ≤ B) (hr : ∀ c ∈ C, D.inter c (r c) ≠ 0)
    (hm : IsTwisted D d (f H) C P r t B m) (hg : ∀ c ∈ C, g • c ∈ C)
    (hg' : ∀ c ∈ C, g⁻¹ • c ∈ C) (hPm : ∀ q ∈ P, D.len m (g⁻¹ • q) ≤ M) (hB : B ≤ M)
    (href : ∀ c ∈ C, (d (g • c) (g • r c) (r (g • c))).natAbs ≤ M)
    (htw : ∀ c ∈ C, ∀ u, D.len m u ≤ f H → D.inter c u ≠ 0 →
      (d (g • c) (g • u) (g • r c) - t' (g • c)).natAbs ≤ M) :
    IsTwisted D d (f H) C P r t' (f^[2] M) (g * m) := by
  have hlen : ∀ q, D.len (g * m) q = D.len m (g⁻¹ • q) := fun q => by
    conv_lhs => rw [← smul_inv_smul g q, L.len_smul]
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun c' hc' x hx hcx => ?_⟩
  · rw [hlen]
    exact ((hm.1 _ (hg' q hq)).trans hB).trans (L.le_iterate 2 M)
  · rw [hlen]
    exact (hPm q hq).trans (L.le_iterate 2 M)
  · obtain ⟨c, hc, rfl⟩ : ∃ c ∈ C, g • c = c' := ⟨_, hg' c' hc', smul_inv_smul g c'⟩
    obtain ⟨u, rfl⟩ : ∃ u, g • u = x := ⟨_, smul_inv_smul g x⟩
    rw [L.len_smul] at hx
    have hcu : D.inter c u ≠ 0 := by rwa [L.inter_smul] at hcx
    have a1 := htw c hc u hx hcu
    have a2 := L.twist_add hcx (by rw [L.inter_smul]; exact hr c hc) (hr _ (hg c hc))
      (z := r (g • c)) (y := g • r c)
    have a3 := href c hc
    have b1 : _ ≤ f^[1] M := L.add_le (k := 0) (le_refl M) (le_refl M)
    have b2 : _ ≤ f^[2] M := L.add_le (le_refl (f^[1] M)) (le_refl (f^[1] M))
    have b3 := hH.trans hB
    omega

/-- **Completion.**  A filling family with small crossings and a marking which the tuple moves a
little give a state in which the curves with small crossings on the family are short. -/
theorem exists_complete {n : ℕ} {φ : Fin n → A} (hH : H ≤ N) (hC : D.IsSystem φ C)
    (hdisp : ∀ i, D.Near N a (φ i * a)) (hP : ∀ p ∈ P, D.Off C p) (hF : D.Fills C P)
    (hcard : P.card ≤ N) (hPP : ∀ p ∈ P, ∀ q ∈ P, D.inter p q ≤ N)
    (hPφ : ∀ i, ∀ p ∈ P, ∀ q ∈ P, D.inter p (φ i • q) ≤ N) :
    ∃ m, D.IsState φ (f^[59 + 3 * H] N) C m ∧
      ∀ e, D.Off C e → (∀ p ∈ P, D.inter p e ≤ N) → D.len m e ≤ f^[59 + 3 * H] N := by
  classical
  choose r hrm hr using L.exists_mem_family a
  obtain ⟨m₀, hm₀C, hm₀P⟩ := L.exists_short_marking hC.1 hP hF hH hPP
  obtain ⟨m, hm⟩ := L.exists_twisted (r := r) hC.1 hP (hH.trans (L.le_iterate _ N))
    (fun c _ => hr c) hm₀C hm₀P fun _ => 0
  rw [← Function.iterate_add_apply] at hm
  set B := f^[5 + (21 + 3 * H)] N with hBdef
  have hNB : N ≤ B := L.le_iterate _ N
  have hf1 : f^[1] N ≤ B := L.iterate_le_iterate (by omega) le_rfl
  have hoff : ∀ e, D.Off C e → (∀ p ∈ P, D.inter p e ≤ N) → D.len m e ≤ f^[15] B := by
    intro e he hpe
    refine L.len_le_of_twisted hC.1 hP hF (hH.trans hNB) (hcard.trans hNB) hm
      ((weight_eq_zero_of_off he).trans_le (Nat.zero_le _)) ?_ fun x _ c hc _ hce => absurd
        (he.2 c hc) hce
    exact (((weight_le hpe).trans (L.mul_le (k := 0) hcard le_rfl)).trans hf1).trans
      (L.le_iterate 3 B)
  have key : f^[33] B = f^[59 + 3 * H] N := by
    rw [hBdef, ← Function.iterate_add_apply, show 33 + (5 + (21 + 3 * H)) = 59 + 3 * H by omega]
  refine ⟨m, ⟨fun i => ?_, fun c hc => ?_⟩, fun e he hpe => ?_⟩
  · have himage := L.isTwisted_smul (t' := fun _ => 0) (M := f^[15] B) (g := φ i)
      (hH.trans hNB) (fun c _ => hr c) hm (hC.2 i) (fun c hc => inv_smul_mem_system hC i hc)
      (fun q hq => hoff _ (L.off_inv_smul hC i (hP q hq)) fun p hp => by
        rw [← L.inter_smul (φ i), smul_inv_smul, L.inter_comm]
        exact hPφ i q hq p hp)
      (L.le_iterate 15 B)
      (fun c hc => (L.twist_ref_le (hH.trans hNB) hNB (hdisp i) (hrm c) (hrm _) (hr c)
        (hr _)).trans (L.iterate_le_iterate (by omega) le_rfl))
      (fun c hc u hu hcu => by
        have a1 := hm.2.2 c hc u hu hcu
        rw [sub_zero] at a1 ⊢
        have a2 := L.twist_smul (φ i) hcu (hr c)
        have b1 : _ ≤ f^[1] B := L.add_le (k := 0) (le_refl B) (hH.trans hNB)
        have b2 := L.iterate_le_iterate (show 1 ≤ 15 by omega) (le_refl B)
        omega)
    rw [← Function.iterate_add_apply] at himage
    have hup : B ≤ f^[2 + 15] B := L.le_iterate _ B
    have hn := L.near_of_twisted (t := fun _ => 0) hC.1 hP hF ((hH.trans hNB).trans hup)
      ((hcard.trans hNB).trans hup) (fun c _ => hr c)
      ⟨fun q hq => (hm.1 q hq).trans hup, fun q hq => (hm.2.1 q hq).trans hup,
        fun c hc x hx hcx => (hm.2.2 c hc x hx hcx).trans hup⟩ himage (fun c _ => by simp)
    rwa [← Function.iterate_add_apply, key] at hn
  · exact ((hm.1 c hc).trans (L.le_iterate 33 B)).trans_eq key
  · exact ((hoff e he hpe).trans (L.iterate_le_iterate (by omega) le_rfl)).trans_eq key

end NormalSurfaces.Conjugacy.TwistLaws
