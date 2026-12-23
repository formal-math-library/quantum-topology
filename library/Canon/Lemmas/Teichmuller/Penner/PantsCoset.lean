/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.PantsHexagon
import Canon.Lemmas.Teichmuller.Penner.WPAxes
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# The seam reflections of a decomposition into pairs of pants

A group acts on the pieces, with two generators of the stabiliser of each piece, and by
unimodular matrices up to sign.  Every end of a piece has a partner, the next generator; if the
reflections of an end and its two partners agree on connected pieces, one reflection normalises
the whole group and, up to the group, inverts every end.

## Main definitions and statements

* `Teichmuller.Penner.SameCoset`: equal up to the group and sign.
* `Teichmuller.Penner.exists_partners`: **the partners and the reflection**.
-/

namespace Teichmuller.Penner

open Matrix

variable {G : Type*} [Group G] {ρ : G → Matrix (Fin 2) (Fin 2) ℝ}

/-- Two matrices differ by an element of the group and a sign. -/
def SameCoset (ρ : G → Matrix (Fin 2) (Fin 2) ℝ) (X Y : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∃ δ, X = ρ δ * Y ∨ X = -(ρ δ * Y)

/-- The adjugate of two-by-two matrices is an involution. -/
theorem adjugate_adjugate_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) : M.adjugate.adjugate = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]

variable (hdet : ∀ g, (ρ g).det = 1)
  (hmul : ∀ g h, ρ (g * h) = ρ g * ρ h ∨ ρ (g * h) = -(ρ g * ρ h))

include hdet hmul

/-- The identity acts by a sign. -/
theorem map_one_eq_or_neg : ρ 1 = 1 ∨ ρ 1 = -1 := by
  have e : (ρ 1).adjugate * ρ 1 = 1 := by rw [adjugate_mul, hdet, one_smul]
  have h := hmul 1 1
  rw [one_mul] at h
  rcases h with h | h
  · left
    have := congrArg ((ρ 1).adjugate * ·) h
    simp only [← Matrix.mul_assoc, e, Matrix.one_mul] at this
    exact this.symm
  · right
    have := congrArg ((ρ 1).adjugate * ·) h
    simp only [Matrix.mul_neg, ← Matrix.mul_assoc, e, Matrix.one_mul] at this
    rw [← this.symm.trans (by simp : (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1)]
    simp

/-- The inverse acts by the adjugate up to a sign. -/
theorem map_inv_eq_or_neg (g : G) : ρ g⁻¹ = (ρ g).adjugate ∨ ρ g⁻¹ = -(ρ g).adjugate := by
  have e : (ρ g).adjugate * ρ g = 1 := by rw [adjugate_mul, hdet, one_smul]
  have h := hmul g g⁻¹
  rw [mul_inv_cancel] at h
  rcases map_one_eq_or_neg hdet hmul with h1 | h1 <;> rcases h with h | h <;> rw [h1] at h <;>
    have h' := congrArg ((ρ g).adjugate * ·) h <;>
    simp only [Matrix.mul_neg, Matrix.mul_one, ← Matrix.mul_assoc, e, Matrix.one_mul] at h'
  · exact Or.inl h'.symm
  · exact Or.inr (by rw [h', neg_neg])
  · exact Or.inr h'.symm
  · exact Or.inl (neg_injective h'.symm)

/-- Conjugates act by conjugates up to a sign. -/
theorem map_conj_eq_or_neg (g x : G) : ρ (g * x * g⁻¹) = ρ g * ρ x * (ρ g).adjugate ∨
    ρ (g * x * g⁻¹) = -(ρ g * ρ x * (ρ g).adjugate) := by
  rcases hmul (g * x) g⁻¹ with h | h <;> rcases hmul g x with h' | h' <;>
    rcases map_inv_eq_or_neg hdet hmul g with h'' | h'' <;> rw [h, h', h''] <;> simp

/-- The relation is reflexive up to sign. -/
theorem SameCoset.of_eq_or_neg {X Y : Matrix (Fin 2) (Fin 2) ℝ} (h : X = Y ∨ X = -Y) :
    SameCoset ρ X Y := by
  refine ⟨1, ?_⟩
  rcases h with rfl | rfl <;> rcases map_one_eq_or_neg hdet hmul with h1 | h1 <;> simp [h1]

omit hdet in
/-- The relation is transitive. -/
theorem SameCoset.trans {X Y Z : Matrix (Fin 2) (Fin 2) ℝ} (h : SameCoset ρ X Y)
    (h' : SameCoset ρ Y Z) : SameCoset ρ X Z := by
  obtain ⟨δ, hδ⟩ := h
  obtain ⟨ε, hε⟩ := h'
  refine ⟨δ * ε, ?_⟩
  rcases hδ with rfl | rfl <;> rcases hε with rfl | rfl <;> rcases hmul δ ε with e | e <;>
    simp [e, Matrix.mul_assoc]

/-- The relation is symmetric. -/
theorem SameCoset.symm {X Y : Matrix (Fin 2) (Fin 2) ℝ} (h : SameCoset ρ X Y) :
    SameCoset ρ Y X := by
  obtain ⟨δ, hδ⟩ := h
  refine ⟨δ⁻¹, ?_⟩
  rcases hδ with rfl | rfl <;> rcases map_inv_eq_or_neg hdet hmul δ with e | e <;>
    simp [e, ← Matrix.mul_assoc, adjugate_mul, hdet]

/-- The relation moves with the group. -/
theorem SameCoset.conj {X Y : Matrix (Fin 2) (Fin 2) ℝ} (h : SameCoset ρ X Y) (g : G) :
    SameCoset ρ (ρ g * X * (ρ g).adjugate) (ρ g * Y * (ρ g).adjugate) := by
  obtain ⟨δ, hδ⟩ := h
  refine ⟨g * δ * g⁻¹, ?_⟩
  have e := conj_mul_conj (hdet g) (ρ δ) Y
  rcases hδ with rfl | rfl <;> rcases map_conj_eq_or_neg hdet hmul g δ with h' | h' <;>
    simp [h', e]

/-- A matrix inverting two generators carries their subgroup into the group. -/
theorem exists_mul_eq_of_mem_closure {J : Matrix (Fin 2) (Fin 2) ℝ} {A B : G}
    (hA : J * ρ A = (ρ A).adjugate * J) (hB : J * ρ B = (ρ B).adjugate * J) {g : G}
    (hg : g ∈ Subgroup.closure {A, B}) :
    ∃ g', J * ρ g = ρ g' * J ∨ J * ρ g = -(ρ g' * J) := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    refine ⟨x⁻¹, ?_⟩
    rcases map_inv_eq_or_neg hdet hmul x with e | e <;> rcases hx with rfl | rfl <;> simp [e, hA, hB]
  | one => exact ⟨1, by rcases map_one_eq_or_neg hdet hmul with e | e <;> simp [e]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨x', hx'⟩ := hx
    obtain ⟨y', hy'⟩ := hy
    refine ⟨x' * y', ?_⟩
    rcases hmul x y with e | e <;> rcases hmul x' y' with e' | e' <;>
      rcases hx' with hx' | hx' <;> rcases hy' with hy' | hy' <;>
      simp [e, e', ← Matrix.mul_assoc, hx'] <;> simp [Matrix.mul_assoc, hy']
  | inv x _ hx =>
    obtain ⟨x', hx'⟩ := hx
    refine ⟨x'⁻¹, ?_⟩
    have h' : (ρ x').adjugate * J = J * (ρ x).adjugate ∨
        (ρ x').adjugate * J = -(J * (ρ x).adjugate) := by
      rcases hx' with h | h <;> [left; right] <;>
        have h0 := congrArg (fun M => (ρ x').adjugate * M * (ρ x).adjugate) h <;>
        simp [Matrix.mul_assoc, mul_adjugate, hdet] at h0 <;>
        simp [← Matrix.mul_assoc, adjugate_mul, hdet] at h0 <;> simp [h0]
    rcases map_inv_eq_or_neg hdet hmul x with e | e <;>
      rcases map_inv_eq_or_neg hdet hmul x' with e' | e' <;>
      rcases h' with h | h <;> simp [e, e', h]

omit hdet hmul

/-- **The partners and the reflection.**  A choice of a next generator for every end of every
piece, such that, whenever linked pieces have the same reflection at their common ends and the
links connect all pieces, one reflection normalises the group and inverts, up to the group,
every end. -/
theorem exists_partners {α : Type*} [MulAction G α] (A B : α → G) (End : α → G → Prop)
    (hstab : ∀ a g, g • a = a → g ∈ Subgroup.closure {A a, B a})
    (hEnd : ∀ a N (g : G), End a N → End (g • a) (g * N * g⁻¹))
    (hcover : ∀ a N, End a N → ∃ σ, σ • a = a ∧ ∃ X ∈ ({A a, B a, A a * B a} : Set G),
      N = σ * X * σ⁻¹ ∨ N = σ * X⁻¹ * σ⁻¹) :
    ∃ h : α → G → G,
      (∀ a N, End a N → ∃ b γ, γ • b = a ∧
        ∃ XY ∈ ({(A b, B b), (B b, A b), (A b * B b, A b)} : Set (G × G)),
          (N = γ * XY.1 * γ⁻¹ ∨ N = γ * XY.1⁻¹ * γ⁻¹) ∧ h a N = γ * XY.2 * γ⁻¹) ∧
      ∀ ρ : G → Matrix (Fin 2) (Fin 2) ℝ, (∀ g, (ρ g).det = 1) →
        (∀ g h, ρ (g * h) = ρ g * ρ h ∨ ρ (g * h) = -(ρ g * ρ h)) →
        (∀ a, (ρ (A a) * ρ (B a) - ρ (B a) * ρ (A a)).det < 0) →
        (∀ a N, End a N → (ρ N * ρ (h a N) - ρ (h a N) * ρ N).det < 0) ∧
        ∀ L : α → α → G → Prop, (∀ a a' N, L a a' N → End a N ∧ End a' N) →
          (∀ a a' N, L a a' N → reflMat (ρ N) (ρ (h a N)) = reflMat (ρ N) (ρ (h a' N)) ∨
            reflMat (ρ N) (ρ (h a N)) = -reflMat (ρ N) (ρ (h a' N))) →
          (∀ P : α → Prop, (∀ a a' N, L a a' N → ∀ g : G, (P (g • a) ↔ P (g • a'))) →
            ∀ a a', P a → P a') →
          Nonempty α → ∃ J : Matrix (Fin 2) (Fin 2) ℝ, J.det = -1 ∧ J * J = 1 ∧
            (∀ g, ∃ g', J * ρ g * J = ρ g' ∨ J * ρ g * J = -ρ g') ∧
            ∀ a N, End a N → ∃ δ, (ρ δ * J).trace = 0 ∧
              ρ δ * J * ρ N = (ρ N).adjugate * (ρ δ * J) := by
  classical
  let rep : α → α := fun a => (Quotient.mk (MulAction.orbitRel G α) a).out
  have hsel : ∀ a, ∃ γ : G, γ • rep a = a := fun a => by
    obtain ⟨γ, hγ⟩ : rep a ∈ MulAction.orbit G a :=
      MulAction.orbitRel_apply.1 (Quotient.mk_out a)
    exact ⟨γ⁻¹, by rw [inv_smul_eq_iff]; exact hγ.symm⟩
  choose sel hsel using hsel
  have hrep : ∀ (g : G) a, rep (g • a) = rep a := fun g a => congrArg Quotient.out
    (Quotient.sound (s := MulAction.orbitRel G α) (MulAction.orbitRel_apply.2 ⟨g, rfl⟩))
  have key : ∀ a N, ∃ h : G, End a N → ∃ σ, σ • rep a = rep a ∧
      ∃ XY ∈ ({(A (rep a), B (rep a)), (B (rep a), A (rep a)),
          (A (rep a) * B (rep a), A (rep a))} : Set (G × G)),
        (N = (sel a * σ) * XY.1 * (sel a * σ)⁻¹ ∨ N = (sel a * σ) * XY.1⁻¹ * (sel a * σ)⁻¹) ∧
          h = (sel a * σ) * XY.2 * (sel a * σ)⁻¹ := by
    intro a N
    by_cases hN : End a N
    · have h' := hEnd a N (sel a)⁻¹ hN
      rw [inv_smul_eq_iff.2 (hsel a).symm, inv_inv] at h'
      obtain ⟨σ, hσ, X, hX, hN'⟩ := hcover _ _ h'
      obtain ⟨XY, hXY, rfl⟩ : ∃ XY ∈ ({(A (rep a), B (rep a)), (B (rep a), A (rep a)),
          (A (rep a) * B (rep a), A (rep a))} : Set (G × G)), XY.1 = X := by
        rcases hX with rfl | rfl | rfl
        · exact ⟨_, Or.inl rfl, rfl⟩
        · exact ⟨_, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨_, Or.inr (Or.inr rfl), rfl⟩
      refine ⟨_, fun _ => ⟨σ, hσ, XY, hXY, ?_, rfl⟩⟩
      rcases hN' with e | e <;> [left; right] <;>
        calc N = sel a * ((sel a)⁻¹ * N * sel a) * (sel a)⁻¹ := by group
          _ = _ := by rw [e]; group
    · exact ⟨1, fun h => absurd h hN⟩
  choose h hh using key
  refine ⟨h, fun a N hN => ?_, fun ρ hdet hmul hK => ?_⟩
  · obtain ⟨σ, hσ, XY, hXY, hN', hh'⟩ := hh a N hN
    exact ⟨rep a, sel a * σ, by rw [mul_smul, hσ, hsel], XY, hXY, hN', hh'⟩
  set R : α → Matrix (Fin 2) (Fin 2) ℝ := fun b => reflMat (ρ (A b)) (ρ (B b))
  set J : α → Matrix (Fin 2) (Fin 2) ℝ := fun a => ρ (sel a) * R (rep a) * (ρ (sel a)).adjugate
  have hR : ∀ b σ, σ • b = b → SameCoset ρ (ρ σ * R b * (ρ σ).adjugate) (R b) := by
    intro b σ hσ
    obtain ⟨σ', hσ'⟩ := exists_mul_eq_of_mem_closure (J := R b) hdet hmul reflMat_mul_left
      reflMat_mul_right (inv_mem (hstab b σ hσ))
    refine ⟨σ * σ', ?_⟩
    have h1 : R b * (ρ σ).adjugate = ρ σ' * R b ∨ R b * (ρ σ).adjugate = -(ρ σ' * R b) := by
      rcases map_inv_eq_or_neg hdet hmul σ with e | e <;> rw [e] at hσ'
      · exact hσ'
      · simpa [neg_eq_iff_eq_neg, or_comm] using hσ'
    rcases hmul σ σ' with e' | e' <;> rcases h1 with h1 | h1 <;>
      rw [Matrix.mul_assoc, h1] <;> simp [e', Matrix.mul_assoc]
  have hcomp : ∀ g g' (M : Matrix (Fin 2) (Fin 2) ℝ),
      ρ (g * g') * M * (ρ (g * g')).adjugate = ρ g * (ρ g' * M * (ρ g').adjugate) * (ρ g).adjugate := by
    intro g g' M
    rcases hmul g g' with e | e <;> rw [e]
    · rw [adjugate_mul_distrib]
      simp only [Matrix.mul_assoc]
    · rw [adjugate_neg_fin_two, adjugate_mul_distrib]
      simp [Matrix.mul_assoc]
  have hJ : ∀ (g : G) a, SameCoset ρ (ρ g * J a * (ρ g).adjugate) (J (g • a)) := by
    intro g a
    have hσ : ((sel (g • a))⁻¹ * (g * sel a)) • rep a = rep a := by
      rw [mul_smul, mul_smul, hsel, inv_smul_eq_iff, ← hrep g a, hsel]
    have h' := (hR _ _ hσ).conj hdet hmul (sel (g • a))
    rw [← hcomp, mul_inv_cancel_left, hcomp] at h'
    simpa only [J, hrep] using h'
  -- the reflection of an end and its partner
  have hpart : ∀ a N, End a N → (ρ N * ρ (h a N) - ρ (h a N) * ρ N).det < 0 ∧
      SameCoset ρ (reflMat (ρ N) (ρ (h a N))) (J a) := by
    intro a N hN
    obtain ⟨σ, hσ, XY, hXY, hN', hh'⟩ := hh a N hN
    set b := rep a
    set γ := sel a * σ
    have hZ : (ρ XY.1 * ρ XY.2 - ρ XY.2 * ρ XY.1).det < 0 ∧
        SameCoset ρ (reflMat (ρ XY.1) (ρ XY.2)) (R b) := by
      rcases hXY with rfl | rfl | rfl
      · exact ⟨hK b, SameCoset.of_eq_or_neg hdet hmul (Or.inl rfl)⟩
      · refine ⟨?_, SameCoset.of_eq_or_neg hdet hmul (Or.inr reflMat_swap)⟩
        rw [← neg_sub (ρ (A b) * ρ (B b)), det_neg, Fintype.card_fin]
        simpa using hK b
      · have hc := (det_commutator_mul_self_left (B := ρ (B b)) (hdet (A b))).trans_lt (hK b)
        have hr := reflMat_mul_self_left (B := ρ (B b)) (hdet (A b))
        simp only
        rcases hmul (A b) (B b) with e | e <;> rw [e]
        · exact ⟨hc, A b, Or.inr hr⟩
        · refine ⟨?_, A b, Or.inl ?_⟩
          · rw [Matrix.neg_mul, Matrix.mul_neg, ← neg_sub', det_neg, Fintype.card_fin]
            simpa using hc
          · rw [reflMat, Matrix.neg_mul, Matrix.mul_neg, ← neg_sub', det_neg, Fintype.card_fin,
              smul_neg]
            simp only [even_two.neg_pow, one_pow, one_mul]
            rw [show _ • _ = reflMat (ρ (A b) * ρ (B b)) (ρ (A b)) from rfl, hr, neg_neg]
    obtain ⟨hZ, hZR⟩ := hZ
    set P := ρ γ with hP
    have hPd : P.det = 1 := hdet γ
    set U := P * ρ XY.1 * P.adjugate
    set V := P * ρ XY.2 * P.adjugate
    have hUV : (U * V - V * U).det < 0 := (det_commutator_conj hPd).trans_lt hZ
    have hNU : ρ N = U ∨ ρ N = -U ∨ ρ N = U.adjugate ∨ ρ N = -U.adjugate := by
      have hn : U.adjugate = P * (ρ XY.1).adjugate * P.adjugate := by
        rw [adjugate_mul_distrib, adjugate_mul_distrib, adjugate_adjugate_fin_two P, Matrix.mul_assoc]
      rcases hN' with e | e <;> subst e
      · rcases map_conj_eq_or_neg hdet hmul γ XY.1 with e | e <;> simp [e, U, P]
      · rcases map_conj_eq_or_neg hdet hmul γ XY.1⁻¹ with e | e <;>
          rcases map_inv_eq_or_neg hdet hmul XY.1 with e' | e' <;> simp [e, e', hn, P]
    have hhV : ρ (h a N) = V ∨ ρ (h a N) = -V := by
      rw [hh']
      exact map_conj_eq_or_neg hdet hmul γ XY.2
    set X := reflMat U V
    have hadj : X * U.adjugate = U * X := by
      show reflMat U V * U.adjugate = U * reflMat U V
      rw [reflMat, smul_mul_assoc, commutator_mul_adjugate_left, mul_smul_comm]
    have hXN : X * ρ N = (ρ N).adjugate * X := by
      rcases hNU with e | e | e | e <;>
        simp [e, adjugate_neg_fin_two, X, reflMat_mul_left, hadj, adjugate_adjugate_fin_two U]
    have hXh : X * ρ (h a N) = (ρ (h a N)).adjugate * X := by
      rcases hhV with e | e <;> rw [e]
      · exact reflMat_mul_right
      · simp [adjugate_neg_fin_two, X, reflMat_mul_right]
    have hneg : (ρ N * ρ (h a N) - ρ (h a N) * ρ N).det < 0 := by
      have e4 : ∀ W : Matrix (Fin 2) (Fin 2) ℝ, W = U * V - V * U ∨ W = -(U * V - V * U) →
          W.det < 0 := by
        rintro W (rfl | rfl)
        · exact hUV
        · rw [det_neg, Fintype.card_fin]
          simpa using hUV
      refine e4 _ ?_
      have hadjU : U.adjugate * V - V * U.adjugate = -(U * V - V * U) := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, adjugate_fin_two] <;>
          ring
      have hadjU' : V * U.adjugate - U.adjugate * V = U * V - V * U := by
        rw [← neg_sub, hadjU, neg_neg]
      rcases hNU with e | e | e | e <;> rcases hhV with e' | e' <;> rw [e, e'] <;>
        simp only [Matrix.neg_mul, Matrix.mul_neg, neg_sub_neg, neg_neg, hadjU, hadjU'] <;>
        simp
    refine ⟨hneg, ?_⟩
    refine (SameCoset.of_eq_or_neg hdet hmul (Y := X) ?_).trans hmul ?_
    · rcases eq_or_eq_neg_reflMat hneg hXN hXh (det_reflMat hUV) with e | e
      · exact Or.inl e.symm
      · exact Or.inr (by rw [e, neg_neg])
    rw [show X = P * reflMat (ρ XY.1) (ρ XY.2) * P.adjugate from reflMat_conj hPd]
    refine (hZR.conj hdet hmul γ).trans hmul ?_
    rw [hcomp]
    exact (hR _ _ hσ).conj hdet hmul (sel a)
  refine ⟨fun a N hN => (hpart a N hN).1, fun L hLEnd hL hconn ⟨a₀⟩ => ?_⟩
  have hall : ∀ a, SameCoset ρ (J a) (J a₀) := fun a => by
    refine hconn (fun a => SameCoset ρ (J a) (J a₀)) (fun b b' N hb g => ?_) a₀ a
      (SameCoset.of_eq_or_neg hdet hmul (Or.inl rfl))
    have hbb : SameCoset ρ (J b) (J b') :=
      (((hpart b N (hLEnd _ _ _ hb).1).2.symm hdet hmul).trans hmul
        (SameCoset.of_eq_or_neg hdet hmul (hL _ _ _ hb))).trans hmul
        (hpart b' N (hLEnd _ _ _ hb).2).2
    have e : SameCoset ρ (J (g • b)) (J (g • b')) :=
      (((hJ g b).symm hdet hmul).trans hmul (hbb.conj hdet hmul g)).trans hmul (hJ g b')
    exact ⟨fun hP => (e.symm hdet hmul).trans hmul hP, fun hP => e.trans hmul hP⟩
  set J₀ := J a₀
  have hJJ : J₀ * J₀ = 1 ∧ J₀.det = -1 := by
    have e := hdet (sel a₀)
    refine ⟨?_, ?_⟩
    · show ρ (sel a₀) * R (rep a₀) * (ρ (sel a₀)).adjugate *
        (ρ (sel a₀) * R (rep a₀) * (ρ (sel a₀)).adjugate) = 1
      rw [conj_mul_conj e, reflMat_mul_self (hK _), Matrix.mul_one, mul_adjugate, e, one_smul]
    · simp [J₀, J, R, det_mul, det_adjugate, e, det_reflMat (hK _)]
  refine ⟨J₀, hJJ.2, hJJ.1, fun g => ?_, fun a N hN => ?_⟩
  · obtain ⟨δ, hδ⟩ := ((hJ g⁻¹ a₀).trans hmul (hall (g⁻¹ • a₀)))
    refine ⟨g * δ, ?_⟩
    have key : ∀ W : Matrix (Fin 2) (Fin 2) ℝ, (ρ g).adjugate * J₀ * ρ g = W * J₀ →
        J₀ * ρ g * J₀ = ρ g * W := fun W h => by
      calc J₀ * ρ g * J₀ = ρ g * ((ρ g).adjugate * J₀ * ρ g) * J₀ := by
            simp [← Matrix.mul_assoc, mul_adjugate, hdet]
        _ = ρ g * W := by rw [h]; simp [Matrix.mul_assoc, hJJ.1]
    have hW : (ρ g).adjugate * J₀ * ρ g = ρ δ * J₀ ∨
        (ρ g).adjugate * J₀ * ρ g = -ρ δ * J₀ := by
      rcases map_inv_eq_or_neg hdet hmul g with e | e <;> rw [e] at hδ <;>
        simpa only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, adjugate_neg_fin_two,
          adjugate_adjugate_fin_two] using hδ
    rcases hW with h | h <;> rw [key _ h] <;> rcases hmul g δ with e' | e' <;>
      simp [e']
  · obtain ⟨hneg, hco⟩ := hpart a N hN
    obtain ⟨δ, hδ⟩ := hco.trans hmul (hall a)
    refine ⟨δ, ?_⟩
    have hX : ρ δ * J₀ = reflMat (ρ N) (ρ (h a N)) ∨
        ρ δ * J₀ = -reflMat (ρ N) (ρ (h a N)) := by
      rcases hδ with h | h <;> simp [h]
    rcases hX with e | e <;> rw [e] <;> simp [trace_reflMat, reflMat_mul_left]

end Teichmuller.Penner
