/-
States of an invariant multicurve are joined.
-/
import Canon.Lemmas.NormalSurfaces.Conjugacy.Sweep.Retract
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Joining two states

At every weight of the sweep the ball of least curves either fills, and is completed to a state
by the twists of the first state, or has a larger invariant multicurve next to it, in which the
first state is retracted.  Neighbouring stations are joined by the twist step or, inside a larger
multicurve, by induction.

## Main results

* `NormalSurfaces.Conjugacy.Toolkit.joined`: any two states are joined, with an iterate of the
  bound.

This file contains lemmas and auxiliary definitions only.
-/

open Relation

namespace NormalSurfaces.Conjugacy

/-- The ball around an invariant set and two families is in the set and their balls. -/
theorem mem_union_of_mem_orbitBall {A Γ : Type*} [Group A] [MulAction A Γ] [DecidableEq Γ] {r : ℕ}
    {φ : Fin r → A} {V : Finset Γ} (hinv : ∀ i, ∀ v ∈ V, φ i • v ∈ V ∧ (φ i)⁻¹ • v ∈ V)
    (P P' : Finset Γ) (j : ℕ) {p : Γ} (hp : p ∈ orbitBall φ (V ∪ (P ∪ P')) j) :
    p ∈ V ∪ (orbitBall φ P j ∪ orbitBall φ P' j) := by
  refine Toolkit.orbitBall_induction
    (R := fun j p => p ∈ V ∪ (orbitBall φ P j ∪ orbitBall φ P' j))
    (fun p hp => hp) (fun j p hp => ?_) (fun j i p hp => ?_) j hp
  · exact Finset.union_subset_union_right (Finset.union_subset_union
      (subset_orbitBall_succ P j) (subset_orbitBall_succ P' j)) hp
  · simp only [Finset.mem_union] at hp ⊢
    rcases hp with hp | hp | hp
    · exact ⟨Or.inl (hinv i p hp).1, Or.inl (hinv i p hp).2⟩
    all_goals
      have hmap : ∀ S : Finset Γ, p ∈ orbitBall φ S j →
          φ i • p ∈ orbitBall φ S (j + 1) ∧ (φ i)⁻¹ • p ∈ orbitBall φ S (j + 1) :=
        fun S h => smul_mem_orbitBall h i
    · exact ⟨Or.inr (Or.inl (hmap P hp).1), Or.inr (Or.inl (hmap P hp).2)⟩
    · exact ⟨Or.inr (Or.inr (hmap P' hp).1), Or.inr (Or.inr (hmap P' hp).2)⟩

namespace Toolkit

variable {A Γ : Type*} [Group A] [MulAction A Γ] [DecidableEq Γ] {H : ℕ} {f : ℕ → ℕ}
  (T : Toolkit A Γ H f) {r : ℕ} {φ : Fin r → A} {C : Finset Γ} {M e : ℕ} {a : A}

/-- A marking put at a family: completed by twists when the family fills, else retracted to an
invariant multicurve next to the family. -/
def IsStation (φ : Fin r → A) (M : ℕ) (C B : Finset Γ) (m : A) : Prop :=
  (T.Fills C B ∧ T.IsState φ (f^[4] M) C m ∧
      ∀ d, T.Off C d → (∀ p ∈ B, T.inter p d ≤ f^[3] M) → T.len m d ≤ f^[4] M) ∨
    ∃ C', T.IsSystem φ C' ∧ C ⊂ C' ∧ T.IsState φ (f^[8] M) C' m ∧
      (∀ x ∈ C', ∀ p ∈ B, T.inter x p = 0) ∧
      ∀ x ∈ C', x ∉ C → ∀ d, T.inter x d ≤ f H * (T.weight C d + T.weight B d)

include T

/-- The curves of two invariant multicurves off a third are kept. -/
theorem smul_mem_union_sdiff {C C₁ C₂ : Finset Γ} (hC : T.IsSystem φ C) (h₁ : T.IsSystem φ C₁)
    (h₂ : T.IsSystem φ C₂) {v : Γ} (hv : v ∈ (C₁ ∪ C₂) \ C) (i : Fin r) :
    φ i • v ∈ (C₁ ∪ C₂) \ C ∧ (φ i)⁻¹ • v ∈ (C₁ ∪ C₂) \ C := by
  obtain ⟨hv', hvC⟩ := Finset.mem_sdiff.1 hv
  have hv' := Finset.mem_union.1 hv'
  exact ⟨Finset.mem_sdiff.2 ⟨Finset.mem_union.2 (hv'.imp (h₁.2 i v) (h₂.2 i v)),
      fun h => hvC (by simpa using T.inv_smul_mem hC i h)⟩,
    Finset.mem_sdiff.2 ⟨Finset.mem_union.2 (hv'.imp (T.inv_smul_mem h₁ i) (T.inv_smul_mem h₂ i)),
      fun h => hvC (by simpa using hC.2 i _ h)⟩⟩

/-- Two invariant multicurves and two small families are few. -/
theorem card_union_le {C C₁ C₂ B B' : Finset Γ} (hH : H ≤ M) (h₁ : T.IsSystem φ C₁)
    (h₂ : T.IsSystem φ C₂) (hcard : B.card ≤ M) (hcard' : B'.card ≤ M) :
    ((C₁ ∪ C₂) \ C ∪ (B ∪ B')).card ≤ f^[5] M := by
    refine ((Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_union_le _ _))
      (Finset.card_union_le _ _))).trans ?_
    have h1 := T.add_le (k := 0) (l := 0) (N := M) ((T.card_le h₁.1).trans hH)
      ((T.card_le h₂.1).trans hH)
    have h2 := T.add_le (k := 0) (l := 0) (N := M) hcard hcard'
    have h3 := T.add_le h1 h2
    exact (show _ ≤ _ by omega : _ ≤ f^[max (max 0 0 + 1) (max 0 0 + 1) + 1] M).trans
      (T.iterate_le_iterate (by simp) le_rfl)

/-- A ball which fills gives a station. -/
theorem exists_station (hC : T.IsSystem φ C) (hH : H ≤ M) (hr : r ≤ M) (hM : 4 ≤ M)
    (ha : T.IsState φ M C a)
    {P : Finset Γ} (hne : ∀ c, T.Off C c → ∃ p ∈ P, T.Linked C c p)
    (hoff : ∀ p ∈ orbitBall φ P H, T.Off C p)
    (hcard : (orbitBall φ P H).card ≤ M)
    (hinter : ∀ p ∈ orbitBall φ P (H + 1), ∀ q ∈ orbitBall φ P (H + 1), T.inter p q ≤ M) :
    ∃ m, T.IsStation φ M C (orbitBall φ P H) m := by
  have h3 := T.le_iterate 3 M
  have hsub := subset_orbitBall_succ (φ := φ) P H
  rcases T.fills_or_exists_system P hC hoff hne with hF | ⟨C', hC', hlt, hdis, hle⟩
  · obtain ⟨m, hm, hlen⟩ := T.exists_complete (orbitBall φ P H) (hH.trans h3) hC
      (fun i => T.near_mono (ha.1 i) h3) hoff hF (hcard.trans h3)
      (fun p hp q hq => (hinter p (hsub hp) q (hsub hq)).trans h3)
      (fun i p hp q hq => (hinter p (hsub hp) _ ((smul_mem_orbitBall hq i).1)).trans h3)
    exact ⟨m, Or.inl ⟨hF, by rwa [← Function.iterate_succ_apply' f] at hm,
      fun d hd hd' => by rw [Function.iterate_succ_apply']; exact hlen d hd hd'⟩⟩
  · obtain ⟨m, hm⟩ := T.exists_retract hC' hH hr hM ha.1
    exact ⟨m, Or.inr ⟨C', hC', hlt, hm, hdis, hle⟩⟩

/-- The crossings of a curve next to a family with a curve off the multicurve. -/
theorem inter_le_of_next {B : Finset Γ} {x d : Γ} {k : ℕ} (hH : H ≤ M) (hB : B.card ≤ M)
    (hle : T.inter x d ≤ f H * (T.weight C d + T.weight B d)) (hd : ∀ c ∈ C, T.inter c d = 0)
    (h : ∀ p ∈ B, T.inter p d ≤ f^[k] M) : T.inter x d ≤ f^[k + 2] M := by
  rw [show T.weight C d = 0 from Finset.sum_eq_zero hd, Nat.zero_add] at hle
  have hw : T.weight B d ≤ B.card * f^[k] M :=
    (Finset.sum_le_card_nsmul B _ _ h).trans_eq (smul_eq_mul _ _)
  refine (hle.trans (Nat.mul_le_mul_left _ hw)).trans ?_
  exact (T.mul_le (T.f_le_iterate hH) (T.mul_le (k := 0) (l := k) hB le_rfl)).trans
    (T.iterate_le_iterate (by omega) le_rfl)

variable (IH : ∀ C', C ⊂ C' → T.IsSystem φ C' → ∀ X, M ≤ X → ∀ x y, T.IsState φ X C' x →
  T.IsState φ X C' y → T.Joined φ (f^[e] X) C' x y)

include IH

/-- A larger invariant multicurve joins states by the induction. -/
theorem joined_of_ssubset {C' : Finset Γ} (hlt : C ⊂ C') (hC' : T.IsSystem φ C') {k : ℕ}
    (hk : k ≤ 8) {x y : A} (hx : T.IsState φ (f^[k] M) C' x) (hy : T.IsState φ (f^[k] M) C' y) :
    T.Joined φ (f^[e + 9] M) C x y :=
  T.joined_mono (T.joined_subset (IH C' hlt hC' (f^[k] M) (T.le_iterate k M) x y hx hy)
    hlt.subset) (by rw [← Function.iterate_add_apply]; exact T.iterate_le_iterate (by omega) le_rfl)

/-- Two invariant multicurves next to the balls of neighbouring families. -/
theorem joined_two (hC : T.IsSystem φ C) (hH : H ≤ M) (hr : r ≤ M) (hM : 4 ≤ M)
    (ha : T.IsState φ M C a)
    {P P' : Finset Γ} (hmeet : ∀ c, T.Off C c → ∃ p ∈ P, T.Linked C c p)
    (hoff : ∀ p ∈ orbitBall φ P (H + 1) ∪ orbitBall φ P' (H + 1), T.Off C p)
    (hcard : (orbitBall φ P H).card ≤ M) (hcard' : (orbitBall φ P' H).card ≤ M)
    (hinter : ∀ p ∈ orbitBall φ P (H + 1) ∪ orbitBall φ P' (H + 1),
      ∀ q ∈ orbitBall φ P (H + 1) ∪ orbitBall φ P' (H + 1), T.inter p q ≤ M)
    {C₁ C₂ : Finset Γ} {m₁ m₂ : A} (h₁ : T.IsSystem φ C₁) (h₂ : T.IsSystem φ C₂)
    (hlt₁ : C ⊂ C₁) (hlt₂ : C ⊂ C₂) (hm₁ : T.IsState φ (f^[8] M) C₁ m₁)
    (hm₂ : T.IsState φ (f^[8] M) C₂ m₂)
    (hnext : ∀ x ∈ C₁ ∪ C₂, x ∉ C → ∀ p ∈ orbitBall φ P (H + 1) ∪ orbitBall φ P' (H + 1),
      T.inter x p ≤ f^[2] M)
    (h12 : ∀ x ∈ C₁, x ∉ C → ∀ y ∈ C₂, y ∉ C → T.inter x y ≤ f^[5] M) :
    T.Joined φ (f^[e + 9] M) C m₁ m₂ := by
  set V := (C₁ ∪ C₂) \ C with hV
  set U := V ∪ (orbitBall φ P H ∪ orbitBall φ P' H) with hU
  set U' := V ∪ (orbitBall φ P (H + 1) ∪ orbitBall φ P' (H + 1)) with hU'
  have hUU' : U ⊆ U' := Finset.union_subset_union_right
    (Finset.union_subset_union (subset_orbitBall_succ P H) (subset_orbitBall_succ P' H))
  have hmem : ∀ v ∈ V, v ∉ C ∧ (v ∈ C₁ ∨ v ∈ C₂) := fun v hv =>
    ⟨(Finset.mem_sdiff.1 hv).2, Finset.mem_union.1 (Finset.mem_sdiff.1 hv).1⟩
  have hoffV : ∀ v ∈ U', T.Off C v := fun v hv => (Finset.mem_union.1 hv).elim
    (fun hv => (hmem v hv).2.elim
      (fun h => T.off_of_subset h₁.1 hlt₁.subset h (hmem v hv).1)
      fun h => T.off_of_subset h₂.1 hlt₂.subset h (hmem v hv).1) (hoff v)
  have hinv : ∀ i, ∀ v ∈ V, φ i • v ∈ V ∧ (φ i)⁻¹ • v ∈ V := fun i v hv =>
    T.smul_mem_union_sdiff hC h₁ h₂ hv i
  have hUinter : ∀ p ∈ U', ∀ q ∈ U', T.inter p q ≤ f^[5] M := by
    have h25 : f^[2] M ≤ f^[5] M := T.iterate_le_iterate (by omega) le_rfl
    intro p hp q hq
    rcases Finset.mem_union.1 hp with hp | hp <;> rcases Finset.mem_union.1 hq with hq | hq
    · obtain ⟨hpC, hp'⟩ := hmem p hp
      obtain ⟨hqC, hq'⟩ := hmem q hq
      rcases hp' with hp' | hp' <;> rcases hq' with hq' | hq'
      · rw [T.inter_eq_zero_of_isMulti h₁.1 hp' hq']; exact Nat.zero_le _
      · exact h12 p hp' hpC q hq' hqC
      · rw [T.inter_comm]; exact h12 q hq' hqC p hp' hpC
      · rw [T.inter_eq_zero_of_isMulti h₂.1 hp' hq']; exact Nat.zero_le _
    · exact (hnext p (Finset.mem_sdiff.1 hp).1 (hmem p hp).1 q hq).trans h25
    · rw [T.inter_comm]
      exact (hnext q (Finset.mem_sdiff.1 hq).1 (hmem q hq).1 p hp).trans h25
    · exact (hinter p hp q hq).trans (T.le_iterate 5 M)
  have hmap : ∀ i, ∀ q ∈ U, φ i • q ∈ U' := fun i q hq => by
    simp only [hU, hU', Finset.mem_union] at hq ⊢
    rcases hq with hq | hq | hq
    exacts [Or.inl (hinv i q hq).1, Or.inr (Or.inl ((smul_mem_orbitBall hq i).1)),
      Or.inr (Or.inr ((smul_mem_orbitBall hq i).1))]
  have h5 := T.le_iterate 5 M
  have hsubU : ∀ p ∈ orbitBall φ (V ∪ (P ∪ P')) H, p ∈ U := fun p hp =>
    mem_union_of_mem_orbitBall hinv P P' H hp
  rcases T.fills_or_exists_system (V ∪ (P ∪ P')) hC (fun p hp => hoffV p (hUU' (hsubU p hp)))
    (fun c hc => (hmeet c hc).imp fun p hp =>
      ⟨Finset.mem_union_right _ (Finset.mem_union_left _ hp.1), hp.2⟩) with
    hF | ⟨C₃, h₃, hlt₃, hdis, -⟩
  · have hF' : T.Fills C U := fun c hc => (hF c hc).imp fun p hp => ⟨hsubU p hp.1, hp.2⟩
    have hVcard : U.card ≤ f^[5] M := T.card_union_le hH h₁ h₂ hcard hcard'
    obtain ⟨w, hw, hlen⟩ := T.exists_complete U (hH.trans h5) hC
      (fun i => T.near_mono (ha.1 i) h5)
      (fun p hp => hoffV p (hUU' hp)) hF' hVcard
      (fun p hp q hq => hUinter p (hUU' hp) q (hUU' hq))
      (fun i p hp q hq => hUinter p (hUU' hp) _ (hmap i q hq))
    rw [← Function.iterate_succ_apply' f] at hw
    have hwlen : ∀ v ∈ V, T.len w v ≤ f^[6] M := fun v hv => by
      rw [Function.iterate_succ_apply']
      exact hlen v (hoffV v (Finset.mem_union_left _ hv)) fun p hp =>
        hUinter p (hUU' hp) v (Finset.mem_union_left _ hv)
    have hstate : ∀ C', C ⊂ C' → C' ⊆ C₁ ∪ C₂ → T.IsState φ (f^[6] M) C' w := fun C' _ hsub =>
      ⟨hw.1, fun x hx => if h : x ∈ C then hw.2 x h else
        hwlen x (Finset.mem_sdiff.2 ⟨hsub hx, h⟩)⟩
    have h68 : f^[6] M ≤ f^[8] M := T.iterate_le_iterate (by omega) le_rfl
    exact (T.joined_of_ssubset IH hlt₁ h₁ le_rfl hm₁
      (T.isState_mono (hstate C₁ hlt₁ Finset.subset_union_left) h68)).trans
      (T.joined_of_ssubset IH hlt₂ h₂ le_rfl
        (T.isState_mono (hstate C₂ hlt₂ Finset.subset_union_right) h68) hm₂)
  · have hdis' : ∀ x ∈ C₃, ∀ p ∈ V, T.inter x p = 0 := fun x hx p hp =>
      hdis x hx p (orbitBall_mono φ _ (Nat.zero_le H) (Finset.mem_union_left _ hp))
    have hsys : ∀ C', T.IsSystem φ C' → C ⊂ C' → C' ⊆ C₁ ∪ C₂ → T.IsSystem φ (C' ∪ C₃) :=
      fun C' h' _ hsub => T.isSystem_union h' h₃ fun x hx y hy => by
        by_cases hxC : x ∈ C
        · exact T.inter_eq_zero_of_isMulti h₃.1 (hlt₃.subset hxC) hy
        · rw [T.inter_comm]
          exact hdis' y hy x (Finset.mem_sdiff.2 ⟨hsub hx, hxC⟩)
    have hs₁ := hsys C₁ h₁ hlt₁ Finset.subset_union_left
    have hs₂ := hsys C₂ h₂ hlt₂ Finset.subset_union_right
    obtain ⟨r₁, hr₁'⟩ := T.exists_retract hs₁ hH hr hM ha.1
    obtain ⟨r₂, hr₂'⟩ := T.exists_retract hs₂ hH hr hM ha.1
    exact ((T.joined_of_ssubset IH hlt₁ h₁ (by omega) hm₁
        (T.isState_subset hr₁' Finset.subset_union_left)).trans
      (T.joined_of_ssubset IH hlt₃ h₃ (by omega)
        (T.isState_subset hr₁' Finset.subset_union_right)
        (T.isState_subset hr₂' Finset.subset_union_right))).trans
      (T.joined_of_ssubset IH hlt₂ h₂ (by omega)
        (T.isState_subset hr₂' Finset.subset_union_left) hm₂)

/-- Stations at the balls of neighbouring families are joined. -/
theorem joined_station (hC : T.IsSystem φ C) (hH : H ≤ M) (hr : r ≤ M) (hM : 4 ≤ M)
    (ha : T.IsState φ M C a)
    {P P' : Finset Γ} {m m' : A} (hmeet : ∀ c, T.Off C c → ∃ p ∈ P, T.Linked C c p)
    (hoff₀ : ∀ p ∈ orbitBall φ P (H + 1) ∪ orbitBall φ P' (H + 1), T.Off C p)
    (hcard : (orbitBall φ P H).card ≤ M) (hcard' : (orbitBall φ P' H).card ≤ M)
    (hinter₀ : ∀ p ∈ orbitBall φ P (H + 1) ∪ orbitBall φ P' (H + 1),
      ∀ q ∈ orbitBall φ P (H + 1) ∪ orbitBall φ P' (H + 1), T.inter p q ≤ M)
    (hm : T.IsStation φ M C (orbitBall φ P H) m) (hm' : T.IsStation φ M C (orbitBall φ P' H) m') :
    T.Joined φ (f^[e + 9] M) C m m' := by
  have hl : ∀ {p}, p ∈ orbitBall φ P H →
      p ∈ orbitBall φ P (H + 1) ∪ orbitBall φ P' (H + 1) := fun hp =>
    Finset.mem_union_left _ (subset_orbitBall_succ P H hp)
  have hl' : ∀ {p}, p ∈ orbitBall φ P' H →
      p ∈ orbitBall φ P (H + 1) ∪ orbitBall φ P' (H + 1) := fun hp =>
    Finset.mem_union_right _ (subset_orbitBall_succ P' H hp)
  have hoff : ∀ p ∈ orbitBall φ P H, T.Off C p := fun p hp => hoff₀ p (hl hp)
  have hoff' : ∀ p ∈ orbitBall φ P' H, T.Off C p := fun p hp => hoff₀ p (hl' hp)
  have hinter : ∀ p ∈ orbitBall φ P H, ∀ q ∈ orbitBall φ P' H, T.inter p q ≤ M :=
    fun p hp q hq => hinter₀ p (hl hp) q (hl' hq)
  have hinter' : ∀ p ∈ orbitBall φ P' H, ∀ q ∈ orbitBall φ P' H, T.inter p q ≤ M :=
    fun p hp q hq => hinter₀ p (hl' hp) q (hl' hq)
  have h3 := T.le_iterate 3 M
  have hnext : ∀ {B₁ : Finset Γ} {x d : Γ}, B₁.card ≤ M →
      T.inter x d ≤ f H * (T.weight C d + T.weight B₁ d) → T.Off C d →
      (∀ p ∈ B₁, T.inter p d ≤ M) → T.inter x d ≤ f^[2] M :=
    fun hB hle hd h => T.inter_le_of_next (k := 0) hH hB hle hd.2 h
  have h48 : f^[4] M ≤ f^[8] M := T.iterate_le_iterate (by omega) le_rfl
  rcases hm with ⟨hF, hs, hlen⟩ | ⟨C₁, h₁, hlt₁, hs₁, -, hle₁⟩ <;>
    rcases hm' with ⟨hF', hs', hlen'⟩ | ⟨C₂, h₂, hlt₂, hs₂, -, hle₂⟩
  · refine T.joined_mono (T.joined_of_fills (orbitBall φ P' H) (hH.trans (T.le_iterate 4 M))
      hC hs hs' hoff' hF'
      (hcard'.trans (T.le_iterate 4 M)) fun p hp =>
        ⟨hlen p (hoff' p hp) fun q hq => (hinter q hq p hp).trans h3,
          hlen' p (hoff' p hp) fun q hq => (hinter' q hq p hp).trans h3⟩) ?_
    rw [← Function.iterate_succ_apply' f]
    exact T.iterate_le_iterate (by omega) le_rfl
  · refine T.joined_of_ssubset IH hlt₂ h₂ le_rfl
      (T.isState_mono (M := f^[4] M) ⟨hs.1, fun x hx => ?_⟩ h48) hs₂
    by_cases hxC : x ∈ C
    · exact hs.2 x hxC
    refine hlen x (T.off_of_subset h₂.1 hlt₂.subset hx hxC) fun p hp => ?_
    rw [T.inter_comm]
    exact (hnext hcard' (hle₂ x hx hxC p) (hoff p hp) fun q hq => by
      rw [T.inter_comm]; exact hinter p hp q hq).trans
        (T.iterate_le_iterate (by omega) le_rfl)
  · refine T.joined_symm (T.joined_of_ssubset IH hlt₁ h₁ le_rfl
      (T.isState_mono (M := f^[4] M) ⟨hs'.1, fun x hx => ?_⟩ h48) hs₁)
    by_cases hxC : x ∈ C
    · exact hs'.2 x hxC
    refine hlen' x (T.off_of_subset h₁.1 hlt₁.subset hx hxC) fun p hp => ?_
    rw [T.inter_comm]
    exact (hnext hcard (hle₁ x hx hxC p) (hoff' p hp) fun q hq => hinter q hq p hp).trans
      (T.iterate_le_iterate (by omega) le_rfl)
  · refine T.joined_two IH hC hH hr hM ha hmeet hoff₀ hcard hcard' hinter₀ h₁ h₂ hlt₁ hlt₂ hs₁ hs₂
      (fun x hx hxC p hp => ?_) fun x hx hxC y hy hyC => ?_
    · rcases Finset.mem_union.1 hx with hx | hx
      · exact hnext hcard (hle₁ x hx hxC p) (hoff₀ p hp) fun q hq => hinter₀ q (hl hq) p hp
      · exact hnext hcard' (hle₂ x hx hxC p) (hoff₀ p hp) fun q hq => hinter₀ q (hl' hq) p hp
    · refine (T.inter_le_of_next (k := 2) hH hcard (hle₁ x hx hxC y)
        (T.off_of_subset h₂.1 hlt₂.subset hy hyC).2 fun p hp => ?_).trans
          (T.iterate_le_iterate (by omega) le_rfl)
      rw [T.inter_comm]
      exact hnext hcard' (hle₂ y hy hyC p) (hoff p hp) fun q hq => by
        rw [T.inter_comm]; exact hinter p hp q hq

/-- A state in which the family is short is joined to a station of the family. -/
theorem joined_station_start (hC : T.IsSystem φ C) (hH : H ≤ M) {b : A}
    (hb : T.IsState φ M C b) {B : Finset Γ} {m : A} (hoff : ∀ p ∈ B, T.Off C p)
    (hcard : B.card ≤ M) (hinter : ∀ p ∈ B, ∀ q ∈ B, T.inter p q ≤ M)
    (hlenB : ∀ p ∈ B, T.len b p ≤ M) (hm : T.IsStation φ M C B m) :
    T.Joined φ (f^[e + 9] M) C b m := by
  have h4 := T.le_iterate 4 M
  rcases hm with ⟨hF, hs, hlen⟩ | ⟨C₁, h₁, hlt₁, hs₁, -, hle₁⟩
  · refine T.joined_mono (T.joined_of_fills B (hH.trans h4) hC (T.isState_mono hb h4) hs hoff hF
      (hcard.trans h4) fun p hp => ⟨(hlenB p hp).trans h4,
        hlen p (hoff p hp) fun q hq => (hinter q hq p hp).trans (T.le_iterate 3 M)⟩) ?_
    rw [← Function.iterate_succ_apply' f]
    exact T.iterate_le_iterate (by omega) le_rfl
  refine T.joined_of_ssubset IH hlt₁ h₁ le_rfl
    (T.isState_mono (M := f^[6] M)
      ⟨fun i => T.near_mono (hb.1 i) (T.le_iterate 6 M), fun x hx => ?_⟩
      (T.iterate_le_iterate (by omega) le_rfl)) hs₁
  by_cases hxC : x ∈ C
  · exact (hb.2 x hxC).trans (T.le_iterate 6 M)
  have hswap : ∀ S : Finset Γ,
      ∑ y ∈ T.family b, T.weight S y = ∑ p ∈ S, T.weight (T.family b) p := fun S => by
    simp only [CurveData.weight]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun y _ => T.inter_comm p y
  have hfH := T.f_le_iterate hH (f := f) (N := M)
  have hC' : C.card ≤ f^[0] M := (T.card_le hC.1).trans hH
  have hB' : B.card ≤ f^[0] M := hcard
  have hsum : ∑ y ∈ T.family b, (T.weight C y + T.weight B y) ≤
      (C.card + B.card) * (f H * M) := by
    rw [Finset.sum_add_distrib, hswap, hswap, Nat.add_mul]
    exact Nat.add_le_add
      ((Finset.sum_le_card_nsmul C _ _ fun p hp => (T.weight_le b p).trans
        (Nat.mul_le_mul_left _ (hb.2 p hp))).trans_eq (smul_eq_mul _ _))
      ((Finset.sum_le_card_nsmul B _ _ fun p hp => (T.weight_le b p).trans
        (Nat.mul_le_mul_left _ (hlenB p hp))).trans_eq (smul_eq_mul _ _))
  calc T.len b x ≤ f H * T.weight (T.family b) x := T.len_le_weight b x
    _ ≤ f H * (f H * ∑ y ∈ T.family b, (T.weight C y + T.weight B y)) :=
        Nat.mul_le_mul_left _ (by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun y _ => by rw [T.inter_comm]; exact hle₁ x hx hxC y)
    _ ≤ f H * (f H * ((C.card + B.card) * (f H * M))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsum)
    _ ≤ f^[6] M := (T.mul_le hfH (T.mul_le hfH (T.mul_le
        ((Nat.le_add_right _ 2).trans (T.add_le hC' hB'))
        (T.mul_le (l := 0) hfH le_rfl)))).trans (T.iterate_le_iterate (by omega) le_rfl)

omit IH

/-- **States are joined.** With `H` at most `card C + d`, two states of bound `N` of an invariant
multicurve `C` are joined with the bound `f^[16 (d + 1)] N`. -/
theorem joined (d : ℕ) : ∀ {C : Finset Γ} {N : ℕ} {a b : A}, T.IsSystem φ C → H ≤ C.card + d →
    H ≤ N → r ≤ N → 4 ≤ N → T.IsState φ N C a → T.IsState φ N C b →
      T.Joined φ (f^[18 * (d + 1)] N) C a b := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro C N a b hC hd hH hr hN ha hb
    obtain ⟨Q, hQcard, hQoff, hQ⟩ := T.exists_pieces hC.1
    rcases Q.eq_empty_or_nonempty with hQe | hQne
    · refine T.joined_mono (T.joined_of_fills ∅ hH hC ha hb (by simp) (fun c hc => ?_)
        (by simp) (by simp)) ?_
      · obtain ⟨q, hq, -⟩ := hQ c hc
        exact absurd hq (hQe ▸ Finset.notMem_empty q)
      · rw [show f N = f^[1] N from rfl]
        exact T.iterate_le_iterate (by omega) le_rfl
    obtain ⟨t, P, hne, hoff, hcard, hinter, hP0, hPt⟩ :=
      T.exists_sweep hC hH hr hN ha hb hQcard hQoff hQ hQne
    set M := f^[8] N with hMdef
    have hNM : N ≤ M := T.le_iterate 8 N
    have ha' := T.isState_mono ha hNM
    have hb' := T.isState_mono hb hNM
    have hsame : ∀ k, ∀ p ∈ orbitBall φ (P k) (H + 1), ∀ q ∈ orbitBall φ (P k) (H + 1),
        T.inter p q ≤ M := fun k p hp q hq => hinter k p hp q (Or.inl hq)
    choose m hm using fun k =>
      T.exists_station hC (hH.trans hNM) (hr.trans hNM) (hN.trans hNM) ha' (hne k)
        (hoff k) (hcard k) (hsame k)
    have hsub : ∀ k, orbitBall φ (P k) H ⊆ orbitBall φ (P k) (H + 1) :=
      fun k => subset_orbitBall_succ (P k) H
    have IH : ∀ C', C ⊂ C' → T.IsSystem φ C' → ∀ X, M ≤ X → ∀ x y, T.IsState φ X C' x →
        T.IsState φ X C' y → T.Joined φ (f^[18 * d] X) C' x y := by
      intro C' hlt hC' X hX x y hx hy
      have h1 := Finset.card_lt_card hlt
      have h2 := T.card_le hC'.1
      refine T.joined_mono (ih (d - 1) (by omega) hC' (by omega) (hH.trans (hNM.trans hX))
        (hr.trans (hNM.trans hX)) (hN.trans (hNM.trans hX)) hx hy) ?_
      exact T.iterate_le_iterate (by omega) le_rfl
    have hbound : f^[18 * d + 9] M ≤ f^[18 * (d + 1)] N := by
      rw [hMdef, ← Function.iterate_add_apply]
      exact T.iterate_le_iterate (by omega) le_rfl
    have hchain : ∀ k, T.Joined φ (f^[18 * d + 9] M) C (m 0) (m k) := by
      intro k
      induction k with
      | zero => exact ReflTransGen.refl
      | succ k ihk =>
        refine ihk.trans (T.joined_station IH hC (hH.trans hNM) (hr.trans hNM) (hN.trans hNM) ha'
          (hne k) (fun p hp => ?_)
          (hcard k) (hcard (k + 1)) (fun p hp q hq => ?_) (hm k) (hm (k + 1)))
        · rcases Finset.mem_union.1 hp with hp | hp
          · exact T.off_orbitBall hC (hoff k) hp
          · exact T.off_orbitBall hC (hoff (k + 1)) hp
        · rcases Finset.mem_union.1 hp with hp | hp <;> rcases Finset.mem_union.1 hq with hq | hq
          · exact hsame k p hp q hq
          · exact hinter k p hp q (Or.inr hq)
          · rw [T.inter_comm]; exact hinter k q hq p (Or.inr hp)
          · exact hsame (k + 1) p hp q hq
    have hends : ∀ (x : A) (k : ℕ), T.IsState φ M C x →
        (∀ p ∈ orbitBall φ (P k) H, T.len x p ≤ M) →
        T.Joined φ (f^[18 * d + 9] M) C x (m k) := fun x k hx hlen =>
      T.joined_station_start IH hC (hH.trans hNM) hx (hoff k) (hcard k)
        (fun p hp q hq => hsame k p (hsub k hp) q (hsub k hq)) hlen (hm k)
    exact T.joined_mono (((hends a 0 ha' hP0).trans (hchain t)).trans
      (T.joined_symm (hends b t hb' hPt))) hbound

end Toolkit

end NormalSurfaces.Conjugacy
