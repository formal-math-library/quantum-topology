/-
The frontier of a set of whole lakes changes its type an even number of times.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.SheetDisc

/-!
# Exits of a set of lakes

From an exit of a set of whole lakes one step along the frontier leads to another exit, and no two
exits step to one. So the steps permute the exits, and a type of exits changes along them an even
number of times.

## Main results

* `PatternedComplex.exists_exitStep`, `PatternedComplex.even_card_changes`.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable {C : PatternedComplex} {A : Finset (Fin C.size)} (hA : ∀ d ∈ A, C.next d ∈ A)
include hA

/-- At the head of an exit the turn meets an exit. -/
theorem exists_exitStep {d : Fin C.size} (hd : C.IsExitOf A d) :
    ∃ e, C.IsRimStep (C.IsExitOf A) d e := by
  classical
  have key : ∀ n, (∀ m < n, ¬ C.IsExitOf A ((⇑C.turn)^[m] (C.next d))) →
      (⇑C.turn)^[n] (C.next d) ∈ A := by
    intro n
    induction n with
    | zero => exact fun _ => hA d hd.1
    | succ n ih =>
      intro h
      rw [Function.iterate_succ_apply', turn_apply]
      exact hA _ (by_contra fun hn => h n (Nat.lt_succ_self n)
        ⟨ih fun m hm => h m (hm.trans (Nat.lt_succ_self n)), hn⟩)
  have hex : ∃ n, C.IsExitOf A ((⇑C.turn)^[n] (C.next d)) := by
    by_contra hno
    push Not at hno
    refine hd.2 ?_
    have h := key (orderOf C.turn - 1) fun m _ => hno m
    have e : C.next d = C.turn (C.boundaryMate d) := by
      rw [turn_apply, boundaryMate_boundaryMate]
    rwa [e, ← Function.iterate_succ_apply, Nat.succ_eq_add_one,
      Nat.sub_add_cancel (orderOf_pos _), ← Perm.coe_pow, pow_orderOf_eq_one, Perm.one_apply] at h
  exact ⟨_, Nat.find hex, rfl, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩

/-- No two exits step to one. -/
theorem eq_of_exitStep {d d' e : Fin C.size} (hd : C.IsExitOf A d) (hd' : C.IsExitOf A d')
    (h : C.IsRimStep (C.IsExitOf A) d e) (h' : C.IsRimStep (C.IsExitOf A) d' e) : d = d' := by
  wlog hle : h.choose ≤ h'.choose generalizing d d'
  · exact (this hd' hd h' h (Nat.le_of_not_le hle)).symm
  obtain ⟨hn, -, -⟩ := h.choose_spec
  obtain ⟨hn', -, hmin⟩ := h'.choose_spec
  generalize h.choose = n at hn hle
  generalize h'.choose = m at hn' hle hmin
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [← hn', Function.iterate_add_apply] at hn
  have e' := (C.turn.injective.iterate n) hn
  rcases j with _ | j
  · exact C.next.injective e'
  exfalso
  have hin : ∀ i ≤ j, (⇑C.turn)^[i] (C.next d') ∈ A ∧
      C.boundaryMate ((⇑C.turn)^[i] (C.next d')) ∈ A := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨hA _ hd'.1, by_contra fun hx => hmin 0 (by omega) ⟨hA _ hd'.1, hx⟩⟩
    | succ i ih =>
      intro hi
      have hx : (⇑C.turn)^[i + 1] (C.next d') ∈ A := by
        rw [Function.iterate_succ_apply', turn_apply]
        exact hA _ (ih (by omega)).2
      exact ⟨hx, by_contra fun hy => hmin (i + 1) (by omega) ⟨hx, hy⟩⟩
  rw [Function.iterate_succ_apply', turn_apply] at e'
  have hd₀ := C.next.injective e'
  refine hd.2 ?_
  rw [hd₀, boundaryMate_boundaryMate]
  exact (hin j le_rfl).1

/-- **The frontier changes from one type to the other as often as back.** -/
theorem even_card_changes (p : Fin C.size → Prop) :
    Even (Nat.card {d // C.IsExitOf A d ∧ ∃ e, C.IsRimStep (C.IsExitOf A) d e ∧
      ¬ (p d ↔ p e)}) := by
  classical
  let E := {d // C.IsExitOf A d}
  let σ : E → E := fun d =>
    ⟨(exists_exitStep hA d.2).choose, (exists_exitStep hA d.2).choose_spec.choose_spec.2.1⟩
  have hσ : ∀ d : E, C.IsRimStep (C.IsExitOf A) d.1 (σ d).1 := fun d =>
    (exists_exitStep hA d.2).choose_spec
  have huniq : ∀ {d e e'}, C.IsRimStep (C.IsExitOf A) d e →
      C.IsRimStep (C.IsExitOf A) d e' → e = e' := by
    rintro d _ _ ⟨n, rfl, hn, hmin⟩ ⟨m, rfl, hm, hmin'⟩
    rcases lt_trichotomy n m with h | rfl | h
    · exact absurd hn (hmin' n h)
    · rfl
    · exact absurd hm (hmin m h)
  have hinj : Function.Injective σ := fun d d' e =>
    Subtype.ext (eq_of_exitStep hA d.2 d'.2 (hσ d) (e ▸ hσ d'))
  have hcard : (Finset.univ.filter fun d : E => p (σ d).1).card =
      (Finset.univ.filter fun d : E => p d.1).card := by
    rw [← Finset.card_map ⟨σ, hinj⟩]
    refine congrArg Finset.card (Finset.ext fun d => ?_)
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨x, hx, e⟩ => e ▸ hx, fun h => ?_⟩
    obtain ⟨x, rfl⟩ := (Finite.injective_iff_surjective.1 hinj) d
    exact ⟨x, h, rfl⟩
  have hsum : Nat.card {d // C.IsExitOf A d ∧ ∃ e, C.IsRimStep (C.IsExitOf A) d e ∧
      ¬ (p d ↔ p e)} =
      (Finset.univ.filter fun d : E => p d.1 ∧ ¬ p (σ d).1).card +
        (Finset.univ.filter fun d : E => p (σ d).1 ∧ ¬ p d.1).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun x _ h h' => h'.2 h.1),
      ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      ⟨fun d => ⟨⟨d.1, d.2.1⟩, ?_⟩, fun d => ⟨d.1.1, d.1.2, _, hσ d.1, ?_⟩,
        fun _ => rfl, fun _ => rfl⟩
    · obtain ⟨-, e, he, hp⟩ := d.2
      obtain rfl := huniq he (hσ ⟨d.1, d.2.1⟩)
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hd' : p d.1
      · exact .inl ⟨hd', fun h => hp (iff_of_true hd' h)⟩
      · exact .inr ⟨(not_iff.1 hp).1 hd', hd'⟩
    · have := d.2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at this
      tauto
  have h₁ := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun d : E => p d.1) (fun d => p (σ d).1)
  have h₂ := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun d : E => p (σ d).1) (fun d => p d.1)
  simp only [Finset.filter_filter] at h₁ h₂
  have hcomm : (Finset.univ.filter fun d : E => p (σ d).1 ∧ p d.1) =
      Finset.univ.filter fun d : E => p d.1 ∧ p (σ d).1 :=
    Finset.filter_congr fun _ _ => and_comm
  rw [hcomm] at h₂
  exact ⟨(Finset.univ.filter fun d : E => p d.1 ∧ ¬ p (σ d).1).card, by omega⟩

end NormalSurfaces.Knottedness.PatternedComplex
