/-
Connectedness of a glued space, decided on lists in polynomial time.
-/
import Canon.Lemmas.NormalSurfaces.Decide.Classes
import Canon.Lemmas.NormalSurfaces.Verifier.ListTests

/-!
# Connectedness in polynomial time

The tetrahedra that are reached from the first one across faces are found by `n` rounds of one
loop.  The glued space is connected exactly when all of them are reached.

## Main definitions and results

* `NormalSurfaces.isReachedList`, with `NormalSurfaces.isReachedList_iff` and
  `NormalSurfaces.polyTime_isReachedList`.

This file contains lemmas and auxiliary definitions only.
-/

open Complexity NormalSurface TetrahedralGluing

namespace NormalSurfaces

/-- One round: a tetrahedron is reached when it or one of its neighbours is. -/
def reachStep (c : List ℕ) (S : List Bool) : List Bool :=
  (List.range c.headI).map fun t =>
    S.getD t false || anyBelow 4 fun a => S.getD (partnerAt c t a) false

/-- All tetrahedra are reached from the first one, and there is one. -/
def isReachedList (c : List ℕ) : Bool :=
  decide (0 < c.headI) && allBelow c.headI fun t =>
    ((reachStep c)^[c.headI] ((List.range c.headI).map fun u => u == 0)).getD t false

/-- The test of reached tetrahedra is computed in polynomial time. -/
theorem polyTime_isReachedList {α : Type} [PCode α] {c : α → List ℕ} (hc : PolyTime c)
    (hle : ∀ x, (c x).headI ≤ (c x).length) : PolyTime fun x => isReachedList (c x) := by
  have hn := polyTime_unary_headI hc hle
  obtain ⟨q, hq⟩ := hn.size_le
  have hinit : PolyTime fun x => (List.range (c x).headI).map fun u => u == 0 :=
    PolyTime.map (g := fun (_ : α) (u : ℕ) => u == 0)
      (polyTime_natBeq PolyTime.snd' (polyTime_const 0)) (PolyTime.listRange hn)
  -- the variables are `((x, S), t), a`
  have hS₂ : PolyTime fun r : ((α × List Bool) × ℕ) × ℕ => r.1.1.2 :=
    PolyTime.snd'.comp (PolyTime.fst'.comp PolyTime.fst')
  have hc₂ : PolyTime fun r : ((α × List Bool) × ℕ) × ℕ => c r.1.1.1 :=
    hc.comp (PolyTime.fst'.comp (PolyTime.fst'.comp PolyTime.fst'))
  have hpart := polyTime_partnerAt hc₂
    (PolyTime.snd'.comp (PolyTime.fst' (α := (α × List Bool) × ℕ) (β := ℕ))) PolyTime.snd'
  have hbody : PolyTime fun r : (α × List Bool) × ℕ =>
      r.1.2.getD r.2 false || anyBelow 4 fun a => r.1.2.getD (partnerAt (c r.1.1) r.2 a) false :=
    (polyTime_getD_nat (PolyTime.snd'.comp PolyTime.fst') PolyTime.snd').bor
      (polyTime_anyBelow (polyTime_const (List.replicate 4 ())) (polyTime_getD_nat hS₂ hpart))
  have hstep : PolyTime fun r : α × List Bool => reachStep (c r.1) r.2 :=
    PolyTime.map hbody (PolyTime.listRange (hn.comp PolyTime.fst'))
  have hlen : ∀ (x : α) (m : ℕ), ((reachStep (c x))^[m]
      ((List.range (c x).headI).map fun u => u == 0)).length = (c x).headI := by
    intro x m
    cases m with
    | zero => simp
    | succ m => rw [Function.iterate_succ_apply']; simp [reachStep]
  have hiter : PolyTime fun x => (reachStep (c x))^[(c x).headI]
      ((List.range (c x).headI).map fun u => u == 0) :=
    PolyTime.iterate (f := fun x S => reachStep (c x) S) hstep hinit hn (2 * q) fun x m _ => by
      have h := hq x
      rw [Complexity.size_replicate_unit] at h
      rw [Complexity.size_list_bool, hlen, Polynomial.eval_mul, Polynomial.eval_ofNat]
      omega
  exact (PolyTime.natLT (polyTime_const 0) (polyTime_headI hc)).band
    (polyTime_allBelow hn (polyTime_getD_nat (hiter.comp PolyTime.fst') PolyTime.snd'))

variable {n : ℕ} (g : TetrahedralGluing (Fin n))

/-- The tetrahedra reached after `k` rounds. -/
def reachedAfter (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun t => ((reachStep g.numberList)^[k]
    ((List.range n).map fun u => u == 0)).getD t.val false = true

/-- One more round adds the neighbours of reached tetrahedra. -/
theorem mem_reachedAfter_succ (k : ℕ) (t : Fin n) :
    t ∈ reachedAfter g (k + 1) ↔
      t ∈ reachedAfter g k ∨ ∃ a, (g.partner (t, a)).1 ∈ reachedAfter g k := by
  simp only [reachedAfter, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Function.iterate_succ_apply', reachStep,
    List.getD_eq_getElem _ _ (by simp [g.headI_numberList]),
    List.getElem_map, List.getElem_range]
  simp only [Bool.or_eq_true, anyBelow_iff]
  exact or_congr Iff.rfl ⟨fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, g.partnerAt_numberList t ⟨a, ha⟩ ▸ h⟩,
    fun ⟨a, h⟩ => ⟨a, a.isLt, (g.partnerAt_numberList t a).symm ▸ h⟩⟩

/-- The first round reaches the first tetrahedron alone. -/
theorem mem_reachedAfter_zero (t : Fin n) : t ∈ reachedAfter g 0 ↔ t.val = 0 := by
  rw [reachedAfter, Finset.mem_filter, Function.iterate_zero_apply,
    List.getD_eq_getElem _ _ (by simp)]
  simp

/-- **The test decides connectedness.** -/
theorem isReachedList_iff : isReachedList g.numberList = true ↔ ConnectedSpace g.space := by
  rw [← isConnectedList_iff]
  simp only [isReachedList, isConnectedList, g.headI_numberList, Bool.and_eq_true,
    allBelow_iff_forall_fin, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, isInvariantLabelling, beq_iff_eq, mem_boxList, g.partnerAt_numberList]
  refine and_congr_right fun hn' => ?_
  have hn : 0 < n := of_decide_eq_true hn'
  have hmem : ∀ t : Fin n, t ∈ reachedAfter g n ↔ ((reachStep g.numberList)^[n]
      ((List.range n).map fun u => u == 0)).getD t.val false = true := fun t => by
    rw [reachedAfter, Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ t)
  simp only [← hmem]
  constructor
  · intro hall s _
    by_cases hs : ∀ (t : Fin n) (a : Fin 4), s.getD t 0 = s.getD (g.partner (t, a)).1 0
    swap
    · exact Or.inl hs
    have key : ∀ k, ∀ t ∈ reachedAfter g k, s.getD t.val 0 = s.getD 0 0 := by
      intro k
      induction k with
      | zero => intro t ht; rw [(mem_reachedAfter_zero g t).1 ht]
      | succ k ih =>
        intro t ht
        rcases (mem_reachedAfter_succ g k t).1 ht with h | ⟨a, h⟩
        · exact ih t h
        · rw [hs t a]; exact ih _ h
    exact Or.inr fun t => key n t (hall t)
  · intro H t
    have hsub : ∀ k, reachedAfter g k ⊆ reachedAfter g (k + 1) := fun k t ht =>
      (mem_reachedAfter_succ g k t).2 (Or.inl ht)
    obtain ⟨k, hk, hstop⟩ : ∃ k ≤ n, reachedAfter g (k + 1) = reachedAfter g k := by
      by_contra! hne
      have hgrow : ∀ k ≤ n + 1, k ≤ (reachedAfter g k).card := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          intro hk
          exact (ih (by omega)).trans_lt (Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.2 ⟨hsub k, (hne k (by omega)).symm⟩))
      have := (hgrow (n + 1) le_rfl).trans (Finset.card_le_univ _)
      simp at this
    have hstable : ∀ m, k ≤ m → reachedAfter g m = reachedAfter g k := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => rfl
      | succ m _ ih => rw [← hstop]; ext u; simp only [mem_reachedAfter_succ, ih]
    let s : List ℕ := List.ofFn fun u : Fin n => if u ∈ reachedAfter g n then 1 else 0
    have hget : ∀ u : Fin n, s.getD u.val 0 = if u ∈ reachedAfter g n then 1 else 0 := fun u => by
      simp [s]
    have hclosed : ∀ (u : Fin n) (a : Fin 4),
        u ∈ reachedAfter g n ↔ (g.partner (u, a)).1 ∈ reachedAfter g n := by
      have h1 : ∀ (u : Fin n) (a : Fin 4),
          (g.partner (u, a)).1 ∈ reachedAfter g n → u ∈ reachedAfter g n := fun u a h => by
        rw [hstable n hk, ← hstop]
        exact (mem_reachedAfter_succ g k u).2 (Or.inr ⟨a, hstable n hk ▸ h⟩)
      intro u a
      refine ⟨fun h => h1 _ (g.partner (u, a)).2 ?_, h1 u a⟩
      rwa [g.partner_partner]
    rcases H s ⟨by simp [s], fun v hv => by
      obtain ⟨u, rfl⟩ := List.mem_ofFn.1 hv
      split_ifs <;> omega⟩ with h | h
    · exact absurd (fun u a => by rw [hget, hget]; exact if_congr (hclosed u a) rfl rfl) h
    · have h0 : (⟨0, hn⟩ : Fin n) ∈ reachedAfter g n := by
        have h00 : (⟨0, hn⟩ : Fin n) ∈ reachedAfter g 0 := (mem_reachedAfter_zero g _).2 rfl
        have : ∀ m, reachedAfter g 0 ⊆ reachedAfter g m := fun m => by
          induction m with
          | zero => exact subset_rfl
          | succ m ih => exact ih.trans (hsub m)
        exact this n h00
      have hts := h t
      rw [hget, show s.getD 0 0 = _ from hget ⟨0, hn⟩, if_pos h0] at hts
      by_contra hne
      rw [if_neg hne] at hts
      exact absurd hts (by omega)

end NormalSurfaces
