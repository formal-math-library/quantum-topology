/-
The circles of a collapsible subgraph.
-/
import Canon.Lemmas.Surface.FatGraph.ChainCount
import Canon.Lemmas.Surface.FatGraph.CollapsibleCount
import Canon.Lemmas.Surface.FatGraph.CycleClass

/-!
# The circles of a collapsible subgraph

In a connected graph, the peripheral circles inside a proper collapsible subgraph have no common
vertex, and no path in the subgraph joins one of them to a marked vertex or to another one.
Without one edge of each circle the subgraph is contractible.

* `Surface.FatGraph.IsCollapsible.mem_circle`: a path from a special vertex to a circle runs
  on it.
* `Surface.FatGraph.IsCollapsible.eq_of_sameVertex`: circles with a common vertex are equal.
* `Surface.FatGraph.IsCollapsible.exists_circleEdges`: one dart for each circle.
* `Surface.FatGraph.IsContractible.isBalanced`: closed paths in a forest are balanced.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G : FatGraph} {A C D : Set G.Dart} {c u v : G.Dart} {l m : List G.Dart}

/-- A generator of a peripheral circle: the boundary cycle from it and its reverse form the
circle, whose vertices are unmarked and are passed once. -/
def IsCircleGenerator (G : FatGraph) (C : Set G.Dart) (c : G.Dart) : Prop :=
  (∀ d, d ∈ C ↔ ∃ n : ℕ, d = G.next^[n] c ∨ d = G.τ (G.next^[n] c)) ∧
    (∀ d ∈ C, d ∉ G.marked) ∧
    ∀ m n : ℕ, G.SameVertex (G.next^[m] c) (G.next^[n] c) → G.next^[m] c = G.next^[n] c

theorem IsCircleGenerator.isPeripheralCircle (hc : G.IsCircleGenerator C c) :
    G.IsPeripheralCircle C :=
  ⟨c, hc⟩

namespace IsCircleGenerator

variable (hc : G.IsCircleGenerator C c)
include hc

theorem iterate_mem (n : ℕ) : G.next^[n] c ∈ C :=
  (hc.1 _).2 ⟨n, Or.inl rfl⟩

theorem mem : c ∈ C :=
  hc.iterate_mem 0

theorem τ_mem {d : G.Dart} (hd : d ∈ C) : G.τ d ∈ C := by
  obtain ⟨n, rfl | rfl⟩ := (hc.1 _).1 hd
  · exact (hc.1 _).2 ⟨n, Or.inr rfl⟩
  · rw [G.τ_τ]
    exact hc.iterate_mem n

/-- The dart after a forward one, along a path in the circle without backtrack. -/
theorem eq_next {n : ℕ} {b : G.Dart} (hb : b ∈ C)
    (h : G.SameVertex (G.τ (G.next^[n] c)) b) (hne : b ≠ G.τ (G.next^[n] c)) :
    b = G.next^[n + 1] c := by
  have hn := (sameVertex_τ_next (G.next^[n] c)).symm.trans h
  rw [← Function.iterate_succ_apply' G.next] at hn
  obtain ⟨k, rfl | rfl⟩ := (hc.1 b).1 hb
  · exact (hc.2.2 _ _ hn).symm
  · have h' := hn.trans (sameVertex_τ_next (G.next^[k] c))
    rw [← Function.iterate_succ_apply' G.next] at h'
    have e := hc.2.2 _ _ h'
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at e
    exact absurd (congrArg G.τ (G.next_injective e).symm) hne

/-- In a connected graph a proper circle is passed in one direction by its boundary cycle. -/
theorem τ_iterate_ne (hG : G.IsConnected) (hC : C ≠ Set.univ) (m n : ℕ) :
    G.τ (G.next^[m] c) ≠ G.next^[n] c := by
  intro h
  have h₁ : G.next (G.next^[m] c) = G.τ (G.next^[m] c) := by
    rw [h, ← Function.iterate_succ_apply' G.next]
    refine hc.2.2 _ _ ?_
    rw [Function.iterate_succ_apply', ← h]
    exact (sameVertex_τ_next _).symm
  have h₂ : G.next (G.τ (G.next^[m] c)) = G.next^[m] c := by
    rw [h, ← Function.iterate_succ_apply' G.next]
    refine hc.2.2 _ _ ?_
    rw [Function.iterate_succ_apply', ← h]
    have := (sameVertex_τ_next (G.τ (G.next^[m] c))).symm
    rwa [G.τ_τ] at this
  generalize hy : G.next^[m] c = y at h₁ h₂
  have hfix : ∀ {a b : G.Dart}, G.SameVertex a b → G.σ a = a → b = a := by
    intro a b hab ha
    obtain ⟨i, rfl⟩ := hab.exists_nat_pow_eq
    clear hab
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, ha]
  have hτy : G.σ (G.τ y) = G.τ y := h₁
  have hσy : G.σ y = y := by
    have : G.σ (G.τ (G.τ y)) = y := h₂
    rwa [G.τ_τ] at this
  have hyC : y ∈ C := hy ▸ hc.iterate_mem m
  have hwalk : ∀ (l : List G.Dart) (a b : G.Dart), (a = y ∨ a = G.τ y) → G.IsWalk a l b →
      (b = y ∨ b = G.τ y) := by
    intro l
    induction l with
    | nil =>
      rintro a b (rfl | rfl) hw
      exacts [Or.inl (hfix hw hσy), Or.inr (hfix hw hτy)]
    | cons x l ih =>
      rintro a b (rfl | rfl) ⟨h', hw⟩
      · exact ih _ b (Or.inr (congrArg G.τ (hfix h' hσy))) hw
      · exact ih _ b (Or.inl ((congrArg G.τ (hfix h' hτy)).trans (G.τ_τ y))) hw
  refine hC (Set.eq_univ_of_forall fun b => ?_)
  obtain ⟨l, hl⟩ := hG.2 y b
  rcases hwalk l y b (Or.inl rfl) hl with rfl | rfl
  exacts [hyC, hc.τ_mem hyC]

/-- The boundary cycle is a closed path without backtracks. -/
theorem exists_closed_walk (hG : G.IsConnected) (hC : C ≠ Set.univ) {d : G.Dart} (hd : d ∈ C) :
    ∃ l, l ≠ [] ∧ (∀ x ∈ l, x ∈ C) ∧ (∀ x ∈ C, x ∈ l ∨ G.τ x ∈ l) ∧ G.IsReduced l ∧
      G.IsWalk d l d := by
  -- the forward dart at the vertex of `d`
  obtain ⟨n, hn⟩ : ∃ n, G.SameVertex d (G.next^[n] c) := by
    obtain ⟨n, rfl | rfl⟩ := (hc.1 d).1 hd
    · exact ⟨n, SameVertex.refl _ _⟩
    · exact ⟨n + 1, Function.iterate_succ_apply' G.next n c ▸ sameVertex_τ_next _⟩
  set a := G.next^[n] c with ha
  refine ⟨G.cycleWord a, ?_, fun x hx => ?_, fun x hx => ?_, ?_,
    ((isWalk_cycleWord a).congr_start hn).congr_end hn.symm⟩
  · rw [← List.length_pos_iff, length_cycleWord]
    exact cyclePeriod_pos a
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    rw [ha, ← Function.iterate_add_apply]
    exact hc.iterate_mem _
  · have key : ∀ i, G.next^[i] c ∈ G.cycleWord a := fun i => by
      obtain ⟨p, hp, hpa⟩ : ∃ p, n ≤ p ∧ G.next^[p] c = G.next^[i] c := by
        refine ⟨i + n * G.cyclePeriod c, ?_, ?_⟩
        · exact (Nat.le_mul_of_pos_right n (cyclePeriod_pos c)).trans (Nat.le_add_left _ _)
        · rw [Function.iterate_add_apply, cyclePeriod,
          (Function.IsPeriodicPt.const_mul (Function.isPeriodicPt_minimalPeriod G.next c) n).eq]
      refine List.mem_map.2 ⟨(p - n) % G.cyclePeriod a,
        List.mem_range.2 (Nat.mod_lt _ (cyclePeriod_pos a)), ?_⟩
      rw [cyclePeriod, Function.iterate_mod_minimalPeriod_eq, ha, ← Function.iterate_add_apply,
        Nat.sub_add_cancel hp, hpa]
    obtain ⟨i, rfl | rfl⟩ := (hc.1 x).1 hx
    · exact Or.inl (key i)
    · refine Or.inr ?_
      rw [G.τ_τ]
      exact key i
  · refine (List.isChain_map _).2 ((List.isChain_range _ _).2 fun i _ e => ?_)
    rw [Function.iterate_succ_apply'] at e
    rw [ha, ← Function.iterate_add_apply, ← Function.iterate_succ_apply' G.next] at e
    exact hc.τ_iterate_ne hG hC _ _ e.symm

/-- A closed path of the circle without backtracks, also at its ends, runs over each edge. -/
theorem mem_or_τ_mem (hm : m ≠ []) (hw : G.IsWalk u m u) (hr : G.IsReduced m)
    (he : m.head hm ≠ G.τ (m.getLast hm)) (hmC : ∀ x ∈ m, x ∈ C) : c ∈ m ∨ G.τ c ∈ m := by
  suffices ∀ (m : List G.Dart) (u : G.Dart) (hm : m ≠ []), G.IsWalk u m u → G.IsReduced m →
      m.head hm ≠ G.τ (m.getLast hm) → (∀ x ∈ m, x ∈ C) →
      (∃ n : ℕ, G.next^[n] c ∈ m) → c ∈ m by
    obtain ⟨n, h | h⟩ := (hc.1 _).1 (hmC _ (List.head_mem hm))
    · exact Or.inl (this m u hm hw hr he hmC ⟨n, h ▸ List.head_mem hm⟩)
    · have hm' : G.revWalk m ≠ [] := by simpa [revWalk] using hm
      have hτ : G.next^[n] c ∈ G.revWalk m :=
        List.mem_map.2 ⟨m.head hm, List.mem_reverse.2 (List.head_mem hm), by rw [h, G.τ_τ]⟩
      have e₁ : (G.revWalk m).head hm' = G.τ (m.getLast hm) := Option.some.inj <| by
        rw [← List.head?_eq_some_head hm']
        simp [revWalk, List.getLast?_eq_some_getLast hm]
      have e₂ : (G.revWalk m).getLast hm' = G.τ (m.head hm) := Option.some.inj <| by
        rw [← List.getLast?_eq_some_getLast hm']
        simp [revWalk, List.head?_eq_some_head hm]
      obtain ⟨x, hx, hxc⟩ := List.mem_map.1 (this (G.revWalk m) u hm' hw.revWalk hr.revWalk
        (by rw [e₁, e₂, G.τ_τ]; exact fun k => he k.symm)
        (fun x hx => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          exact hc.τ_mem (hmC y (List.mem_reverse.1 hy))) ⟨n, hτ⟩)
      exact Or.inr (by rw [← hxc, G.τ_τ]; exact List.mem_reverse.1 hx)
  intro m u hm hw hr he hmC ⟨n, hn⟩
  have hsucc : ∀ i, G.next^[i] c ∈ m → G.next^[i + 1] c ∈ m := by
    intro i hi
    obtain ⟨p, q, hpq⟩ := List.append_of_mem hi
    subst hpq
    obtain ⟨w, hp, hw₂⟩ := isWalk_append.1 hw
    cases q with
    | nil =>
      have hlast := (hp.congr_end (SameVertex.refl G w))
      have hh : (p ++ [G.next^[i] c]).head hm ∈ p ++ [G.next^[i] c] := List.head_mem hm
      refine hc.eq_next (hmC _ hh) (hw₂.2.trans (hw.sameVertex_head hm)) ?_ ▸ hh
      simpa using he
    | cons b q =>
      refine hc.eq_next (hmC b (by simp)) hw₂.2.1
        (List.isChain_cons_cons.1 (List.isChain_append.1 hr).2.1).1 ▸ by simp
  have hall : ∀ k, G.next^[n + k] c ∈ m := fun k => by
    induction k with
    | zero => exact hn
    | succ k ih => exact hsucc _ ih
  have := hall (n * G.cyclePeriod c - n)
  rwa [Nat.add_sub_cancel' (Nat.le_mul_of_pos_right n (cyclePeriod_pos c)), cyclePeriod,
    (Function.IsPeriodicPt.const_mul (Function.isPeriodicPt_minimalPeriod G.next c) n).eq] at this

end IsCircleGenerator

namespace IsCollapsible

variable (hA : G.IsCollapsible A) (hG : G.IsConnected) (hne : A ≠ Set.univ)
include hA hG hne

/-- A path without backtracks in the subgraph from a special vertex to a circle runs on that
circle. -/
theorem mem_circle (hC : C ⊆ A) (hCP : G.IsPeripheralCircle C) (hu : G.IsSpecial A u)
    (hw : G.IsWalk u l v) (hr : G.IsReduced l) (hlA : ∀ e ∈ l, e ∈ A)
    (hv : ∃ d ∈ C, G.SameVertex v d) :
    (∃ d ∈ C, G.SameVertex u d) ∧ ∀ e ∈ l, e ∈ C := by
  induction hn : l.length using Nat.strong_induction_on generalizing l v with
  | _ n ih => ?_
  by_cases hl : l = []
  · subst hl
    obtain ⟨d, hd, hvd⟩ := hv
    exact ⟨⟨d, hd, SameVertex.trans hw hvd⟩, by simp⟩
  obtain ⟨p, z, rfl⟩ := (List.eq_nil_or_concat' l).resolve_left hl
  obtain ⟨w, hp, hz, hzv⟩ := isWalk_append.1 hw
  obtain ⟨d, hd, hvd⟩ := hv
  by_cases hzC : z ∈ C
  · obtain ⟨h₁, h₂⟩ := ih p.length (by simp at hn; omega) (hp.congr_end hz)
      (List.isChain_append.1 hr).1 (fun e he => hlA e (List.mem_append_left _ he))
      ⟨z, hzC, SameVertex.refl G z⟩ rfl
    refine ⟨h₁, fun e he => ?_⟩
    rcases List.mem_append.1 he with he | he
    exacts [h₂ e he, List.mem_singleton.1 he ▸ hzC]
  -- otherwise there and back round the circle is a path in a circle
  obtain ⟨c, hc⟩ : ∃ c, G.IsCircleGenerator C c := hCP
  have hCne : C ≠ Set.univ := fun e => hne (Set.eq_univ_of_univ_subset (e ▸ hC))
  obtain ⟨Γ, hΓ0, hΓC, -, hΓr, hΓw⟩ := hc.exists_closed_walk hG hCne hd
  have hΓ : G.IsWalk v Γ v := (hΓw.congr_start hvd).congr_end hvd.symm
  have hwalk : G.IsWalk u ((p ++ [z]) ++ Γ ++ G.revWalk (p ++ [z])) u :=
    (hw.append hΓ).append hw.revWalk
  have hred : G.IsReduced ((p ++ [z]) ++ Γ ++ G.revWalk (p ++ [z])) := by
    refine List.isChain_append.2 ⟨List.isChain_append.2 ⟨hr, hΓr, fun x hx y hy h => hzC ?_⟩,
      hr.revWalk, fun x hx y hy h => hzC ?_⟩
    · obtain rfl : z = x := by simpa using hx
      have := hc.τ_mem (hΓC y (List.mem_of_mem_head? hy))
      rwa [h, G.τ_τ] at this
    · rw [List.getLast?_append_of_ne_nil _ hΓ0] at hx
      obtain rfl : G.τ z = y := by simpa using hy
      have e : z = x := by simpa [G.τ_τ] using congrArg G.τ h
      exact e ▸ hΓC x (List.mem_of_mem_getLast? hx)
  have hlA' : ∀ e ∈ (p ++ [z]) ++ Γ ++ G.revWalk (p ++ [z]), e ∈ A := by
    intro e he
    rcases List.mem_append.1 he with he | he
    · rcases List.mem_append.1 he with he | he
      exacts [hlA e he, hC (hΓC e he)]
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
      exact hA.1 x (hlA x (List.mem_reverse.1 hx))
  obtain ⟨D, -, hD, hlD⟩ :=
    hA.2 u u _ (by simp) hlA' hwalk hred (Or.inr ⟨hu, hu⟩)
  exact absurd (List.mem_append_right _ (List.mem_map.2
      ⟨z, List.mem_reverse.2 (List.mem_append_right _ (List.mem_singleton_self z)), rfl⟩))
    (hD.not_mem_τ hwalk hred hlD
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_singleton_self z)))))

/-- Two circles of the subgraph with a common vertex are equal. -/
theorem eq_of_sameVertex (hC : C ⊆ A) (hCP : G.IsPeripheralCircle C) (hD : D ⊆ A)
    (hDP : G.IsPeripheralCircle D) (h : ∃ a ∈ C, ∃ b ∈ D, G.SameVertex a b) : C = D := by
  suffices ∀ C D : Set G.Dart, C ⊆ A → G.IsPeripheralCircle C → D ⊆ A →
      G.IsPeripheralCircle D → (∃ a ∈ C, ∃ b ∈ D, G.SameVertex a b) → D ⊆ C by
    obtain ⟨a, ha, b, hb, hab⟩ := h
    exact (this D C hD hDP hC hCP ⟨b, hb, a, ha, hab.symm⟩).antisymm
      (this C D hC hCP hD hDP ⟨a, ha, b, hb, hab⟩)
  rintro C D hC hCP hD hDP ⟨a, ha, b, hb, hab⟩
  obtain ⟨c, hc⟩ : ∃ c, G.IsCircleGenerator C c := hCP
  obtain ⟨d, hd⟩ : ∃ d, G.IsCircleGenerator D d := hDP
  have hDne : D ≠ Set.univ := fun e => hne (Set.eq_univ_of_univ_subset (e ▸ hD))
  obtain ⟨Γ, -, hΓD, hΓall, hΓr, hΓw⟩ := hd.exists_closed_walk hG hDne hb
  obtain ⟨-, hΓC⟩ := hA.mem_circle hG hne hC ⟨c, hc⟩
    (Or.inr ⟨D, hD, hd.isPeripheralCircle, b, hb, SameVertex.refl G b⟩) hΓw hΓr
    (fun e he => hD (hΓD e he)) ⟨a, ha, hab.symm⟩
  intro x hx
  rcases hΓall x hx with k | k
  · exact hΓC x k
  · simpa [G.τ_τ] using hc.τ_mem (hΓC _ k)

/-- One dart for each circle of the subgraph, different ones at vertices of different circles;
without their edges the subgraph is contractible. -/
theorem exists_circleEdges : ∃ L : Set G.Dart,
    (∀ c ∈ L, ∃ C ⊆ A, G.IsCircleGenerator C c) ∧
    (∀ c ∈ L, ∀ c' ∈ L, ∀ C C' : Set G.Dart, C ⊆ A → C' ⊆ A → G.IsCircleGenerator C c →
      G.IsCircleGenerator C' c' → (∃ a ∈ C, ∃ b ∈ C', G.SameVertex a b) → c = c') ∧
    G.IsContractible {d | d ∈ A ∧ d ∉ L ∧ G.τ d ∉ L} := by
  let L : Set G.Dart :=
    {x | ∃ (C : Set G.Dart) (_ : C ⊆ A) (h : G.IsPeripheralCircle C), x = h.choose}
  have hLgen : ∀ c ∈ L, ∃ C ⊆ A, G.IsCircleGenerator C c := by
    rintro _ ⟨C, hC, h, rfl⟩
    exact ⟨C, hC, h.choose_spec⟩
  refine ⟨L, hLgen, ?_, ?_⟩
  · rintro _ ⟨B, hB, h, rfl⟩ _ ⟨B', hB', h', rfl⟩ C C' hC hC' hc hc' hv
    obtain rfl : B = C := Set.ext fun d => (h.choose_spec.1 d).trans (hc.1 d).symm
    obtain rfl : B' = C' := Set.ext fun d => (h'.choose_spec.1 d).trans (hc'.1 d).symm
    obtain rfl := hA.eq_of_sameVertex hG hne hC h hC' h' hv
    rfl
  refine ⟨fun d hd => ⟨hA.1 d hd.1, hd.2.2, by rw [G.τ_τ]; exact hd.2.1⟩,
    fun u v l hl hlF hw hr => ?_⟩
  constructor
  · intro huv
    obtain ⟨w, m, hm, hmw, hmr, hme, hml⟩ := exists_cyclicallyReduced hl hw huv hr
    obtain ⟨C, hC, hCP, hmC⟩ := hA.2 w w m hm (fun e he => (hlF e (hml e he)).1) hmw hmr
      (Or.inl ⟨SameVertex.refl G w, hme⟩)
    rcases IsCircleGenerator.mem_or_τ_mem (c := hCP.choose) hCP.choose_spec hm hmw hmr hme hmC
      with k | k
    · exact (hlF _ (hml _ k)).2.1 ⟨C, hC, hCP, rfl⟩
    · exact (hlF _ (hml _ k)).2.2 ⟨C, hC, hCP, G.τ_τ _⟩
  · rintro ⟨hu, hv⟩
    obtain ⟨C, -, ⟨c, -, hCm, -⟩, hlC⟩ := hA.2 u v l hl (fun e he => (hlF e he).1) hw hr
      (Or.inr ⟨Or.inl hu, Or.inl hv⟩)
    exact hCm _ (hlC _ (List.head_mem hl)) ((hw.sameVertex_head hl).mem_marked.1 hu)

end IsCollapsible

/-- Cancellations keep the difference of the two counts of an edge. -/
theorem PathEquiv.count_sub_count {l l' : List G.Dart} (h : G.PathEquiv l l') (e : G.Dart) :
    (l.count e : ℤ) - l.count (G.τ e) = l'.count e - l'.count (G.τ e) := by
  induction h with
  | rel _ _ h =>
    obtain ⟨p, q, a⟩ := h
    have e₁ : (a = e) ↔ (G.τ a = G.τ e) := (Function.Involutive.injective G.τ_τ).eq_iff.symm
    have e₂ : (G.τ a = e) ↔ (a = G.τ e) :=
      ⟨fun k => by rw [← k, G.τ_τ], fun k => by rw [k, G.τ_τ]⟩
    simp only [List.count_append, List.count_cons, beq_iff_eq, e₁, e₂, Nat.cast_add,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    split_ifs <;> omega
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A closed edge path in a contractible subgraph is balanced. -/
theorem IsContractible.isBalanced (hA : G.IsContractible A) (hw : G.IsWalk u l u)
    (hlA : ∀ e ∈ G.reduce l, e ∈ A) : G.IsBalanced l := by
  have h0 : G.reduce l = [] := by
    by_contra h
    exact (hA.2 u u _ h hlA hw.reduce (isReduced_reduce l)).1 (SameVertex.refl G u)
  intro e
  have := (pathEquiv_reduce l).count_sub_count e
  rw [h0] at this
  simp at this
  omega

end FatGraph

end Surface

end
