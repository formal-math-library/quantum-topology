import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.TurnDoubling

/-!
# A doubled turn among turns

Four strands end in two nested turns, the doubles of one turn, and further strands in turns of
their own inside. The regrouping of the turns into the doubled one joins to the regrouping at the
inner turn, read on the two parallel strands of one side.

## Main definitions

* `Canon.FiniteType.Gluing.IsTurn`: a joined strand runs through two pieces one after the other.

## Main results

* `Canon.FiniteType.ChordSeries.join_doubledCup`, `join_doubledCap`.
-/

noncomputable section

namespace Canon.FiniteType

open Gluing StrandBlocks HorizontalChordAlgebra

variable {R : Type*} [CommRing R] {l m : ℕ} {q : Fin l → List (Fin m × Bool)}

/-- Some joined strand runs through a piece and right after it through another. -/
def Gluing.IsTurn (q : Fin l → List (Fin m × Bool)) (s t : Fin m × Bool) : Prop :=
  ∃ c L₁ L₂, q c = L₁ ++ s :: t :: L₂

/-- Two strands moved to the two sides of a cup. -/
theorem Gluing.comp_foldCup_singlePieces {b c d : Fin m} (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ι₃ : Fin 3 ↪ Fin m) (ι₂ : Fin 2 ↪ Fin m) (h₃ : ⇑ι₃ = ![b, c, d]) (h₂ : ⇑ι₂ = ![c, d])
    (r : Fin m) :
    comp (foldCup b c) (singlePieces ι₃) r =
      comp (singlePieces ι₂) ![[(0, false), (1, true)], [(2, true)]] r := by
  have hp : ∀ i, singlePieces ι₃ (![b, c, d] i) = [(i, true)] := fun i => by
    rw [← h₃]; exact singlePieces_apply ι₃ i
  have hp₂ : ∀ i, singlePieces ι₂ (![c, d] i) = [(i, true)] := fun i => by
    rw [← h₂]; exact singlePieces_apply ι₂ i
  by_cases hc : r = c
  · subst hc
    have := hp 0; have := hp 1; have := hp₂ 0
    simp_all [comp, foldCup, foldTurn, substPieces]
  by_cases hb : r = b
  · subst hb
    have e : singlePieces ι₂ r = [] := singlePieces_eq_nil ι₂ fun s => by
      rw [h₂]; fin_cases s <;> simp [Ne.symm hbc, Ne.symm hbd]
    simp [comp, foldCup, foldTurn, e, hbc.symm]
  by_cases hd : r = d
  · subst hd
    have := hp 2; have := hp₂ 1
    simp_all [comp, foldCup, foldTurn, substPieces, Equiv.swap_apply_of_ne_of_ne]
  · have e₃ : singlePieces ι₃ r = [] := singlePieces_eq_nil ι₃ fun s => by
      rw [h₃]; fin_cases s <;> simp [Ne.symm hb, Ne.symm hc, Ne.symm hd]
    have e₂ : singlePieces ι₂ r = [] := singlePieces_eq_nil ι₂ fun s => by
      rw [h₂]; fin_cases s <;> simp [Ne.symm hc, Ne.symm hd]
    simp [comp, foldCup, foldTurn, substPieces, Equiv.swap_apply_of_ne_of_ne hb hc, hb, hc, e₃, e₂]

/-- Two strands moved to the two sides of a cap. -/
theorem Gluing.comp_foldTurn_singlePieces {b c d : Fin m} (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ι₃ : Fin 3 ↪ Fin m) (ι₂ : Fin 2 ↪ Fin m) (h₃ : ⇑ι₃ = ![b, c, d]) (h₂ : ⇑ι₂ = ![c, d])
    (r : Fin m) :
    comp (foldTurn (c, true) (b, false)) (singlePieces ι₃) r =
      comp (singlePieces ι₂) ![[(1, true), (0, false)], [(2, true)]] r := by
  have hp : ∀ i, singlePieces ι₃ (![b, c, d] i) = [(i, true)] := fun i => by
    rw [← h₃]; exact singlePieces_apply ι₃ i
  have hp₂ : ∀ i, singlePieces ι₂ (![c, d] i) = [(i, true)] := fun i => by
    rw [← h₂]; exact singlePieces_apply ι₂ i
  by_cases hc : r = c
  · subst hc
    have := hp 0; have := hp 1; have := hp₂ 0
    simp_all [comp, foldTurn, substPieces]
  by_cases hb : r = b
  · subst hb
    have e : singlePieces ι₂ r = [] := singlePieces_eq_nil ι₂ fun s => by
      rw [h₂]; fin_cases s <;> simp [Ne.symm hbc, Ne.symm hbd]
    simp [comp, foldTurn, e, hbc]
  by_cases hd : r = d
  · subst hd
    have := hp 2; have := hp₂ 1
    simp_all [comp, foldTurn, substPieces]
  · have e₃ : singlePieces ι₃ r = [] := singlePieces_eq_nil ι₃ fun s => by
      rw [h₃]; fin_cases s <;> simp [Ne.symm hb, Ne.symm hc, Ne.symm hd]
    have e₂ : singlePieces ι₂ r = [] := singlePieces_eq_nil ι₂ fun s => by
      rw [h₂]; fin_cases s <;> simp [Ne.symm hc, Ne.symm hd]
    simp [comp, foldTurn, substPieces, hb, hc, e₃, e₂]

omit [CommRing R] in
/-- Rotated lists with two neighbours have them in a row, unless one begins with the second. -/
theorem Gluing.exists_append_of_isRotated {α : Type*} {L Q : List α} {a b : α}
    (h : L ~r a :: b :: Q) (hb : L.head? ≠ some b) : ∃ L₁ L₂, L = L₁ ++ a :: b :: L₂ := by
  obtain ⟨t, ht⟩ := h.symm
  rw [List.rotate_eq_drop_append_take_mod] at ht
  set r := t % (a :: b :: Q).length
  match r, ht with
  | 0, ht => exact ⟨[], Q, by simpa using ht.symm⟩
  | 1, ht => simp [← ht] at hb
  | r + 2, ht => exact ⟨Q.drop r, Q.take r, by simpa using ht.symm⟩

namespace ChordSeries

/-- Series that join alike whenever some turns of a gluing are turns of the joining glue alike. -/
theorem glue_eq_of_join_of_turns {ι : Type*} {k : ℕ} {p : Fin k → List (Fin m × Bool)}
    (hp : IsGluing p) {s t : ι → Fin m × Bool} {X Y : ChordSeries R m}
    (hturn : ∀ i, ∃ d Q, p d ~r s i :: t i :: Q) (hst : ∀ i j, s i ≠ t j)
    (h : ∀ (q : Fin k → List (Fin m × Bool)) (hq : IsGluing q),
      (∀ i, IsTurn q (s i) (t i)) → join hq X = join hq Y) (n : ℕ) :
    FramedChordSpace.glue hp (component R m n X) =
      FramedChordSpace.glue hp (component R m n Y) := by
  have hex : ∀ d, ∃ L, L ~r p d ∧ ((∃ j, s j ∈ p d) → ∀ i, L.head? ≠ some (t i)) := fun d => by
    by_cases hd : ∃ j, s j ∈ p d
    · obtain ⟨j, hj⟩ := hd
      obtain ⟨A, B, e⟩ := List.append_of_mem hj
      exact ⟨s j :: B ++ A, e ▸ List.isRotated_append, fun _ i => by simpa using hst j i⟩
    · exact ⟨p d, List.IsRotated.refl _, fun h => absurd h hd⟩
  choose q hrot hhead using hex
  have hq : IsGluing q := fun r => (Finset.sum_congr rfl fun d _ =>
    ((hrot d).perm.map Prod.fst).count_eq r).trans (hp r)
  have hcircles : IsGluing (fun c : Fin k => [(c, true)]) := fun r => by
    rw [Finset.sum_eq_single r] <;> simp +contextual [eq_comm]
  have key : ∀ x, FramedChordSpace.glue hp x =
      FramedChordSpace.glue hcircles (FramedChordSpace.join hq (n := n) (R := R) x) := fun x => by
    rw [FramedChordSpace.glue_join]
    exact FramedChordSpace.glue_eq_of_forall_isRotated hp _
      (fun d => by simpa [Gluing.comp, substPieces] using (hrot d).symm) x
  rw [key, key, ← component_join, h q hq fun i => ?_, component_join]
  obtain ⟨d, Q, hd⟩ := hturn i
  have hs : s i ∈ p d := hd.mem_iff.2 List.mem_cons_self
  exact ⟨d, exists_append_of_isRotated ((hrot d).trans hd) (hhead d ⟨i, hs⟩ i)⟩

/-- A series inside one of the blocks, or outside all of them, commutes with their associator. -/
theorem commute_extendStrands_assoc {k₀ : ℕ} (ι : Fin k₀ ↪ Fin m) {A B C : Finset (Fin m)}
    {i : Option (Fin 3)} (hι : ∀ s, blockMap A B C (ι s) = i) (u : ChordSeries R k₀)
    (Φ : FreeSeries R (Fin 2)) :
    Commute (extendStrands ι u) (toChordSeries (assoc A B C Φ)) := by
  let g : Option (Fin 3) → Fin 4 := fun o => o.elim 3 Fin.castSucc
  rw [← pullStrands_assoc (fun x => g (blockMap A B C x)) (i := (0 : Fin 4)) (j := 1) (k := 2)
    (fun x => by
      generalize blockMap A B C x = o
      revert o
      decide) Φ]
  exact commute_extendStrands_pullStrands _ ι (g i) (fun s => by rw [hι s]) _ _

variable [Algebra ℚ R] {Φ : FreeSeries R (Fin 2)} (hΦ : IsDrinfeldSeries Φ) (hq : IsGluing q)
include hΦ

omit hΦ [Algebra ℚ R] in
/-- The strands of a list of pairs. -/
def pairsSet (P : List (Fin m × Fin m)) : Finset (Fin m) :=
  (P.flatMap fun x => [x.1, x.2]).toFinset

omit hΦ [Algebra ℚ R] in
theorem mem_pairsSet {P : List (Fin m × Fin m)} {k : Fin m} :
    k ∈ pairsSet P ↔ ∃ x ∈ P, k = x.1 ∨ k = x.2 := by
  simp [pairsSet]

omit hΦ [Algebra ℚ R] in
/-- The strands of pairs inside one of three blocks have one block. -/
theorem blockMap_eq_of_pairsSet_subset {P : List (Fin m × Fin m)} {A B C : Finset (Fin m)}
    (h : pairsSet P ⊆ A ∨ pairsSet P ⊆ B ∨ pairsSet P ⊆ C) (hAB : Disjoint A B)
    (hAC : Disjoint A C) (hBC : Disjoint B C) :
    ∀ x ∈ P, blockMap A B C x.1 = blockMap A B C x.2 := fun x hx => by
  have h₁ : x.1 ∈ pairsSet P := mem_pairsSet.2 ⟨x, hx, .inl rfl⟩
  have h₂ : x.2 ∈ pairsSet P := mem_pairsSet.2 ⟨x, hx, .inr rfl⟩
  simp only [Finset.disjoint_left] at hAB hAC hBC
  rcases h with h | h | h <;>
    · have := h h₁
      have := h h₂
      simp only [blockMap]
      split_ifs <;> simp_all +decide

/-- Pairs at cups drop out of an associator in whose blocks they lie, above a series that avoids
them. -/
theorem join_assoc_dropCups {k₀ : ℕ} (ι : Fin k₀ ↪ Fin m) :
    ∀ (P : List (Fin m × Fin m)), (P.flatMap fun x => [x.1, x.2]).Nodup →
      (∀ x ∈ P, IsTurn q (x.1, false) (x.2, true)) → (∀ s, ι s ∉ pairsSet P) →
      ∀ {A B C : Finset (Fin m)},
        (∀ x ∈ P, blockMap C B A x.1 = blockMap C B A x.2) →
        Disjoint A B ∧ Disjoint A C ∧ Disjoint B C →
        ∀ (Z : ChordSeries R m) (u : ChordSeries R k₀),
      join hq (Z * toChordSeries (assoc A B C Φ) * extendStrands ι u) =
        join hq (Z * toChordSeries (assoc (A \ pairsSet P) (B \ pairsSet P) (C \ pairsSet P) Φ) *
          extendStrands ι u)
  | [], _, _, _, _, _, _, _, _, Z, u => by simp [pairsSet]
  | (a, b) :: P, hnd, hP, hι, A, B, C, hblock, hd, Z, u => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, not_or] at hnd
    obtain ⟨⟨-, haP⟩, hbP, hnd⟩ := hnd
    obtain ⟨c, L₁, L₂, h⟩ := hP (a, b) List.mem_cons_self
    have ha : ∀ s, ι s ≠ a := fun s e => hι s (mem_pairsSet.2 ⟨_, List.mem_cons_self, .inl e⟩)
    have hb : ∀ s, ι s ≠ b := fun s e => hι s (mem_pairsSet.2 ⟨_, List.mem_cons_self, .inr e⟩)
    have e : ∀ S : Finset (Fin m), S \ pairsSet ((a, b) :: P) = (S \ {a, b}) \ pairsSet P :=
      fun S => by
        ext k
        simp only [Finset.mem_sdiff, mem_pairsSet, List.mem_cons, Finset.mem_insert,
          Finset.mem_singleton, exists_eq_or_imp]
        rw [not_or]
        exact and_assoc.symm
    have hd' : Disjoint (A \ {a, b}) (B \ {a, b}) ∧ Disjoint (A \ {a, b}) (C \ {a, b}) ∧
        Disjoint (B \ {a, b}) (C \ {a, b}) :=
      ⟨hd.1.mono Finset.sdiff_subset Finset.sdiff_subset,
        hd.2.1.mono Finset.sdiff_subset Finset.sdiff_subset,
        hd.2.2.mono Finset.sdiff_subset Finset.sdiff_subset⟩
    have hblock' : ∀ x ∈ P, blockMap (C \ {a, b}) (B \ {a, b}) (A \ {a, b}) x.1 =
        blockMap (C \ {a, b}) (B \ {a, b}) (A \ {a, b}) x.2 := fun x hx => by
      have h₁ : x.1 ≠ a ∧ x.1 ≠ b :=
        ⟨fun e => haP (List.mem_flatMap.2 ⟨x, hx, by simp [e]⟩),
          fun e => hbP (List.mem_flatMap.2 ⟨x, hx, by simp [e]⟩)⟩
      have h₂ : x.2 ≠ a ∧ x.2 ≠ b :=
        ⟨fun e => haP (List.mem_flatMap.2 ⟨x, hx, by simp [e]⟩),
          fun e => hbP (List.mem_flatMap.2 ⟨x, hx, by simp [e]⟩)⟩
      simpa [blockMap, h₁.1, h₁.2, h₂.1, h₂.2] using hblock x (List.mem_cons_of_mem _ hx)
    rw [e, e, e, join_assoc_erase_cup hΦ hq h ha hb (A' := A \ {a, b}) (B' := B \ {a, b})
      (C' := C \ {a, b}) (fun k hk => by
        rw [mem_avoiding] at hk
        simp [hk.1, hk.2]) (hblock _ List.mem_cons_self) (by simp) (by simp) hd hd']
    exact join_assoc_dropCups ι P hnd (fun x hx => hP x (List.mem_cons_of_mem _ hx))
      (fun s hs => hι s (by
        obtain ⟨x, hx, hx'⟩ := mem_pairsSet.1 hs
        exact mem_pairsSet.2 ⟨x, List.mem_cons_of_mem _ hx, hx'⟩)) hblock' hd' Z u

/-- The regrouping of two nested cups, with further cups inside, joins to the regrouping at the
inner one on the two parallel strands of its right side. -/
theorem join_doubledCup {a b c d : Fin m} (hne : [a, b, c, d].Nodup)
    (had : IsTurn q (a, false) (d, true)) (hbc : IsTurn q (b, false) (c, true))
    (P : List (Fin m × Fin m)) (hnd : (P.flatMap fun x => [x.1, x.2]).Nodup)
    (hP : ∀ x ∈ P, IsTurn q (x.1, false) (x.2, true))
    (hout : ∀ k ∈ [a, b, c, d], k ∉ pairsSet P)
    (ι : Fin 2 ↪ Fin m) (hι : ⇑ι = ![c, d]) (Z : ChordSeries R m) :
    join hq (Z * toChordSeries (assoc (pairsSet P ∪ {c, d}) {b} {a} Φ *
        assoc (pairsSet P) {c} {d} Φ * assoc {b} (pairsSet P ∪ {c}) {d} Φ)) =
      join hq (Z * extendStrands ι (cupTurn Φ)) := by
  set C := pairsSet P with hC
  obtain ⟨⟨hab, hac, had'⟩, ⟨hbc', hbd⟩, hcd⟩ :
      (a ≠ b ∧ a ≠ c ∧ a ≠ d) ∧ (b ≠ c ∧ b ≠ d) ∧ c ≠ d := by
    simpa [and_assoc] using hne
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hout
  obtain ⟨ha, hb, hc, hd⟩ := hout
  let none₀ : Fin 0 ↪ Fin m := ⟨Fin.elim0, fun s => s.elim0⟩
  let ι₃ : Fin 3 ↪ Fin m :=
    ⟨![b, c, d], fun i j => by
      fin_cases i <;> fin_cases j <;> simp [hbc', hbd, hcd, hbc'.symm, hbd.symm, hcd.symm]⟩
  have hι₃ : ∀ k i, blockMap {ι₃ 0} {ι₃ 1} {ι₃ 2} k = some i ↔ ι₃ i = k := by
    intro k i
    change blockMap {b} {c} {d} k = some i ↔ ![b, c, d] i = k
    simp only [blockMap, Finset.mem_singleton]
    split_ifs with h₀ h₁ h₂
    · subst h₀; fin_cases i <;> simp [hbc'.symm, hbd.symm]
    · subst h₁; fin_cases i <;> simp [hbc', hcd.symm]
    · subst h₂; fin_cases i <;> simp [hbd, hcd]
    · fin_cases i <;> simp [Ne.symm h₀, Ne.symm h₁, Ne.symm h₂]
  have single : ∀ {k : Fin m}, k ∉ C → ({k} : Finset (Fin m)) \ C = {k} := fun h =>
    Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_left.2 h)
  -- the bottom one
  have e₁ : ∀ W, join hq (W * toChordSeries (assoc {b} (C ∪ {c}) {d} Φ)) =
      join hq (W * extendStrands ι₃ (toChordSeries (assoc {0} {1} {2} Φ))) := fun W => by
    have hd₁ : Disjoint ({b} : Finset (Fin m)) (C ∪ {c}) ∧ Disjoint ({b} : Finset (Fin m)) {d} ∧
        Disjoint (C ∪ {c}) {d} := by simp [hb, hd, hbc', hbd, hcd.symm]
    have h := join_assoc_dropCups hΦ hq none₀ P hnd hP (fun s => s.elim0)
      (blockMap_eq_of_pairsSet_subset (.inr (.inl Finset.subset_union_left))
        hd₁.2.2.symm hd₁.2.1.symm hd₁.1.symm) hd₁ W (1 : ChordSeries R 0)
    rw [map_one, mul_one, mul_one] at h
    rw [h, DoubledZigzag.extendStrands_assoc Φ ι₃ hι₃]
    change join hq (W * toChordSeries (assoc ({b} \ C) ((C ∪ {c}) \ C) ({d} \ C) Φ)) =
      join hq (W * toChordSeries (assoc {b} {c} {d} Φ))
    rw [single hb, single hd, Finset.union_sdiff_left, single hc]
  -- the middle one
  have e₂ : ∀ W, join hq (W * toChordSeries (assoc C {c} {d} Φ) *
      extendStrands ι₃ (toChordSeries (assoc {0} {1} {2} Φ))) =
      join hq (W * extendStrands ι₃ (toChordSeries (assoc {0} {1} {2} Φ))) := fun W => by
    have hd₂ : Disjoint C {c} ∧ Disjoint C {d} ∧ Disjoint ({c} : Finset (Fin m)) {d} := by
      simp [hc, hd, hcd]
    rw [join_assoc_dropCups hΦ hq ι₃ P hnd hP (fun s => by fin_cases s <;> assumption)
      (blockMap_eq_of_pairsSet_subset (.inr (.inr subset_rfl))
        hd₂.2.2.symm hd₂.2.1.symm hd₂.1.symm) hd₂ W, ← hC, Finset.sdiff_self,
      assoc_empty_left hΦ, map_one,
      mul_one]
  -- the top one
  have e₃ : ∀ W, join hq (W * toChordSeries (assoc (C ∪ {c, d}) {b} {a} Φ) *
      extendStrands ι₃ (toChordSeries (assoc {0} {1} {2} Φ))) =
      join hq (W * toChordSeries (assoc {c, d} {b} {a} Φ) *
        extendStrands ι₃ (toChordSeries (assoc {0} {1} {2} Φ))) := fun W => by
    have hd₃ : Disjoint (C ∪ {c, d}) {b} ∧ Disjoint (C ∪ {c, d}) {a} ∧
        Disjoint ({b} : Finset (Fin m)) {a} := by
      simp [ha, hb, hac, had', hbc', hbd, hab.symm]
    rw [join_assoc_dropCups hΦ hq ι₃ P hnd hP (fun s => by fin_cases s <;> assumption)
      (blockMap_eq_of_pairsSet_subset (.inr (.inr Finset.subset_union_left))
        hd₃.2.2.symm hd₃.2.1.symm hd₃.1.symm) hd₃ W]
    rw [← hC, single hb, single ha, Finset.union_sdiff_left,
      Finset.sdiff_eq_self_of_disjoint (by simp [hc, hd])]
  rw [map_mul toChordSeries, map_mul toChordSeries, ← mul_assoc, e₁, ← mul_assoc, e₂, e₃]
  -- fold the inner cup, carry it over and drop the nested cups
  obtain ⟨r, L₁, L₂, h⟩ := hbc
  obtain ⟨r', M₁, M₂, h'⟩ := had
  have hfold : join (isGluing_foldCup hbc')
      (extendStrands ι₃ (toChordSeries (assoc {0} {1} {2} Φ))) = extendStrands ι (cupTurn Φ) := by
    rw [← join_singlePieces ι₃, ← join_singlePieces ι, cupTurn, ChordSeries.join_join,
      ChordSeries.join_join]
    exact join_congr _ _ (funext fun r => comp_foldCup_singlePieces hbc' hbd hcd ι₃ ι rfl hι r) _
  rw [← join_mul_foldCup hq h hbc', hfold]
  let f : Fin m → Fin (m + 1) := fun k => if k = c ∨ k = d then Fin.last m else k.castSucc
  have hcomm : Commute (extendStrands ι (cupTurn Φ))
      (toChordSeries (assoc ({c, d} : Finset (Fin m)) {b} {a} Φ)) := by
    rw [← pullStrands_assoc f (i := Fin.last m) (j := b.castSucc) (k := a.castSucc) (fun k => by
      simp only [blockMap, f, Finset.mem_insert, Finset.mem_singleton]
      by_cases hk : k = c ∨ k = d
      · rw [if_pos hk, if_pos hk]
        simp
      · rw [if_neg hk, if_neg hk]
        simp [Fin.castSucc_inj, (Fin.castSucc_lt_last k).ne]) Φ]
    exact commute_extendStrands_pullStrands f ι (Fin.last m)
      (fun s => by fin_cases s <;> simp [hι, f]) _ _
  have hrho : CongrMod (slideSubmodule a d ⊔ slideSubmodule b c)
      (assoc ({a} : Finset (Fin m)) {b} {c, d} Φ) (1 : gradedCompletion (degree R m)) :=
    congrMod_strandMapSeries_one hΦ (a := a) (b := b) (a' := d) (b' := c) hab had' hbc' hac hbd
      hcd.symm (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide)
      (by simp [blockMap]) (by simp [blockMap, hab.symm])
      (by simp [blockMap, had'.symm, hbd.symm]) (by simp [blockMap, hac.symm, hbc'.symm])
      fun k h₁ h₂ h₃ h₄ => by simp [blockMap, h₁, h₂, h₃, h₄]
  rw [mul_assoc, ← hcomm.eq, ← mul_assoc]
  have h₂ := join_cupCongr₂ hq h' h (ι := none₀) (fun s => s.elim0) hrho
    (Z * extendStrands ι (cupTurn Φ)) (1 : ChordSeries R 0)
  rwa [antipodeSeries_assoc hΦ (by simp [hab]) (by simp [hac, had']) (by simp [hbc', hbd]),
    antipodeSeries_one, map_one, map_one, mul_one, mul_one, mul_one] at h₂

omit hΦ [Algebra ℚ R] in
/-- Pairs at caps drop out of an associator in whose blocks they lie, below a series that avoids
them. -/
theorem join_assoc_dropCaps {k₀ : ℕ} (ι : Fin k₀ ↪ Fin m) :
    ∀ (P : List (Fin m × Fin m)), (P.flatMap fun x => [x.1, x.2]).Nodup →
      (∀ x ∈ P, IsTurn q (x.1, true) (x.2, false)) → (∀ s, ι s ∉ pairsSet P) →
      ∀ {A B C : Finset (Fin m)}, (∀ x ∈ P, blockMap A B C x.1 = blockMap A B C x.2) →
        ∀ (u : ChordSeries R k₀) (Z : ChordSeries R m),
      join hq (extendStrands ι u * toChordSeries (assoc A B C Φ) * Z) =
        join hq (extendStrands ι u *
          toChordSeries (assoc (A \ pairsSet P) (B \ pairsSet P) (C \ pairsSet P) Φ) * Z)
  | [], _, _, _, _, _, _, _, u, Z => by simp [pairsSet]
  | (a, b) :: P, hnd, hP, hι, A, B, C, hblock, u, Z => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, not_or] at hnd
    obtain ⟨⟨-, haP⟩, hbP, hnd⟩ := hnd
    obtain ⟨c, L₁, L₂, h⟩ := hP (a, b) List.mem_cons_self
    have ha : ∀ s, ι s ≠ a := fun s e => hι s (mem_pairsSet.2 ⟨_, List.mem_cons_self, .inl e⟩)
    have hb : ∀ s, ι s ≠ b := fun s e => hι s (mem_pairsSet.2 ⟨_, List.mem_cons_self, .inr e⟩)
    have e : ∀ S : Finset (Fin m), S \ pairsSet ((a, b) :: P) = (S \ {a, b}) \ pairsSet P :=
      fun S => by
        ext k
        simp only [Finset.mem_sdiff, mem_pairsSet, List.mem_cons, Finset.mem_insert,
          Finset.mem_singleton, exists_eq_or_imp]
        rw [not_or]
        exact and_assoc.symm
    have hblock' : ∀ x ∈ P, blockMap (A \ {a, b}) (B \ {a, b}) (C \ {a, b}) x.1 =
        blockMap (A \ {a, b}) (B \ {a, b}) (C \ {a, b}) x.2 := fun x hx => by
      have h₁ : x.1 ≠ a ∧ x.1 ≠ b :=
        ⟨fun e => haP (List.mem_flatMap.2 ⟨x, hx, by simp [e]⟩),
          fun e => hbP (List.mem_flatMap.2 ⟨x, hx, by simp [e]⟩)⟩
      have h₂ : x.2 ≠ a ∧ x.2 ≠ b :=
        ⟨fun e => haP (List.mem_flatMap.2 ⟨x, hx, by simp [e]⟩),
          fun e => hbP (List.mem_flatMap.2 ⟨x, hx, by simp [e]⟩)⟩
      simpa [blockMap, h₁.1, h₁.2, h₂.1, h₂.2] using hblock x (List.mem_cons_of_mem _ hx)
    rw [e, e, e, join_assoc_erase_cap hq h ha hb Φ (A' := A \ {a, b}) (B' := B \ {a, b})
      (C' := C \ {a, b}) (fun k hk => by
        rw [mem_avoiding] at hk
        simp [hk.1, hk.2]) (hblock _ List.mem_cons_self) (by simp) (by simp)]
    exact join_assoc_dropCaps ι P hnd (fun x hx => hP x (List.mem_cons_of_mem _ hx))
      (fun s hs => hι s (by
        obtain ⟨x, hx, hx'⟩ := mem_pairsSet.1 hs
        exact mem_pairsSet.2 ⟨x, List.mem_cons_of_mem _ hx, hx'⟩)) hblock' u Z

/-- The inverse regrouping of two nested caps, with further caps inside, joins to the regrouping at
the inner one on the two parallel strands of its left side. -/
theorem join_doubledCap {a b c d : Fin m} (hne : [a, b, c, d].Nodup)
    (hda : IsTurn q (d, true) (a, false)) (hcb : IsTurn q (c, true) (b, false))
    (P : List (Fin m × Fin m)) (hnd : (P.flatMap fun x => [x.1, x.2]).Nodup)
    (hP : ∀ x ∈ P, IsTurn q (x.1, true) (x.2, false))
    (hout : ∀ k ∈ [a, b, c, d], k ∉ pairsSet P)
    (ι : Fin 2 ↪ Fin m) (hι : ⇑ι = ![c, d]) (Z : ChordSeries R m) :
    join hq (toChordSeries (assoc {d} (pairsSet P ∪ {c}) {b} Φ * assoc {d} {c} (pairsSet P) Φ *
        assoc {a} {b} (pairsSet P ∪ {c, d}) Φ) * Z) =
      join hq (extendStrands ι (capTurn Φ) * Z) := by
  set C := pairsSet P with hC
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ :
      (a ≠ b ∧ a ≠ c ∧ a ≠ d) ∧ (b ≠ c ∧ b ≠ d) ∧ c ≠ d := by
    simpa [and_assoc] using hne
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hout
  obtain ⟨ha, hb, hc, hd⟩ := hout
  let none₀ : Fin 0 ↪ Fin m := ⟨Fin.elim0, fun s => s.elim0⟩
  let ι₃ : Fin 3 ↪ Fin m :=
    ⟨![b, c, d], fun i j => by
      fin_cases i <;> fin_cases j <;> simp [hbc, hbd, hcd, hbc.symm, hbd.symm, hcd.symm]⟩
  have hι₃ : ∀ k i, blockMap {d} {c} {b} k = some i ↔ ι₃ (Fin.rev i) = k := by
    intro k i
    change blockMap {d} {c} {b} k = some i ↔ ![b, c, d] (Fin.rev i) = k
    simp only [blockMap, Finset.mem_singleton]
    split_ifs with h₀ h₁ h₂
    · subst h₀; fin_cases i <;> simp [hbd, hcd]
    · subst h₁; fin_cases i <;> simp [hbc, hcd.symm]
    · subst h₂; fin_cases i <;> simp [hbc.symm, hbd.symm]
    · fin_cases i <;> simp [Ne.symm h₀, Ne.symm h₁, Ne.symm h₂]
  have single : ∀ {k : Fin m}, k ∉ C → ({k} : Finset (Fin m)) \ C = {k} := fun h =>
    Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_left.2 h)
  set t := toChordSeries (assoc ({2} : Finset (Fin 3)) {1} {0} Φ)
  have ht : extendStrands ι₃ t = toChordSeries (assoc {d} {c} {b} Φ) := by
    rw [show t = extendStrands ⟨Fin.rev, Fin.rev_injective⟩
        (toChordSeries (assoc {0} {1} {2} Φ)) from
      (DoubledZigzag.extendStrands_assoc Φ ⟨Fin.rev, Fin.rev_injective⟩ (by decide)).symm,
      extendStrands_extendStrands _ ι₃ (Function.Embedding.trans _ ι₃) fun _ => rfl]
    exact DoubledZigzag.extendStrands_assoc Φ (Function.Embedding.trans _ ι₃) hι₃
  -- the top one
  have e₁ : ∀ W, join hq (toChordSeries (assoc {d} (C ∪ {c}) {b} Φ) * W) =
      join hq (extendStrands ι₃ t * W) := fun W => by
    have h := join_assoc_dropCaps hq none₀ P hnd hP (fun s => s.elim0) (Φ := Φ)
      (A := {d}) (B := C ∪ {c}) (C := {b})
      (blockMap_eq_of_pairsSet_subset (.inr (.inl Finset.subset_union_left))
        (by simp [hd, hcd.symm]) (by simp [hbd.symm]) (by simp [hb, hbc])) (1 : ChordSeries R 0) W
    rw [map_one, one_mul, one_mul] at h
    rw [h, ht]
    change join hq (toChordSeries (assoc ({d} \ C) ((C ∪ {c}) \ C) ({b} \ C) Φ) * W) = _
    rw [single hd, single hb, Finset.union_sdiff_left, single hc]
  -- the middle one
  have e₂ : ∀ W, join hq (extendStrands ι₃ t * toChordSeries (assoc {d} {c} C Φ) * W) =
      join hq (extendStrands ι₃ t * W) := fun W => by
    rw [join_assoc_dropCaps hq ι₃ P hnd hP (fun s => by fin_cases s <;> assumption)
      (blockMap_eq_of_pairsSet_subset (.inr (.inr subset_rfl)) (by simp [hcd.symm])
        (by simp [← hC, hd]) (by simp [← hC, hc])), ← hC, Finset.sdiff_self,
      assoc_empty_right hΦ, map_one,
      mul_one]
  -- the bottom one
  have e₃ : ∀ W, join hq (extendStrands ι₃ t *
      toChordSeries (assoc {a} {b} (C ∪ {c, d}) Φ) * W) =
      join hq (extendStrands ι₃ t * toChordSeries (assoc {a} {b} {c, d} Φ) * W) := fun W => by
    rw [join_assoc_dropCaps hq ι₃ P hnd hP (fun s => by fin_cases s <;> assumption)
      (blockMap_eq_of_pairsSet_subset (.inr (.inr Finset.subset_union_left)) (by simp [hab])
        (by simp [← hC, ha, hac, had]) (by simp [← hC, hb, hbc, hbd])), ← hC, single ha, single hb,
      Finset.union_sdiff_left, Finset.sdiff_eq_self_of_disjoint (by simp [hc, hd])]
  rw [map_mul toChordSeries, map_mul toChordSeries, mul_assoc, mul_assoc, e₁,
    ← mul_assoc (extendStrands ι₃ t), e₂, ← mul_assoc, e₃, mul_assoc]
  -- fold the inner cap, carry it over and drop the nested caps
  obtain ⟨r, L₁, L₂, h⟩ := hcb
  obtain ⟨r', M₁, M₂, h'⟩ := hda
  have hfold : join (isGluing_foldTurn (s := (c, true)) (t := (b, false)) hbc.symm)
      (extendStrands ι₃ t) = extendStrands ι (capTurn Φ) := by
    rw [← join_singlePieces ι₃, ← join_singlePieces ι, capTurn, ChordSeries.join_join,
      ChordSeries.join_join]
    exact join_congr _ _
      (funext fun r => comp_foldTurn_singlePieces hbc hbd hcd ι₃ ι rfl hι r) _
  rw [← join_mul_foldTurn hq h hbc.symm, hfold]
  let f : Fin m → Fin (m + 1) := fun k => if k = c ∨ k = d then Fin.last m else k.castSucc
  have hcomm : Commute (extendStrands ι (capTurn Φ))
      (toChordSeries (assoc ({a} : Finset (Fin m)) {b} {c, d} Φ)) := by
    rw [← pullStrands_assoc f (i := a.castSucc) (j := b.castSucc) (k := Fin.last m) (fun k => by
      simp only [blockMap, f, Finset.mem_insert, Finset.mem_singleton]
      by_cases hk : k = c ∨ k = d
      · rcases hk with rfl | rfl <;>
          simp [hac.symm, had.symm, hbc.symm, hbd.symm, (Fin.castSucc_lt_last _).ne']
      · rw [if_neg hk, if_neg hk]
        simp [Fin.castSucc_inj, (Fin.castSucc_lt_last k).ne]) Φ]
    exact commute_extendStrands_pullStrands f ι (Fin.last m)
      (fun s => by fin_cases s <;> simp [hι, f]) _ _
  have hrho : CongrMod (slideSubmodule d a ⊔ slideSubmodule c b)
      (assoc ({a} : Finset (Fin m)) {b} {c, d} Φ) (1 : gradedCompletion (degree R m)) := by
    rw [slideSubmodule_comm d a, slideSubmodule_comm c b]
    exact congrMod_strandMapSeries_one hΦ (a := a) (b := b) (a' := d) (b' := c) hab had hbc hac
      hbd hcd.symm (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide)
      (by simp [blockMap]) (by simp [blockMap, hab.symm])
      (by simp [blockMap, had.symm, hbd.symm]) (by simp [blockMap, hac.symm, hbc.symm])
      fun k h₁ h₂ h₃ h₄ => by simp [blockMap, h₁, h₂, h₃, h₄]
  rw [← mul_assoc, hcomm.eq, mul_assoc]
  have h₂ := join_capCongr₂ hq h' h (ι := none₀) (fun s => s.elim0) hrho (1 : ChordSeries R 0)
    (extendStrands ι (capTurn Φ) * Z)
  rwa [map_one, map_one, one_mul, one_mul, one_mul] at h₂

omit hΦ in
/-- A series on strands apart from two others commutes with their half-twist. -/
theorem commute_extendStrands_halfBraid {k₀ : ℕ} (ι : Fin k₀ ↪ Fin m) {a b : Fin m} (hab : a ≠ b)
    (hι : ∀ s, ι s ≠ a ∧ ι s ≠ b) (u : ChordSeries R k₀) (e : ℤ) :
    Commute (extendStrands ι u) (toChordSeries (halfBraid (R := R) {a} {b} e)) := by
  let f : Fin m → Fin 3 := fun x => if x = a then 0 else if x = b then 1 else 2
  have h : toChordSeries (halfBraid (R := R) ({a} : Finset (Fin m)) {b} e) =
      pullStrands f (toChordSeries (halfBraid ({0} : Finset (Fin 3)) {1} e)) := by
    rw [pullStrands_toChordSeries f _ (fun _ => rfl), strandMapSeries_halfBraid _ (by decide)]
    congr 2 <;>
    · ext x
      simp only [Finset.mem_singleton, mem_preimage, exists_eq_left, Option.some.injEq, f]
      split_ifs <;> simp_all
  rw [h]
  exact commute_extendStrands_pullStrands f ι 2 (fun s => by simp [f, (hι s).1, (hι s).2]) _ _

end ChordSeries

end Canon.FiniteType

end
