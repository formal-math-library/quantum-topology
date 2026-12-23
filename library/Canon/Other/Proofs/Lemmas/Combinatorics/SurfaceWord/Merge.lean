import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.Elimination
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Merging polygons

Polygons whose sides are glued in pairs, no proper set of them closing up, merge along glued
sides into a single polygon. Having one vertex and gluing every side to an opposite one survive.

## Main results

* `Canon.SurfaceWord.exists_single_word`: the merged polygon presents the same group.
-/

universe u v

namespace Canon.SurfaceWord

open FreeGroup

variable {α : Type u} [DecidableEq α] {ι : Type v} {V : Type*}

omit [DecidableEq α] in
/-- A word that runs from `p` to `q`, read with exponent `b`, is one step along an edge from `p`
to `q` with that exponent. -/
theorem isWalk_singleton_of_isWalk_cond {β : Type*} {φ : α × Bool → V} {ψ : β × Bool → V}
    {p q r s : V} {T : List (β × Bool)} {a : α} {b : Bool} (ha : φ (a, true) = q ∧ φ (a, false) = p)
    (hb : (b = true ∧ r = p ∧ s = q) ∨ (b = false ∧ r = q ∧ s = p)) (hT : IsWalk ψ p T q) :
    IsWalk ψ r (cond b T (invRev T)) s ∧ IsWalk φ r [(a, b)] s := by
  rcases hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨hT, by simp [ha]⟩
  · exact ⟨hT.invRev, by simp [ha]⟩

section Substitute

variable {a : α} {U W U₂ W₂ : List ({x : α // x ≠ a} × Bool)} {b c : Bool}

/-- The word obtained by inserting the solution for `a` in the place of `(a, c)`. -/
def substWord (b c : Bool) (U W U₂ W₂ : List ({x : α // x ≠ a} × Bool)) :
    List ({x : α // x ≠ a} × Bool) :=
  U₂ ++ cond c (solveWord b U W) (invRev (solveWord b U W)) ++ W₂

/-- The substitution sends a word with one `a` to the word with the solution inserted. -/
theorem lift_eliminate_substWord :
    lift (eliminate a (FreeGroup.mk (solveWord b U W)))
        (FreeGroup.mk (U₂.map (fun l => ((l.1 : α), l.2)) ++
          (a, c) :: W₂.map fun l => ((l.1 : α), l.2))) =
      FreeGroup.mk (substWord b c U W U₂ W₂) := by
  rw [List.append_cons, ← mul_mk, ← mul_mk, _root_.map_mul, _root_.map_mul, lift_eliminate_mk,
    lift_eliminate_mk, lift_eliminate_self, substWord, ← mul_mk, ← mul_mk]
  cases c <;> simp [inv_mk]

/-- The inserted word has, in each remaining generator, the occurrences of both words. -/
theorem countP_substWord (x : {x : α // x ≠ a}) :
    ((substWord b c U W U₂ W₂).countP fun l => l.1 = x) =
      ((U.map (fun l => ((l.1 : α), l.2)) ++ (a, b) :: W.map fun l => ((l.1 : α), l.2)).countP
        fun l => l.1 = (x : α)) +
      ((U₂.map (fun l => ((l.1 : α), l.2)) ++ (a, c) :: W₂.map fun l => ((l.1 : α), l.2)).countP
        fun l => l.1 = (x : α)) := by
  have hx : (x : α) ≠ a := x.2
  simp only [substWord, List.countP_append, countP_map_val]
  rw [List.countP_cons_of_neg (by simpa using hx.symm),
    List.countP_cons_of_neg (by simpa using hx.symm), countP_map_val, countP_map_val]
  cases b <;> cases c <;> simp [solveWord, countP_invRev] <;> omega

omit [DecidableEq α] in
/-- Opposite exponents of the eliminated generator keep the exponents of the others. -/
theorem mem_substWord_of_ne (h : c = !b) {l : {x : α // x ≠ a} × Bool}
    (hl : l ∈ U ∨ l ∈ W ∨ l ∈ U₂ ∨ l ∈ W₂) : l ∈ substWord b c U W U₂ W₂ := by
  subst h
  cases b <;> simp [substWord, solveWord, invRev] <;> tauto

/-- A labelling that closes the merged word extends to one closing both words. -/
theorem exists_isClosedWalk_extend {ψ : {x : α // x ≠ a} × Bool → V}
    (h : IsClosedWalk ψ (substWord b c U W U₂ W₂)) :
    ∃ φ : α × Bool → V, (∀ (x : {x : α // x ≠ a}) s, φ ((x : α), s) = ψ (x, s)) ∧
      IsClosedWalk φ (U.map (fun l => ((l.1 : α), l.2)) ++
        (a, b) :: W.map fun l => ((l.1 : α), l.2)) ∧
      IsClosedWalk φ (U₂.map (fun l => ((l.1 : α), l.2)) ++
        (a, c) :: W₂.map fun l => ((l.1 : α), l.2)) := by
  obtain ⟨o, ho⟩ := h
  rw [substWord, List.append_assoc] at ho
  obtain ⟨r, h₁, h'⟩ := isWalk_append.1 ho
  obtain ⟨s, h₂, h₃⟩ := isWalk_append.1 h'
  obtain ⟨p, q, hT, hpq⟩ : ∃ p q, IsWalk ψ p (solveWord b U W) q ∧
      ((c = true ∧ r = p ∧ s = q) ∨ (c = false ∧ r = q ∧ s = p)) := by
    cases c
    · exact ⟨s, r, isWalk_invRev.1 h₂, by simp⟩
    · exact ⟨r, s, h₂, by simp⟩
  refine ⟨fun l => if hl : l.1 = a then cond l.2 q p else ψ (⟨l.1, hl⟩, l.2),
    fun x s => by simp [x.2], ?_, ?_⟩
  all_goals set φ := fun l : α × Bool => if hl : l.1 = a then cond l.2 q p else ψ (⟨l.1, hl⟩, l.2)
    with hφ
  all_goals have hmap : ∀ {L : List ({x : α // x ≠ a} × Bool)} {u v : V}, IsWalk ψ u L v →
      IsWalk φ u (L.map fun l => ((l.1 : α), l.2)) v := fun {L u v} hL =>
    (isWalk_map (φ := φ) Subtype.val).2 ((isWalk_congr fun l _ b => by simp [hφ, l.1.2]).2 hL)
  · cases b
    · simp only [solveWord, Bool.false_eq_true, if_false] at hT
      obtain ⟨z, hW, hU⟩ := isWalk_append.1 hT
      refine ⟨z, (hmap hU).append ⟨by simp [hφ], ?_⟩⟩
      simpa [hφ] using hmap hW
    · simp only [solveWord, if_true] at hT
      obtain ⟨z, hW, hU⟩ := isWalk_append.1 (isWalk_invRev.1 hT)
      refine ⟨z, (hmap hU).append ⟨by simp [hφ], ?_⟩⟩
      simpa [hφ] using hmap hW
  · rw [List.append_cons, List.append_assoc]
    exact ⟨o, (hmap h₁).append <| ((isWalk_singleton_of_isWalk_cond (φ := φ)
      (by simp [hφ]) hpq hT).2).append (hmap h₃)⟩

end Substitute

omit [DecidableEq α] in
/-- A letter other than `a` in a word split at `a` comes from one of the two sides. -/
theorem exists_mem_of_mem_split {a : α} {U W : List ({x : α // x ≠ a} × Bool)} {b : Bool}
    {x : {x : α // x ≠ a}} {s : Bool} (h : ((x : α), s) ∈ U.map (fun l => ((l.1 : α), l.2)) ++
      (a, b) :: W.map fun l => ((l.1 : α), l.2)) : (x, s) ∈ U ∨ (x, s) ∈ W := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨y, hy, hy'⟩ := List.mem_map.1 h
    exact Or.inl (by rwa [show y = (x, s) from Prod.ext (Subtype.ext (congrArg Prod.fst hy'))
      (congrArg Prod.snd hy' :)] at hy)
  rcases List.mem_cons.1 h with h | h
  · exact absurd (congrArg Prod.fst h) x.2
  obtain ⟨y, hy, hy'⟩ := List.mem_map.1 h
  exact Or.inr (by rwa [show y = (x, s) from Prod.ext (Subtype.ext (congrArg Prod.fst hy'))
    (congrArg Prod.snd hy' :)] at hy)

/-- Two polygons merge along a side that they share, and the hypotheses on the family survive. -/
theorem exists_merge [Finite α] [Fintype ι] [DecidableEq ι] (w : ι → List (α × Bool))
    (h2 : ∀ a, letterCount w Finset.univ a = 2)
    (hS : ∀ S : Finset ι, S.Nonempty → S ≠ Finset.univ → ∃ a, letterCount w S a = 1)
    (hv : OneVertex w) (hι : 2 ≤ Fintype.card ι) :
    ∃ (a : α) (i₀ : ι) (w' : {i // i ≠ i₀} → List ({x : α // x ≠ a} × Bool)),
      (∀ x, letterCount w' Finset.univ x = 2) ∧
      (∀ S : Finset {i // i ≠ i₀}, S.Nonempty → S ≠ Finset.univ →
        ∃ x, letterCount w' S x = 1) ∧
      OneVertex w' ∧ ((∀ a s, ∃ i, (a, s) ∈ w i) → ∀ x s, ∃ i, (x, s) ∈ w' i) ∧
      Nonempty (WordGroup w ≃* WordGroup w') := by
  obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨a, ha⟩ := hS {i₀} (Finset.singleton_nonempty _) fun h => by
    have := congrArg Finset.card h
    rw [Finset.card_singleton, Finset.card_univ] at this
    omega
  simp only [letterCount, Finset.sum_singleton] at ha
  have hsum : ∑ i ∈ Finset.univ.erase i₀, (w i).countP (fun l => l.1 = a) = 1 := by
    have := Finset.add_sum_erase Finset.univ (fun i => (w i).countP fun l => l.1 = a)
      (Finset.mem_univ i₀)
    have := h2 a
    simp only [letterCount] at this
    omega
  obtain ⟨j, hj, hj0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
  have hj1 : ((w j).countP fun l => l.1 = a) = 1 := by
    have := Finset.single_le_sum (f := fun i => (w i).countP fun l => l.1 = a)
      (fun _ _ => Nat.zero_le _) hj
    omega
  have h0 : ∀ i, i ≠ i₀ → i ≠ j → ∀ l ∈ w i, l.1 ≠ a := by
    intro i hi hij
    have := Finset.add_sum_erase (Finset.univ.erase i₀)
      (fun i => (w i).countP fun l => l.1 = a) hj
    have : ((w i).countP fun l => l.1 = a) = 0 := by
      have := Finset.single_le_sum (f := fun i => (w i).countP fun l => l.1 = a)
        (fun _ _ => Nat.zero_le _)
        (show i ∈ (Finset.univ.erase i₀).erase j by simp [hi, hij])
      omega
    simpa using List.countP_eq_zero.1 this
  obtain ⟨U, W, b, hw₀⟩ := exists_split ha
  obtain ⟨U₂, W₂, c, hwj⟩ := exists_split hj1
  let jj : {i // i ≠ i₀} := ⟨j, (Finset.mem_erase.1 hj).1⟩
  have hex : ∀ i : {i // i ≠ i₀}, ∃ L, (i = jj → L = substWord b c U W U₂ W₂) ∧
      (i ≠ jj → L.map (fun l => ((l.1 : α), l.2)) = w i) := fun i => by
    by_cases hi : i = jj
    · exact ⟨_, fun _ => rfl, fun h => absurd hi h⟩
    · obtain ⟨L, hL⟩ := exists_map_val_eq (h0 i i.2 fun h => hi (Subtype.ext h))
      exact ⟨L, fun h => absurd h hi, fun _ => hL⟩
  choose w' hw'j hw' using hex
  have hcount : ∀ (x : {x : α // x ≠ a}) (i : {i // i ≠ i₀}),
      ((w' i).countP fun l => l.1 = x) = ((w i).countP fun l => l.1 = (x : α)) +
        if i = jj then ((w i₀).countP fun l => l.1 = (x : α)) else 0 := fun x i => by
    by_cases hi : i = jj
    · rw [if_pos hi, hw'j i hi, hi, hw₀, hwj, countP_substWord, add_comm]
    · rw [if_neg hi, ← hw' i hi, countP_map_val, add_zero]
  let lift' : Finset {i // i ≠ i₀} → Finset ι := fun S =>
    S.map (Function.Embedding.subtype _) ∪ if jj ∈ S then {i₀} else ∅
  have hlc : ∀ (S : Finset {i // i ≠ i₀}) (x : α), letterCount w (lift' S) x =
      ∑ i ∈ S, (((w i).countP fun l => l.1 = x) +
        if i = jj then ((w i₀).countP fun l => l.1 = x) else 0) := fun S x => by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', letterCount,
      Finset.sum_union (by split <;> simp), Finset.sum_map]
    split <;> simp
  have hlc' : ∀ (S : Finset {i // i ≠ i₀}) (x : {x : α // x ≠ a}),
      letterCount w' S x = letterCount w (lift' S) x := fun S x =>
    (Finset.sum_congr rfl fun i _ => hcount x i).trans (hlc S x).symm
  refine ⟨a, i₀, w', fun x => ?_, fun S hSne hSu => ?_, fun ψ hψ => ?_, fun hboth x s => ?_,
    nonempty_mulEquiv_eliminate_split hw₀ w' fun i => ?_⟩
  · rw [hlc']
    refine (congrArg (letterCount w · (x : α)) ?_).trans (h2 x)
    ext i
    by_cases hi : i = i₀ <;> simp [lift', hi]
  · obtain ⟨x, hx⟩ := hS (lift' S) (hSne.map.mono Finset.subset_union_left) fun h => by
      refine hSu (Finset.eq_univ_iff_forall.2 fun i => ?_)
      have := Finset.eq_univ_iff_forall.1 h i.1
      by_cases hjS : jj ∈ S <;> simp [lift', hjS, i.2] at this <;> exact this
    have hxa : x ≠ a := by
      intro hxa
      rw [hxa, hlc] at hx
      by_cases hjS : jj ∈ S
      · rw [Finset.sum_eq_single_of_mem jj hjS fun i _ hi => by
          rw [if_neg hi, add_zero]
          exact List.countP_eq_zero.2 (by simpa using h0 i i.2 fun h => hi (Subtype.ext h))] at hx
        rw [if_pos rfl, hj1, ha] at hx
        omega
      · rw [Finset.sum_eq_zero fun i hi => ?_] at hx
        · exact zero_ne_one hx
        have hne : i ≠ jj := fun h => hjS (h ▸ hi)
        rw [if_neg hne, add_zero]
        exact List.countP_eq_zero.2 (by simpa using h0 i i.2 fun h => hne (Subtype.ext h))
    exact ⟨⟨x, hxa⟩, (hlc' S ⟨x, hxa⟩).trans hx⟩
  · have hm := hψ jj
    rw [hw'j jj rfl] at hm
    obtain ⟨φ, hφ, hc₀, hcj⟩ := exists_isClosedWalk_extend hm
    have := hv φ fun i => by
      by_cases hi : i = i₀
      · rw [hi, hw₀]; exact hc₀
      by_cases hij : i = j
      · rw [hij, hwj]; exact hcj
      have hne : (⟨i, hi⟩ : {i // i ≠ i₀}) ≠ jj := fun h => hij (congrArg Subtype.val h)
      have hcl : IsClosedWalk (fun l : {x : α // x ≠ a} × Bool => φ ((l.1 : α), l.2))
          (w' ⟨i, hi⟩) :=
        (isClosedWalk_congr fun l _ b => hφ l.1 b).2 (hψ _)
      rw [← isClosedWalk_map (φ := φ) Subtype.val, hw' ⟨i, hi⟩ hne] at hcl
      exact hcl
    intro x y
    rw [← hφ x.1 x.2, ← hφ y.1 y.2]
    exact this _ _
  · have hcb : c = !b := by
      obtain ⟨i, hi⟩ := hboth a !b
      by_cases hi0 : i = i₀
      · subst hi0
        simp [hw₀] at hi
      by_cases hij : i = j
      · subst hij
        simp [hwj] at hi
        revert hi; cases b <;> cases c <;> decide
      exact absurd rfl (h0 i hi0 hij _ hi)
    obtain ⟨i, hi⟩ := hboth x s
    by_cases hi0 : i = i₀
    · refine ⟨jj, ?_⟩
      rw [hi0, hw₀] at hi
      rw [hw'j jj rfl]
      exact mem_substWord_of_ne hcb ((exists_mem_of_mem_split hi).imp id fun h => Or.inl h)
    by_cases hij : i = j
    · refine ⟨jj, ?_⟩
      rw [hij, hwj] at hi
      rw [hw'j jj rfl]
      exact mem_substWord_of_ne hcb (Or.inr (Or.inr (exists_mem_of_mem_split hi)))
    have hne : (⟨i, hi0⟩ : {i // i ≠ i₀}) ≠ jj := fun h => hij (congrArg Subtype.val h)
    refine ⟨⟨i, hi0⟩, ?_⟩
    rw [← hw' ⟨i, hi0⟩ hne] at hi
    obtain ⟨y, hy, hy'⟩ := List.mem_map.1 hi
    rwa [show y = (x, s) from Prod.ext (Subtype.ext (congrArg Prod.fst hy'))
      (congrArg Prod.snd hy' :)] at hy
  · by_cases hi : i = jj
    · rw [hw'j i hi, hi]
      simp only [jj, hwj, lift_eliminate_substWord]
    · rw [← hw' i hi, lift_eliminate_mk]

/-- Polygons glued in pairs, with no proper set of them closing up, merge into one polygon, which
keeps having one vertex and keeps every exponent that occurs. -/
theorem exists_single_word [Finite α] [Fintype ι] [Nonempty ι] (w : ι → List (α × Bool))
    (h2 : ∀ a, letterCount w Finset.univ a = 2)
    (hS : ∀ S : Finset ι, S.Nonempty → S ≠ Finset.univ → ∃ a, letterCount w S a = 1)
    (hv : OneVertex w) :
    ∃ (β : Type u) (_ : Finite β) (_ : DecidableEq β) (L : List (β × Bool)),
      (∀ x, (L.countP fun l => l.1 = x) = 2) ∧ OneVertex (fun _ : Unit => L) ∧
      ((∀ a s, ∃ i, (a, s) ∈ w i) → ∀ x s, (x, s) ∈ L) ∧
      Nat.card β + Fintype.card ι = Nat.card α + 1 ∧
      Nonempty (WordGroup w ≃* PresentedGroup {FreeGroup.mk L}) := by
  classical
  induction hn : Fintype.card ι generalizing α ι with
  | zero => exact absurd hn Fintype.card_ne_zero
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.1 hn
      have hrange : (Set.range fun j => FreeGroup.mk (w j)) = {FreeGroup.mk (w i)} := by
        ext r
        simp only [Set.mem_range, Set.mem_singleton_iff]
        exact ⟨fun ⟨j, hj⟩ => hi j ▸ hj.symm, fun hr => ⟨i, hr.symm⟩⟩
      refine ⟨α, inferInstance, inferInstance, w i, fun x => ?_,
        fun φ hφ => hv φ fun j => (hi j).symm ▸ hφ (), fun h x s => ?_, rfl, ?_⟩
      · have := h2 x
        rwa [letterCount, Fintype.sum_eq_single i fun j hj => absurd (hi j) hj] at this
      · obtain ⟨j, hj⟩ := h x s
        exact hi j ▸ hj
      · unfold WordGroup
        rw [hrange]
        exact ⟨MulEquiv.refl _⟩
    obtain ⟨a, i₀, w', h2', hS', hv', hb', ⟨e⟩⟩ := exists_merge w h2 hS hv (by omega)
    have hcard : Fintype.card {i // i ≠ i₀} = n := by simp [Fintype.card_subtype_compl, hn]
    have : Nonempty {i // i ≠ i₀} := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨β, fβ, dβ, L, hL2, hLv, hLo, hLc, ⟨e'⟩⟩ := ih w' h2' hS' hv' hcard
    refine ⟨β, fβ, dβ, L, hL2, hLv, fun h => hLo (hb' h), ?_, ⟨e.trans e'⟩⟩
    have : Nat.card {x : α // x ≠ a} + 1 = Nat.card α := by
      have := Fintype.ofFinite α
      have := Fintype.card_pos_iff.2 ⟨a⟩
      simp [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
      omega
    omega

end Canon.SurfaceWord
