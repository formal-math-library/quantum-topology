/-
Tracks on a disc of polygons with bounded moves.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Shortcuts
import Canon.Lemmas.NormalSurfaces.Knottedness.Disc
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Tracks on a disc

Let the points of a disc given by flags carry vertices, those of one polygon in a filled set.
Every polygon has a side that is free or leads to a polygon nearer the boundary. The other sides
join all points, and as the Euler characteristic is one they make a tree. Paths in this tree from
a base point are tracks along which every side of the disc goes to the base point within a number
of moves that is exponential in the flags: the disc is simply connected with a bound.

## Main results

* `LowDimensionalTopology.Tower.exists_tracks_of_disc`.
-/

namespace LowDimensionalTopology.Tower

open Equiv StateCircles FlagSurface NormalSurfaces.Knottedness

variable {Φ : Type*} {r₀ r₁ r₂ : Perm Φ}

/-- Each polygon has a flag at a side that is free or leads to a polygon of smaller rank. -/
theorem exists_ranked_free_flag (h : IsBorderedSurface r₀ r₁ r₂)
    (hc : FlagSurface.IsConnected r₀ r₁ r₂) (hb : ∃ p, r₂ p = p) :
    ∃ (rank : Quotient (circleSetoid r₀ r₁) → ℕ) (free : Quotient (circleSetoid r₀ r₁) → Φ),
      ∀ P, Quotient.mk _ (free P) = P ∧
        (r₂ (free P) = free P ∨ rank (Quotient.mk _ (r₂ (free P))) < rank P) := by
  classical
  let Q := Quotient (circleSetoid r₀ r₁)
  let reach : ℕ → Q → Prop := fun n => Nat.rec (motive := fun _ => Q → Prop)
    (fun P => ∃ x, Quotient.mk _ x = P ∧ r₂ x = x)
    (fun _ R P => ∃ x, Quotient.mk _ x = P ∧ R (Quotient.mk _ (r₂ x))) n
  let K : Φ → Prop := fun x => ∃ n, reach n (Quotient.mk _ x)
  obtain ⟨p, hp⟩ := hb
  have hK : ∀ x, K p ↔ K x := fun x => by
    refine iff_of_eq (flagSetoid_le (r := Setoid.ker K) (fun a => ?_) (fun a => ?_) (fun a => ?_)
      (hc p x))
    · exact congrArg (fun q => ∃ n, reach n q) (Quotient.sound (circleSetoid_left r₀ r₁ a))
    · exact congrArg (fun q => ∃ n, reach n q) (Quotient.sound (circleSetoid_right r₀ r₁ a))
    · refine propext ⟨fun ⟨n, hn⟩ => ⟨n + 1, r₂ a, rfl, by rw [h.invol₂]; exact hn⟩,
        fun ⟨n, hn⟩ => ⟨n + 1, a, rfl, hn⟩⟩
  have hall : ∀ P, ∃ n, reach n P := fun P => by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep P
    exact (hK x).1 ⟨0, p, rfl, hp⟩
  have key : ∀ P, ∃ x, Quotient.mk _ x = P ∧
      (r₂ x = x ∨ Nat.find (hall (Quotient.mk _ (r₂ x))) < Nat.find (hall P)) := fun P => by
    have hs := Nat.find_spec (hall P)
    generalize hn : Nat.find (hall P) = n at hs
    cases n with
    | zero =>
      obtain ⟨x, hx, hx'⟩ := hs
      exact ⟨x, hx, Or.inl hx'⟩
    | succ n =>
      obtain ⟨x, hx, hx'⟩ := hs
      exact ⟨x, hx, Or.inr (Nat.lt_succ_of_le (Nat.find_min' _ hx'))⟩
  choose free hfree using key
  exact ⟨fun P => Nat.find (hall P), free, hfree⟩

/-- A track, one step on and back, and the track back again move to the first vertex. -/
theorem IsTrack.moves_detour {V : Type*} {F : V → V → V → Prop} {B : ℕ} {w : List V} {a b c : V}
    (h : IsTrack F B w a b) (hF : F b c b) :
    MovesWithin F (2 * B + 3) (w ++ c :: w.reverse) [a] := by
  obtain ⟨v, hv⟩ : ∃ v, w = v ++ [b] := by
    obtain ⟨v, hv⟩ := List.getLast?_eq_some_iff.1 h.last
    exact ⟨v, hv⟩
  have e₁ : w ++ c :: w.reverse = v ++ b :: c :: b :: v.reverse := by simp [hv]
  have e₂ : w ++ w.reverse = v ++ b :: b :: v.reverse := by simp [hv]
  have h₁ : MovesWithin F 1 (w ++ c :: w.reverse) (w ++ w.reverse) := by
    rw [e₁, e₂]
    exact .of_move (.face v v.reverse b c b hF)
  exact (h₁.trans h.moves_append_reverse).mono (by omega)

/-- A tree in which each step and back is filled gives tracks along which every edge is short. -/
theorem exists_tracks_of_isTree {W V : Type*} [Fintype W] {F : V → V → V → Prop} {π : W → V}
    {G : SimpleGraph W} (hG : G.IsTree)
    (hadj : ∀ a b, G.Adj a b → F (π a) (π b) (π a)) (w₀ : W) :
    ∃ τ : W → List V, (∀ w, IsTrack F (Fintype.card W) (τ w) (π w₀) (π w)) ∧
      ∀ a b, G.Adj a b →
        MovesWithin F (2 * Fintype.card W + 3) (τ a ++ (τ b).reverse) [π w₀] := by
  classical
  choose p hp using fun w => (hG.connected w₀ w).exists_isPath
  have htrack : ∀ w, IsTrack F (Fintype.card W) ((p w).support.map π) (π w₀) (π w) := fun w => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.head?_map, List.head?_eq_some_head (p w).support_ne_nil, (p w).head_support]
      rfl
    · rw [List.getLast?_map, List.getLast?_eq_some_getLast (p w).support_ne_nil,
        (p w).getLast_support]
      rfl
    · exact (List.isChain_map π).2 ((p w).isChain_adj_support.imp fun x y e =>
        ⟨hadj x y e, hadj y x e.symm⟩)
    · rw [List.length_map]
      exact (hp w).support_nodup.length_le_card
  refine ⟨fun w => (p w).support.map π, htrack, fun a b hab => ?_⟩
  have key : ∀ a b (hab : G.Adj a b), b ∉ (p a).support →
      (p b).support.map π = (p a).support.map π ++ [π b] := fun a b hab hb => by
    have : p b = (p a).concat hab :=
      (hG.existsUnique_path w₀ b).unique (hp b) ((hp a).concat hb hab)
    rw [this, SimpleGraph.Walk.support_concat]
    simp
  by_cases hb : b ∈ (p a).support
  · have ha : a ∉ (p b).support := fun ha => by
      have e₁ : (p a).takeUntil b hb = p b :=
        (hG.existsUnique_path w₀ b).unique ((hp a).takeUntil hb) (hp b)
      have := (p a).length_takeUntil_lt_length hb hab.ne'
      have e₂ : (p b).takeUntil a ha = p a :=
        (hG.existsUnique_path w₀ a).unique ((hp b).takeUntil ha) (hp a)
      have := (p b).length_takeUntil_lt_length ha hab.ne
      rw [e₁] at *
      rw [e₂] at *
      omega
    show MovesWithin F _ ((p a).support.map π ++ ((p b).support.map π).reverse) _
    rw [key b a hab.symm ha, List.append_assoc, List.singleton_append]
    exact (htrack b).moves_detour (hadj b a hab.symm)
  · show MovesWithin F _ ((p a).support.map π ++ ((p b).support.map π).reverse) _
    rw [key a b hab hb, List.reverse_append, List.reverse_singleton, List.singleton_append]
    exact (htrack a).moves_detour (hadj a b hab)

variable (h : IsBorderedSurface r₀ r₁ r₂) {rank : Quotient (circleSetoid r₀ r₁) → ℕ}
  {free : Quotient (circleSetoid r₀ r₁) → Φ}
  (hfree : ∀ P, Quotient.mk _ (free P) = P ∧
    (r₂ (free P) = free P ∨ rank (Quotient.mk _ (r₂ (free P))) < rank P))
include h hfree

/-- A side that is free for another polygon leads up in rank. -/
theorem eq_or_rank_lt_of_free {x : Φ} {R : Quotient (circleSetoid r₀ r₁)}
    (hR : circleSetoid r₀ r₂ (free R) x) :
    R = Quotient.mk _ x ∨ rank (Quotient.mk _ x) < rank R := by
  have hR' := (hfree R).1
  have hpoly₀ : ∀ y, Quotient.mk (circleSetoid r₀ r₁) (r₀ y) = Quotient.mk _ y := fun y =>
    Quotient.sound (Setoid.symm' _ (circleSetoid_left r₀ r₁ y))
  rcases h.eq_of_circleSetoid₀₂ (Setoid.symm' _ hR) with e | e | e | e
  · exact Or.inl (by rw [← hR', e])
  · exact Or.inl (by rw [← hR', e, hpoly₀])
  all_goals
    have e' : Quotient.mk (circleSetoid r₀ r₁) (r₂ (free R)) = Quotient.mk _ x := by
      simp only [e, h.invol₂, h.comm, hpoly₀]
    rcases (hfree R).2 with hf | hf
    · exact Or.inl (by rw [← hR', ← e', hf])
    · exact Or.inr (e' ▸ hf)

/-- The rim of a polygon without its free side, in order from the far end of that side. -/
theorem exists_rim [Fintype Φ] (P : Quotient (circleSetoid r₀ r₁)) :
    ∃ l : List Φ, l.length ≤ Fintype.card Φ ∧
      (∀ q ∈ l, Quotient.mk _ q = P) ∧
      (∀ R, ∀ q ∈ l, circleSetoid r₀ r₂ (free R) q → rank P < rank R) ∧
      l.IsChain (fun a b => b = r₁ (r₀ a)) ∧
      (∀ q, l.head? = some q → q = r₁ (r₀ (free P))) ∧
      (∀ q, l.getLast? = some q → r₁ (r₀ q) = free P) ∧
      (l = [] → r₁ (r₀ (free P)) = free P) := by
  set p := free P with hp
  let g : Φ → Φ := ⇑(r₁ * r₀)
  have hpoly₀ : ∀ y, Quotient.mk (circleSetoid r₀ r₁) (r₀ y) = Quotient.mk _ y := fun y =>
    Quotient.sound (Setoid.symm' _ (circleSetoid_left r₀ r₁ y))
  have hper : p ∈ Function.periodicPts g := (r₁ * r₀).injective.mem_periodicPts p
  set L := Function.minimalPeriod g p with hL
  have hLpos : 0 < L := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hLn : L ≤ Fintype.card Φ := by
    have hi : Function.Injective fun k : Fin L => g^[k.1] p := fun a b e => Fin.ext
      (Function.iterate_injOn_Iio_minimalPeriod (Set.mem_Iio.2 a.2) (Set.mem_Iio.2 b.2) e)
    simpa using Fintype.card_le_of_injective _ hi
  have hP : ∀ k, Quotient.mk (circleSetoid r₀ r₁) (g^[k] p) = P := fun k => by
    induction k with
    | zero => exact (hfree P).1
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ((Quotient.sound (Setoid.symm' _ (circleSetoid_right r₀ r₁ _))).trans (hpoly₀ _)).trans
        ih
  refine ⟨(List.range (L - 1)).map fun k => g^[k + 1] p, by simp; omega, fun q hq => ?_,
    fun R q hq hR => ?_, ?_, fun q hq => ?_, fun q hq => ?_, fun hq => ?_⟩
  · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hq
    exact hP _
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hq
    rw [List.mem_range] at hk
    have hupR := eq_or_rank_lt_of_free h hfree hR
    rw [hP (k + 1)] at hupR
    rcases hupR with rfl | e
    swap; · exact e
    exfalso
    have hne : g^[k + 1] p ≠ p := fun e =>
      Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod (f := g) (by omega)
        (show k + 1 < L by omega) e
    have hne' : r₀ p ≠ g^[k + 1] p :=
      NormalSurfaces.Knottedness.apply_ne_iterate h.invol₀ h.ne₀ h.invol₁ h.ne₁ (k + 1) p
    rcases h.eq_of_circleSetoid₀₂ (Setoid.symm' _ hR) with e | e | e | e
    · exact hne e.symm
    · exact hne' (show r₀ (free R) = _ by rw [e, h.invol₀])
    · rcases (hfree R).2 with hf | hf
      · refine hne ?_
        rw [show free R = r₂ (g^[k + 1] p) from e, h.invol₂] at hf
        rw [hf]
        exact e.symm
      · rw [show free R = r₂ (g^[k + 1] p) from e, h.invol₂, hP] at hf
        exact lt_irrefl _ hf
    · have e' : r₂ (free R) = r₀ (g^[k + 1] p) := by rw [e, ← h.comm, h.invol₂]
      rcases (hfree R).2 with hf | hf
      · exact hne' (show r₀ (free R) = _ by rw [← hf, e', h.invol₀])
      · rw [e', hpoly₀, hP] at hf
        exact lt_irrefl _ hf
  · refine (List.isChain_iff_getElem).2 fun k hk => ?_
    simp only [List.getElem_map, List.getElem_range]
    exact Function.iterate_succ_apply' g (k + 1) p
  · rw [List.head?_map, List.head?_range] at hq
    split_ifs at hq with hL0
    · simp at hq
    · simp at hq
      exact hq.symm
  · rw [List.getLast?_map, List.getLast?_range] at hq
    split_ifs at hq with hL0
    · simp at hq
    · simp at hq
      subst hq
      show g (g^[L - 1 - 1 + 1] p) = p
      rw [← Function.iterate_succ_apply' g, show (L - 1 - 1 + 1).succ = L by omega]
      exact Function.iterate_minimalPeriod
  · have hL1 : L = 1 := by simp at hq; omega
    have := Function.iterate_minimalPeriod (f := g) (x := p)
    rw [← hL, hL1] at this
    exact this

omit h hfree

/-- **A disc is simply connected with a bound**: tracks from a base point along which both ends
of every side go to the base point within exponentially many moves. -/
theorem exists_tracks_of_disc [Fintype Φ] {V : Type*} {F : V → V → V → Prop} {π : Φ → V}
    (h : IsBorderedSurface r₀ r₁ r₂) (hc : FlagSurface.IsConnected r₀ r₁ r₂)
    (hχ : eulerChar r₀ r₁ r₂ = 1) (hb : ∃ p, r₂ p = p) (hπ₁ : ∀ x, π (r₁ x) = π x)
    (hπ₂ : ∀ x, π (r₂ x) = π x) (hsymm : ∀ a b c, F a b c → F c b a)
    (hfill : ∀ x a b c, circleSetoid r₀ r₁ x a → circleSetoid r₀ r₁ x b →
      circleSetoid r₀ r₁ x c → F (π a) (π b) (π c)) (x₀ : Φ) :
    ∃ τ : Φ → List V, (∀ x, IsTrack F (Fintype.card Φ) (τ x) (π x₀) (π x)) ∧
      (∀ x, τ (r₁ x) = τ x ∧ τ (r₂ x) = τ x) ∧
      ∀ x, MovesWithin F ((8 * Fintype.card Φ + 8) ^ (2 * Fintype.card Φ + 1))
        (τ x ++ (τ (r₀ x)).reverse) [π x₀] := by
  classical
  set n := Fintype.card Φ with hn
  let W := Quotient (circleSetoid r₁ r₂)
  let pt : Φ → W := Quotient.mk _
  have hpt₁ : ∀ x, pt (r₁ x) = pt x := fun x =>
    Quotient.sound (Setoid.symm' _ (circleSetoid_left r₁ r₂ x))
  have hpt₂ : ∀ x, pt (r₂ x) = pt x := fun x =>
    Quotient.sound (Setoid.symm' _ (circleSetoid_right r₁ r₂ x))
  have hπ : ∀ a b, circleSetoid r₁ r₂ a b → π a = π b := fun a b e =>
    circleSetoid_le (r := Setoid.ker π) (fun x => (hπ₁ x).symm) (fun x => (hπ₂ x).symm) e
  let πW : W → V := Quotient.lift π hπ
  obtain ⟨rank, free, hfree⟩ := exists_ranked_free_flag h hc hb
  let poly : Φ → Quotient (circleSetoid r₀ r₁) := Quotient.mk _
  let side : Φ → Quotient (circleSetoid r₀ r₂) := Quotient.mk _
  have hpoly₀ : ∀ x, poly (r₀ x) = poly x := fun x =>
    Quotient.sound (Setoid.symm' _ (circleSetoid_left r₀ r₁ x))
  have hinj : Function.Injective fun P => side (free P) := fun P R e => by
    have h₁ := eq_or_rank_lt_of_free h hfree (Quotient.exact e)
    have h₂ := eq_or_rank_lt_of_free h hfree (Quotient.exact e.symm)
    rw [(hfree R).1] at h₁
    rw [(hfree P).1] at h₂
    rcases h₁ with e₁ | e₁
    · exact e₁
    rcases h₂ with e₂ | e₂
    · exact e₂.symm
    · omega
  choose rim hrimlen hrimpoly hrimfree hrimchain hrimhead hrimlast hrimnil using
    fun P => exists_rim h hfree P
  -- the height of a polygon
  let height : Quotient (circleSetoid r₀ r₁) → ℕ := fun P =>
    (Finset.univ.filter fun R => rank P < rank R).card
  have hheight : ∀ {P R}, rank P < rank R → height R < height P := fun {P R} e => by
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun Q hQ => ?_).2
      ⟨R, by simp [e], by simp⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ ⊢
    omega
  have hnP : Fintype.card (Quotient (circleSetoid r₀ r₁)) ≤ n :=
    Fintype.card_le_of_surjective poly Quotient.mk_surjective
  -- sides kept
  let Kept : Φ → Prop := fun x => ∀ R, side (free R) ≠ side x
  let G : SimpleGraph W := SimpleGraph.fromRel fun a b =>
    ∃ x, Kept x ∧ pt x = a ∧ pt (r₀ x) = b
  -- what holds of kept sides and passes round a polygon holds of all sides
  have hind : ∀ (Good : ℕ → Φ → Prop), (∀ {m x}, Good m x → Good m (r₀ x)) →
      (∀ {m x}, Good m x → Good m (r₂ x)) → (∀ {m m' x}, Good m x → m ≤ m' → Good m' x) →
      (∀ x, Kept x → Good 0 x) →
      (∀ {m} P, (∀ q ∈ rim P, Good m q) → Good (m + 1) (free P)) →
      ∀ x, Good (n + 1) x := by
    intro Good hg₀ hg₂ hmono hkept hfreeGood
    have hclass : ∀ {m x y}, side x = side y → Good m x → Good m y := by
      intro m x y e hx
      rcases h.eq_of_circleSetoid₀₂ (Quotient.exact e) with rfl | rfl | rfl | rfl
      exacts [hx, hg₀ hx, hg₂ hx, hg₀ (hg₂ hx)]
    have key : ∀ k P, height P ≤ k → Good (k + 1) (free P) := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro P hP
        refine hfreeGood P fun q hq => ?_
        by_cases hk : Kept q
        · exact hmono (hkept q hk) (Nat.zero_le _)
        · simp only [Kept, not_forall, not_not] at hk
          obtain ⟨R, hR⟩ := hk
          have := hheight (hrimfree P R q hq (Quotient.exact hR))
          exact hclass hR (hmono (ih (height R) (by omega) R le_rfl) (by omega))
    intro x
    by_cases hk : Kept x
    · exact hmono (hkept x hk) (Nat.zero_le _)
    simp only [Kept, not_forall, not_not] at hk
    obtain ⟨R, hR⟩ := hk
    refine hclass hR (hmono (key (height R) R le_rfl) ?_)
    exact Nat.add_le_add_right ((Finset.card_le_univ _).trans hnP) 1
  -- the kept sides join all points
  have hreach : ∀ x, G.Reachable (pt x) (pt (r₀ x)) := by
    refine hind (fun _ x => G.Reachable (pt x) (pt (r₀ x))) (fun {_ x} e => ?_) (fun {_ x} e => ?_)
      (fun e _ => e) (fun x hx => ?_) fun {_} P hP => ?_
    · rw [h.invol₀]
      exact e.symm
    · rw [h.comm, hpt₂, hpt₂]
      exact e
    · by_cases e : pt x = pt (r₀ x)
      · rw [e]
      · exact SimpleGraph.Adj.reachable
          ((SimpleGraph.fromRel_adj _ _ _).2 ⟨e, Or.inl ⟨x, hx, rfl, rfl⟩⟩)
    · have key : ∀ l : List Φ, l.IsChain (fun a b => b = r₁ (r₀ a)) →
          (∀ q ∈ l, G.Reachable (pt q) (pt (r₀ q))) → ∀ a b, l.head? = some a →
          l.getLast? = some b → G.Reachable (pt a) (pt (r₀ b)) := by
        intro l hl hgood
        induction l with
        | nil => simp
        | cons c l ih =>
          intro a b ha hb'
          obtain rfl : c = a := by simpa using ha
          cases l with
          | nil =>
            obtain rfl : c = b := by simpa using hb'
            exact hgood c (by simp)
          | cons c' l =>
            obtain ⟨e, hl'⟩ := List.isChain_cons_cons.1 hl
            have := ih hl' (fun q hq => hgood q (List.mem_cons_of_mem _ hq)) c' b rfl
              (by simpa [List.getLast?_cons_cons] using hb')
            rw [e, hpt₁] at this
            exact (hgood c (by simp)).trans this
      rcases (rim P).eq_nil_or_concat with hnil | ⟨u, b, hub⟩
      · have := congrArg pt (hrimnil P hnil)
        rw [hpt₁] at this
        rw [this]
      · obtain ⟨a, ha⟩ : ∃ a, (rim P).head? = some a := by
          cases hh : (rim P).head? with
          | none => simp_all
          | some a => exact ⟨a, rfl⟩
        have hbl : (rim P).getLast? = some b := by rw [hub]; simp
        have := key _ (hrimchain P) hP a b ha hbl
        rw [hrimhead P a ha, hpt₁] at this
        have e := congrArg pt (hrimlast P b hbl)
        rw [hpt₁] at e
        rw [e] at this
        exact this.symm
  have : Nonempty W := ⟨pt x₀⟩
  have hconn : G.Connected := ⟨fun a b => by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep a
    obtain ⟨y, rfl⟩ := Quotient.exists_rep b
    refine flagSetoid_le (r := Setoid.comap pt ⟨G.Reachable, ⟨SimpleGraph.Reachable.refl,
      SimpleGraph.Reachable.symm, SimpleGraph.Reachable.trans⟩⟩) (fun z => hreach z) (fun z => ?_)
      (fun z => ?_) (hc x y)
    · show G.Reachable (pt z) (pt (r₁ z))
      rw [hpt₁]
    · show G.Reachable (pt z) (pt (r₂ z))
      rw [hpt₂]⟩
  -- and are no more than a tree has
  have htree : G.IsTree := by
    refine SimpleGraph.isTree_iff_connected_and_card.2 ⟨hconn, le_antisymm ?_
      hconn.card_vert_le_card_edgeSet_add_one⟩
    let keep := (Finset.univ.image fun P => side (free P))ᶜ
    let ends : Quotient (circleSetoid r₀ r₂) → Sym2 W := fun E =>
      s(pt E.out, pt (r₀ E.out))
    have hsub : G.edgeSet ⊆ ↑(keep.image ends) := by
      intro e
      induction e using Sym2.inductionOn with
      | _ a b =>
        intro hab
        obtain ⟨-, hx⟩ := (SimpleGraph.fromRel_adj _ a b).1 ((G.mem_edgeSet).1 hab)
        have : ∀ x a b, Kept x → pt x = a → pt (r₀ x) = b → s(a, b) ∈ keep.image ends := by
          rintro x _ _ hk rfl rfl
          refine Finset.mem_image.2 ⟨side x, by simpa [keep, Kept] using hk, ?_⟩
          rcases h.eq_of_circleSetoid₀₂ (Quotient.exact (Quotient.out_eq (side x)).symm) with
            e | e | e | e <;> simp only [ends, e, h.invol₀, h.comm, hpt₂, Sym2.eq_swap]
        rcases hx with ⟨x, hk, ha, hb'⟩ | ⟨x, hk, ha, hb'⟩
        · exact this x a b hk ha hb'
        · rw [Sym2.eq_swap]
          exact this x b a hk ha hb'
    have hcard : keep.card + Fintype.card (Quotient (circleSetoid r₀ r₁)) =
        Fintype.card (Quotient (circleSetoid r₀ r₂)) := by
      have := Finset.card_le_univ (Finset.univ.image fun P => side (free P))
      rw [Finset.card_compl, Finset.card_image_of_injective _ hinj, Finset.card_univ] at *
      omega
    have hle : Nat.card G.edgeSet ≤ keep.card := by
      rw [Nat.card_coe_set_eq]
      refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
      rw [Set.ncard_coe_finset]
      exact Finset.card_image_le
    simp only [eulerChar, numCircles] at hχ
    rw [Nat.card_eq_fintype_card (α := Quotient (circleSetoid r₀ r₁)),
      Nat.card_eq_fintype_card (α := Quotient (circleSetoid r₀ r₂))] at hχ
    show Nat.card G.edgeSet + 1 ≤ Nat.card (Quotient (circleSetoid ⇑r₁ ⇑r₂))
    omega
  obtain ⟨τ, hτ, hτadj⟩ := exists_tracks_of_isTree (F := F) (π := πW) htree (fun a b hab => by
    obtain ⟨-, ⟨x, -, rfl, rfl⟩ | ⟨x, -, rfl, rfl⟩⟩ := (SimpleGraph.fromRel_adj _ a b).1 hab
    · exact hfill x _ _ _ (Setoid.refl' _ _) (circleSetoid_left r₀ r₁ x) (Setoid.refl' _ _)
    · exact hfill x _ _ _ (circleSetoid_left r₀ r₁ x) (Setoid.refl' _ _)
        (circleSetoid_left r₀ r₁ x)) (pt x₀)
  have hWn : Fintype.card W ≤ n := Fintype.card_le_of_surjective pt Quotient.mk_surjective
  have htrack : ∀ x, IsTrack F n (τ (pt x)) (π x₀) (π x) := fun x => (hτ (pt x)).mono hWn
  refine ⟨fun x => τ (pt x), htrack, fun x => ⟨congrArg τ (hpt₁ x), congrArg τ (hpt₂ x)⟩, ?_⟩
  let B : ℕ → ℕ := fun m => (8 * n + 8) ^ (m + 1)
  have hnpos : 1 ≤ n := Fintype.card_pos_iff.2 ⟨x₀⟩
  let Good : ℕ → Φ → Prop := fun m x =>
    MovesWithin F (B m) (τ (pt x) ++ (τ (pt (r₀ x))).reverse) [π x₀]
  suffices hgood : ∀ x, Good (n + 1) x from fun x =>
    (hgood x).mono (Nat.pow_le_pow_right (by omega) (by omega))
  refine hind Good (fun {m x} e => ?_) (fun {m x} e => ?_)
    (fun e hm => e.mono (Nat.pow_le_pow_right (by omega) (by omega))) (fun x hx => ?_)
    fun {m} P hP => ?_
  · show MovesWithin F (B m) _ _
    rw [h.invol₀]
    simpa using e.reverse hsymm
  · show MovesWithin F (B m) _ _
    rw [h.comm, hpt₂, hpt₂]
    exact e
  · have hB : 2 * n + 3 ≤ B 0 := by simp [B]; omega
    by_cases e : pt x = pt (r₀ x)
    · show MovesWithin F (B 0) _ _
      rw [← e]
      exact (htrack x).moves_append_reverse.mono (by omega)
    · exact (hτadj _ _ ((SimpleGraph.fromRel_adj _ _ _).2
        ⟨e, Or.inl ⟨x, hx, rfl, rfl⟩⟩)).mono (by omega)
  · set p := free P
    -- the flags of the rim, from the far end of the free side to its near end
    let l : List Φ := r₁ (r₀ p) :: (rim P).map r₀
    have hl : l.IsChain (fun a b => ∃ q ∈ rim P, pt a = pt q ∧ b = r₀ q) := by
      have key : ∀ (l' : List Φ) (c : Φ), l'.IsChain (fun a b => b = r₁ (r₀ a)) →
          (∀ q, l'.head? = some q → pt c = pt q) → (∀ q ∈ l', q ∈ rim P) →
          (c :: l'.map r₀).IsChain (fun a b => ∃ q ∈ rim P, pt a = pt q ∧ b = r₀ q) := by
        intro l'
        induction l' with
        | nil => intro c _ _ _; simp
        | cons q l' ih =>
          intro c hl' hhead hmem
          refine List.isChain_cons_cons.2 ⟨⟨q, hmem q (by simp), hhead q rfl, rfl⟩,
            ih (r₀ q) (List.IsChain.of_cons hl') (fun q' hq' => ?_) fun x hx =>
              hmem x (List.mem_cons_of_mem _ hx)⟩
          cases l' with
          | nil => simp at hq'
          | cons d l' =>
            obtain rfl : d = q' := by simpa using hq'
            rw [(List.isChain_cons_cons.1 hl').1, hpt₁]
      exact key _ _ (hrimchain P) (fun q hq => by rw [hrimhead P q hq]) fun q hq => hq
    have hlast : ∃ z, l.getLast? = some z ∧ pt z = pt p := by
      rcases (rim P).eq_nil_or_concat with hnil | ⟨u, b, hub⟩
      · exact ⟨r₁ (r₀ p), by simp [l, hnil], by rw [hrimnil P hnil]⟩
      · refine ⟨r₀ b, by simp [l, hub, List.getLast?_cons], ?_⟩
        rw [← hpt₁, hrimlast P b (by simp [hub])]
    obtain ⟨z, hz, hzp⟩ := hlast
    have hBm : n ≤ B m := le_trans (by omega) (Nat.le_self_pow (by omega) _)
    obtain ⟨w, hw₀, hw₁, -, hwlen, hwmove⟩ := IsShortcut.exists_walk (α := Unit) (β := Φ)
      (R := fun _ _ => True) (π := fun _ => π x₀)
      (R' := fun a b => ∃ q ∈ rim P, pt a = pt q ∧ b = r₀ q) (π' := π) (r := fun _ => ())
      (τ := fun x => τ (pt x)) (F := F) (B := B m + 2) (fun x => (htrack x).mono (by omega))
      (fun a b ⟨q, hq, e₁, e₂⟩ => ⟨[(), ()], rfl, rfl, List.isChain_pair.2 trivial, by simp,
        by
          show MovesWithin F _ [π x₀, π x₀] _
          subst e₂
          rw [e₁]
          exact (MovesWithin.of_move (PathMove.repeated (F := F) [] [] (π x₀))).trans
            (hP q hq).symm |>.mono (by omega)⟩)
      (x := r₁ (r₀ p)) (y := z) rfl hz hl
    have hconst : MovesWithin F w.length (w.map fun _ => π x₀) [π x₀] := by
      have key : ∀ (k : ℕ) (v : V), MovesWithin F k (List.replicate (k + 1) v) [v] := by
        intro k v
        induction k with
        | zero => exact .refl _ _
        | succ k ih =>
          exact .head (Or.inl (by
            simpa [List.replicate_succ] using
              PathMove.repeated (F := F) [] (List.replicate k v) v)) ih
      obtain ⟨k, hk⟩ : ∃ k, w.length = k + 1 :=
        ⟨w.length - 1, by cases w <;> simp_all⟩
      rw [List.map_const', hk]
      exact (key k _).mono (by omega)
    have hS : ∀ a ∈ π '' {y | circleSetoid r₀ r₁ p y}, ∀ b ∈ π '' {y | circleSetoid r₀ r₁ p y},
        ∀ c ∈ π '' {y | circleSetoid r₀ r₁ p y}, F a b c := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb', rfl⟩ _ ⟨c, hc', rfl⟩
      exact hfill p a b c ha hb' hc'
    have hlmem : ∀ y ∈ l, circleSetoid r₀ r₁ p y := by
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact Setoid.trans' _ (circleSetoid_left r₀ r₁ p) (circleSetoid_right r₀ r₁ _)
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
        refine Quotient.exact ?_
        exact (hfree P).1.trans ((hrimpoly P q hq).symm.trans (hpoly₀ q).symm)
    have hchord := MovesWithin.of_filled hS (l := l.map π) (u := π (r₁ (r₀ p))) (v := π z)
      (fun v hv => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
        exact ⟨y, hlmem y hy, rfl⟩)
      (by simp [l]) (by rw [List.getLast?_map, hz]; rfl)
    have hπz : π z = π p := hπ _ _ (Quotient.exact hzp)
    rw [hπ₁, hπz, List.length_map] at hchord
    simp only [hpt₁, hzp] at hwmove
    have h₁ := hwmove.trans ((hchord.append_right (τ (pt p)).reverse).append_left (τ (pt (r₀ p))))
    have h₂ : MovesWithin F 2 (τ (pt (r₀ p)) ++ ([π (r₀ p), π p] ++ (τ (pt p)).reverse))
        (τ (pt (r₀ p)) ++ (τ (pt p)).reverse) := by
      have e₁ := MovesWithin.repeat_join (F := F) (htrack (r₀ p)).last
        (π p :: (τ (pt p)).reverse)
      have e₂ := (MovesWithin.repeat_last (F := F) (htrack p).last).reverse hsymm
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at e₂
      simpa using (e₁.symm.trans (e₂.symm.append_left (τ (pt (r₀ p)))))
    have h₃ := ((h₁.trans h₂).symm.trans hconst).reverse hsymm
    refine (show MovesWithin F _ (τ (pt p) ++ (τ (pt (r₀ p))).reverse) [π x₀] by
      simpa using h₃).mono ?_
    have hll : l.length ≤ n + 1 := by simpa [l] using hrimlen P
    have hB1 : B (m + 1) = (8 * n + 8) * B m := by simp only [B]; ring
    rw [hB1]
    calc _ ≤ (5 * (B m + 2) + 5) * (n + 1) + (n + 1) + 2 + ((B m + 2) * (n + 1) + 1) := by
          have := Nat.mul_le_mul_left (5 * (B m + 2) + 5) hll
          have := Nat.mul_le_mul_left (B m + 2) hll
          omega
      _ ≤ _ := by
          have : 16 ≤ B m := le_trans (by omega) (Nat.le_self_pow (by omega) _)
          nlinarith

end LowDimensionalTopology.Tower
