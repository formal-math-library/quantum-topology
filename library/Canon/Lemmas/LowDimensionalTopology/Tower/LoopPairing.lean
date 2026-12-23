/-
The crossings of a null path, paired along the surface.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.LoopSplitting
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Defs

/-!
# Pairings of the crossings of a path

The crossings of a path are listed with the stretches of the path before them.  When the path
splits along the marked surface, they are paired by chords that do not cross, each chord with a
walk in the surface and boundedly many moves from the path between its ends to the side of the
walk.  On the rim of a face these are the arcs of the preimage of the surface.

## Main definitions

* `LowDimensionalTopology.Tower.cuts`: the crossings of a path.
* `LowDimensionalTopology.Tower.Paired`: nested pairings.

## Main results

* `LowDimensionalTopology.Tower.Reducible.paired`: split paths are paired.
* `LowDimensionalTopology.Tower.Paired.exists_chords`: chords that do not cross, with their walks.
-/

namespace LowDimensionalTopology.Tower

variable {V : Type*}

open Classical in
/-- The crossings of a path, each as the path up to it and the vertex after it. -/
noncomputable def cuts (X : V → V → Prop) : List V → List (List V × V)
  | [] => []
  | [_] => []
  | a :: b :: w =>
    (if X a b then [([a], b)] else []) ++ (cuts X (b :: w)).map fun p => (a :: p.1, p.2)

/-- A path whose crossings are nested pairs, each pair with a walk of at most `K` steps and at
most `T` moves from the path between the two to its right side. -/
inductive Paired (F : V → V → V → Prop) (X : V → V → Prop) (K T : ℕ) : List V → Prop
  | flat {w : List V} (hw : IsFlat X w) : Paired F X K T w
  | node (u M v : List V) {a b c d : V} {k : ℕ} {L R : List V} (hu : IsFlat X (u ++ [a]))
      (hab : X a b) (hcd : X c d) (hb : M.head? = some b) (hc : M.getLast? = some c)
      (hq : SlideWalk F X (a, b) (d, c) k L R) (hk : k ≤ K) (hj : MovesWithin F T M R)
      (hM : Paired F X K T M) (hv : Paired F X K T (d :: v)) :
      Paired F X K T (u ++ a :: M ++ d :: v)

variable {F : V → V → V → Prop} {X : V → V → Prop}

/-- The crossings of a path in two parts. -/
theorem cuts_append : ∀ (u : List V) (x : V) (v : List V),
    cuts X (u ++ x :: v) = cuts X (u ++ [x]) ++ (cuts X (x :: v)).map fun p => (u ++ p.1, p.2)
  | [], x, v => by simp [cuts]
  | [a], x, v => by simp [cuts]
  | a :: b :: u, x, v => by
    have ih := cuts_append (b :: u) x v
    simp only [List.cons_append] at ih ⊢
    rw [cuts, cuts, ih]
    simp [List.map_append, List.map_map, Function.comp_def]

/-- The crossings of a path in two parts add up. -/
theorem length_cuts_append (u : List V) (x : V) (v : List V) :
    (cuts X (u ++ x :: v)).length = (cuts X (u ++ [x])).length + (cuts X (x :: v)).length := by
  rw [cuts_append, List.length_append, List.length_map]

/-- Paths off the surface have no crossings. -/
theorem cuts_of_isFlat : ∀ {w : List V}, IsFlat X w → cuts X w = []
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: w, h => by
    obtain ⟨hab, hw⟩ := List.isChain_cons_cons.1 h
    rw [cuts, if_neg hab, cuts_of_isFlat hw]
    rfl

/-- The crossings of a path with a first pair. -/
theorem cuts_node {u M v : List V} {a b c d : V} (hu : IsFlat X (u ++ [a])) (hab : X a b)
    (hcd : X c d) (hb : M.head? = some b) (hc : M.getLast? = some c) :
    cuts X (u ++ a :: M ++ d :: v) =
      ((u ++ [a], b) :: (cuts X M).map fun p => (u ++ a :: p.1, p.2)) ++
        (u ++ a :: M, d) :: (cuts X (d :: v)).map fun p => (u ++ a :: M ++ p.1, p.2) := by
  obtain ⟨M₀, rfl⟩ := exists_eq_cons hb
  obtain ⟨M₁, hM₁⟩ := exists_eq_concat hc
  rw [show u ++ a :: (b :: M₀) ++ d :: v = (u ++ [a]).dropLast ++ a :: (b :: M₀ ++ d :: v) by simp,
    cuts_append, List.dropLast_concat, cuts_of_isFlat hu, List.nil_append, List.cons_append, cuts,
    if_pos hab, hM₁, show b :: (M₀ ++ d :: v) = M₁ ++ c :: d :: v by
      rw [← List.cons_append, hM₁]; simp,
    cuts_append, cuts, if_pos hcd, ← hM₁]
  simp [List.map_append, List.map_map, Function.comp_def, hM₁]

/-- The same path written differently. -/
theorem Paired.congr_list {K T : ℕ} {w w' : List V} (h : Paired F X K T w) (e : w = w') :
    Paired F X K T w' :=
  e ▸ h

/-- More moves may be allowed. -/
theorem Paired.mono_moves {K T T' : ℕ} {w : List V} (h : Paired F X K T w) (hT : T ≤ T') :
    Paired F X K T' w := by
  induction h with
  | flat hw => exact .flat hw
  | node u M v hu hab hcd hb hc hq hk hj _ _ ihM ihv =>
    exact .node u M v hu hab hcd hb hc hq hk (hj.mono hT) ihM ihv

/-- A pair adds two crossings. -/
theorem cuts_insert (hX : IsMarking F X) {u M v : List V} {a b c d : V} {k : ℕ} {L R : List V}
    (hab : X a b) (hcd : X c d) (hM : IsFlat X M) (hb : M.head? = some b)
    (hc : M.getLast? = some c) (hq : SlideWalk F X (a, b) (d, c) k L R) :
    (cuts X (u ++ L ++ v)).length + 2 ≤ (cuts X (u ++ a :: M ++ d :: v)).length := by
  have hL := (hq.isFlat hX).1
  obtain ⟨L₀, rfl⟩ := exists_eq_cons hq.ends.1
  obtain ⟨L₁, hL₁⟩ := exists_eq_concat hq.ends.2.1
  obtain ⟨M₁, rfl⟩ := exists_eq_concat hc
  obtain ⟨M₀, hM₀⟩ := exists_eq_cons hb
  have hadd : ∀ (u : List V) (x : V) (v : List V), (cuts X (u ++ x :: v)).length =
      (cuts X (u ++ [x])).length + (cuts X (x :: v)).length := fun u x v => by
    rw [cuts_append, List.length_append, List.length_map]
  have hone : ∀ (x y : V) (w : List V), X x y →
      (cuts X (x :: y :: w)).length = (cuts X (y :: w)).length + 1 := fun x y w h => by
    rw [cuts, if_pos h]
    simp [Nat.add_comm]
  have e₁ : (cuts X (u ++ (a :: L₀) ++ v)).length =
      (cuts X (u ++ [a])).length + (cuts X (d :: v)).length := by
    rw [show u ++ (a :: L₀) ++ v = u ++ a :: (L₀ ++ v) by simp, hadd u a (L₀ ++ v),
      show a :: (L₀ ++ v) = L₁ ++ d :: v by rw [← List.cons_append, hL₁]; simp, hadd L₁ d v,
      ← hL₁, cuts_of_isFlat hL]
    simp
  have e₂ : M₁ ++ c :: d :: v = b :: (M₀ ++ d :: v) := by
    rw [← List.cons_append, ← hM₀]; simp
  rw [e₁, show u ++ a :: (M₁ ++ [c]) ++ d :: v = u ++ a :: b :: (M₀ ++ d :: v) by
    rw [← e₂]; simp, hadd u a (b :: (M₀ ++ d :: v)), hone a b _ hab, ← e₂,
    hadd M₁ c (d :: v), hone c d _ hcd]
  omega

variable (hX : IsMarking F X) (hedge : ∀ a b, X a b → F a a b)
include hX hedge

/-- The left side of a walk is its right side run between the two left ends. -/
theorem SlideWalk.moves_left {p q : V × V} {k : ℕ} {L R : List V}
    (h : SlideWalk F X p q k L R) : MovesWithin F (2 * k + 2) L (p.1 :: R ++ [q.1]) := by
  induction h with
  | single a b hab =>
    exact ((MovesWithin.of_move (.face [] [] a b a (hX.rot (hedge a b hab)))).trans
      (MovesWithin.of_move (.repeated [] [] a))).symm.mono (by omega)
  | @cons a b p q k L R hs h' ih =>
    obtain ⟨r, rfl⟩ := exists_eq_cons h'.ends.2.2.1
    obtain ⟨a', b'⟩ := p
    have h₁ : MovesWithin F 2 [a, a', b'] [a, b, b'] := by
      rcases hs.2.2 with ⟨rfl, hF⟩ | ⟨rfl, hF⟩
      · exact (MovesWithin.of_move (show PathMove F [a, a, b'] [a, b'] from
          .repeated [] [b'] a)).trans (MovesWithin.of_move (.face [] [] a b b' hF)).symm
      · exact (MovesWithin.of_move (show PathMove F [a, a', b] [a, b] from
          .face [] [] a a' b hF)).trans (MovesWithin.of_move (show PathMove F [a, b, b] [a, b] from
            .repeated [a] [] b)).symm
    have h₂ := ih.congr [a] []
    have h₃ := h₁.congr [] (r ++ [q.1])
    simp only [List.cons_append, List.nil_append, List.append_nil] at h₂ h₃ ⊢
    exact (h₂.trans h₃).mono (by omega)

/-- A flat stretch is replaced by a pair. -/
theorem Paired.insert {K T k j : ℕ} {u v M : List V} {a b c d : V} {L R : List V} (hab : X a b)
    (hcd : X c d) (hM : IsFlat X M) (hb : M.head? = some b) (hc : M.getLast? = some c)
    (hq : SlideWalk F X (a, b) (d, c) k L R) (hk : k ≤ K) (hj : MovesWithin F j M R)
    (h : Paired F X K T (u ++ L ++ v)) :
    Paired F X K (T + (j + 2 * k + 2)) (u ++ a :: M ++ d :: v) := by
  generalize hw : u ++ L ++ v = w at h
  have hL := (hq.isFlat hX).1
  induction h generalizing u v with
  | @flat w hfl =>
    subst hw
    obtain ⟨L₀, rfl⟩ := exists_eq_cons hq.ends.1
    obtain ⟨L₁, hL₁⟩ := exists_eq_concat hq.ends.2.1
    refine .node u M v ?_ hab hcd hb hc hq hk (hj.mono (by omega)) (.flat hM) (.flat ?_)
    · rw [show u ++ (a :: L₀) ++ v = (u ++ [a]) ++ (L₀ ++ v) by simp] at hfl
      exact (List.isChain_append.1 hfl).1
    · rw [hL₁, show u ++ (L₁ ++ [d]) ++ v = (u ++ L₁) ++ (d :: v) by simp] at hfl
      exact (List.isChain_append.1 hfl).2.1
  | @node U N W a₀ b₀ c₀ d₀ k₀ L₀ R₀ hU hab₀ hcd₀ hb₀ hc₀ hq₀ hk₀ hj₀ hN hW ihN ihW =>
    obtain ⟨N₀, rfl⟩ := exists_eq_cons hb₀
    obtain ⟨N₁, hN₁⟩ := exists_eq_concat hc₀
    have hLhead := hq.ends.1
    have hLlast := hq.ends.2.1
    have hnew : MovesWithin F (j + 2 * k + 2) (a :: M ++ [d]) L :=
      ((hj.congr [a] [d]).trans (hq.moves_left hX hedge).symm).mono (by omega)
    rcases split_of_isFlat hab₀ hL (show u ++ L ++ v = U ++ a₀ :: b₀ :: (N₀ ++ d₀ :: W) by
      simpa using hw) with ⟨t, ht, ht'⟩ | ⟨t, ht, ht'⟩
    · -- before the first pair
      obtain ⟨L₁, hL₁⟩ := exists_eq_concat hLlast
      obtain ⟨L₂, hL₂⟩ := exists_eq_cons hLhead
      obtain ⟨t', ht''⟩ : ∃ t', d :: t = t' ++ [a₀] := exists_eq_concat (by
        have e := congrArg List.getLast? ht'
        rw [List.getLast?_concat, hL₁] at e
        simp only [List.getLast?_append, List.getLast?_cons] at e ⊢
        rcases t with _ | ⟨y, t⟩ <;> simp_all)
      have hflat : IsFlat X ((u ++ [a]) ++ L₂ ++ t) := by
        rw [show u ++ [a] ++ L₂ ++ t = u ++ L ++ t by rw [hL₂]; simp, ← ht']
        exact hU
      refine (Paired.node u M (t ++ b₀ :: (N₀ ++ d₀ :: W)) (List.isChain_append.1
        (List.isChain_append.1 hflat).1).1 hab hcd hb hc hq hk (hj.mono (by omega)) (.flat hM)
        ?_).congr_list (by rw [ht])
      rw [show d :: (t ++ b₀ :: (N₀ ++ d₀ :: W)) = t' ++ a₀ :: (b₀ :: N₀) ++ d₀ :: W by
        rw [← List.cons_append, ht'']; simp]
      refine .node t' (b₀ :: N₀) W ?_ hab₀ hcd₀ hb₀ hc₀ hq₀ hk₀ (hj₀.mono (by omega))
        (hN.mono_moves (by omega)) (hW.mono_moves (by omega))
      rw [← ht'']
      rw [show u ++ [a] ++ L₂ ++ t = (u ++ L₁) ++ d :: t by
        rw [show u ++ [a] ++ L₂ = u ++ L by rw [hL₂]; simp, hL₁]; simp] at hflat
      exact (List.isChain_append.1 hflat).2.1
    · rcases split_of_isFlat hcd₀ hL (show t ++ L ++ v = N₁ ++ c₀ :: d₀ :: W by
        rw [← ht', ← List.cons_append, hN₁]; simp) with ⟨s, hs, hs'⟩ | ⟨s, hs, hs'⟩
      · -- inside the first pair
        have hN' := ihN (u := t) (v := s) (by rw [hN₁]; exact hs'.symm)
        have hmoves : MovesWithin F (T + (j + 2 * k + 2)) (t ++ a :: M ++ d :: s) R₀ := by
          have := ((hnew.congr t s).trans (show MovesWithin F T (t ++ L ++ s) R₀ by
            rw [show t ++ L ++ s = b₀ :: N₀ by rw [← hs', hN₁]]
            exact hj₀)).mono (Nat.add_comm _ T).le
          simpa using this
        refine (Paired.node U (t ++ a :: M ++ d :: s) W hU hab₀ hcd₀ ?_ ?_ hq₀ hk₀
          (by simpa using hmoves) hN' (hW.mono_moves (by omega))).congr_list
            (by rw [ht, hs]; simp)
        · have e := congrArg List.head? hs'
          rw [← hN₁, hb₀] at e
          obtain ⟨L₂, hL₂⟩ := exists_eq_cons hLhead
          rw [hL₂] at e
          cases t <;> simp_all
        · have e := congrArg List.getLast? hs'
          rw [← hN₁, hc₀] at e
          obtain ⟨L₁, hL₁⟩ := exists_eq_concat hLlast
          rw [hL₁] at e
          rcases s with _ | ⟨y, s⟩ <;> simp_all [List.getLast?_append, List.getLast?_cons]
      · -- after the first pair
        have hW' := ihW (u := s) (v := v) hs'.symm
        obtain ⟨W', hW''⟩ : ∃ W', s ++ a :: M ++ d :: v = d₀ :: W' := exists_eq_cons (by
          have e := congrArg List.head? hs'
          obtain ⟨L₂, hL₂⟩ := exists_eq_cons hLhead
          rw [hL₂] at e
          cases s <;> simp_all)
        refine (Paired.node U (b₀ :: N₀) W' hU hab₀ hcd₀ hb₀ hc₀ hq₀ hk₀ (hj₀.mono (by omega))
          (hN.mono_moves (by omega)) (hW'' ▸ hW')).congr_list ?_
        rw [← hW'', ht, hs, hN₁]
        simp

/-- **Split paths are paired.** -/
theorem Reducible.paired {p₀ w : List V} {n B : ℕ} (h : Reducible F X p₀ n B w) :
    Paired F X n (B + 2 * n + 2 * (cuts X w).length) w := by
  suffices ∀ K, n ≤ K → Paired F X K (B + 2 * n + 2 * (cuts X w).length) w from this n le_rfl
  induction h with
  | flat hw _ => exact fun _ _ => .flat hw
  | @pair m k C i u M v a b c d L R hab hcd hM hb hc hq hi _ ih =>
    intro K hK
    have := Paired.insert hX hedge hab hcd hM hb hc hq (by omega)
      (hi.imp fun _ _ _ e => e.1) (ih K (by omega))
    refine this.mono_moves ?_
    have e : (cuts X (u ++ L ++ v)).length + 2 ≤ (cuts X (u ++ a :: M ++ d :: v)).length :=
      cuts_insert hX hab hcd hM hb hc hq
    omega

/-- **The chords.**  The crossings are paired by chords that do not cross; the two crossings of a
chord are joined by a walk whose left side is within boundedly many moves of the path. -/
theorem Paired.exists_chords {K T : ℕ} {w : List V} (h : Paired F X K T w) :
    ∃ σ : ℕ → ℕ, ∀ i < (cuts X w).length, σ i < (cuts X w).length ∧ σ (σ i) = i ∧ σ i ≠ i ∧
      (∀ j, i < j → j < σ i → i < σ j ∧ σ j < σ i) ∧
      (i < σ i → ∀ x y, (cuts X w)[i]? = some x → (cuts X w)[σ i]? = some y →
        ∃ u z a c k L R, x.1 = u ++ [a] ∧ y.1 = z ++ [c] ∧ k ≤ K ∧
          SlideWalk F X (a, x.2) (y.2, c) k L R ∧
          MovesWithin F (T + 2 * K + 2) (u ++ L) (y.1 ++ [y.2])) := by
  induction h with
  | @flat w hw => exact ⟨id, fun i hi => by simp [cuts_of_isFlat hw] at hi⟩
  | @node u M v a b c d k L R hu hab hcd hb hc hq hk hj _ _ ihM ihv =>
    obtain ⟨σ, hσ⟩ := ihM
    obtain ⟨τ, hτ⟩ := ihv
    rw [cuts_node hu hab hcd hb hc]
    simp only [List.length_append, List.length_cons, List.length_map]
    set m := (cuts X M).length
    set r := (cuts X (d :: v)).length
    let ρ : ℕ → ℕ := fun i =>
      if i = 0 then m + 1 else if i = m + 1 then 0
      else if i < m + 1 then σ (i - 1) + 1 else τ (i - (m + 2)) + (m + 2)
    have h0 : ρ 0 = m + 1 := if_pos rfl
    have hm : ρ (m + 1) = 0 := by simp [ρ]
    have hin : ∀ i, i < m → ρ (i + 1) = σ i + 1 := fun i hi => by
      simp [ρ, hi.ne, hi]
    have hout : ∀ i, ρ (i + (m + 2)) = τ i + (m + 2) := fun i => by
      simp [ρ, show i + (m + 2) ≠ m + 1 by omega, show ¬ i + (m + 2) < m + 1 by omega]
    refine ⟨ρ, fun i hi => ?_⟩
    obtain rfl | rfl | ⟨i, rfl, hi'⟩ | ⟨i, rfl, hi'⟩ :
        i = 0 ∨ i = m + 1 ∨ (∃ i', i = i' + 1 ∧ i' < m) ∨ ∃ i', i = i' + (m + 2) ∧ i' < r := by
      rcases Nat.lt_trichotomy i (m + 1) with h | h | h
      · rcases Nat.eq_zero_or_pos i with h' | h'
        · exact .inl h'
        · exact .inr (.inr (.inl ⟨i - 1, by omega, by omega⟩))
      · exact .inr (.inl h)
      · exact .inr (.inr (.inr ⟨i - (m + 2), by omega, by omega⟩))
    · -- the chord of the first crossing
      refine ⟨by omega, by rw [h0, hm], by omega, fun j hj hj' => ?_, fun _ x y hx hy => ?_⟩
      · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        have := (hσ j (by omega)).1
        rw [hin j (by omega), h0]
        omega
      · rw [h0] at hy
        rw [List.getElem?_append_left (by simp)] at hx
        rw [List.getElem?_append_right (by simp [m])] at hy
        simp [m] at hx hy
        subst hx hy
        obtain ⟨M₁, hM₁⟩ := exists_eq_concat hc
        refine ⟨u, u ++ a :: M₁, a, c, k, L, R, rfl, by rw [hM₁]; simp, hk, hq, ?_⟩
        have := (((hj.congr [a] [d]).trans (hq.moves_left hX hedge).symm).congr u []).symm
        simp only [List.append_nil] at this
        exact (by simpa using this : MovesWithin F _ (u ++ L) (u ++ a :: M ++ [d])).mono (by omega)
    · exact ⟨by omega, by rw [hm, h0], by omega, fun j hj hj' => by omega,
        fun h => by omega⟩
    · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hσ i hi'
      rw [hin i hi']
      refine ⟨by omega, by rw [hin _ h₁, h₂], by omega, fun j hj hj' => ?_, fun hlt x y hx hy => ?_⟩
      · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        obtain ⟨e₁, e₂⟩ := h₄ j (by omega) (by omega)
        rw [hin j (by omega)]
        omega
      · rw [List.getElem?_append_left (by simp; omega), List.getElem?_cons_succ,
          List.getElem?_map, Option.map_eq_some_iff] at hx hy
        obtain ⟨x, hx, rfl⟩ := hx
        obtain ⟨y, hy, rfl⟩ := hy
        obtain ⟨u₁, z, a₁, c₁, k₁, L₁, R₁, e₁, e₂, hk₁, hq₁, hj₁⟩ := h₅ (by omega) x y hx hy
        refine ⟨u ++ a :: u₁, u ++ a :: z, a₁, c₁, k₁, L₁, R₁, by simp [e₁], by simp [e₂], hk₁,
          hq₁, ?_⟩
        simpa using hj₁.congr (u ++ [a]) []
    · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hτ i hi'
      rw [hout i]
      refine ⟨by omega, by rw [hout, h₂], by omega, fun j hj hj' => ?_, fun hlt x y hx hy => ?_⟩
      · obtain ⟨j, rfl⟩ : ∃ j', j = j' + (m + 2) := ⟨j - (m + 2), by omega⟩
        obtain ⟨e₁, e₂⟩ := h₄ j (by omega) (by omega)
        rw [hout j]
        omega
      · rw [List.getElem?_append_right (by simp; omega)] at hx hy
        simp only [List.length_cons, List.length_map] at hx hy
        rw [show i + (m + 2) - (m + 1) = i + 1 by omega, List.getElem?_cons_succ,
          List.getElem?_map, Option.map_eq_some_iff] at hx
        rw [show τ i + (m + 2) - (m + 1) = τ i + 1 by omega, List.getElem?_cons_succ,
          List.getElem?_map, Option.map_eq_some_iff] at hy
        obtain ⟨x, hx, rfl⟩ := hx
        obtain ⟨y, hy, rfl⟩ := hy
        obtain ⟨u₁, z, a₁, c₁, k₁, L₁, R₁, e₁, e₂, hk₁, hq₁, hj₁⟩ := h₅ (by omega) x y hx hy
        refine ⟨u ++ a :: M ++ u₁, u ++ a :: M ++ z, a₁, c₁, k₁, L₁, R₁, by simp [e₁],
          by simp [e₂], hk₁, hq₁, ?_⟩
        simpa using hj₁.congr (u ++ a :: M) []

end LowDimensionalTopology.Tower
