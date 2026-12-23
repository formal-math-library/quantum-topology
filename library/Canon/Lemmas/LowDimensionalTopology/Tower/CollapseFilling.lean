/-
Null walks in a collapsing set of triangles have exponential fillings.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.MoveClasses
import Mathlib.Data.Finset.Insert
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.Group

/-!
# Fillings in a collapsing surface

When a finite set of triangles collapses, every edge is replaced by a walk in the edges that stay,
of length exponential in the number of triangles, and the values of these walks in a free group
are multiplicative on the triangles.  So a walk of `n` vertices that moves to one vertex does so
within boundedly many moves, with a bound that is linear in `n`.

## Main definitions

* `LowDimensionalTopology.Tower.triangleFill`: three vertices of one triangle.
* `LowDimensionalTopology.Tower.IsCollapse`: the order and the free edges of a collapse.

## Main results

* `LowDimensionalTopology.Tower.IsCollapse.movesWithin`: bounded fillings.
* `LowDimensionalTopology.Tower.IsCollapse.movesWithin_of_walkProd`: walks with trivial value contract.
-/

namespace LowDimensionalTopology.Tower

variable {α : Type*} [LinearOrder α]

/-- Three vertices of one triangle, in any order and not always different. -/
def triangleFill (K : Finset (Finset α)) (a b c : α) : Prop :=
  ∃ s ∈ K, a ∈ s ∧ b ∈ s ∧ c ∈ s

/-- A collapse: every triangle loses its free edge after all the others on that edge. -/
structure IsCollapse (K : Finset (Finset α)) (rank : Finset α → ℕ)
    (free : Finset α → Finset α) : Prop where
  card : ∀ s ∈ K, s.card = 3
  lt : ∀ s ∈ K, rank s < K.card
  free_spec : ∀ s ∈ K, free s ⊆ s ∧ (free s).card = 2 ∧
    ∀ u ∈ K, u ≠ s → free s ⊆ u → rank u < rank s

omit [LinearOrder α] in
/-- The triangles are a face relation. -/
theorem isFaceRel_triangleFill (K : Finset (Finset α)) : IsFaceRel (triangleFill K) :=
  ⟨fun ⟨s, hs, ha, hb, hc⟩ => ⟨s, hs, hb, ha, hc⟩, fun ⟨s, hs, ha, hb, hc⟩ => ⟨s, hs, ha, hc, hb⟩,
    fun ⟨s, hs, ha, hb, _⟩ => ⟨s, hs, ha, ha, hb⟩⟩

/-- The letter of an edge, inverse backwards. -/
def edgeLetter (a b : α) : (α × α) × Bool :=
  if a < b then ((a, b), true) else ((b, a), false)

/-- The value of an edge in the free group on edges. -/
def edgeValue (a b : α) : FreeGroup (α × α) :=
  if a = b then 1 else FreeGroup.mk [edgeLetter a b]

/-- Reading an edge backwards inverts it. -/
theorem edgeValue_symm (a b : α) : edgeValue b a = (edgeValue a b)⁻¹ := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp [edgeValue, edgeLetter, h.ne, h.ne', h, h.not_gt, FreeGroup.invRev]
  · simp [edgeValue]
  · simp [edgeValue, edgeLetter, h.ne, h.ne', h, h.not_gt, FreeGroup.invRev]

/-- The letters of a walk with no vertex repeated make its value. -/
theorem walkProd_edgeValue : ∀ {w : List α}, w.IsChain (· ≠ ·) →
    walkProd edgeValue w = FreeGroup.mk ((w.zip w.tail).map fun p => edgeLetter p.1 p.2)
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: w, h => by
    obtain ⟨hab, hw⟩ := List.isChain_cons_cons.1 h
    rw [walkProd_cons_cons, walkProd_edgeValue hw, edgeValue, if_neg hab, FreeGroup.mul_mk]
    rfl

/-- Walks with trivial value move to one vertex by cancelling. -/
theorem movesWithin_of_walkProd_eq_one {F : α → α → α → Prop} (hF : IsFaceRel F) :
    ∀ (n : ℕ) (w : List α) (a : α), w.length ≤ n → w.head? = some a → w.getLast? = some a →
      w.IsChain (fun x y => F x x y) → walkProd edgeValue w = 1 →
      MovesWithin F (2 * n) w [a]
  | 0, w, a, hn, ha, _, _, _ => by simp_all
  | n + 1, w, a, hn, ha, hb, hc, hv => by
    rcases Nat.lt_or_ge w.length 2 with hlen | hlen
    · obtain ⟨t, rfl⟩ := exists_eq_cons ha
      obtain rfl : t = [] := List.length_eq_zero_iff.1 (by
        simp only [List.length_cons] at hlen; omega)
      exact .refl _ _
    have hshort : ∀ {u v : List α} {w' : List α}, PathMove F w w' →
        w'.head? = some a → w'.getLast? = some a → w'.IsChain (fun x y => F x x y) →
        walkProd edgeValue w' = 1 → w'.length + 1 ≤ w.length →
        MovesWithin F (2 * n + 1) w [a] := fun {u v w'} hm h₁ h₂ h₃ h₄ h₅ =>
      ((MovesWithin.of_move hm).trans
        (movesWithin_of_walkProd_eq_one hF n w' a (by omega) h₁ h₂ h₃ h₄)).mono (by omega)
    by_cases hrep : w.IsChain (· ≠ ·)
    · have hred : ¬ FreeGroup.IsReduced ((w.zip w.tail).map fun p => edgeLetter p.1 p.2) := by
        intro hr
        have e := congrArg FreeGroup.toWord ((walkProd_edgeValue hrep).symm.trans hv)
        rw [FreeGroup.toWord_mk, hr.reduce_eq, FreeGroup.toWord_one, List.map_eq_nil_iff] at e
        match w, hlen, e with
        | x :: y :: r, _, e => simp at e
      -- two neighbouring letters cancel
      obtain ⟨u, x, y, z, v, hw, hl⟩ : ∃ u x y z v, w = u ++ x :: y :: z :: v ∧
          (edgeLetter x y).1 = (edgeLetter y z).1 ∧ (edgeLetter x y).2 ≠ (edgeLetter y z).2 := by
        clear hv ha hb hn hshort hc hlen hrep
        induction w with
        | nil => exact absurd List.isChain_nil hred
        | cons x w ih =>
          match w, ih, hred with
          | [], _, hred => exact absurd List.isChain_nil hred
          | [y], _, hred => exact absurd (List.isChain_singleton _) hred
          | y :: z :: v, ih, hred =>
            by_cases hh : (edgeLetter x y).1 = (edgeLetter y z).1 →
                (edgeLetter x y).2 = (edgeLetter y z).2
            · obtain ⟨u, x', y', z', v', e, h⟩ := ih fun hr =>
                hred (List.isChain_cons_cons.2 ⟨hh, hr⟩)
              exact ⟨x :: u, x', y', z', v', by simp [e], h⟩
            · rw [Classical.not_imp] at hh
              exact ⟨[], x, y, z, v, rfl, hh⟩
      subst hw
      obtain rfl : z = x := by
        obtain ⟨h₁, h₂⟩ := hl
        unfold edgeLetter at h₁ h₂
        split_ifs at h₁ h₂ <;> simp_all
      rw [List.isChain_split] at hc
      simp only [List.isChain_cons_cons] at hc
      obtain ⟨hc₁, hzy, -, hc₃⟩ := hc
      have hzz : F z z z := hF.dup hzy
      obtain ⟨-, hyz⟩ := (IsWalkMap.track_step hF hzy)
      have h₁ : PathMove F (u ++ z :: y :: z :: v) (u ++ z :: z :: v) :=
        .face u v z y z (hF.rot hzy)
      have h₂ : PathMove F (u ++ z :: z :: v) (u ++ z :: v) := .repeated u v z
      have hv' : walkProd edgeValue (u ++ z :: v) = 1 := by
        rw [← hv]
        clear hv ha hb hn hshort hrep h₁ h₂ hc₁ hc₃ hlen hred hl hyz
        induction u with
        | nil => simp [walkProd_cons_cons, edgeValue_symm z y, mul_inv_cancel_left]
        | cons p u ih =>
          cases u with
          | nil => simp [walkProd_cons_cons, edgeValue_symm z y, mul_inv_cancel_left]
          | cons q u =>
            simp only [List.cons_append, walkProd_cons_cons] at ih ⊢
            rw [ih]
      refine (((MovesWithin.of_move h₁).trans (MovesWithin.of_move h₂)).trans
        (movesWithin_of_walkProd_eq_one hF n (u ++ z :: v) a ?_ ?_ ?_ ?_ hv')).mono (by omega)
      · simp only [List.length_append, List.length_cons] at hn ⊢
        omega
      · rw [List.head?_append] at ha ⊢
        simpa using ha
      · rw [List.getLast?_append, List.getLast?_cons] at hb ⊢
        simpa [List.getLast?_cons] using hb
      · exact List.isChain_split.2 ⟨hc₁, hc₃⟩
    · obtain ⟨u, x, v, hw⟩ : ∃ u x v, w = u ++ x :: x :: v := by
        clear hv ha hb hn hshort hc hlen
        induction w with
        | nil => exact absurd List.isChain_nil hrep
        | cons x w ih =>
          match w, ih, hrep with
          | [], _, hrep => exact absurd (List.isChain_singleton _) hrep
          | y :: v, ih, hrep =>
            by_cases hxy : x = y
            · exact ⟨[], x, v, by rw [← hxy]; rfl⟩
            · obtain ⟨u, x', v', e⟩ := ih fun hr => hrep (List.isChain_cons_cons.2 ⟨hxy, hr⟩)
              exact ⟨x :: u, x', v', by simp [e]⟩
      subst hw
      rw [List.isChain_split] at hc
      obtain ⟨hc₁, hc₂⟩ := hc
      refine (hshort (u := u) (v := v) (.repeated u v x) ?_ ?_
        (List.isChain_split.2 ⟨hc₁, (List.isChain_cons_cons.1 hc₂).2⟩) ?_
          (by simp only [List.length_append, List.length_cons]; omega)).mono (by omega)
      · rw [List.head?_append] at ha ⊢
        simpa using ha
      · rw [List.getLast?_append, List.getLast?_cons] at hb ⊢
        simpa [List.getLast?_cons] using hb
      · rw [← hv]
        clear hv ha hb hn hshort hc₁ hc₂ hrep hlen
        induction u with
        | nil => simp [walkProd_cons_cons, edgeValue]
        | cons p u ih =>
          cases u with
          | nil => simp [walkProd_cons_cons, edgeValue]
          | cons q u =>
            simp only [List.cons_append, walkProd_cons_cons] at ih ⊢
            rw [ih]

variable {K : Finset (Finset α)} {rank : Finset α → ℕ} {free : Finset α → Finset α}

/-- `c` is the third corner of the triangle whose free edge is `a b`. -/
def IsFreeEdge (K : Finset (Finset α)) (free : Finset α → Finset α) (a b c : α) : Prop :=
  ({a, b, c} : Finset α) ∈ K ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ free {a, b, c} = {a, b}

open Classical in
/-- An edge pushed off free edges at most `n` times in a row. -/
noncomputable def collapseWalk (K : Finset (Finset α)) (free : Finset α → Finset α) :
    ℕ → α → α → List α
  | 0, a, b => [a, b]
  | n + 1, a, b =>
    if h : ∃ c, IsFreeEdge K free a b c then
      collapseWalk K free n a h.choose ++ (collapseWalk K free n h.choose b).tail
    else [a, b]

omit [LinearOrder α] in
/-- The product over two walks in a row. -/
theorem walkProd_join {G : Type*} [Monoid G] (σ : α → α → G) :
    ∀ {u : List α} {x : α} (v : List α), u.getLast? = some x →
      walkProd σ (u ++ v) = walkProd σ u * walkProd σ (x :: v)
  | [], _, _, h => by simp at h
  | [y], x, v, h => by
    obtain rfl : y = x := by simpa using h
    rw [walkProd_singleton, one_mul, List.singleton_append]
  | y :: z :: u, x, v, h => by
    rw [List.cons_append, List.cons_append, walkProd_cons_cons, walkProd_cons_cons, mul_assoc,
      ← List.cons_append, walkProd_join σ v (by simpa [List.getLast?_cons_cons] using h)]

namespace IsCollapse

variable (hK : IsCollapse K rank free)
include hK

/-- An edge is free for one triangle. -/
theorem eq_of_isFreeEdge {a b c c' : α} (h : IsFreeEdge K free a b c)
    (h' : IsFreeEdge K free a b c') : c' = c := by
  obtain ⟨hs, -, hac, hbc, hf⟩ := h
  obtain ⟨hs', -, hac', hbc', hf'⟩ := h'
  have e : ({a, b, c'} : Finset α) = {a, b, c} := by
    by_contra hne
    have h₁ := (hK.free_spec _ hs).2.2 _ hs' hne (hf ▸ hf' ▸ (hK.free_spec _ hs').1)
    have h₂ := (hK.free_spec _ hs').2.2 _ hs (Ne.symm hne) (hf' ▸ hf ▸ (hK.free_spec _ hs).1)
    exact lt_asymm h₁ h₂
  have : c' ∈ ({a, b, c} : Finset α) := e ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with h | h | h
  exacts [absurd h.symm hac', absurd h.symm hbc', h]

omit hK in
/-- A free edge is free backwards. -/
theorem _root_.LowDimensionalTopology.Tower.IsFreeEdge.symm {a b c : α} (h : IsFreeEdge K free a b c) :
    IsFreeEdge K free b a c := by
  obtain ⟨hs, hab, hac, hbc, hf⟩ := h
  have e : ({b, a, c} : Finset α) = {a, b, c} := Finset.insert_comm _ _ _
  exact ⟨e ▸ hs, hab.symm, hbc, hac, by rw [e, hf, Finset.pair_comm]⟩

/-- The other two edges of a collapsed triangle are free only later. -/
theorem rank_lt {a b c x y z : α} (h : IsFreeEdge K free a b c) (h' : IsFreeEdge K free x y z)
    (hx : x ∈ ({a, b, c} : Finset α)) (hy : y ∈ ({a, b, c} : Finset α)) (hz : x = c ∨ y = c) :
    rank {a, b, c} < rank {x, y, z} := by
  obtain ⟨hs, -, hac, hbc, hf⟩ := h
  obtain ⟨hs', -, -, -, hf'⟩ := h'
  refine (hK.free_spec _ hs').2.2 _ hs (fun e => ?_) ?_
  · have hc : c ∈ free ({a, b, c} : Finset α) := by
      rw [e, hf']
      rcases hz with rfl | rfl <;> simp
    rw [hf] at hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with h | h
    exacts [hac h.symm, hbc h.symm]
  · rw [hf']
    exact Finset.insert_subset hx (Finset.singleton_subset_iff.2 hy)

omit hK in
/-- The pushed edge: its ends, its length, its steps and its moves. -/
theorem collapseWalk_spec : ∀ (n : ℕ) (a b : α), triangleFill K a a b →
    (collapseWalk K free n a b).head? = some a ∧ (collapseWalk K free n a b).getLast? = some b ∧
      (collapseWalk K free n a b).length ≤ 2 ^ n + 1 ∧
      (collapseWalk K free n a b).IsChain (fun x y => triangleFill K x x y) ∧
      MovesWithin (triangleFill K) (2 ^ n - 1) [a, b] (collapseWalk K free n a b)
  | 0, a, b, h => ⟨rfl, rfl, le_rfl, List.isChain_pair.2 h, .refl _ _⟩
  | n + 1, a, b, h => by
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
    have := Nat.one_le_two_pow (n := n)
    by_cases hc : ∃ c, IsFreeEdge K free a b c
    · have hF := isFaceRel_triangleFill K
      rw [collapseWalk, dif_pos hc]
      obtain ⟨hs, -, -, -, -⟩ := hc.choose_spec
      set c := hc.choose
      have hacb : triangleFill K a c b := ⟨_, hs, by simp, by simp, by simp⟩
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := collapseWalk_spec n a c (hF.dup hacb)
      obtain ⟨k₁, k₂, k₃, k₄, k₅⟩ := collapseWalk_spec n c b (hF.dup (hF.rot (hF.swap hacb)))
      obtain ⟨t, ht⟩ := exists_eq_cons k₁
      obtain ⟨u, hu⟩ := exists_eq_concat h₂
      rw [ht] at k₂ k₃ k₄ k₅
      rw [hu] at h₁ h₃ h₄ h₅ ⊢
      rw [ht, List.tail_cons]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [List.head?_append, h₁, Option.some_or]
      · cases t with
        | nil => simpa using k₂
        | cons y t =>
          rw [List.getLast?_cons_cons] at k₂
          rw [List.getLast?_append, k₂]
          rfl
      · simp only [List.length_append, List.length_cons, List.length_nil] at h₃ k₃ ⊢
        omega
      · rw [List.append_assoc, List.singleton_append]
        exact List.isChain_split.2 ⟨h₄, k₄⟩
      · have e₁ : MovesWithin (triangleFill K) 1 [a, b] [a, c, b] :=
          (MovesWithin.of_move (PathMove.face [] [] a c b hacb)).symm
        have e₂ := h₅.append_right [b]
        have e₃ := k₅.append_left u
        simp only [List.cons_append, List.nil_append, List.append_assoc] at e₂ e₃ ⊢
        exact ((e₁.trans e₂).trans e₃).mono (by omega)
    · rw [collapseWalk, dif_neg hc]
      exact ⟨rfl, rfl, by simp only [List.length_cons, List.length_nil]; omega,
        List.isChain_pair.2 h,
        .refl _ _⟩

/-- The value of a pushed edge backwards is inverse. -/
theorem walkProd_collapseWalk_symm : ∀ (n : ℕ) (a b : α), triangleFill K a a b →
    walkProd edgeValue (collapseWalk K free n b a) =
      (walkProd edgeValue (collapseWalk K free n a b))⁻¹
  | 0, a, b, _ => by simp [collapseWalk, walkProd_cons_cons, walkProd_singleton, edgeValue_symm a b]
  | n + 1, a, b, h => by
    by_cases hc : ∃ c, IsFreeEdge K free a b c
    · have hc' : ∃ c, IsFreeEdge K free b a c := ⟨_, hc.choose_spec.symm⟩
      rw [collapseWalk, dif_pos hc', collapseWalk, dif_pos hc,
        hK.eq_of_isFreeEdge hc.choose_spec.symm hc'.choose_spec]
      obtain ⟨hs, -, -, -, -⟩ := hc.choose_spec
      set c := hc.choose
      have hF := isFaceRel_triangleFill K
      have hacb : triangleFill K a c b := ⟨_, hs, by simp, by simp, by simp⟩
      have hac := hF.dup hacb
      have hcb := hF.dup (hF.rot (hF.swap hacb))
      have hbc := hF.dup (hF.swap (hF.rot hcb))
      have hca := hF.dup (hF.swap (hF.rot hac))
      have hjoin : ∀ {p q r : α}, triangleFill K p p q → triangleFill K q q r →
          walkProd edgeValue (collapseWalk K free n p q ++ (collapseWalk K free n q r).tail) =
            walkProd edgeValue (collapseWalk K free n p q) *
              walkProd edgeValue (collapseWalk K free n q r) := fun {p q r} h₁ h₂ => by
        obtain ⟨t, ht⟩ := exists_eq_cons (collapseWalk_spec n q r h₂).1
        rw [walkProd_join _ _ (collapseWalk_spec n p q h₁).2.1, ht]
        rfl
      rw [hjoin hbc hca, hjoin hac hcb, walkProd_collapseWalk_symm n c b hcb,
        walkProd_collapseWalk_symm n a c hac, mul_inv_rev]
    · have hc' : ¬ ∃ c, IsFreeEdge K free b a c := fun ⟨c, h'⟩ => hc ⟨c, h'.symm⟩
      rw [collapseWalk, dif_neg hc', collapseWalk, dif_neg hc]
      simp [walkProd_cons_cons, walkProd_singleton, edgeValue_symm a b]

/-- More pushes change nothing once the rounds are used up. -/
theorem collapseWalk_succ : ∀ (n : ℕ) (a b : α),
    (∀ c, IsFreeEdge K free a b c → K.card ≤ rank {a, b, c} + n) →
    collapseWalk K free (n + 1) a b = collapseWalk K free n a b
  | 0, a, b, h => by
    have : ¬ ∃ c, IsFreeEdge K free a b c := fun ⟨c, hc⟩ =>
      absurd (hK.lt _ hc.1) (by have := h c hc; omega)
    simp [collapseWalk, this]
  | n + 1, a, b, h => by
    by_cases hc : ∃ c, IsFreeEdge K free a b c
    · have hsub : ∀ {x y : α}, x ∈ ({a, b, hc.choose} : Finset α) →
          y ∈ ({a, b, hc.choose} : Finset α) → x = hc.choose ∨ y = hc.choose →
          ∀ d, IsFreeEdge K free x y d → K.card ≤ rank {x, y, d} + n := fun hx hy hz d hd => by
        have := hK.rank_lt hc.choose_spec hd hx hy hz
        have := h _ hc.choose_spec
        omega
      rw [collapseWalk, dif_pos hc, collapseWalk_succ n a hc.choose (hsub (by simp) (by simp)
        (Or.inr rfl)), collapseWalk_succ n hc.choose b (hsub (by simp) (by simp) (Or.inl rfl))]
      conv_rhs => rw [collapseWalk, dif_pos hc]
    · rw [collapseWalk, dif_neg hc]
      conv_rhs => rw [collapseWalk, dif_neg hc]

/-- The values of the pushed edges are multiplicative on the triangles. -/
theorem walkProd_collapseWalk_mul {a b c : α} (h : triangleFill K a b c) :
    walkProd edgeValue (collapseWalk K free K.card a b) *
        walkProd edgeValue (collapseWalk K free K.card b c) =
      walkProd edgeValue (collapseWalk K free K.card a c) := by
  set σ := fun x y => walkProd edgeValue (collapseWalk K free K.card x y) with hσ
  obtain ⟨s, hs, ha, hb, hc⟩ := h
  have hedge : ∀ {x y}, x ∈ s → y ∈ s → triangleFill K x x y := fun hx hy => ⟨s, hs, hx, hx, hy⟩
  have hinv : ∀ {x y}, x ∈ s → y ∈ s → σ y x = (σ x y)⁻¹ := fun hx hy =>
    hK.walkProd_collapseWalk_symm _ _ _ (hedge hx hy)
  have hone : ∀ {x}, x ∈ s → σ x x = 1 := fun {x} hx => by
    have hno : ¬ ∃ c, IsFreeEdge K free x x c := fun ⟨c, hc⟩ => hc.2.1 rfl
    show walkProd edgeValue (collapseWalk K free K.card x x) = 1
    cases K.card with
    | zero => simp [collapseWalk, walkProd_cons_cons, walkProd_singleton, edgeValue]
    | succ n =>
      rw [collapseWalk, dif_neg hno]
      simp [walkProd_cons_cons, walkProd_singleton, edgeValue]
  show σ a b * σ b c = σ a c
  obtain ⟨hsub, htwo, -⟩ := hK.free_spec s hs
  obtain ⟨p, q, hpq, hfree⟩ := Finset.card_eq_two.1 htwo
  have hp : p ∈ s := hsub (by simp [hfree])
  have hq : q ∈ s := hsub (by simp [hfree])
  obtain ⟨r, hr, hrp, hrq⟩ : ∃ r ∈ s, r ≠ p ∧ r ≠ q := by
    by_contra hno
    simp only [not_exists, not_and, not_not] at hno
    have := Finset.card_le_card (show s ⊆ {p, q} from fun x hx => by
      by_cases e : x = p
      · simp [e]
      · simp [hno x hx e])
    rw [hK.card s hs] at this
    have := this.trans Finset.card_le_two
    omega
  have hs' : s = {p, q, r} := (Finset.eq_of_subset_of_card_le (by
    simp [Finset.insert_subset_iff, hp, hq, hr]) (by
    rw [hK.card s hs, Finset.card_eq_three.2 ⟨p, q, r, hpq, hrp.symm, hrq.symm, rfl⟩])).symm
  subst hs'
  have key : σ p q = σ p r * σ r q := by
    have he : IsFreeEdge K free p q r := ⟨hs, hpq, hrp.symm, hrq.symm, hfree⟩
    have hex : ∃ c, IsFreeEdge K free p q c := ⟨r, he⟩
    show walkProd edgeValue (collapseWalk K free K.card p q) = _
    obtain ⟨n, hn⟩ : ∃ n, K.card = n + 1 := ⟨K.card - 1, by have := hK.lt _ hs; omega⟩
    simp only [σ, hn]
    conv_lhs => rw [collapseWalk, dif_pos hex]
    rw [hK.eq_of_isFreeEdge he hex.choose_spec]
    have hstab : ∀ {x y}, x ∈ ({p, q, r} : Finset α) → y ∈ ({p, q, r} : Finset α) →
        x = r ∨ y = r → collapseWalk K free (n + 1) x y = collapseWalk K free n x y :=
      fun hx hy hz => hK.collapseWalk_succ n _ _ fun d hd => by
        have := hK.rank_lt he hd hx hy hz
        omega
    rw [hstab (by simp) (by simp) (Or.inr rfl), hstab (by simp) (by simp) (Or.inl rfl),
      walkProd_join _ _ (collapseWalk_spec n p r (hedge hp hr)).2.1]
    obtain ⟨t, ht⟩ := exists_eq_cons (collapseWalk_spec n r q (hedge hr hq)).1
    rw [ht]
    rfl
  have e₁ := hinv hp hq
  have e₂ := hinv hp hr
  have e₃ := hinv hr hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;>
    simp only [hone hp, hone hq, hone hr, key, e₁, e₂, e₃, one_mul, mul_one, mul_inv_rev] <;>
      group

omit hK in
/-- A walk pushed off the free edges: its ends, length, steps, value and moves. -/
theorem exists_pushedWalk : ∀ (w : List α) (x y : α), w.head? = some x → w.getLast? = some y →
    w.IsChain (fun x y => triangleFill K x x y) →
    ∃ w', w'.head? = some x ∧ w'.getLast? = some y ∧ w'.length ≤ w.length * 2 ^ K.card + 1 ∧
      w'.IsChain (fun x y => triangleFill K x x y) ∧
      walkProd edgeValue w' =
        walkProd (fun x y => walkProd edgeValue (collapseWalk K free K.card x y)) w ∧
      MovesWithin (triangleFill K) (2 * (w.length * 2 ^ K.card)) w w' := by
  have hF := isFaceRel_triangleFill K
  intro w
  induction w with
  | nil => simp
  | cons z w ih =>
    intro x y hx hy hc
    obtain rfl : z = x := by simpa using hx
    cases w with
    | nil =>
      obtain rfl : z = y := by simpa using hy
      exact ⟨[z], rfl, rfl, by simp, List.isChain_singleton _, rfl, .refl _ _⟩
    | cons z' w =>
      obtain ⟨hzz, hc'⟩ := List.isChain_cons_cons.1 hc
      obtain ⟨w', k₀, k₁, k₂, k₃, k₄, k₅⟩ := ih z' y rfl
        (by simpa [List.getLast?_cons_cons] using hy) hc'
      obtain ⟨m₀, m₁, m₂, m₃, m₄⟩ := collapseWalk_spec K.card z z' hzz
      obtain ⟨t, rfl⟩ := exists_eq_cons k₀
      obtain ⟨p, hp⟩ := exists_eq_concat m₁
      refine ⟨p ++ z' :: t, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hp, List.head?_append] at m₀
        rw [List.head?_append]
        simpa using m₀
      · rw [List.getLast?_append, k₁]
        rfl
      · rw [hp] at m₂
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_mul,
          Nat.one_mul] at m₂ k₂ ⊢
        omega
      · exact List.isChain_split.2 ⟨hp ▸ m₃, k₃⟩
      · rw [show p ++ z' :: t = (p ++ [z']) ++ t by simp, ← hp, walkProd_join _ _ m₁, k₄,
          walkProd_cons_cons]
      · have e₁ := k₅.append_left [z]
        have e₂ := (hp ▸ m₄).append_right t
        simp only [List.cons_append, List.nil_append, List.append_assoc] at e₁ e₂ ⊢
        exact (e₁.trans e₂).mono (by
          have := Nat.one_le_two_pow (n := K.card)
          simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega)

omit hK in
/-- A closed walk with trivial value contracts within boundedly many moves. -/
theorem movesWithin_of_walkProd {w : List α} {a : α} (h₀ : w.head? = some a)
    (h₁ : w.getLast? = some a) (hc : w.IsChain fun x y => triangleFill K x x y)
    (h : walkProd (fun x y => walkProd edgeValue (collapseWalk K free K.card x y)) w = 1) :
    MovesWithin (triangleFill K) (4 * (w.length * 2 ^ K.card) + 2) w [a] := by
  obtain ⟨w', k₀, k₁, k₂, k₃, k₄, k₅⟩ := exists_pushedWalk (free := free) w a a h₀ h₁ hc
  exact (k₅.trans (movesWithin_of_walkProd_eq_one (isFaceRel_triangleFill K) _ w' a k₂ k₀ k₁ k₃
    (k₄.trans h))).mono (by omega)

/-- **Bounded fillings.**  A walk that moves to one vertex does so within `4 * 2 ^ #K` moves for
each of its vertices. -/
theorem movesWithin {w : List α} {a : α} (h₀ : w.head? = some a) (h₁ : w.getLast? = some a)
    (hc : w.IsChain fun x y => triangleFill K x x y) (ha : triangleFill K a a a)
    (h : ∃ n, MovesWithin (triangleFill K) n w [a]) :
    MovesWithin (triangleFill K) (4 * (w.length * 2 ^ K.card) + 2) w [a] := by
  have hF := isFaceRel_triangleFill K
  set σ := fun x y => walkProd edgeValue (collapseWalk K free K.card x y) with hσ
  have hσ₁ : ∀ x, triangleFill K x x x → σ x x = 1 := fun x hx => by
    have := hK.walkProd_collapseWalk_mul hx
    exact mul_eq_left.1 this
  have hprod : walkProd σ w = 1 := by
    obtain ⟨n, hn⟩ := h
    suffices ∀ {m : ℕ} {u v : List α}, MovesWithin (triangleFill K) m u v →
        (∀ x ∈ v, triangleFill K x x x) ∧ v.IsChain (fun x y => triangleFill K x x y) →
        ((∀ x ∈ u, triangleFill K x x x) ∧ u.IsChain (fun x y => triangleFill K x x y)) ∧
          walkProd σ u = walkProd σ v from
      ((this hn ⟨by simp [ha], List.isChain_singleton a⟩).2).trans (walkProd_singleton σ a)
    intro m u v hm hv
    induction hm with
    | refl => exact ⟨hv, rfl⟩
    | head hs _ ih =>
      obtain ⟨hu, he⟩ := ih hv
      rcases hs with hs | hs
      · obtain ⟨hiff, heq⟩ := walkProd_of_move hF (fun _ _ _ => hK.walkProd_collapseWalk_mul) hσ₁ hs
        exact ⟨hiff.2 hu, (heq hu.1).trans he⟩
      · obtain ⟨hiff, heq⟩ := walkProd_of_move hF (fun _ _ _ => hK.walkProd_collapseWalk_mul) hσ₁ hs
        exact ⟨hiff.1 hu, (heq (hiff.1 hu).1).symm.trans he⟩
  exact movesWithin_of_walkProd h₀ h₁ hc hprod

end IsCollapse

end LowDimensionalTopology.Tower
