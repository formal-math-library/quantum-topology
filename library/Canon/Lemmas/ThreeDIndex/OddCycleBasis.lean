/-
A set of edges of a graph on which the sums over the ends determine and realise doubled labels.
-/
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import Mathlib.Tactic.Ring

/-!
# Edges that omit one label for each vertex

In a finite graph, loops and multiple edges allowed, in which every vertex lies on a triangle,
possibly degenerate, there are as many edges as vertices such that for all values `s` on them a
unique integral labelling `w` of the vertices has `w a + w b = 2 (s e)` at each of them, and then
its parity is constant along all edges.  In each component these edges are a maximal tree and one
loop, or a maximal tree with one triangle, as in the choice of the edges omitted in the 3D index.
-/

namespace ThreeDIndex.OddCycleBasis

variable {V E : Type*} (p q : E → V)

/-- Two vertices are the ends of an edge. -/
def Adjacent (a b : V) : Prop :=
  ∃ e, (p e = a ∧ q e = b) ∨ (p e = b ∧ q e = a)

theorem adjacent_symm {a b : V} (h : Adjacent p q a b) : Adjacent p q b a := by
  obtain ⟨e, h | h⟩ := h
  · exact ⟨e, Or.inr h⟩
  · exact ⟨e, Or.inl h⟩

/-- The invariant of the construction: the edges in `X` lie in `S`, are as many as the vertices
in `S`, determine a labelling on `S` and realise every value, with connected vertices of `S` of
equal parity. -/
structure IsBasisOn (S : Finset V) (X : Finset E) : Prop where
  card_eq : X.card = S.card
  ends_mem : ∀ e ∈ X, p e ∈ S ∧ q e ∈ S
  unique : ∀ w : V → ℤ, (∀ e ∈ X, w (p e) + w (q e) = 0) → ∀ c ∈ S, w c = 0
  realise : ∀ s : E → ℤ, ∃ w : V → ℤ, (∀ e ∈ X, w (p e) + w (q e) = 2 * s e) ∧
    ∀ c ∈ S, ∀ d ∈ S, Relation.ReflTransGen (Adjacent p q) c d → Even (w c + w d)

variable {p q}

/-- Vertices outside a set closed under adjacency are not connected to it. -/
theorem not_connected {S : Finset V} (hS : ∀ a ∈ S, ∀ b, Adjacent p q a b → b ∈ S) {a b : V}
    (ha : a ∈ S) (h : Relation.ReflTransGen (Adjacent p q) a b) : b ∈ S := by
  induction h with
  | refl => exact ha
  | tail _ h ih => exact hS _ ih _ h

/-- Connection is symmetric. -/
theorem connected_symm {a b : V} (h : Relation.ReflTransGen (Adjacent p q) a b) :
    Relation.ReflTransGen (Adjacent p q) b a := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head (adjacent_symm p q h) ih

variable [DecidableEq V] [DecidableEq E]

/-- A new vertex joined to `S` is added with the joining edge. -/
theorem IsBasisOn.attach {S : Finset V} {X : Finset E} (h : IsBasisOn p q S X) {e : E} {c d : V}
    (he : (p e = c ∧ q e = d) ∨ (p e = d ∧ q e = c)) (hc : c ∉ S) (hd : d ∈ S) :
    IsBasisOn p q (insert c S) (insert e X) := by
  have heX : e ∉ X := fun hx => by
    rcases he with ⟨h1, -⟩ | ⟨-, h1⟩
    · exact hc (h1 ▸ (h.ends_mem e hx).1)
    · exact hc (h1 ▸ (h.ends_mem e hx).2)
  have hcd : d ≠ c := fun h' => hc (h' ▸ hd)
  have hsum : ∀ w : V → ℤ, w (p e) + w (q e) = w c + w d := fun w => by
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, add_comm]
  constructor
  · rw [Finset.card_insert_of_notMem heX, Finset.card_insert_of_notMem hc, h.card_eq]
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, hd]
    · exact ⟨Finset.mem_insert_of_mem (h.ends_mem x hx).1,
        Finset.mem_insert_of_mem (h.ends_mem x hx).2⟩
  · intro w hw a ha
    have hS := h.unique w fun x hx => hw x (Finset.mem_insert_of_mem hx)
    rcases Finset.mem_insert.1 ha with rfl | ha
    · have := hw e (Finset.mem_insert_self e X)
      rw [hsum, hS d hd] at this
      simpa using this
    · exact hS a ha
  · intro s
    obtain ⟨w, hw, hpar⟩ := h.realise s
    refine ⟨Function.update w c (2 * s e - w d), fun x hx => ?_, ?_⟩
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · rw [hsum, Function.update_self, Function.update_of_ne hcd]
        ring
      · obtain ⟨hp, hq⟩ := h.ends_mem x hx
        rw [Function.update_of_ne fun h' : p x = c => hc (h' ▸ hp),
          Function.update_of_ne fun h' : q x = c => hc (h' ▸ hq)]
        exact hw x hx
    · have hcd' : Relation.ReflTransGen (Adjacent p q) c d :=
        .single ⟨e, he⟩
      have hnew : Even (2 * s e - w d + w d) := by simp
      intro a ha b hb hab
      rcases Finset.mem_insert.1 ha with ha' | ha <;> rcases Finset.mem_insert.1 hb with hb' | hb
      · rw [ha', hb']; simp
      · rw [ha'] at hab ⊢
        rw [Function.update_self, Function.update_of_ne fun h' : b = c => hc (h' ▸ hb)]
        have := hpar d hd b hb (.trans (.single (adjacent_symm p q ⟨e, he⟩)) hab)
        rw [Int.even_iff] at *
        omega
      · rw [hb'] at hab ⊢
        rw [Function.update_self, Function.update_of_ne fun h' : a = c => hc (h' ▸ ha)]
        have := hpar a ha d hd (hab.trans hcd')
        rw [Int.even_iff] at *
        omega
      · rw [Function.update_of_ne fun h' : a = c => hc (h' ▸ ha),
          Function.update_of_ne fun h' : b = c => hc (h' ▸ hb)]
        exact hpar a ha b hb hab

/-- Two bases on parts without connection form a basis on their union. -/
theorem IsBasisOn.union {S S' : Finset V} {X X' : Finset E} (h : IsBasisOn p q S X)
    (h' : IsBasisOn p q S' X') (hS : ∀ a ∈ S, ∀ b, Adjacent p q a b → b ∈ S)
    (hdis : ∀ a ∈ S', a ∉ S) : IsBasisOn p q (S ∪ S') (X ∪ X') := by
  have hd : Disjoint S S' := Finset.disjoint_left.2 fun a ha ha' => hdis a ha' ha
  have hX : Disjoint X X' :=
    Finset.disjoint_left.2 fun e he he' => hdis _ (h'.ends_mem e he').1 (h.ends_mem e he).1
  constructor
  · rw [Finset.card_union_of_disjoint hd, Finset.card_union_of_disjoint hX, h.card_eq, h'.card_eq]
  · intro e he
    rcases Finset.mem_union.1 he with he | he
    · exact ⟨Finset.mem_union_left _ (h.ends_mem e he).1, Finset.mem_union_left _ (h.ends_mem e he).2⟩
    · exact ⟨Finset.mem_union_right _ (h'.ends_mem e he).1,
        Finset.mem_union_right _ (h'.ends_mem e he).2⟩
  · intro w hw c hc
    rcases Finset.mem_union.1 hc with hc | hc
    · exact h.unique w (fun e he => hw e (Finset.mem_union_left _ he)) c hc
    · exact h'.unique w (fun e he => hw e (Finset.mem_union_right _ he)) c hc
  · intro s
    obtain ⟨w, hw, hpar⟩ := h.realise s
    obtain ⟨w', hw', hpar'⟩ := h'.realise s
    refine ⟨fun a => if a ∈ S then w a else w' a, fun e he => ?_, ?_⟩
    · rcases Finset.mem_union.1 he with he | he
      · obtain ⟨hp, hq⟩ := h.ends_mem e he
        simpa [hp, hq] using hw e he
      · obtain ⟨hp, hq⟩ := h'.ends_mem e he
        simpa [hdis _ hp, hdis _ hq] using hw' e he
    · intro a ha b hb hab
      by_cases haS : a ∈ S
      · have hbS := not_connected hS haS hab
        simpa [haS, hbS] using hpar a haS b hbS hab
      · have hbS : b ∉ S := fun hbS => by
          have hba : Relation.ReflTransGen (Adjacent p q) b a := connected_symm hab
          exact haS (not_connected hS hbS hba)
        simpa [haS, hbS] using hpar' a ((Finset.mem_union.1 ha).resolve_left haS) b
          ((Finset.mem_union.1 hb).resolve_left hbS) hab

/-- A loop or a triangle starts a basis. -/
theorem exists_isBasisOn_triangle {a b c : V} {x y z : E}
    (hx : (p x = a ∧ q x = b) ∨ (p x = b ∧ q x = a)) (hy : (p y = b ∧ q y = c) ∨ (p y = c ∧ q y = b))
    (hz : (p z = c ∧ q z = a) ∨ (p z = a ∧ q z = c)) :
    ∃ S X, IsBasisOn p q S X ∧ S.Nonempty ∧ S ⊆ {a, b, c} := by
  have loop : ∀ e v, p e = v → q e = v → v ∈ ({a, b, c} : Finset V) →
      ∃ S X, IsBasisOn p q S X ∧ S.Nonempty ∧ S ⊆ ({a, b, c} : Finset V) := fun e v h1 h2 hv => by
    refine ⟨{v}, {e}, ⟨by simp, by simp [h1, h2], fun w hw d hd => ?_, fun s => ?_⟩,
      Finset.singleton_nonempty v, by simpa using hv⟩
    · have := hw e (Finset.mem_singleton_self e)
      rw [h1, h2] at this
      rw [Finset.mem_singleton.1 hd]
      omega
    · refine ⟨fun _ => s e, by simp [two_mul], by simp⟩
  by_cases hab : a = b
  · subst hab
    exact loop x a (by rcases hx with h | h <;> exact h.1) (by rcases hx with h | h <;> exact h.2)
      (by simp)
  by_cases hbc : b = c
  · subst hbc
    exact loop y b (by rcases hy with h | h <;> exact h.1) (by rcases hy with h | h <;> exact h.2)
      (by simp)
  by_cases hca : c = a
  · subst hca
    exact loop z c (by rcases hz with h | h <;> exact h.1) (by rcases hz with h | h <;> exact h.2)
      (by simp)
  have sums : ∀ w : V → ℤ, w (p x) + w (q x) = w a + w b ∧ w (p y) + w (q y) = w b + w c ∧
      w (p z) + w (q z) = w c + w a := fun w => by
    refine ⟨?_, ?_, ?_⟩
    · rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, add_comm]
    · rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, add_comm]
    · rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, add_comm]
  have hxy : x ≠ y := fun h => by subst h; grind
  have hyz : y ≠ z := fun h => by subst h; grind
  have hzx : z ≠ x := fun h => by subst h; grind
  refine ⟨{a, b, c}, {x, y, z}, ⟨?_, ?_, ?_, ?_⟩, Finset.insert_nonempty _ _, subset_rfl⟩
  · simp [hab, hbc, Ne.symm hca, hxy, hyz, hzx.symm]
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢
    grind
  · intro w hw d hd
    obtain ⟨s1, s2, s3⟩ := sums w
    have e1 := hw x (by simp)
    have e2 := hw y (by simp)
    have e3 := hw z (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;> omega
  · intro s
    refine ⟨fun v => if v = a then s x + s z - s y else if v = b then s x + s y - s z
      else s y + s z - s x, fun e he => ?_, ?_⟩
    · obtain ⟨s1, s2, s3⟩ := sums fun v => if v = a then s x + s z - s y else
        if v = b then s x + s y - s z else s y + s z - s x
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      simp only [↓reduceIte, Ne.symm hab, hca, Ne.symm hbc] at s1 s2 s3
      rcases he with rfl | rfl | rfl <;> simp only [s1, s2, s3] <;> ring
    · intro u hu v hv _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rw [Int.even_iff]
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        simp only [↓reduceIte, Ne.symm hab, hca, Ne.symm hbc] <;> omega

variable [Fintype V]

omit [DecidableEq V] [DecidableEq E] in
/-- In a graph in which every vertex lies on a triangle, possibly degenerate, there are as many
edges as vertices on which the doubled sums over the ends determine and realise the labellings,
of constant parity along edges. -/
theorem exists_basis
    (htri : ∀ a, ∃ b c x y z, ((p x = a ∧ q x = b) ∨ (p x = b ∧ q x = a)) ∧
      ((p y = b ∧ q y = c) ∨ (p y = c ∧ q y = b)) ∧
      ((p z = c ∧ q z = a) ∨ (p z = a ∧ q z = c))) :
    ∃ X : Finset E, X.card = Fintype.card V ∧
      (∀ w : V → ℤ, (∀ e ∈ X, w (p e) + w (q e) = 0) → w = 0) ∧
      ∀ s : E → ℤ, ∃ w : V → ℤ, (∀ e ∈ X, w (p e) + w (q e) = 2 * s e) ∧
        ∀ e, Even (w (p e) + w (q e)) := by
  classical
  suffices H : ∀ n (S : Finset V) (X : Finset E), IsBasisOn p q S X →
      Fintype.card V - S.card ≤ n → ∃ X', IsBasisOn p q Finset.univ X' by
    obtain ⟨X, hX⟩ := H (Fintype.card V) ∅ ∅
      ⟨rfl, by simp, by simp, fun s => ⟨0, by simp, by simp⟩⟩ (by simp)
    refine ⟨X, hX.card_eq, fun w hw => funext fun c => hX.unique w hw c (Finset.mem_univ c),
      fun s => ?_⟩
    obtain ⟨w, hw, hpar⟩ := hX.realise s
    exact ⟨w, hw, fun e => hpar _ (Finset.mem_univ _) _ (Finset.mem_univ _)
      (.single ⟨e, Or.inl ⟨rfl, rfl⟩⟩)⟩
  intro n
  induction n with
  | zero =>
    intro S X h hn
    refine ⟨X, ?_⟩
    rwa [← (Finset.card_eq_iff_eq_univ S).1
      (le_antisymm (Finset.card_le_univ S) (by omega))]
  | succ n ih =>
    intro S X h hn
    by_cases hS : S = Finset.univ
    · exact ⟨X, hS ▸ h⟩
    have hlt : S.card < Fintype.card V :=
      lt_of_le_of_ne (Finset.card_le_univ S) fun h' => hS ((Finset.card_eq_iff_eq_univ S).1 h')
    by_cases hcl : ∀ a ∈ S, ∀ b, Adjacent p q a b → b ∈ S
    · obtain ⟨a, ha⟩ : ∃ a, a ∉ S := by
        by_contra hall
        push Not at hall
        exact hS (Finset.eq_univ_iff_forall.2 hall)
      obtain ⟨b, c, x, y, z, hx, hy, hz⟩ := htri a
      obtain ⟨S', X', h', ⟨v, hv⟩, hsub⟩ := exists_isBasisOn_triangle hx hy hz
      have hout : ∀ u ∈ ({a, b, c} : Finset V), u ∉ S := by
        intro u hu hu'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact ha hu'
        · exact ha (hcl _ hu' a (adjacent_symm p q ⟨x, hx⟩))
        · exact ha (hcl _ hu' a ⟨z, hz⟩)
      have hdis : ∀ u ∈ S', u ∉ S := fun u hu => hout u (hsub hu)
      refine ih _ _ (h.union h' hcl hdis) ?_
      rw [Finset.card_union_of_disjoint
        (Finset.disjoint_left.2 fun u hu hu' => hdis u hu' hu)]
      have := Finset.card_pos.2 ⟨v, hv⟩
      omega
    · push Not at hcl
      obtain ⟨d, hd, c, hdc, hc⟩ := hcl
      obtain ⟨e, he⟩ := hdc
      refine ih _ _ (h.attach he.symm hc hd) ?_
      rw [Finset.card_insert_of_notMem hc]
      omega

end ThreeDIndex.OddCycleBasis
