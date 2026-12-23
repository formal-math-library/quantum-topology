/-
The fat map of a flip of a trivalent fat graph.
-/
import Canon.Lemmas.Surface.FatGraph.Composition
import Canon.Lemmas.Surface.FatGraph.PathEquiv

/-!
# Flips

A flip of a trivalent fat graph at an edge with two different ends replaces that edge by the other
one in the square about it.  With the darts of the two graphs identified, the vertex of a dart
`n` of the edge goes to the vertex of its new dart; of the four other darts the two which change
their vertex get the new edge as a prefix.

* `Surface.FatGraph.IsFlipPair`: two trivalent graphs which differ by a flip.
* `Surface.FatGraph.IsFlipPair.pre`: the prefix of the image of a dart.
* `Surface.FatGraph.IsFlipPair.fatMap`: the fat map, with `fatMap_word`.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G H : FatGraph}

/-- The darts of a vertex at which the rotation has order three. -/
theorem eq_or_eq_or_eq_of_sameVertex {a b : G.Dart} (h3 : G.σ (G.σ (G.σ a)) = a)
    (h : G.SameVertex a b) : b = a ∨ b = G.σ a ∨ b = G.σ (G.σ a) := by
  obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction i with
  | zero => exact Or.inl rfl
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    rcases ih with e | e | e <;> rw [e]
    exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl h3]

/-- At a vertex of valence three or more the successor comes before its successor. -/
theorem btw_σ_σ {a : G.Dart} (h2 : G.σ (G.σ a) ≠ a) :
    G.Btw a (G.σ a) (G.σ (G.σ a)) := by
  have h1 : a ≠ G.σ a := fun e => h2 (by rw [← e, ← e])
  refine ⟨sameVertex_σ a, (sameVertex_σ a).trans (sameVertex_σ _), h1, h2.symm, ?_⟩
  rw [steps_σ_self]
  have hv : G.SameVertex a (G.σ (G.σ a)) := (sameVertex_σ a).trans (sameVertex_σ _)
  refine lt_of_le_of_ne (steps_pos hv) fun e => ?_
  have := pow_steps hv
  rw [← e, pow_one] at this
  exact h1 (G.σ.injective this)

/-- Conversely, three darts in order at such a vertex are successors. -/
theorem eq_of_btw_of_three {a b c : G.Dart} (h3 : G.σ (G.σ (G.σ a)) = a)
    (h2 : G.σ (G.σ a) ≠ a) (h : G.Btw a b c) : b = G.σ a ∧ c = G.σ (G.σ a) := by
  rcases eq_or_eq_or_eq_of_sameVertex h3 h.1 with e | e | e <;>
    rcases eq_or_eq_or_eq_of_sameVertex h3 h.2.1 with e' | e' | e' <;> subst e e'
  exacts [absurd rfl h.ne.1, absurd rfl h.ne.1, absurd rfl h.ne.1, absurd rfl h.ne.2.2,
    absurd rfl h.ne.2.1, ⟨rfl, rfl⟩, absurd rfl h.ne.2.2, absurd h (btw_σ_σ h2).asymm,
    absurd rfl h.ne.2.1]

/-- The trivalent graphs `G` and `H` differ by the flip at the edge of `m`: the bijection `e`
keeps reversal and the rotation away from the two ends of `m`, and at the new ends each dart `n`
of the edge is followed by the second of the other end and the first of its own. -/
structure IsFlipPair (G H : FatGraph) (e : G.Dart ≃ H.Dart) (m : G.Dart) : Prop where
  /-- The source has no marked vertices. -/
  marked_eq : G.marked = ∅
  /-- The target has no marked vertices. -/
  marked_eq' : H.marked = ∅
  /-- The valences are at most three. -/
  σ_three : ∀ d, G.σ (G.σ (G.σ d)) = d
  /-- The valences are at least three. -/
  σ_two : ∀ d, G.σ (G.σ d) ≠ d
  /-- The two ends of the edge differ. -/
  not_sameVertex : ¬ G.SameVertex m (G.τ m)
  /-- Reversal is kept. -/
  map_τ : ∀ d, e (G.τ d) = H.τ (e d)
  /-- The other vertices are kept. -/
  map_σ : ∀ d, ¬ G.SameVertex m d → ¬ G.SameVertex (G.τ m) d → H.σ (e d) = e (G.σ d)
  /-- The dart after a new dart. -/
  σ_new : ∀ n, n = m ∨ n = G.τ m → H.σ (e n) = e (G.σ (G.σ (G.τ n)))
  /-- The dart after that. -/
  σ_moved : ∀ n, n = m ∨ n = G.τ m → H.σ (e (G.σ (G.σ (G.τ n)))) = e (G.σ n)
  /-- And the dart after that. -/
  σ_kept : ∀ n, n = m ∨ n = G.τ m → H.σ (e (G.σ n)) = e n

namespace IsFlipPair

variable {e : G.Dart ≃ H.Dart} {m n d : G.Dart} (h : IsFlipPair G H e m)

include h

omit h in
/-- The reverse of a dart of the flipped edge is one. -/
theorem τ_mem (hn : n = m ∨ n = G.τ m) : G.τ n = m ∨ G.τ n = G.τ m := by
  rcases hn with rfl | rfl
  exacts [Or.inr rfl, Or.inl (G.τ_τ m)]

/-- The ends of the edge differ, seen from either dart. -/
theorem not_sameVertex_τ (hn : n = m ∨ n = G.τ m) : ¬ G.SameVertex n (G.τ n) := by
  rcases hn with rfl | rfl
  · exact h.not_sameVertex
  · rw [G.τ_τ]
    exact fun k => h.not_sameVertex k.symm

/-- A dart of the edge at the vertex of one of them is that one. -/
theorem eq_of_sameVertex {n' : G.Dart} (hn : n = m ∨ n = G.τ m) (hn' : n' = m ∨ n' = G.τ m)
    (hv : G.SameVertex n n') : n' = n := by
  rcases hn with rfl | rfl <;> rcases hn' with rfl | rfl
  exacts [rfl, absurd hv h.not_sameVertex, absurd hv.symm h.not_sameVertex, rfl]

/-- The successors of a dart of the edge are not on the edge. -/
theorem σ_not_mem (hn : n = m ∨ n = G.τ m) (hd : d = G.σ n ∨ d = G.σ (G.σ n)) :
    ¬ (d = m ∨ d = G.τ m) := fun hm => by
  have hv : G.SameVertex n d := by
    rcases hd with rfl | rfl
    exacts [sameVertex_σ n, (sameVertex_σ n).trans (sameVertex_σ _)]
  have hdn := h.eq_of_sameVertex hn hm hv
  rcases hd with rfl | rfl
  · exact h.σ_two n (by rw [hdn, hdn])
  · exact h.σ_two n hdn

/-- The rotation of the target has order three at a new vertex. -/
theorem map_σ_three (hn : n = m ∨ n = G.τ m) : H.σ (H.σ (H.σ (e n))) = e n := by
  rw [h.σ_new n hn, h.σ_moved n hn, h.σ_kept n hn]

/-- The darts of a new vertex. -/
theorem eq_of_sameVertex_new (hn : n = m ∨ n = G.τ m) {x : H.Dart}
    (hv : H.SameVertex (e n) x) :
    x = e n ∨ x = e (G.σ (G.σ (G.τ n))) ∨ x = e (G.σ n) := by
  have := eq_or_eq_or_eq_of_sameVertex (h.map_σ_three hn) hv
  rwa [h.σ_new n hn, h.σ_moved n hn] at this

omit h in
/-- The prefix of the image of a dart: the new edge for the two darts which change their
vertex. -/
def pre (e : G.Dart ≃ H.Dart) (m d : G.Dart) : List H.Dart :=
  if d = G.σ (G.σ m) then [e m] else if d = G.σ (G.σ (G.τ m)) then [e (G.τ m)] else []

/-- The moved dart of an end has the new edge as prefix. -/
theorem pre_moved (hn : n = m ∨ n = G.τ m) : pre e m (G.σ (G.σ n)) = [e n] := by
  rcases hn with rfl | rfl
  · rw [pre, if_pos rfl]
  · have hne : G.σ (G.σ (G.τ m)) ≠ G.σ (G.σ m) := fun k => G.τ_ne m (by
      simpa using k)
    rw [pre, if_neg hne, if_pos rfl]

omit h in
/-- The other darts have no prefix. -/
theorem pre_eq_nil (hd : ∀ n, n = m ∨ n = G.τ m → d ≠ G.σ (G.σ n)) : pre e m d = [] := by
  rw [pre, if_neg (hd m (Or.inl rfl)), if_neg (hd _ (Or.inr rfl))]

/-- Either case. -/
theorem pre_cases (d : G.Dart) :
    (∃ n, (n = m ∨ n = G.τ m) ∧ d = G.σ (G.σ n) ∧ pre e m d = [e n]) ∨
      (pre e m d = [] ∧ ∀ n, n = m ∨ n = G.τ m → d ≠ G.σ (G.σ n)) := by
  by_cases hd : ∃ n, (n = m ∨ n = G.τ m) ∧ d = G.σ (G.σ n)
  · obtain ⟨n, hn, rfl⟩ := hd
    exact Or.inl ⟨n, hn, rfl, h.pre_moved hn⟩
  · have hd' : ∀ n, n = m ∨ n = G.τ m → d ≠ G.σ (G.σ n) := fun n hn hd' => hd ⟨n, hn, hd'⟩
    exact Or.inr ⟨pre_eq_nil hd', hd'⟩

/-- The darts of the edge have no prefix. -/
theorem pre_self (hn : n = m ∨ n = G.τ m) : pre e m n = [] :=
  pre_eq_nil fun _ hn' hd => h.σ_not_mem hn' (Or.inr hd) hn

/-- The kept darts have no prefix. -/
theorem pre_kept (hn : n = m ∨ n = G.τ m) : pre e m (G.σ n) = [] :=
  pre_eq_nil fun _ hn' hd => h.σ_not_mem hn' (Or.inl rfl) (G.σ.injective hd ▸ hn)

omit h in
/-- The image of the tail of a dart. -/
def base (e : G.Dart ≃ H.Dart) (m d : G.Dart) : H.Dart :=
  (pre e m d).headD (e d)

omit h in
/-- The base of a dart without prefix. -/
theorem base_of_nil (hd : pre e m d = []) : base e m d = e d := by
  rw [base, hd, List.headD_nil]

/-- The ends of the edge go to the new vertices. -/
theorem sameVertex_base_new (hn : n = m ∨ n = G.τ m) (hv : G.SameVertex n d) :
    H.SameVertex (e n) (base e m d) := by
  rcases eq_or_eq_or_eq_of_sameVertex (h.σ_three n) hv with rfl | rfl | rfl
  · rw [base_of_nil (h.pre_self hn)]
  · rw [base_of_nil (h.pre_kept hn), ← h.σ_kept n hn]
    exact (sameVertex_σ _).symm
  · rw [base, h.pre_moved hn, List.headD_cons]

/-- At the other vertices the base is the dart itself. -/
theorem base_of_not_sameVertex (h₁ : ¬ G.SameVertex m d) (h₂ : ¬ G.SameVertex (G.τ m) d) :
    base e m d = e d := by
  refine base_of_nil (pre_eq_nil fun n hn hd => ?_)
  have hv : G.SameVertex n d := hd ▸ (sameVertex_σ n).trans (sameVertex_σ _)
  rcases hn with rfl | rfl
  exacts [h₁ hv, h₂ hv]

omit h in
/-- Every vertex is one of the two ends or no end. -/
theorem vertex_cases (d : G.Dart) :
    (∃ n, (n = m ∨ n = G.τ m) ∧ G.SameVertex n d) ∨
      (¬ G.SameVertex m d ∧ ¬ G.SameVertex (G.τ m) d) := by
  by_cases h₁ : G.SameVertex m d
  · exact Or.inl ⟨m, Or.inl rfl, h₁⟩
  by_cases h₂ : G.SameVertex (G.τ m) d
  · exact Or.inl ⟨_, Or.inr rfl, h₂⟩
  exact Or.inr ⟨h₁, h₂⟩

/-- Darts at one vertex have images at one vertex. -/
theorem base_σ (d : G.Dart) : H.SameVertex (base e m d) (base e m (G.σ d)) := by
  rcases vertex_cases d with ⟨n, hn, hv⟩ | ⟨h₁, h₂⟩
  · exact (h.sameVertex_base_new hn hv).symm.trans
      (h.sameVertex_base_new hn (hv.trans (sameVertex_σ d)))
  · rw [h.base_of_not_sameVertex h₁ h₂, h.base_of_not_sameVertex
      (fun k => h₁ (k.trans (sameVertex_σ d).symm)) (fun k => h₂ (k.trans (sameVertex_σ d).symm)),
      ← h.map_σ d h₁ h₂]
    exact sameVertex_σ _

/-- The vertices of the target away from the edge are those of the source. -/
theorem sameVertex_of_map (h₁ : ¬ G.SameVertex m d) (h₂ : ¬ G.SameVertex (G.τ m) d) {x : H.Dart}
    (hv : H.SameVertex (e d) x) : G.SameVertex d (e.symm x) := by
  obtain ⟨i, rfl⟩ := hv.exists_nat_pow_eq
  clear hv
  induction i with
  | zero => simp [SameVertex.refl]
  | succ i ih =>
    obtain ⟨x, hx⟩ : ∃ x, (H.σ ^ i) (e d) = e x := ⟨_, (e.apply_symm_apply _).symm⟩
    rw [hx, e.symm_apply_apply] at ih
    rw [pow_succ', Equiv.Perm.mul_apply, hx,
      h.map_σ x (fun k => h₁ (k.trans ih.symm)) (fun k => h₂ (k.trans ih.symm)),
      e.symm_apply_apply]
    exact ih.trans (sameVertex_σ x)

/-- Different vertices have different images. -/
theorem sameVertex_of_base {d' : G.Dart} (hv : H.SameVertex (base e m d) (base e m d')) :
    G.SameVertex d d' := by
  have key : ∀ a b : G.Dart, ¬ G.SameVertex m a → ¬ G.SameVertex (G.τ m) a →
      H.SameVertex (base e m a) (base e m b) → G.SameVertex a b := by
    intro a b h₁ h₂ hv
    rw [h.base_of_not_sameVertex h₁ h₂] at hv
    rcases vertex_cases b with ⟨n, hn, hb⟩ | ⟨k₁, k₂⟩
    · have := h.sameVertex_of_map h₁ h₂ (hv.trans (h.sameVertex_base_new hn hb).symm)
      rw [e.symm_apply_apply] at this
      rcases hn with rfl | rfl
      exacts [absurd this.symm h₁, absurd this.symm h₂]
    · rw [h.base_of_not_sameVertex k₁ k₂] at hv
      simpa using h.sameVertex_of_map h₁ h₂ hv
  rcases vertex_cases d with ⟨n, hn, hd⟩ | ⟨h₁, h₂⟩
  · rcases vertex_cases d' with ⟨n', hn', hd'⟩ | ⟨k₁, k₂⟩
    · have hnn := h.eq_of_sameVertex_new hn (((h.sameVertex_base_new hn hd).trans hv).trans
        (h.sameVertex_base_new hn' hd').symm)
      rcases hnn with k | k | k
      · exact hd.symm.trans (e.injective k ▸ hd')
      · exact absurd hn' (h.σ_not_mem (τ_mem hn) (Or.inr (e.injective k)))
      · exact absurd hn' (h.σ_not_mem hn (Or.inl (e.injective k)))
    · exact (key d' d k₁ k₂ hv.symm).symm
  · exact key d d' h₁ h₂ hv

/-- A prefix runs from the base to the dart. -/
theorem isWalk_pre (d : G.Dart) : H.IsWalk (base e m d) (pre e m d) (e d) := by
  rcases h.pre_cases d with ⟨n, hn, rfl, hp⟩ | ⟨hp, -⟩
  · rw [base, hp, List.headD_cons, isWalk_cons]
    refine ⟨SameVertex.refl H _, ?_⟩
    show H.SameVertex (H.τ (e n)) (e (G.σ (G.σ n)))
    rw [← h.map_τ]
    have := h.σ_new _ (τ_mem hn)
    rw [G.τ_τ] at this
    rw [← this]
    exact sameVertex_σ _
  · rw [base_of_nil hp, hp]
    exact SameVertex.refl H _

omit h in
/-- The image of a dart. -/
def word (e : G.Dart ≃ H.Dart) (m d : G.Dart) : List H.Dart :=
  pre e m d ++ e d :: H.revWalk (pre e m (G.τ d))

/-- The map of graphs. -/
def walkMap : WalkMap G H where
  base := base e m
  word := word e m
  base_σ := h.base_σ
  word_τ d := by
    simp only [word, G.τ_τ, revWalk, List.reverse_append, List.reverse_cons, List.map_append,
      List.map_cons, List.map_reverse, List.map_map, List.append_assoc,
      List.singleton_append, h.map_τ]
    simp [Function.comp_def, H.τ_τ]
  isWalk d := by
    refine isWalk_append.2 ⟨e d, h.isWalk_pre d, isWalk_cons.2 ⟨SameVertex.refl H _, ?_⟩⟩
    rw [← h.map_τ]
    exact (h.isWalk_pre (G.τ d)).revWalk

omit h in
/-- The place of a strand among those over its dart. -/
def rank (e : G.Dart ≃ H.Dart) (m : G.Dart) (s : Strand (word e m)) : ℕ :=
  if s.1 = m ∨ s.1 = G.τ m then 1 else if (s.2 : ℕ) = 0 then 0 else 2

omit h in
/-- The order of the strands over one dart. -/
def lt (e : G.Dart ≃ H.Dart) (m : G.Dart) (s t : Strand (word e m)) : Prop :=
  s.over = t.over ∧ rank e m s < rank e m t

/-- The three kinds of strands: prefix, reversed prefix and main strand. -/
theorem strand_cases (s : Strand (word e m)) :
    (∃ n, (n = m ∨ n = G.τ m) ∧ s.1 = G.σ (G.σ n) ∧ (s.2 : ℕ) = 0 ∧ s.over = e n ∧
      rank e m s = 0) ∨
    (∃ n, (n = m ∨ n = G.τ m) ∧ G.τ s.1 = G.σ (G.σ (G.τ n)) ∧ (s.2 : ℕ) ≠ 0 ∧
      (s.2 : ℕ) + 1 = (word e m s.1).length ∧ s.over = e n ∧ rank e m s = 2) ∨
    ((s.2 : ℕ) = (pre e m s.1).length ∧ s.over = e s.1) := by
  obtain ⟨d, i, hi⟩ := s
  simp only [Strand.over, Fin.getElem_fin]
  have hl : (word e m d).length = (pre e m d).length + 1 + (pre e m (G.τ d)).length := by
    simp [word, revWalk, add_assoc, add_comm 1]
  rcases lt_trichotomy i (pre e m d).length with hlt | heq | hgt
  · rcases h.pre_cases d with ⟨n, hn, hd, hp⟩ | ⟨hp, -⟩
    · rw [hp, List.length_singleton, Nat.lt_one_iff] at hlt
      subst hlt
      refine Or.inl ⟨n, hn, hd, rfl, by simp [word, hp], ?_⟩
      rw [rank, if_neg (h.σ_not_mem hn (Or.inr hd)), if_pos rfl]
    · simp [hp] at hlt
  · exact Or.inr (Or.inr ⟨heq, by simp [word, heq]⟩)
  · rcases h.pre_cases (G.τ d) with ⟨n, hn, hd, hp⟩ | ⟨hp, -⟩
    · rw [hl, hp, List.length_singleton] at hi
      have hi' : i = (pre e m d).length + 1 := by omega
      subst hi'
      refine Or.inr (Or.inl ⟨G.τ n, τ_mem hn, by rw [G.τ_τ, hd], by omega, by
        rw [hl, hp, List.length_singleton], ?_, ?_⟩)
      · simp [word, hp, revWalk, h.map_τ]
      · have hdm : ¬ (d = m ∨ d = G.τ m) := fun k => h.σ_not_mem hn (Or.inr hd) (τ_mem k)
        rw [rank, if_neg hdm, if_neg (Nat.succ_ne_zero _)]
    · rw [hl, hp] at hi
      simp at hi
      omega

omit h in
/-- The main strands over the darts of the edge have the middle place. -/
theorem rank_main {s : Strand (word e m)} (hn : n = m ∨ n = G.τ m) (hs : s.over = e s.1)
    (ho : s.over = e n) : rank e m s = 1 := by
  rw [rank, if_pos]
  rw [e.injective (hs.symm.trans ho)]
  exact hn

/-- Strands over one dart with one place are equal. -/
theorem eq_of_rank {s t : Strand (word e m)} (ho : s.over = t.over)
    (hr : rank e m s = rank e m t) : s = t := by
  have hext : s.1 = t.1 → (s.2 : ℕ) = t.2 → s = t := fun h₁ h₂ => by
    obtain ⟨d, i⟩ := s
    obtain ⟨d', i'⟩ := t
    obtain rfl : d = d' := h₁
    exact congrArg (Sigma.mk d) (Fin.ext h₂)
  rcases h.strand_cases s with ⟨n, hn, h₁, h₂, h₃, hs⟩ | ⟨n, hn, h₁, -, h₂, h₃, hs⟩ | ⟨h₁, h₃⟩ <;>
    rcases h.strand_cases t with ⟨n', hn', k₁, k₂, k₃, ht⟩ | ⟨n', hn', k₁, -, k₂, k₃, ht⟩ |
      ⟨k₁, k₃⟩
  · obtain rfl := e.injective ((h₃.symm.trans ho).trans k₃)
    exact hext (h₁.trans k₁.symm) (h₂.trans k₂.symm)
  · omega
  · have := rank_main hn k₃ (ho.symm.trans h₃)
    omega
  · omega
  · obtain rfl := e.injective ((h₃.symm.trans ho).trans k₃)
    have hd : s.1 = t.1 := by rw [← G.τ_τ s.1, h₁, ← k₁, G.τ_τ]
    have hl : (word e m s.1).length = (word e m t.1).length := by rw [hd]
    exact hext hd (by omega)
  · have := rank_main hn k₃ (ho.symm.trans h₃)
    omega
  · have := rank_main hn' h₃ (ho.trans k₃)
    omega
  · have := rank_main hn' h₃ (ho.trans k₃)
    omega
  · have hd := e.injective ((h₃.symm.trans ho).trans k₃)
    exact hext hd (by rw [h₁, k₁, hd])

/-- Reversal reverses the places over the edge. -/
theorem rank_add_rank {s t : Strand (word e m)} (hn : n = m ∨ n = G.τ m) (ho : s.over = e n)
    (hr : s.IsRev t) : rank e m s + rank e m t = 2 := by
  obtain ⟨ht, hl⟩ := hr
  have := t.2.isLt
  rcases h.strand_cases s with ⟨n', hn', h₁, h₂, -, hs⟩ | ⟨n', hn', h₁, -, h₂, -, hs⟩ | ⟨-, h₃⟩
  · have hdm : ¬ (t.1 = m ∨ t.1 = G.τ m) := fun k => h.σ_not_mem hn' (Or.inr h₁) (by
      rw [ht] at k
      simpa [G.τ_τ] using τ_mem k)
    have hlen : 1 < (word e m s.1).length := by
      simp [word, h₁, h.pre_moved hn']
    rw [hs, rank, if_neg hdm, if_neg (by omega)]
  · have hdm : ¬ (t.1 = m ∨ t.1 = G.τ m) :=
      h.σ_not_mem (τ_mem hn') (Or.inr (ht.trans h₁))
    rw [hs, rank, if_neg hdm, if_pos (by omega)]
  · rw [rank_main hn h₃ ho, rank, if_pos]
    rw [ht, e.injective (h₃.symm.trans ho)]
    exact τ_mem hn

/-- Compared strands lie over the edge. -/
theorem exists_over_of_lt {s t : Strand (word e m)} (hlt : lt e m s t) :
    ∃ n, (n = m ∨ n = G.τ m) ∧ s.over = e n := by
  rcases h.strand_cases s with ⟨n, hn, -, -, h₃, -⟩ | ⟨n, hn, -, -, -, h₃, -⟩ | ⟨h₁, h₃⟩
  · exact ⟨n, hn, h₃⟩
  · exact ⟨n, hn, h₃⟩
  rcases h.strand_cases t with ⟨n, hn, -, -, k₃, -⟩ | ⟨n, hn, -, -, -, k₃, -⟩ | ⟨k₁, k₃⟩
  · exact ⟨n, hn, hlt.1.trans k₃⟩
  · exact ⟨n, hn, hlt.1.trans k₃⟩
  have hd := e.injective ((h₃.symm.trans hlt.1).trans k₃)
  have : s = t := by
    obtain ⟨a, i⟩ := s
    obtain ⟨b, j⟩ := t
    obtain rfl : a = b := hd
    exact congrArg (Sigma.mk a) (Fin.ext (h₁.trans k₁.symm))
  exact absurd (this ▸ hlt.2) (lt_irrefl _)

omit h in
/-- The position of a strand on the new vertex of `n`. -/
def pos (e : G.Dart ≃ H.Dart) (m n : G.Dart) (s : Strand (word e m)) : ℕ :=
  if s.over = e n then rank e m s
  else if s.over = e (G.σ (G.σ (G.τ n))) then 3 + rank e m s else 6 + rank e m s

omit h in
/-- Three numbers follow each other cyclically. -/
def IsCyclic (i j k : ℕ) : Prop :=
  i < j ∧ j < k ∨ j < k ∧ k < i ∨ k < i ∧ i < j

/-- The cyclic order at a new vertex is that of the positions. -/
theorem isCyclic_pos (hn : n = m ∨ n = G.τ m) {x y z : Strand (word e m)}
    (hx : H.SameVertex (e n) x.over) (hy : H.SameVertex (e n) y.over)
    (hz : H.SameVertex (e n) z.over) (hc : CycBtw (lt e m) x y z) :
    IsCyclic (pos e m n x) (pos e m n y) (pos e m n z) := by
  have hle : ∀ s : Strand (word e m), rank e m s ≤ 2 := fun s => by
    unfold rank; split_ifs <;> omega
  have := hle x; have := hle y; have := hle z
  set A := e n with hA
  set B := e (G.σ (G.σ (G.τ n))) with hB
  set C := e (G.σ n) with hC
  have hAB : H.σ A = B := h.σ_new n hn
  have hBC : H.σ B = C := h.σ_moved n hn
  have h3 : H.σ (H.σ (H.σ A)) = A := h.map_σ_three hn
  have hne₁ : A ≠ B := fun k =>
    h.σ_not_mem (τ_mem hn) (Or.inr rfl) (e.injective k ▸ hn)
  have hne₂ : A ≠ C := fun k => h.σ_not_mem hn (Or.inl rfl) (e.injective k ▸ hn)
  have hne₃ : B ≠ C := fun k => hne₁ (H.σ.injective (by rw [hAB, hBC, k]))
  have h2 : H.σ (H.σ A) ≠ A := by rw [hAB, hBC]; exact hne₂.symm
  have hABC : H.Btw A B C := by simpa [hAB, hBC] using btw_σ_σ h2
  have n1 : ¬ H.Btw A C B := hABC.asymm
  have n2 : ¬ H.Btw B A C := fun k => n1 k.rotate
  have n3 : ¬ H.Btw C B A := fun k => n1 k.rotate.rotate
  have hbtw : ∀ {p q r}, H.Btw p q r → p ≠ q ∧ q ≠ r ∧ p ≠ r := fun k => k.ne
  rcases h.eq_of_sameVertex_new hn hx with ex | ex | ex <;>
    rcases h.eq_of_sameVertex_new hn hy with ey | ey | ey <;>
    rcases h.eq_of_sameVertex_new hn hz with ez | ez | ez <;>
    simp only [CycBtw, lt, ex, ey, ez] at hc <;>
    simp only [pos, IsCyclic, ex, ey, ez, if_true] <;>
    grind

/-- Positions at a new vertex: the strands which start at interior points have the places `2` and
`5`, the others one of `0`, `1`, `6`. -/
theorem pos_cases (hn : n = m ∨ n = G.τ m) {s : Strand (word e m)}
    (hs : H.SameVertex (e n) s.over) :
    ((s.2 : ℕ) = 0 ∧ (pos e m n s = 0 ∨ pos e m n s = 1 ∨ pos e m n s = 6)) ∨
      ((s.2 : ℕ) ≠ 0 ∧ (pos e m n s = 2 ∨ pos e m n s = 5)) := by
  rcases h.strand_cases s with ⟨n', hn', -, h₂, h₃, hr⟩ | ⟨n', hn', -, h₂, -, h₃, hr⟩ |
    ⟨h₁, h₃⟩
  · rcases h.eq_of_sameVertex_new hn hs with k | k | k
    · exact Or.inl ⟨h₂, Or.inl (by rw [pos, if_pos k, hr])⟩
    · exact absurd hn' (h.σ_not_mem (τ_mem hn) (Or.inr (e.injective (h₃.symm.trans k))))
    · exact absurd hn' (h.σ_not_mem hn (Or.inl (e.injective (h₃.symm.trans k))))
  · rcases h.eq_of_sameVertex_new hn hs with k | k | k
    · exact Or.inr ⟨h₂, Or.inl (by rw [pos, if_pos k, hr])⟩
    · exact absurd hn' (h.σ_not_mem (τ_mem hn) (Or.inr (e.injective (h₃.symm.trans k))))
    · exact absurd hn' (h.σ_not_mem hn (Or.inl (e.injective (h₃.symm.trans k))))
  · rcases h.eq_of_sameVertex_new hn hs with k | k | k <;>
      have hd := e.injective (h₃.symm.trans k)
    · have hp : (pre e m s.1).length = 0 := by rw [hd, h.pre_self hn]; rfl
      rw [hp] at h₁
      exact Or.inl ⟨h₁, Or.inr (Or.inl (by rw [pos, if_pos k, rank_main hn h₃ k]))⟩
    · have hno := h.σ_not_mem (τ_mem hn) (Or.inr hd)
      have hp : (pre e m s.1).length = 1 := by rw [hd, h.pre_moved (τ_mem hn)]; rfl
      rw [hp] at h₁
      have hne : s.over ≠ e n := fun k' =>
        hno ((e.injective (h₃.symm.trans k') : s.1 = n).symm ▸ hn)
      exact Or.inr ⟨by omega, Or.inr (by rw [pos, if_neg hne, if_pos k, rank, if_neg hno,
        if_neg (by omega)])⟩
    · have hno := h.σ_not_mem hn (Or.inl hd)
      have hp : (pre e m s.1).length = 0 := by rw [hd, h.pre_kept hn]; rfl
      rw [hp] at h₁
      have hne : s.over ≠ e n := fun k' =>
        hno ((e.injective (h₃.symm.trans k') : s.1 = n).symm ▸ hn)
      have hne' : s.over ≠ e (G.σ (G.σ (G.τ n))) := fun k' => by
        have k'' := e.injective (k.symm.trans k')
        exact h.not_sameVertex_τ hn ((k'' ▸ sameVertex_σ n).trans
          ((sameVertex_σ (G.τ n)).trans (sameVertex_σ _)).symm)
      exact Or.inl ⟨h₁, Or.inr (Or.inr (by rw [pos, if_neg hne, if_neg hne', rank, if_neg hno,
        if_pos h₁]))⟩

/-- The strand at an interior point lies at a new vertex. -/
theorem exists_new_of_ne_zero {s : Strand (word e m)} (hs : (s.2 : ℕ) ≠ 0) :
    ∃ n, (n = m ∨ n = G.τ m) ∧ H.SameVertex (e n) s.over := by
  rcases h.strand_cases s with ⟨n, hn, -, h₂, -⟩ | ⟨n, hn, -, -, -, h₃, -⟩ | ⟨h₁, h₃⟩
  · exact absurd h₂ hs
  · exact ⟨n, hn, h₃ ▸ SameVertex.refl H _⟩
  · rcases h.pre_cases s.1 with ⟨n, hn, hd, hp⟩ | ⟨hp, -⟩
    · have := h.σ_new _ (τ_mem hn)
      rw [G.τ_τ] at this
      exact ⟨G.τ n, τ_mem hn, by rw [h₃, hd, ← this]; exact sameVertex_σ _⟩
    · rw [hp] at h₁
      exact absurd h₁ hs

/-- The first letter of an image is the image of the tail. -/
theorem over_eq_base {s : Strand (word e m)} (hs : (s.2 : ℕ) = 0) :
    s.over = base e m s.1 := by
  rcases h.pre_cases s.1 with ⟨n, -, -, hp⟩ | ⟨hp, -⟩ <;>
    simp [Strand.over, word, base, hs, hp]

/-- Darts in order at a vertex have strands in order. -/
theorem cycBtw_of_btw {a b c : Strand (word e m)} (ha : (a.2 : ℕ) = 0) (hb : (b.2 : ℕ) = 0)
    (hc : (c.2 : ℕ) = 0) (habc : G.Btw a.1 b.1 c.1) : CycBtw (lt e m) a b c := by
  obtain ⟨hab, hac⟩ := eq_of_btw_of_three (h.σ_three _) (h.σ_two _) habc
  rcases vertex_cases a.1 with ⟨n, hn, hv⟩ | ⟨h₁, h₂⟩
  · have key : ∀ x y z : Strand (word e m), (x.2 : ℕ) = 0 → (y.2 : ℕ) = 0 → (z.2 : ℕ) = 0 →
        x.1 = n → y.1 = G.σ n → z.1 = G.σ (G.σ n) → CycBtw (lt e m) x y z := by
      intro x y z hx hy hz ex ey ez
      have ox : x.over = e n := by
        rw [h.over_eq_base hx, ex, base_of_nil (h.pre_self hn)]
      have oy : y.over = e (G.σ n) := by
        rw [h.over_eq_base hy, ey, base_of_nil (h.pre_kept hn)]
      have oz : z.over = e n := by
        rw [h.over_eq_base hz, ez, base, h.pre_moved hn, List.headD_cons]
      have hne : x.over ≠ y.over := fun k => h.σ_not_mem hn (Or.inl rfl)
        (e.injective (ox.symm.trans (k.trans oy)) ▸ hn)
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨oz.trans ox.symm, hne, ?_, oz.trans ox.symm, ?_⟩)))
      · rw [ox, oy, ← h.σ_kept n hn]
        exact (sameVertex_σ _).symm
      · rw [rank, rank, if_neg (ez ▸ h.σ_not_mem hn (Or.inr rfl)), if_pos hz,
          if_pos (ex.symm ▸ hn)]
        exact one_pos
    rcases eq_or_eq_or_eq_of_sameVertex (h.σ_three n) hv with k | k | k
    · exact key a b c ha hb hc k (by rw [hab, k]) (by rw [hac, k])
    · exact (key c a b hc ha hb (by rw [hac, k, h.σ_three]) k (by rw [hab, k])).rotate
    · exact (key b c a hb hc ha (by rw [hab, k, h.σ_three]) (by rw [hac, k, h.σ_three])
          k).rotate.rotate
  · have hv : ∀ x, G.SameVertex a.1 x → base e m x = e x := fun x hx =>
      h.base_of_not_sameVertex (fun k => h₁ (k.trans hx.symm)) fun k => h₂ (k.trans hx.symm)
    refine Or.inl ?_
    rw [h.over_eq_base ha, h.over_eq_base hb, h.over_eq_base hc, hv _ (SameVertex.refl G _),
      hv _ habc.1, hv _ habc.2.1, hab, hac]
    have e₁ : H.σ (e a.1) = e (G.σ a.1) := h.map_σ _ h₁ h₂
    have e₂ : H.σ (e (G.σ a.1)) = e (G.σ (G.σ a.1)) :=
      h.map_σ _ (fun k => h₁ (k.trans (sameVertex_σ _).symm))
        fun k => h₂ (k.trans (sameVertex_σ _).symm)
    rw [← e₂, ← e₁]
    exact btw_σ_σ (by rw [e₁, e₂]; exact e.injective.ne (h.σ_two _))

omit h in
/-- Strands in cyclic order lie over one vertex. -/
theorem sameVertex_over {x y z : Strand (word e m)} (hc : CycBtw (lt e m) x y z) :
    H.SameVertex x.over y.over ∧ H.SameVertex x.over z.over := by
  rcases hc with k | ⟨k, -, k', -⟩ | ⟨k, -, k', -⟩ | ⟨k, -, k', -⟩ | ⟨k, k', -⟩
  · exact ⟨k.1, k.2.1⟩
  · exact ⟨k ▸ SameVertex.refl H _, k'⟩
  · exact ⟨k', k ▸ k'⟩
  · exact ⟨k', k ▸ SameVertex.refl H _⟩
  · rw [← k', k]
    exact ⟨SameVertex.refl H _, SameVertex.refl H _⟩

/-- Different vertices do not cross. -/
theorem noncrossing {a b c d : Strand (word e m)} (hac : a.SameVertex c) (hbd : b.SameVertex d)
    (hab : ¬ a.SameVertex b) (h₁ : CycBtw (lt e m) a b c) : ¬ CycBtw (lt e m) c d a := by
  intro h₂
  obtain ⟨vb, vc⟩ := sameVertex_over h₁
  have vd : H.SameVertex a.over d.over := vc.trans (sameVertex_over h₂).1
  by_cases ha : (a.2 : ℕ) = 0
  · by_cases hb : (b.2 : ℕ) = 0
    · refine hab (Or.inl ⟨ha, hb, h.sameVertex_of_base ?_⟩)
      rwa [← h.over_eq_base ha, ← h.over_eq_base hb]
    obtain ⟨n, hn, hv⟩ := h.exists_new_of_ne_zero hb
    have va : H.SameVertex (e n) a.over := hv.trans vb.symm
    have k₁ := h.isCyclic_pos hn va hv (va.trans vc) h₁
    have k₂ := h.isCyclic_pos hn (va.trans vc) (va.trans vd) va h₂
    have hd : (d.2 : ℕ) ≠ 0 := by
      rcases hbd with ⟨k, -, -⟩ | ⟨k, rfl | ⟨-, k'⟩⟩
      exacts [absurd k hb, hb, by have := b.2.isLt; omega]
    have := h.pos_cases hn va
    have := h.pos_cases hn (va.trans vc)
    have := h.pos_cases hn hv
    have := h.pos_cases hn (va.trans vd)
    simp only [IsCyclic] at k₁ k₂
    omega
  · obtain ⟨n, hn, va⟩ := h.exists_new_of_ne_zero ha
    have k₁ := h.isCyclic_pos hn va (va.trans vb) (va.trans vc) h₁
    have k₂ := h.isCyclic_pos hn (va.trans vc) (va.trans vd) va h₂
    have hc : (c.2 : ℕ) ≠ 0 := by
      rcases hac with ⟨k, -, -⟩ | ⟨k, rfl | ⟨-, k'⟩⟩
      exacts [absurd k ha, ha, by have := a.2.isLt; omega]
    have := h.pos_cases hn va
    have := h.pos_cases hn (va.trans vc)
    have := h.pos_cases hn (va.trans vb)
    have := h.pos_cases hn (va.trans vd)
    simp only [IsCyclic] at k₁ k₂
    omega

/-- **The fat map of a flip.** -/
def fatMap : FatMap G H where
  toWalkMap := h.walkMap
  word_ne_nil d := by simp [walkMap, word]
  base_eq d := by
    rcases h.pre_cases d with ⟨n, -, -, hp⟩ | ⟨hp, -⟩ <;> simp [walkMap, word, base, hp]
  lt := lt e m
  lt_over _ _ k := k.1
  lt_irrefl _ k := Nat.lt_irrefl _ k.2
  lt_trans _ _ _ k k' := ⟨k.1.trans k'.1, k.2.trans k'.2⟩
  lt_total s t ho hne := by
    rcases lt_trichotomy (rank e m s) (rank e m t) with k | k | k
    exacts [Or.inl ⟨ho, k⟩, absurd (h.eq_of_rank ho k) hne, Or.inr ⟨ho.symm, k⟩]
  lt_rev s t s' t' hs ht k := by
    obtain ⟨n, hn, ho⟩ := h.exists_over_of_lt k
    refine ⟨?_, ?_⟩
    · exact (h.walkMap.over_of_isRev ht).trans
        ((congrArg H.τ k.1.symm).trans (h.walkMap.over_of_isRev hs).symm)
    · have := h.rank_add_rank hn ho hs
      have := h.rank_add_rank hn (k.1.symm.trans ho) ht
      have := k.2
      omega
  ordered _ _ _ ha hb hc k := h.cycBtw_of_btw ha hb hc k
  noncrossing _ _ _ _ hac hbd hab k := h.noncrossing hac hbd hab k
  base_mem_marked d hd := by simp [h.marked_eq] at hd
  exists_marked_over x hx := by simp [h.marked_eq'] at hx
  marked_injective d hd := by simp [h.marked_eq] at hd

/-- The image of a dart. -/
theorem fatMap_word (d : G.Dart) :
    h.fatMap.word d = pre e m d ++ e d :: H.revWalk (pre e m (G.τ d)) :=
  rfl

end IsFlipPair

end FatGraph

end Surface

end
