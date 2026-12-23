/-
Closing a word with named letters by virtual crossings.
-/
import Canon.Lemmas.Virtual.Word.Named
import Mathlib.GroupTheory.Perm.Fin

/-!
# Codes realised by a closed word with a given first part

A word with named letters leads its strands from the top, or from one letter, to the next letter or
to the bottom.  Virtual letters below it permute the positions in any way, so they can be chosen so
that the strands go on, around the closure, as a signed Gauss code tells.

## Main results

* `Virtual.NamedWord.exists_fall_eq`, `Virtual.NamedWord.exists_fall_eq_of_zero`: words of virtual
  letters with a given permutation.
* `Virtual.NamedWord.exists_closing_perm`: the permutation that closes a word as in a code.
* `Virtual.NamedWord.exists_realisation`: the closure with the code.
-/

open Equiv Reidemeister SharedLemmas.CodeRealisation

namespace Virtual.NamedWord

/-- The position to which the virtual crossings of a list lead a strand. -/
def fall (v : List ℕ) (q : ℕ) : ℕ := v.foldl (fun q i => Equiv.swap i (i + 1) q) q

/-- The first of the virtual crossings comes first. -/
theorem fall_cons (i : ℕ) (v : List ℕ) (q : ℕ) :
    fall (i :: v) q = fall v (Equiv.swap i (i + 1) q) := rfl

/-- Every permutation of the positions is that of a word of virtual crossings. -/
theorem exists_fall_eq {n : ℕ} (π : Perm (Fin n)) :
    ∃ v : List ℕ, (∀ i ∈ v, i + 1 < n) ∧ ∀ q : Fin n, fall v q.val = (π q).val := by
  obtain ⟨v, -, hv⟩ := exists_bottom_eq π
  refine ⟨v.map fun a => a.1.val, fun i hi => ?_, fun q => ?_⟩
  · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hi
    omega
  · rw [← hv]
    clear hv
    induction v generalizing q with
    | nil => rfl
    | cons a v ih =>
      have h := ih (Braid.BraidGroup.adjSwap n a.1 q)
      rw [val_adjSwap] at h
      exact h

/-- A permutation that fixes the first position is that of a word of virtual crossings that leave
the first strand alone. -/
theorem exists_fall_eq_of_zero {n : ℕ} (π : Perm (Fin (n + 1))) (h : π 0 = 0) :
    ∃ v : List ℕ, (∀ i ∈ v, 1 ≤ i ∧ i + 1 < n + 1) ∧
      ∀ q : Fin (n + 1), fall v q.val = (π q).val := by
  obtain ⟨⟨p, π'⟩, rfl⟩ := Perm.decomposeFin.symm.surjective π
  rw [Perm.decomposeFin_symm_apply_zero] at h
  subst h
  obtain ⟨v, hv, hq⟩ := exists_fall_eq π'
  have hshift : ∀ (v : List ℕ) (q : ℕ), fall (v.map (· + 1)) (q + 1) = fall v q + 1 ∧
      fall (v.map (· + 1)) 0 = 0 := fun v => by
    induction v with
    | nil => exact fun q => ⟨rfl, rfl⟩
    | cons i v ih =>
      refine fun q => ⟨?_, ?_⟩
      · have h : Equiv.swap (i + 1) (i + 1 + 1) (q + 1) = Equiv.swap i (i + 1) q + 1 := by
          rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
          split_ifs <;> omega
        rw [List.map_cons, fall_cons, fall_cons, h, (ih _).1]
      · rw [List.map_cons, fall_cons, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), (ih q).2]
  refine ⟨v.map (· + 1), fun i hi => ?_, fun q => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hi
    have := hv a ha
    omega
  · refine Fin.cases ?_ (fun q => ?_) q
    · rw [Perm.decomposeFin_symm_apply_zero]
      exact (hshift v 0).2
    · rw [Perm.decomposeFin_symm_apply_succ, Equiv.swap_self]
      exact (hshift v q.val).1.trans (congrArg (· + 1) (hq q))

/-- Wires `Ψ` that lead the ends of `R` and the positions `N` to ends of `R` and positions can be
closed by a permutation of the positions so that from each end one comes next to the end told by
`σ`, if each position leads to an end and no wire between ends disagrees with `σ`. -/
theorem exists_closing {R N : Type*} [Finite N] (σ : Perm R) (Ψ : Perm (R ⊕ N))
    (h1 : ∀ q, ∃ r, Ψ (.inr q) = .inl r) (h2 : ∀ r r', Ψ (.inl r) = .inl r' → σ r = r') :
    ∃ π : Perm N, ∀ r q, Ψ (.inl r) = .inr q → Ψ (.inr (π q)) = .inl (σ r) := by
  have hex : ∀ q, ∃ (p : N) (r : R), Ψ (.inl r) = .inr q ∧ Ψ (.inr p) = .inl (σ r) := fun q => by
    obtain ⟨x, hx⟩ := Ψ.surjective (.inr q)
    cases x with
    | inr q' =>
      obtain ⟨r, hr⟩ := h1 q'
      exact absurd (hx.symm.trans hr) Sum.inr_ne_inl
    | inl r =>
      obtain ⟨y, hy⟩ := Ψ.surjective (.inl (σ r))
      cases y with
      | inr p => exact ⟨p, r, hx, hy⟩
      | inl r' =>
        have h := σ.injective (h2 _ _ hy)
        rw [h, hx] at hy
        exact absurd hy Sum.inr_ne_inl
  choose f r hr hf using hex
  have hinj : Function.Injective f := fun q q' h => by
    have h1 := hf q
    rw [h, hf q'] at h1
    have h2 := σ.injective (Sum.inl_injective h1)
    have h3 := hr q
    rw [← h2, hr q'] at h3
    exact (Sum.inr_injective h3).symm
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), fun r' q h => ?_⟩
  have h' : r' = r q := Sum.inl_injective (Ψ.injective (h.trans (hr q).symm))
  rw [h']
  exact hf q

variable {C : Type*} {s : C → Bool}

/-- The wires of a word with named letters: each strand that enters at a position, and each strand
that leaves a letter, leads to the letter that it meets first, or to a position at the bottom. -/
theorem exists_wires {n : ℕ} (u : List (ℕ × Option C)) (hn : ∀ a ∈ u, a.1 + 1 < n)
    (hnd : (u.filterMap Prod.snd).Nodup) :
    ∃ Ψ : Perm ((C × Bool) ⊕ Fin n),
      (∀ q, Sum.map id Fin.val (Ψ (.inr q)) = first s u q.val) ∧
      (∀ c, c ∉ u.filterMap Prod.snd → ∀ b, Ψ (.inl (c, b)) = .inl (c, b)) ∧
      ∀ (j : ℕ) (hj : j < u.length) (c : C), u[j].2 = some c →
        Sum.map id Fin.val (Ψ (.inl (c, !s c))) = first s (u.drop (j + 1)) (u[j].1 + 1) ∧
          Sum.map id Fin.val (Ψ (.inl (c, s c))) = first s (u.drop (j + 1)) u[j].1 := by
  classical
  induction u with
  | nil => exact ⟨1, fun _ => rfl, fun _ _ _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | cons a u ih =>
    obtain ⟨i, o⟩ := a
    have hi : i + 1 < n := hn (i, o) List.mem_cons_self
    have hn' : ∀ a ∈ u, a.1 + 1 < n := fun a ha => hn a (List.mem_cons_of_mem _ ha)
    have hval : ∀ q : Fin n, (Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, hi⟩ q).val =
        Equiv.swap i (i + 1) q.val := val_adjSwap ⟨i, by omega⟩
    set κ : Perm ((C × Bool) ⊕ Fin n) :=
      Equiv.swap (.inr ⟨i, by omega⟩) (.inr ⟨i + 1, hi⟩) with hκ
    have hκr : ∀ q, κ (.inr q) = .inr (Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, hi⟩ q) :=
      fun q => Sum.inr_injective.swap_apply _ _ _
    have hκl : ∀ r, κ (.inl r) = .inl r := fun r =>
      Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr
    cases o with
    | none =>
      obtain ⟨Ψ, h1, h2, h3⟩ := ih hn' hnd
      refine ⟨Ψ * κ, fun q => ?_, fun c hc b => ?_, fun j hj c hc => ?_⟩
      · rw [Perm.mul_apply, hκr, h1, hval]
        rfl
      · rw [Perm.mul_apply, hκl]
        exact h2 c hc b
      · cases j with
        | zero => exact absurd hc (by simp)
        | succ j =>
          rw [Perm.mul_apply, Perm.mul_apply, hκl, hκl]
          exact h3 j (Nat.lt_of_succ_lt_succ hj) c hc
    | some c₀ =>
      have hnd' : c₀ ∉ u.filterMap Prod.snd ∧ (u.filterMap Prod.snd).Nodup :=
        List.nodup_cons.1 hnd
      obtain ⟨Ψ, h1, h2, h3⟩ := ih hn' hnd'.2
      set τ : Perm ((C × Bool) ⊕ Fin n) := Equiv.swap (.inr ⟨i, by omega⟩) (.inl (c₀, !s c₀)) *
        Equiv.swap (.inr ⟨i + 1, hi⟩) (.inl (c₀, s c₀)) with hτ
      have hb : (c₀, !s c₀) ≠ (c₀, s c₀) := fun h => by simpa using congrArg Prod.snd h
      have hii : (⟨i, by omega⟩ : Fin n) ≠ ⟨i + 1, hi⟩ := fun h => by simpa using congrArg Fin.val h
      have t1 : τ (.inr ⟨i, by omega⟩) = .inl (c₀, !s c₀) := by
        rw [hτ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (fun h => hii (Sum.inr_injective h))
          Sum.inr_ne_inl, Equiv.swap_apply_left]
      have t2 : τ (.inr ⟨i + 1, hi⟩) = .inl (c₀, s c₀) := by
        rw [hτ, Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr
          fun h => hb (Sum.inl_injective h).symm]
      have t3 : τ (.inl (c₀, !s c₀)) = .inr ⟨i, by omega⟩ := by
        rw [hτ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr
          (fun h => hb (Sum.inl_injective h)), Equiv.swap_apply_right]
      have t4 : τ (.inl (c₀, s c₀)) = .inr ⟨i + 1, hi⟩ := by
        rw [hτ, Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne
          (fun h => hii (Sum.inr_injective h).symm) Sum.inr_ne_inl]
      have t5 : ∀ c b, c ≠ c₀ → τ (.inl (c, b)) = .inl (c, b) := fun c b hc => by
        have h : ∀ b', (.inl (c, b) : (C × Bool) ⊕ Fin n) ≠ .inl (c₀, b') := fun b' h =>
          hc (congrArg Prod.fst (Sum.inl_injective h))
        rw [hτ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (h _),
          Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr (h _)]
      have hmul : ∀ x, (Ψ * κ * τ) x = Ψ (κ (τ x)) := fun _ => rfl
      refine ⟨Ψ * κ * τ, fun q => ?_, fun c hc b => ?_, fun j hj c hc => ?_⟩
      · rw [hmul]
        by_cases hq : q.val = i
        · rw [show q = ⟨i, by omega⟩ from Fin.ext hq, t1, hκl, h2 c₀ hnd'.1, first, if_pos rfl]
          rfl
        by_cases hq' : q.val = i + 1
        · rw [show q = ⟨i + 1, hi⟩ from Fin.ext hq', t2, hκl, h2 c₀ hnd'.1, first,
            if_neg (by simp), if_pos rfl]
          rfl
        · have hqi : ∀ (k : Fin n), q.val ≠ k.val → (.inr q : (C × Bool) ⊕ Fin n) ≠ .inr k :=
            fun k hk h => hk (congrArg Fin.val (Sum.inr_injective h))
          have ht : τ (.inr q) = .inr q := by
            rw [hτ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (hqi _ hq') Sum.inr_ne_inl,
              Equiv.swap_apply_of_ne_of_ne (hqi _ hq) Sum.inr_ne_inl]
          rw [ht, hκr, h1, hval, Equiv.swap_apply_of_ne_of_ne hq hq', first, if_neg hq, if_neg hq']
      · have hc' : c ≠ c₀ ∧ c ∉ u.filterMap Prod.snd := not_or.1 (fun h => hc (List.mem_cons.2 h))
        rw [hmul, t5 c b hc'.1, hκl]
        exact h2 c hc'.2 b
      · rw [hmul, hmul]
        cases j with
        | zero =>
          have hc' : c₀ = c := Option.some.inj hc
          subst hc'
          rw [t3, t4, hκr, hκr, h1, h1, hval, hval, Equiv.swap_apply_left, Equiv.swap_apply_right]
          exact ⟨rfl, rfl⟩
        | succ j =>
          have hc' : c ≠ c₀ := fun h => hnd'.1 (List.mem_filterMap.2
            ⟨u[j]'(Nat.lt_of_succ_lt_succ hj), List.getElem_mem _, h ▸ hc⟩)
          rw [t5 _ _ hc', t5 _ _ hc', hκl, hκl]
          exact h3 j (Nat.lt_of_succ_lt_succ hj) c hc

/-- A word after another one. -/
theorem first_append (u v : List (ℕ × Option C)) (q : ℕ) :
    first s (u ++ v) q = (first s u q).elim .inl (first s v) := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨i, _ | c⟩ := a
    · exact ih _
    · show (if q = i then _ else if q = i + 1 then _ else first s (u ++ v) q) =
        (if q = i then _ else if q = i + 1 then _ else first s u q).elim _ _
      split_ifs
      · rfl
      · rfl
      · exact ih q

/-- A strand stays among the positions of the word. -/
theorem lt_of_first_eq {n : ℕ} {u : List (ℕ × Option C)} (hn : ∀ a ∈ u, a.1 + 1 < n) {p q : ℕ}
    (hp : p < n) (h : first s u p = .inr q) : q < n := by
  induction u generalizing p with
  | nil => exact (Sum.inr_injective h) ▸ hp
  | cons a u ih =>
    have hu : ∀ a ∈ u, a.1 + 1 < n := fun a ha => hn a (List.mem_cons_of_mem _ ha)
    have hi := hn a List.mem_cons_self
    obtain ⟨i, _ | c⟩ := a
    · refine ih hu ?_ h
      rw [Equiv.swap_apply_def]
      split_ifs <;> omega
    · rw [first] at h
      split_ifs at h
      exact ih hu hp h

/-- A strand that meets virtual letters alone. -/
theorem first_virtual (v : List ℕ) (q : ℕ) :
    first s (v.map fun i => (i, none)) q = .inr (fall v q) := by
  induction v generalizing q with
  | nil => rfl
  | cons i v ih => exact ih _

/-- A word in which each crossing of the code `G` is the name of one letter, each strand meets a
named letter, and passages that follow each other on a strand do so in `G`, can be closed by a
permutation of its positions so that passages follow each other as in `G`. -/
theorem exists_closing_perm {G : GaussCode C} {n : ℕ} {u : List (ℕ × Option C)}
    (hn : ∀ a ∈ u, a.1 + 1 < n) (hnd : (u.filterMap Prod.snd).Nodup)
    (hall : ∀ c, c ∈ u.filterMap Prod.snd) (hmeet : ∀ q < n, ∃ r, first G.sgn u q = .inl r)
    (hfit : ∀ (j : ℕ) (hj : j < u.length) (c : C), u[j].2 = some c → ∀ r,
      (first G.sgn (u.drop (j + 1)) (u[j].1 + 1) = .inl r → G.nxt (c, !G.sgn c) = r) ∧
        (first G.sgn (u.drop (j + 1)) u[j].1 = .inl r → G.nxt (c, G.sgn c) = r)) :
    ∃ π : Perm (Fin n), (∀ (j : ℕ) (hj : j < u.length) (c : C), u[j].2 = some c → ∀ q : Fin n,
      (first G.sgn (u.drop (j + 1)) (u[j].1 + 1) = .inr q.val →
          first G.sgn u (π q).val = .inl (G.nxt (c, !G.sgn c))) ∧
        (first G.sgn (u.drop (j + 1)) u[j].1 = .inr q.val →
          first G.sgn u (π q).val = .inl (G.nxt (c, G.sgn c)))) ∧
      ∀ q q' : Fin n, first G.sgn u q.val = first G.sgn u q'.val → q = q' := by
  obtain ⟨Ψ, h1, -, h3⟩ := exists_wires (s := G.sgn) u hn hnd
  have hmap : Function.Injective
      (Sum.map id Fin.val : (C × Bool) ⊕ Fin n → (C × Bool) ⊕ ℕ) :=
    Function.injective_id.sumMap Fin.val_injective
  obtain ⟨π, hπ⟩ := exists_closing G.nxt Ψ
    (fun q => by
      obtain ⟨r, hr⟩ := hmeet q.val q.isLt
      exact ⟨r, hmap ((h1 q).trans hr)⟩)
    fun r r' h => by
      obtain ⟨c, b⟩ := r
      obtain ⟨a, ha, hc⟩ := List.mem_filterMap.1 (hall c)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      by_cases hb : b = G.sgn c
      · subst hb
        refine (hfit j hj c hc r').2 ?_
        rw [← (h3 j hj c hc).2, h]
        rfl
      · rw [Bool.eq_not.2 hb] at h ⊢
        refine (hfit j hj c hc r').1 ?_
        rw [← (h3 j hj c hc).1, h]
        rfl
  refine ⟨π, fun j hj c hc q => ⟨fun h => ?_, fun h => ?_⟩, fun q q' h => ?_⟩
  · rw [← h1, hπ _ q (hmap ((h3 j hj c hc).1.trans h))]
    rfl
  · rw [← h1, hπ _ q (hmap ((h3 j hj c hc).2.trans h))]
    rfl
  · exact Sum.inr_injective (Ψ.injective (hmap ((h1 q).trans (h.trans (h1 q').symm))))

/-- A word in which each crossing of the code `G` is the name of one letter, each strand meets a
named letter, and passages that follow each other on a strand do so in `G`, followed by virtual
letters that close it as in `G`, has a closure with the code `G`. -/
theorem exists_realisation_of_fall [Nonempty C] {G : GaussCode C} {n : ℕ} {u : List (ℕ × Option C)}
    (hn : ∀ a ∈ u, a.1 + 1 < n) (hnd : (u.filterMap Prod.snd).Nodup)
    (hall : ∀ c, c ∈ u.filterMap Prod.snd) (hmeet : ∀ q < n, ∃ r, first G.sgn u q = .inl r)
    (hfit : ∀ (j : ℕ) (hj : j < u.length) (c : C), u[j].2 = some c → ∀ r,
      (first G.sgn (u.drop (j + 1)) (u[j].1 + 1) = .inl r → G.nxt (c, !G.sgn c) = r) ∧
        (first G.sgn (u.drop (j + 1)) u[j].1 = .inl r → G.nxt (c, G.sgn c) = r))
    {π : Perm (Fin n)} (hπ : ∀ (j : ℕ) (hj : j < u.length) (c : C), u[j].2 = some c → ∀ q : Fin n,
      (first G.sgn (u.drop (j + 1)) (u[j].1 + 1) = .inr q.val →
          first G.sgn u (π q).val = .inl (G.nxt (c, !G.sgn c))) ∧
        (first G.sgn (u.drop (j + 1)) u[j].1 = .inr q.val →
          first G.sgn u (π q).val = .inl (G.nxt (c, G.sgn c))))
    {v : List ℕ} (hv : ∀ i ∈ v, i + 1 < n) (hfall : ∀ q : Fin n, fall v q.val = (π q).val) :
    ∃ (hL : ∀ a ∈ u ++ v.map fun i => (i, none), a.1 + 1 < n)
      (e : C ≃ (picture G.sgn (u ++ v.map fun i => (i, none)) hL G.loops).ClassicalCrossing),
      Arrow.diagramCode (picture G.sgn (u ++ v.map fun i => (i, none)) hL G.loops) = G.map e ∧
        ∀ (j : ℕ) (hj : j < u.length) (c : C), u[j].2 = some c → (e c).1.val = j := by
  choose! top htop using hmeet
  have hnone : (v.map fun i => ((i, none) : ℕ × Option C)).filterMap Prod.snd = [] := by
    simp [List.filterMap_map]
  have hL : ∀ a ∈ u ++ v.map fun i => ((i, none) : ℕ × Option C), a.1 + 1 < n := fun a ha => by
    rcases List.mem_append.1 ha with ha | ha
    · exact hn a ha
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
      exact hv i hi
  have hget : ∀ (j : ℕ) (hj : j < (u ++ v.map fun i => ((i, none) : ℕ × Option C)).length) (c : C),
      (u ++ v.map fun i => ((i, none) : ℕ × Option C))[j].2 = some c →
        ∃ hj' : j < u.length, (u ++ v.map fun i => ((i, none) : ℕ × Option C))[j] = u[j] :=
    fun j hj c hc => by
      by_cases hj' : j < u.length
      · exact ⟨hj', List.getElem_append_left hj'⟩
      · rw [List.getElem_append_right (not_lt.1 hj'), List.getElem_map] at hc
        exact absurd hc (by simp)
  obtain ⟨e, he, hidx⟩ := exists_diagramCode_picture (G := G) (top := top) hL
    (by rw [List.filterMap_append, hnone, List.append_nil]; exact hnd)
    (by rw [List.filterMap_append, hnone, List.append_nil]; exact hall)
    (fun a ha q hq => by
      rw [first_append, htop q (by have := hL a ha; omega)]
      rfl)
    fun j hj c hc => by
      obtain ⟨hj', h⟩ := hget j hj c hc
      rw [h] at hc ⊢
      rw [List.drop_append_of_le_length hj']
      have key : ∀ p < n, ∀ t : C × Bool,
          (∀ r, first G.sgn (u.drop (j + 1)) p = .inl r → t = r) →
          (∀ q : Fin n, first G.sgn (u.drop (j + 1)) p = .inr q.val →
            first G.sgn u (π q).val = .inl t) →
          next G.sgn top (u.drop (j + 1) ++ v.map fun i => (i, none)) p = t := by
        intro p hp t h1 h2
        unfold next
        rw [first_append]
        cases hf : first G.sgn (u.drop (j + 1)) p with
        | inl r => exact (h1 r hf).symm
        | inr q =>
          have hq : q < n := lt_of_first_eq (fun a ha => hn a (List.mem_of_mem_drop ha)) hp hf
          have h3 := h2 ⟨q, hq⟩ hf
          rw [htop _ (π ⟨q, hq⟩).isLt, ← hfall] at h3
          rw [Sum.elim_inr, first_virtual]
          exact Sum.inl_injective h3
      have hlt := hn u[j] (List.getElem_mem hj')
      exact ⟨key _ hlt _ (fun r => (hfit j hj' c hc r).1) fun q => (hπ j hj' c hc q).1,
        key _ (by omega) _ (fun r => (hfit j hj' c hc r).2) fun q => (hπ j hj' c hc q).2⟩
  refine ⟨hL, e, he, fun j hj c hc => hidx j (by simp; omega) c ?_⟩
  rw [List.getElem_append_left hj]
  exact hc

/-- **Realisation of a code with a given first part.**  A word in which each crossing of the code
`G` is the name of one letter, each strand meets a named letter, and passages that follow each other
on a strand do so in `G`, can be followed by virtual letters so that its closure has the code `G`.
If the strand that arrives at the bottom on the left then goes on as in `G` when it runs around the
closure, the virtual letters can leave the first position alone. -/
theorem exists_realisation [Nonempty C] {G : GaussCode C} {n : ℕ} {u : List (ℕ × Option C)}
    (hn : ∀ a ∈ u, a.1 + 1 < n) (hnd : (u.filterMap Prod.snd).Nodup)
    (hall : ∀ c, c ∈ u.filterMap Prod.snd) (hmeet : ∀ q < n, ∃ r, first G.sgn u q = .inl r)
    (hfit : ∀ (j : ℕ) (hj : j < u.length) (c : C), u[j].2 = some c → ∀ r,
      (first G.sgn (u.drop (j + 1)) (u[j].1 + 1) = .inl r → G.nxt (c, !G.sgn c) = r) ∧
        (first G.sgn (u.drop (j + 1)) u[j].1 = .inl r → G.nxt (c, G.sgn c) = r)) :
    ∃ (v : List ℕ) (hL : ∀ a ∈ u ++ v.map fun i => (i, none), a.1 + 1 < n)
      (e : C ≃ (picture G.sgn (u ++ v.map fun i => (i, none)) hL G.loops).ClassicalCrossing),
      Arrow.diagramCode (picture G.sgn (u ++ v.map fun i => (i, none)) hL G.loops) = G.map e ∧
        (∀ (j : ℕ) (hj : j < u.length) (c : C), u[j].2 = some c → (e c).1.val = j) ∧
          ((∃ (j : ℕ) (hj : j < u.length) (c : C), u[j].2 = some c ∧
            first G.sgn (u.drop (j + 1)) u[j].1 = .inr 0 ∧
              first G.sgn u 0 = .inl (G.nxt (c, G.sgn c))) → ∀ i ∈ v, 1 ≤ i) := by
  obtain ⟨π, hπ, hinj⟩ := exists_closing_perm hn hnd hall hmeet hfit
  obtain ⟨v, hv, hfall, hzero⟩ : ∃ v : List ℕ, (∀ i ∈ v, i + 1 < n) ∧
      (∀ q : Fin n, fall v q.val = (π q).val) ∧
        ((∃ (j : ℕ) (hj : j < u.length) (c : C), u[j].2 = some c ∧
          first G.sgn (u.drop (j + 1)) u[j].1 = .inr 0 ∧
            first G.sgn u 0 = .inl (G.nxt (c, G.sgn c))) → ∀ i ∈ v, 1 ≤ i) := by
    by_cases h : ∃ (j : ℕ) (hj : j < u.length) (c : C), u[j].2 = some c ∧
        first G.sgn (u.drop (j + 1)) u[j].1 = .inr 0 ∧ first G.sgn u 0 = .inl (G.nxt (c, G.sgn c))
    · obtain ⟨j, hj, c, hc, h1, h2⟩ := id h
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 :=
        ⟨n - 1, by have := hn u[j] (List.getElem_mem hj); omega⟩
      have h0 : π 0 = 0 := hinj _ _ (((hπ j hj c hc 0).2 h1).trans h2.symm)
      obtain ⟨v, hv, hq⟩ := exists_fall_eq_of_zero π h0
      exact ⟨v, fun i hi => (hv i hi).2, hq, fun _ i hi => (hv i hi).1⟩
    · obtain ⟨v, hv, hq⟩ := exists_fall_eq π
      exact ⟨v, hv, hq, fun h' => absurd h' h⟩
  obtain ⟨hL, e, he, hidx⟩ := exists_realisation_of_fall hn hnd hall hmeet hfit hπ hv hfall
  exact ⟨v, hL, e, he, hidx, hzero⟩

end Virtual.NamedWord
