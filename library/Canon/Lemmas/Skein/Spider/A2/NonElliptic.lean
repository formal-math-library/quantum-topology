/-
Grown A2 webs have no loop, bigon or square.
-/
import Canon.Lemmas.Skein.Spider.A2.Spanning

/-!
# Grown webs are non-elliptic

With natural weights a loop is three times nothing, a bigon twice a strand and a square the sum
of its two pairings. As coefficients cannot cancel, the leading state of a grown web forces all
webs in such a sum to be grown webs of the same path, so to have as many vertices.

## Main results

* `Skein.A2Layers.Grow.not_reducible`: a grown web has no bigon and no square.
* `Skein.A2Layers.Grow.not_loop`: a grown web has no loop.
-/

noncomputable section

namespace Skein.A2Layers

open Finsupp

/-- A bigon counts twice. -/
theorem amp_bigon_unit (x : Bool) (j : Fin 3) :
    amp unitWeights (fork 0 x ++ join 0 x) (single [(!x, j)] 1) = 2 • single [(!x, j)] 1 := by
  rw [amp_append, amp_fork]
  cases x <;> fin_cases j <;>
    simp [Fin.sum_univ_three, unitWeights, amp_join, map_add, smul_single] <;>
    (simp only [← single_add])

/-- A square counts as the sum of the two pairings. -/
theorem amp_square_unit (x : Bool) (c d : Fin 3) :
    amp unitWeights (hPiece 0 x ++ hPiece 0 (!x)) (single [(!x, c), (x, d)] 1) =
      single [(!x, c), (x, d)] 1 +
        amp unitWeights [(0, .cap (!x)), (0, .cup (!x))] (single [(!x, c), (x, d)] 1) := by
  have h : ∀ a b : Fin 3, amp unitWeights (hPiece 0 (!x)) (single [(x, a), (!x, b)] 1) =
      ∑ a' : Fin 3, ∑ r : Fin 3, ∑ b' : Fin 3, single [(!x, a'), (x, b')]
        (unitWeights.vert (!x) a' r a.rev * unitWeights.cap (!x) a.rev *
          (unitWeights.vert x r.rev b' b.rev *
            (unitWeights.cap x b.rev * unitWeights.cap (!x) r))) := fun a b => by
    have := amp_hPiece unitWeights (!x) a b
    simpa only [Bool.not_not] using this
  rw [amp_append, amp_hPiece]
  cases x <;> fin_cases c <;> fin_cases d <;>
    simp [Fin.sum_univ_three, unitWeights, map_add, amp_cons_single, stepAt, loc, Kind.dom,
      mapDomain_add, mapDomain_single] at h ⊢ <;>
    simp [h] <;> abel

/-- A state in a sum with natural coefficients is a state of a summand whose states all occur. -/
theorem exists_of_mem_span {S : Set (List End →₀ ℕ)} {f : List End →₀ ℕ}
    (hf : f ∈ Submodule.span ℕ S) :
    ∀ τ ∈ f.support, ∃ s ∈ S, τ ∈ s.support ∧ s.support ⊆ f.support := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact fun τ hτ => ⟨x, hx, hτ, subset_rfl⟩
  | zero => simp
  | add x y _ _ hx hy =>
    classical
    intro τ hτ
    have hxy : (x + y).support = x.support ∪ y.support := by
      ext z
      simp only [mem_support_iff, Finset.mem_union, Finsupp.add_apply]
      omega
    rw [hxy, Finset.mem_union] at hτ
    rw [hxy]
    rcases hτ with hτ | hτ
    · obtain ⟨s, hs, h₁, h₂⟩ := hx τ hτ
      exact ⟨s, hs, h₁, h₂.trans Finset.subset_union_left⟩
    · obtain ⟨s, hs, h₁, h₂⟩ := hy τ hτ
      exact ⟨s, hs, h₁, h₂.trans Finset.subset_union_right⟩
  | smul c x _ hx =>
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · rw [support_smul_eq hc]
      exact hx

/-- The natural state sum of layers above a given list, as a sum over the states of the list. -/
theorem amp_unit_congr {p : List Layer} {w : List Bool} (hp : exec [] p = some w)
    {A B : List Layer} (r : ℕ) {C : List Layer}
    (h : ∀ τ, letters τ = w → amp unitWeights A (single τ 1) =
      amp unitWeights B (single τ 1) + r • amp unitWeights C (single τ 1)) :
    amp unitWeights A (amp unitWeights p (single [] 1)) =
      amp unitWeights B (amp unitWeights p (single [] 1)) +
        r • amp unitWeights C (amp unitWeights p (single [] 1)) := by
  rw [amp_eq_sum, amp_eq_sum _ B, amp_eq_sum _ C, smul_sum, ← Finsupp.sum_add]
  refine Finsupp.sum_congr fun τ hτ => ?_
  have hw : letters τ = w :=
    Option.some.inj ((letters_of_mem_support _ hτ).symm.trans hp)
  rw [h τ hw, smul_add, smul_comm]

/-- A bigon or square in natural weights has fewer vertices. -/
theorem amp_bad_mem_span {p q : List Layer} {u v d B : List _} {w : List Bool} (hB : Bad d B)
    (hp : exec [] p = some (u ++ d ++ v)) (hq : exec (u ++ d ++ v) q = some w) :
    amp unitWeights (p ++ shift u.length B ++ q) (single [] 1) ∈
      Submodule.span ℕ ((fun l => amp unitWeights l (single [] 1)) ''
        {l | exec [] l = some w ∧ vertices l < vertices (p ++ shift u.length B ++ q)}) := by
  have hpq : exec [] (p ++ q) = some w := by rw [exec_append, hp]; exact hq
  cases hB with
  | bigon x =>
    have e := amp_unit_congr hp (A := shift u.length (fork 0 x ++ join 0 x)) (B := []) 1 (C := [])
      fun τ hτ => by
        obtain ⟨a, b, c, rfl, ha, hb, -⟩ := exists_of_letters_eq hτ
        obtain ⟨⟨y, j⟩, rfl⟩ : ∃ e, b = [e] :=
          List.length_eq_one_iff.1 (by simpa using congrArg List.length hb)
        obtain rfl : y = !x := by simpa using hb
        rw [show u.length = a.length by simp [← ha],
          amp_shift _ (t := [!x]) (by cases x <;> rfl), amp_bigon_unit]
        simp [mapDomain_single, two_smul, ← single_add]
    rw [amp_append, amp_append, e, map_add, map_nsmul, one_smul, amp_nil, ← amp_append]
    exact add_mem (Submodule.subset_span ⟨p ++ q, ⟨hpq, by simp⟩, rfl⟩)
      (Submodule.subset_span ⟨p ++ q, ⟨hpq, by simp⟩, rfl⟩)
  | square x =>
    have hcc : exec [!x, x] [(0, .cap (!x)), (0, .cup (!x))] = some [!x, x] := by
      cases x <;> rfl
    have e := amp_unit_congr hp (A := shift u.length (hPiece 0 x ++ hPiece 0 (!x))) (B := []) 1
      (C := shift u.length [(0, .cap (!x)), (0, .cup (!x))]) fun τ hτ => by
        obtain ⟨a, b, c, rfl, ha, hb, -⟩ := exists_of_letters_eq hτ
        obtain ⟨⟨y, i⟩, ⟨z, j⟩, rfl⟩ : ∃ e f, b = [e, f] :=
          List.length_eq_two.1 (by simpa using congrArg List.length hb)
        obtain ⟨rfl, rfl⟩ : y = (!x) ∧ z = x := by simpa using hb
        rw [show u.length = a.length by simp [← ha],
          amp_shift _ (t := [!z, z]) (by cases z <;> rfl), amp_square_unit,
          amp_shift _ (t := [!z, z]) (by simpa using hcc)]
        simp [mapDomain_add, mapDomain_single]
    rw [amp_append, amp_append, e, map_add, map_nsmul, one_smul, amp_nil, ← amp_append,
      ← amp_append, ← amp_append]
    refine add_mem (Submodule.subset_span ⟨p ++ q, ⟨hpq, by simp⟩, rfl⟩)
      (Submodule.subset_span ⟨_, ⟨?_, ?_⟩, rfl⟩)
    · rw [exec_append, hp, Option.bind_some, exec_append, exec_shift hcc u v]
      exact hq
    · simp only [vertices_append, vertices_shift, vertices_hPiece]
      simp [vertices, Kind.vertices]

/-- A grown web has no bigon and no square. -/
theorem Grow.not_reducible {π : List End} {g : List Layer} (h : Grow π g) :
    ¬ Reducible [] g := by
  rintro ⟨u, v, d, B, p, q, hB, hp, hi⟩
  have hl := hi.exec_eq.symm.trans h.exec_eq
  have hq : exec (u ++ d ++ v) q = some (letters π) := by
    rw [exec_append, exec_append, hp, Option.bind_some, exec_shift hB.exec_eq u v,
      Option.bind_some] at hl
    exact hl
  have hs : amp unitWeights g (single [] 1) ∈ Submodule.span ℕ
      ((fun l => amp unitWeights l (single [] 1)) ''
        {g' | (∃ ρ, Grow ρ g') ∧ exec [] g' = some (letters π) ∧ vertices g' < vertices g}) := by
    rw [hi.amp_eq unitWeights (σ := []) rfl]
    refine Submodule.span_le.2 ?_ (amp_bad_mem_span hB hp hq)
    rintro _ ⟨l, ⟨hl₁, hl₂⟩, rfl⟩
    refine Submodule.span_mono ?_ (mem_span_grown (fun l => amp unitWeights l (single [] 1))
      (fun _ _ _ hi => hi.amp_eq _ rfl) ?_ (fun _ _ _ _ _ _ hB hp hq => amp_bad_mem_span hB hp hq)
      l hl₁)
    · rintro _ ⟨g', ⟨a, b, c⟩, rfl⟩
      exact ⟨g', ⟨a, b, by rw [hi.vertices_eq]; omega⟩, rfl⟩
    · intro p q u v x hp _
      obtain ⟨c, -, hc⟩ := (Erase.erase p x q hp).exists_amp_eq (σ := []) rfl
      exact Submodule.mem_span_singleton.2 ⟨c, hc.symm⟩
  obtain ⟨_, ⟨g', ⟨⟨ρ, hρ⟩, he, hlt⟩, rfl⟩, hπ, hsub⟩ :=
    exists_of_mem_span hs π (h.mem_support unitWeights)
  have b₁ := hρ.below_path unitWeights hπ
  have b₂ := h.below_path unitWeights (hsub (hρ.mem_support unitWeights))
  have hl' : letters π = letters ρ := Option.some.inj (he.symm.trans hρ.exec_eq)
  obtain rfl := b₂.antisymm hl' (by simpa using b₁)
  exact absurd (h.iso hρ).vertices_eq (by omega)

/-- A grown web has no loop. -/
theorem Grow.not_loop {π : List End} {g p q : List Layer} (h : Grow π g) {u v : List Bool}
    {x : Bool} (hp : exec [] p = some (u ++ v)) :
    ¬ Iso [] g (p ++ shift u.length (loopWeb x) ++ q) := by
  intro hi
  have e : amp unitWeights g (single [] 1) =
      3 • amp unitWeights (p ++ q) (single [] 1) := by
    rw [hi.amp_eq unitWeights (σ := []) rfl, amp_append, amp_append, amp_append, ← map_nsmul]
    congr 1
    rw [amp_eq_sum]
    conv_rhs => rw [← Finsupp.sum_single (amp unitWeights p (single [] 1)), Finsupp.smul_sum]
    refine Finsupp.sum_congr fun τ hτ => ?_
    obtain ⟨a, c, rfl, ha, -⟩ := List.map_eq_append_iff.1
      (Option.some.inj ((letters_of_mem_support _ hτ).symm.trans hp))
    rw [show u.length = a.length by simp [← ha],
      show shift a.length (loopWeb x) = [(a.length, .cup x), (a.length, .cap x)] by
        simp [shift, loopWeb],
      amp_loop]
    simp [loopVal, unitWeights, smul_single, mul_comm]
  have h1 := Nat.isUnit_iff.1 (h.isUnit_coeff unitWeights)
  rw [e, Finsupp.smul_apply, smul_eq_mul] at h1
  omega

end Skein.A2Layers
