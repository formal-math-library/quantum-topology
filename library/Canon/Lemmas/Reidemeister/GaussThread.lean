/-
Kinks of a signed Gauss code whose loop is threaded by other strands.
-/
import Canon.Lemmas.Reidemeister.GaussMoves

/-!
# Threaded kinks of signed Gauss codes

When an edge of a polygon is folded back across its neighbour, a kink appears in the shadow whose
loop is crossed by every strand that crossed the folded edge.  On the level of signed Gauss codes
this is a *threaded kink*: the passages met along the loop from one passage of a crossing `X` to
the other are `u₁, …, uₖ, uₖ', …, u₁'`, where `uᵢ` and `uᵢ'` are the passages of the loop through
its two crossings with the `i`-th through strand.  The outermost through strand bounds a triangle
with the two strands at `X`; the triangle move pushes it off the loop, and after `k` triangle
moves a plain kink is left.

* `Reidemeister.skipPoint_conj`, `Reidemeister.skipPoint_swap_mul_mul_swap`: removing a point from
  a cycle commutes with renaming, and does not see an exchange of the point with a neighbour.
* `Reidemeister.GaussCode.conj`: a signed Gauss code with its passages renamed.
* `Reidemeister.GaussCode.IsThreadedKink`: threaded kinks.
* `Reidemeister.GaussCode.IsThreadedKink.step`: the triangle move at the outermost through strand.
-/

namespace Reidemeister

/-! ### Removing points and renaming -/

/-- Removing a point from a cycle commutes with renaming the points. -/
theorem skipPoint_conj {α : Type*} [DecidableEq α] (π σ : Equiv.Perm α) (q : α) :
    skipPoint (π * σ * π⁻¹) (π q) = π * skipPoint σ q * π⁻¹ := by
  unfold skipPoint
  have h : (π * σ * π⁻¹) (π q) = π (σ q) := by simp
  rw [h, Equiv.swap_apply_apply]
  group

/-- If the points `q` and `a` are neighbours on a cycle of `σ`, then exchanging them and removing
`q` is the same as removing `q`. -/
theorem skipPoint_swap_mul_mul_swap {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) {q a : α}
    (h : σ q = a ∨ σ a = q) :
    skipPoint (Equiv.swap q a * σ * Equiv.swap q a) q = skipPoint σ q := by
  have h1 : skipPoint (Equiv.swap q a * σ * Equiv.swap q a) q =
      Equiv.swap q a * skipPoint σ a * Equiv.swap q a := by
    have h2 := skipPoint_conj (Equiv.swap q a) σ a
    rw [Equiv.swap_inv, Equiv.swap_apply_right] at h2
    exact h2
  rw [h1]
  unfold skipPoint
  rcases h with h | h
  · have h3 : Equiv.swap a (σ a) = σ * Equiv.swap q a * σ⁻¹ := by
      rw [← Equiv.swap_apply_apply, h]
    rw [h, h3]
    have h4 : Equiv.swap q a * Equiv.swap q a = 1 := Equiv.swap_mul_self q a
    calc Equiv.swap q a * (σ * Equiv.swap q a * σ⁻¹ * σ) * Equiv.swap q a
        = Equiv.swap q a * σ * (Equiv.swap q a * Equiv.swap q a) := by group
      _ = Equiv.swap q a * σ := by rw [h4, mul_one]
  · have h3 : Equiv.swap q (σ q) = σ * Equiv.swap q a * σ⁻¹ := by
      rw [← Equiv.swap_apply_apply, h, Equiv.swap_comm]
    rw [h, h3, Equiv.swap_comm a q]
    have h4 : Equiv.swap q a * Equiv.swap q a = 1 := Equiv.swap_mul_self q a
    calc Equiv.swap q a * (Equiv.swap q a * σ) * Equiv.swap q a
        = (Equiv.swap q a * Equiv.swap q a) * σ * Equiv.swap q a := by group
      _ = σ * Equiv.swap q a * σ⁻¹ * σ := by rw [h4]; group

/-- Removing two points from the cycles of a permutation does not see an exchange of each of
them with a neighbour. -/
theorem skipTwo_swap_mul_swap {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) {q₁ a₁ q₂ a₂ : α}
    (hnd : [q₁, a₁, q₂, a₂].Nodup) (h₁ : σ q₁ = a₁ ∨ σ a₁ = q₁) (h₂ : σ q₂ = a₂ ∨ σ a₂ = q₂) :
    skipTwo (Equiv.swap q₁ a₁ * Equiv.swap q₂ a₂ * σ * Equiv.swap q₂ a₂ * Equiv.swap q₁ a₁)
      q₁ q₂ = skipTwo σ q₁ q₂ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩ := hnd
  have e1 : Equiv.swap q₂ a₂ q₁ = q₁ := Equiv.swap_apply_of_ne_of_ne h13 h14
  have e2 : Equiv.swap q₂ a₂ a₁ = a₁ := Equiv.swap_apply_of_ne_of_ne h23 h24
  have hassoc : Equiv.swap q₁ a₁ * Equiv.swap q₂ a₂ * σ * Equiv.swap q₂ a₂ * Equiv.swap q₁ a₁ =
      Equiv.swap q₁ a₁ * (Equiv.swap q₂ a₂ * σ * Equiv.swap q₂ a₂) * Equiv.swap q₁ a₁ := by
    group
  have step1 : skipPoint (Equiv.swap q₁ a₁ * (Equiv.swap q₂ a₂ * σ * Equiv.swap q₂ a₂) *
      Equiv.swap q₁ a₁) q₁ = skipPoint (Equiv.swap q₂ a₂ * σ * Equiv.swap q₂ a₂) q₁ := by
    refine skipPoint_swap_mul_mul_swap _ ?_
    rcases h₁ with h | h
    · left
      simp [e1, e2, h]
    · right
      simp [e1, e2, h]
  have step2 : skipPoint (Equiv.swap q₂ a₂ * σ * Equiv.swap q₂ a₂) q₁ =
      Equiv.swap q₂ a₂ * skipPoint σ q₁ * Equiv.swap q₂ a₂ := by
    have h := skipPoint_conj (Equiv.swap q₂ a₂) σ q₁
    rw [Equiv.swap_inv, e1] at h
    exact h
  have step3 : skipPoint (Equiv.swap q₂ a₂ * skipPoint σ q₁ * Equiv.swap q₂ a₂) q₂ =
      skipPoint (skipPoint σ q₁) q₂ := by
    refine skipPoint_swap_mul_mul_swap _ ?_
    rcases h₂ with h | h
    · left
      rw [skipPoint_apply_of_ne σ (by rw [h]; exact fun h' => h14 h'.symm)
        (fun h' => h13 h'.symm), h]
    · right
      rw [skipPoint_apply_of_ne σ (by rw [h]; exact fun h' => h13 h'.symm)
        (fun h' => h14 h'.symm), h]
  unfold skipTwo
  rw [hassoc, step1, step2, step3]

/-- Removing two points from the cycles of a permutation commutes with a renaming that fixes the
two points. -/
theorem skipTwo_conj {α : Type*} [DecidableEq α] (π σ : Equiv.Perm α) {q q' : α} (hq : π q = q)
    (hq' : π q' = q') : skipTwo (π * σ * π⁻¹) q q' = π * skipTwo σ q q' * π⁻¹ := by
  unfold skipTwo
  have h1 := skipPoint_conj π σ q
  rw [hq] at h1
  have h2 := skipPoint_conj π (skipPoint σ q) q'
  rw [hq'] at h2
  rw [h1, h2]

namespace GaussCode

variable {C : Type*}

/-! ### Renaming passages -/

/-- The signed Gauss code `G` with its passages renamed by the permutation `ρ`: the successor
permutation is conjugated by `ρ`, the signs and the number of components without crossings are
kept. -/
def conj (G : GaussCode C) (ρ : Equiv.Perm (C × Bool)) : GaussCode C where
  nxt := ρ * G.nxt * ρ⁻¹
  sgn := G.sgn
  loops := G.loops

/-- Conjugating the successor permutation keeps the signs. -/
@[simp] theorem conj_sgn (G : GaussCode C) (ρ : Equiv.Perm (C × Bool)) :
    (G.conj ρ).sgn = G.sgn := rfl

/-- Conjugating the successor permutation keeps the number of components without crossings. -/
@[simp] theorem conj_loops (G : GaussCode C) (ρ : Equiv.Perm (C × Bool)) :
    (G.conj ρ).loops = G.loops := rfl

/-- The successor permutation of a conjugated signed Gauss code. -/
theorem conj_nxt (G : GaussCode C) (ρ : Equiv.Perm (C × Bool)) :
    (G.conj ρ).nxt = ρ * G.nxt * ρ⁻¹ := rfl

/-- Conjugating by the identity changes nothing. -/
theorem conj_one (G : GaussCode C) : G.conj 1 = G := by
  refine GaussCode.ext ?_ rfl rfl
  rw [conj_nxt]
  group

/-- Conjugating twice is conjugating by the product. -/
theorem conj_conj (G : GaussCode C) (ρ ρ' : Equiv.Perm (C × Bool)) :
    (G.conj ρ).conj ρ' = G.conj (ρ' * ρ) := by
  refine GaussCode.ext ?_ rfl rfl
  rw [conj_nxt, conj_nxt, conj_nxt]
  group

/-- The successor of a passage in a conjugated signed Gauss code. -/
theorem conj_nxt_apply (G : GaussCode C) (ρ : Equiv.Perm (C × Bool)) (p : C × Bool) :
    (G.conj ρ).nxt p = ρ (G.nxt (ρ⁻¹ p)) := rfl

/-- A passage that is fixed by `ρ`, and whose successor is fixed by `ρ`, has the same successor
after the renaming by `ρ`. -/
theorem conj_nxt_apply_of_fixed (G : GaussCode C) (ρ : Equiv.Perm (C × Bool)) {p : C × Bool}
    (h1 : ρ p = p) (h2 : ρ (G.nxt p) = G.nxt p) : (G.conj ρ).nxt p = G.nxt p := by
  have h3 : ρ⁻¹ p = p := by
    rw [Equiv.Perm.inv_eq_iff_eq]
    exact h1.symm
  rw [conj_nxt, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h3, h2]

/-- The triangle move is the renaming of the passages by the exchange of passages at the
triangle. -/
theorem triangleFlip_eq_conj [DecidableEq C] (G : GaussCode C) {x y z : C} (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) : G.triangleFlip x y z = G.conj (triangleSwap x y z) := by
  refine GaussCode.ext ?_ rfl rfl
  rw [conj_nxt, triangleSwap_inv hxy hxz hyz]
  rfl

/-! ### Threaded kinks -/

/-- The passage of the other strand through the same crossing. -/
def otherPassage (p : C × Bool) : C × Bool := (p.1, !p.2)

/-- The other passage lies at the same crossing. -/
@[simp] theorem otherPassage_fst (p : C × Bool) : (otherPassage p).1 = p.1 := rfl

/-- Along the component, the passages strictly between the passages `s` and `e` are those of the
pairs of the list, nested: the first passages of the pairs in the order of the list, and then the
second passages in the opposite order. -/
def IsThread (G : GaussCode C) : C × Bool → C × Bool → List ((C × Bool) × (C × Bool)) → Prop
  | s, e, [] => G.nxt s = e
  | s, e, p :: l => G.nxt s = p.1 ∧ G.nxt p.2 = e ∧ G.IsThread p.1 p.2 l

/-- The pair `p` of passages of a loop that starts at the passage `(X, b)` and ends at the other
passage of `X` lies on a through strand: the other passages at the two crossings follow each
other, in one order or the other; the heights of the start of the loop, the end of the loop and
the through strand are not cyclically ordered; the through strand is crossed by the two branches
of the loop from opposite sides, and the first branch crosses it as the sign of `X` tells. -/
def IsThrough (G : GaussCode C) (X : C) (b : Bool) (p : (C × Bool) × (C × Bool)) : Prop :=
  ∃ dH : Bool,
    (if dH then G.nxt (otherPassage p.2) = otherPassage p.1
      else G.nxt (otherPassage p.1) = otherPassage p.2) ∧
    ¬ (b = true ∧ p.1.2 = false ∧ p.2.2 = true) ∧
    ¬ (b = false ∧ p.1.2 = true ∧ p.2.2 = false) ∧
    (G.sgn p.1.1 == G.sgn p.2.1) = (p.1.2 != p.2.2) ∧
    (G.sgn X == G.sgn p.1.1) = ((b == p.1.2) == dH)

/-- The crossings of the pairs of passages of a list. -/
def threadCrossings (l : List ((C × Bool) × (C × Bool))) : List C :=
  l.flatMap fun p => [p.1.1, p.2.1]

/-- The crossing `X` is a threaded kink of the signed Gauss code `G`: along the component, the
passages between the passage `(X, b)` and the other passage of `X` are those of the pairs of the
list `l`, nested; the crossings involved are different; and every pair lies on a through
strand. -/
def IsThreadedKink (G : GaussCode C) (X : C) (b : Bool) (l : List ((C × Bool) × (C × Bool))) :
    Prop :=
  G.IsThread (X, b) (X, !b) l ∧ (X :: threadCrossings l).Nodup ∧ ∀ p ∈ l, G.IsThrough X b p

/-- A nested chain of passages is kept by a renaming that fixes its passages. -/
theorem IsThread.conj {G : GaussCode C} {ρ : Equiv.Perm (C × Bool)} {s e : C × Bool}
    {l : List ((C × Bool) × (C × Bool))} (h : G.IsThread s e l) (hs : ρ s = s) (he : ρ e = e)
    (hl : ∀ p ∈ l, ρ p.1 = p.1 ∧ ρ p.2 = p.2) : (G.conj ρ).IsThread s e l := by
  induction l generalizing s e with
  | nil =>
    have h' : G.nxt s = e := h
    have h2 : ρ (G.nxt s) = G.nxt s := by rw [h', he]
    exact (G.conj_nxt_apply_of_fixed ρ hs h2).trans h'
  | cons p l ih =>
    obtain ⟨h1, h2, h3⟩ := h
    have hp := hl p List.mem_cons_self
    refine ⟨?_, ?_, ih h3 hp.1 hp.2 fun q hq => hl q (List.mem_cons_of_mem p hq)⟩
    · have h4 : ρ (G.nxt s) = G.nxt s := by rw [h1, hp.1]
      exact (G.conj_nxt_apply_of_fixed ρ hs h4).trans h1
    · have h4 : ρ (G.nxt p.2) = G.nxt p.2 := by rw [h2, he]
      exact (G.conj_nxt_apply_of_fixed ρ hp.2 h4).trans h2

/-- The crossings of the first pair of a threaded kink are different from each other, from the
crossing of the kink and from the crossings of the other pairs. -/
theorem IsThreadedKink.ne {G : GaussCode C} {X : C} {b : Bool} {p : (C × Bool) × (C × Bool)}
    {l : List ((C × Bool) × (C × Bool))} (h : G.IsThreadedKink X b (p :: l)) :
    X ≠ p.1.1 ∧ X ≠ p.2.1 ∧ p.1.1 ≠ p.2.1 ∧ (X :: threadCrossings l).Nodup ∧
      ∀ q ∈ l, (q.1.1 ≠ X ∧ q.1.1 ≠ p.1.1 ∧ q.1.1 ≠ p.2.1) ∧
        (q.2.1 ≠ X ∧ q.2.1 ≠ p.1.1 ∧ q.2.1 ≠ p.2.1) := by
  have hnd := h.2.1
  have hcons : threadCrossings (p :: l) = p.1.1 :: p.2.1 :: threadCrossings l := by
    simp [threadCrossings]
  rw [hcons] at hnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6, h7⟩ := hnd
  refine ⟨h1, h2, h4, List.nodup_cons.2 ⟨h3, h7⟩, fun q hq => ?_⟩
  have m1 : q.1.1 ∈ threadCrossings l := by
    unfold threadCrossings
    exact List.mem_flatMap.2 ⟨q, hq, by simp⟩
  have m2 : q.2.1 ∈ threadCrossings l := by
    unfold threadCrossings
    exact List.mem_flatMap.2 ⟨q, hq, by simp⟩
  exact ⟨⟨fun e => h3 (e ▸ m1), fun e => h5 (e ▸ m1), fun e => h6 (e ▸ m1)⟩,
    ⟨fun e => h3 (e ▸ m2), fun e => h5 (e ▸ m2), fun e => h6 (e ▸ m2)⟩⟩

/-- The passages at which the three sides of a triangle start, in the notation of
`Reidemeister.GaussCode.IsTriangle`. -/
def triangleStarts (x y z : C) (dT dM dB : Bool) : List (C × Bool) :=
  [if dT then (y, true) else (x, true), if dM then (z, true) else (x, false),
    if dB then (z, false) else (y, false)]

section Thread

variable [DecidableEq C]

/-- The exchange, along every through strand of a list, of its two passages. -/
def threadSwap : List ((C × Bool) × (C × Bool)) → Equiv.Perm (C × Bool)
  | [] => 1
  | p :: l => threadSwap l * Equiv.swap (otherPassage p.1) (otherPassage p.2)

/-- Four different elements form a list without repetition. -/
theorem nodup_four {α : Type*} {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : [a, b, c, d].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true]
  exact ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩

/-- Conjugating by the product of two commuting elements, in either order of the factors. -/
theorem mul_mul_mul_mul_comm_of_commute {M : Type*} [Monoid M] {a b : M} (h : Commute a b)
    (s : M) : a * b * s * b * a = b * a * s * a * b := by
  have h1 : a * b * s * b * a = (a * b) * s * (b * a) := by simp only [mul_assoc]
  have h2 : b * a * s * a * b = (b * a) * s * (a * b) := by simp only [mul_assoc]
  rw [h1, h2, h.eq]

/-- Three pairwise commuting elements can be multiplied in any order. -/
theorem mul_mul_comm_of_commute {M : Type*} [Monoid M] {a b c : M} (hab : Commute a b)
    (hac : Commute a c) (hbc : Commute b c) :
    a * c * b = a * b * c ∧ b * a * c = a * b * c ∧ b * c * a = a * b * c ∧
      c * a * b = a * b * c ∧ c * b * a = a * b * c := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_assoc, hbc.symm.eq, ← mul_assoc]
  · rw [hab.symm.eq]
  · rw [mul_assoc, hac.symm.eq, ← mul_assoc, hab.symm.eq]
  · rw [hac.symm.eq, mul_assoc, hbc.symm.eq, ← mul_assoc]
  · rw [hbc.symm.eq, mul_assoc, hac.symm.eq, ← mul_assoc, hab.symm.eq]

/-- The triangle at the outermost through strand of a threaded kink, with the passages at which
the three sides of the triangle start: they are the start of the loop, the second passage of the
through strand on the loop, and the first passage of the through strand. -/
theorem exists_isTriangle_of_through_starts (G : GaussCode C) {X c c' : C} {b β β' dH : Bool}
    (hXc : X ≠ c) (hXc' : X ≠ c') (hcc' : c ≠ c')
    (hA : G.nxt (X, b) = (c, β)) (hB : G.nxt (c', β') = (X, !b))
    (hH : if dH then G.nxt (c', !β') = (c, !β) else G.nxt (c, !β) = (c', !β'))
    (hac1 : ¬ (b = true ∧ β = false ∧ β' = true)) (hac2 : ¬ (b = false ∧ β = true ∧ β' = false))
    (hs1 : (G.sgn c == G.sgn c') = (β != β'))
    (hs2 : (G.sgn X == G.sgn c) = ((b == β) == dH)) :
    ∃ x y z dT dM dB, G.IsTriangle x y z dT dM dB ∧
      triangleSwap x y z = Equiv.swap (X, b) (c, β) * Equiv.swap (c', β') (X, !b) *
        Equiv.swap (c, !β) (c', !β') ∧
      ∀ q ∈ triangleStarts x y z dT dM dB,
        q = (X, b) ∨ q = (c', β') ∨ q = if dH then (c', !β') else (c, !β) := by
  have hab : Commute (Equiv.swap ((X, b) : C × Bool) (c, β)) (Equiv.swap (c', β') (X, !b)) :=
    (Equiv.Perm.disjoint_swap_swap
      (by simp [hXc, hXc', hcc', Ne.symm hXc, Ne.symm hXc'])).commute
  have hac : Commute (Equiv.swap ((X, b) : C × Bool) (c, β)) (Equiv.swap (c, !β) (c', !β')) :=
    (Equiv.Perm.disjoint_swap_swap (by simp [hXc, hXc', hcc'])).commute
  have hbc : Commute (Equiv.swap ((c', β') : C × Bool) (X, !b))
      (Equiv.swap (c, !β) (c', !β')) :=
    (Equiv.Perm.disjoint_swap_swap
      (by simp [hXc, hXc', hcc', Ne.symm hXc', Ne.symm hcc'])).commute
  cases b <;> cases β <;> cases β'
  · have key : ∀ d sX sc sc' : Bool, (sc == sc') = (false != false) →
        (sX == sc) = ((false == false) == d) →
        (sc' != sc) = (false != true) ∧ (sc' != sX) = ((!d) != true) := by decide
    obtain ⟨k1, k2⟩ := key dH _ _ _ hs1 hs2
    refine ⟨c', c, X, !dH, false, true,
      ⟨(Ne.symm hcc'), (Ne.symm hXc'), (Ne.symm hXc), by cases dH <;> exact hH, hB, hA, k1, k2⟩, ?_,
      by cases dH <;> simp [triangleStarts]⟩
    unfold triangleSwap
    simp only [Bool.not_false] at hab hac hbc ⊢
    rw [Equiv.swap_comm (c', true) (c, true), Equiv.swap_comm (c, false) (X, false)]
    exact (mul_mul_comm_of_commute hab hac hbc).2.2.2.2
  · have key : ∀ d sX sc sc' : Bool, (sc == sc') = (false != true) →
        (sX == sc) = ((false == false) == d) →
        (sc' != sX) = ((!d) != false) ∧ (sc' != sc) = (false != false) := by decide
    obtain ⟨k1, k2⟩ := key dH _ _ _ hs1 hs2
    refine ⟨c', X, c, false, !dH, false,
      ⟨(Ne.symm hXc'), (Ne.symm hcc'), hXc, hB, by cases dH <;> exact hH, hA, k1, k2⟩, ?_,
      by cases dH <;> simp [triangleStarts]⟩
    unfold triangleSwap
    simp only [Bool.not_true, Bool.not_false] at hab hac hbc ⊢
    rw [Equiv.swap_comm (c', false) (c, true)]
    exact (mul_mul_comm_of_commute hab hac hbc).2.2.1
  · exact absurd ⟨rfl, rfl, rfl⟩ hac2
  · have key : ∀ d sX sc sc' : Bool, (sc == sc') = (true != true) →
        (sX == sc) = ((false == true) == d) →
        (sX != sc') = (false != (!d)) ∧ (sX != sc) = (true != (!d)) := by decide
    obtain ⟨k1, k2⟩ := key dH _ _ _ hs1 hs2
    refine ⟨X, c', c, true, false, !dH,
      ⟨hXc', hXc, (Ne.symm hcc'), hB, hA, by cases dH <;> exact hH, k1, k2⟩, ?_,
      by cases dH <;> simp [triangleStarts]⟩
    unfold triangleSwap
    simp only [Bool.not_true, Bool.not_false] at hab hac hbc ⊢
    rw [Equiv.swap_comm (X, true) (c', true), Equiv.swap_comm (c', false) (c, false)]
    exact (mul_mul_comm_of_commute hab hac hbc).2.1
  · have key : ∀ d sX sc sc' : Bool, (sc == sc') = (false != false) →
        (sX == sc) = ((true == false) == d) →
        (sc != sc') = (true != false) ∧ (sc != sX) = (d != false) := by decide
    obtain ⟨k1, k2⟩ := key dH _ _ _ hs1 hs2
    refine ⟨c, c', X, dH, true, false,
      ⟨hcc', (Ne.symm hXc), (Ne.symm hXc'), hH, hA, hB, k1, k2⟩, ?_,
      by cases dH <;> simp [triangleStarts]⟩
    unfold triangleSwap
    simp only [Bool.not_true, Bool.not_false] at hab hac hbc ⊢
    rw [Equiv.swap_comm (c, false) (X, true)]
    exact (mul_mul_comm_of_commute hab hac hbc).2.2.2.1
  · exact absurd ⟨rfl, rfl, rfl⟩ hac1
  · have key : ∀ d sX sc sc' : Bool, (sc == sc') = (true != false) →
        (sX == sc) = ((true == true) == d) →
        (sc != sX) = (d != true) ∧ (sc != sc') = (true != true) := by decide
    obtain ⟨k1, k2⟩ := key dH _ _ _ hs1 hs2
    refine ⟨c, X, c', true, dH, true, ⟨(Ne.symm hXc), hcc', hXc', hA, hH, hB, k1, k2⟩, ?_,
      by cases dH <;> simp [triangleStarts]⟩
    unfold triangleSwap
    simp only [Bool.not_true, Bool.not_false] at hab hac hbc ⊢
    rw [Equiv.swap_comm (c, true) (X, true), Equiv.swap_comm (X, false) (c', false)]
    exact (mul_mul_comm_of_commute hab hac hbc).1
  · have key : ∀ d sX sc sc' : Bool, (sc == sc') = (true != true) →
        (sX == sc) = ((true == true) == d) →
        (sX != sc) = (true != d) ∧ (sX != sc') = (false != d) := by decide
    obtain ⟨k1, k2⟩ := key dH _ _ _ hs1 hs2
    refine ⟨X, c, c', false, true, dH, ⟨hXc, hXc', hcc', hA, hB, hH, k1, k2⟩, ?_,
      by cases dH <;> simp [triangleStarts]⟩
    unfold triangleSwap
    simp only [Bool.not_true] at hab hac hbc ⊢
    rw [Equiv.swap_comm (X, false) (c', true)]

/-- The outermost through strand of a threaded kink bounds a triangle with the two strands at the
crossing of the kink, and the exchange of passages of the triangle move exchanges the crossing of
the kink with the two crossings of the through strand along the loop, and the two passages of the
through strand. -/
theorem exists_isTriangle_of_through (G : GaussCode C) {X c c' : C} {b β β' dH : Bool}
    (hXc : X ≠ c) (hXc' : X ≠ c') (hcc' : c ≠ c')
    (hA : G.nxt (X, b) = (c, β)) (hB : G.nxt (c', β') = (X, !b))
    (hH : if dH then G.nxt (c', !β') = (c, !β) else G.nxt (c, !β) = (c', !β'))
    (hac1 : ¬ (b = true ∧ β = false ∧ β' = true)) (hac2 : ¬ (b = false ∧ β = true ∧ β' = false))
    (hs1 : (G.sgn c == G.sgn c') = (β != β'))
    (hs2 : (G.sgn X == G.sgn c) = ((b == β) == dH)) :
    ∃ x y z dT dM dB, G.IsTriangle x y z dT dM dB ∧
      triangleSwap x y z = Equiv.swap (X, b) (c, β) * Equiv.swap (c', β') (X, !b) *
        Equiv.swap (c, !β) (c', !β') := by
  obtain ⟨x, y, z, dT, dM, dB, htri, hswap, -⟩ :=
    G.exists_isTriangle_of_through_starts hXc hXc' hcc' hA hB hH hac1 hac2 hs1 hs2
  exact ⟨x, y, z, dT, dM, dB, htri, hswap⟩

/-- The exchange of passages in the triangle move at a through strand `p` of a threaded kink at
`X`: the start of the loop changes places with the first passage of `p`, the end of the loop with
the second one, and the two passages of the through strand with each other. -/
def throughSwap (X : C) (b : Bool) (p : (C × Bool) × (C × Bool)) : Equiv.Perm (C × Bool) :=
  Equiv.swap (X, b) p.1 * Equiv.swap p.2 (X, !b) *
    Equiv.swap (otherPassage p.1) (otherPassage p.2)

/-- The exchange at a through strand moves only passages of the three crossings involved. -/
theorem throughSwap_apply_of_ne (X : C) (b : Bool) (p : (C × Bool) × (C × Bool)) {q : C × Bool}
    (h0 : q.1 ≠ X) (h1 : q.1 ≠ p.1.1) (h2 : q.1 ≠ p.2.1) : throughSwap X b p q = q := by
  have e0 : ∀ b' : Bool, q ≠ (X, b') := fun b' h => h0 (congrArg Prod.fst h)
  have e1 : q ≠ p.1 := fun h => h1 (congrArg Prod.fst h)
  have e2 : q ≠ p.2 := fun h => h2 (congrArg Prod.fst h)
  have e3 : q ≠ otherPassage p.1 := fun h => h1 (by rw [h, otherPassage_fst])
  have e4 : q ≠ otherPassage p.2 := fun h => h2 (by rw [h, otherPassage_fst])
  unfold throughSwap
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne e3 e4,
    Equiv.swap_apply_of_ne_of_ne e2 (e0 _), Equiv.swap_apply_of_ne_of_ne (e0 _) e1]

/-- The exchange at a through strand sends its first passage to the start of the loop. -/
theorem throughSwap_first (X : C) (b : Bool) (p : (C × Bool) × (C × Bool)) (h1 : X ≠ p.1.1)
    (h12 : p.1.1 ≠ p.2.1) : throughSwap X b p p.1 = (X, b) := by
  have e1 : p.1 ≠ otherPassage p.1 := fun h => by
    have := congrArg Prod.snd h
    simp [otherPassage] at this
  have e2 : p.1 ≠ otherPassage p.2 := fun h => h12 (by rw [h, otherPassage_fst])
  have e3 : p.1 ≠ p.2 := fun h => h12 (congrArg Prod.fst h)
  have e4 : p.1 ≠ (X, !b) := fun h => h1 (congrArg Prod.fst h).symm
  unfold throughSwap
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne e1 e2,
    Equiv.swap_apply_of_ne_of_ne e3 e4, Equiv.swap_apply_right]

/-- The exchange at a through strand sends its second passage to the end of the loop. -/
theorem throughSwap_second (X : C) (b : Bool) (p : (C × Bool) × (C × Bool)) (h1 : X ≠ p.1.1)
    (h12 : p.1.1 ≠ p.2.1) : throughSwap X b p p.2 = (X, !b) := by
  have e1 : p.2 ≠ otherPassage p.1 := fun h => h12 (by rw [h, otherPassage_fst])
  have e2 : p.2 ≠ otherPassage p.2 := fun h => by
    have := congrArg Prod.snd h
    simp [otherPassage] at this
  have e3 : ((X, !b) : C × Bool) ≠ (X, b) := fun h => by
    have := congrArg Prod.snd h
    simp at this
  have e4 : ((X, !b) : C × Bool) ≠ p.1 := fun h => h1 (congrArg Prod.fst h)
  unfold throughSwap
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne e1 e2,
    Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne e3 e4]

/-- The exchange at a through strand sends the end of the loop to its second passage. -/
theorem throughSwap_end (X : C) (b : Bool) (p : (C × Bool) × (C × Bool)) (h1 : X ≠ p.1.1)
    (h2 : X ≠ p.2.1) (h12 : p.1.1 ≠ p.2.1) : throughSwap X b p (X, !b) = p.2 := by
  have e1 : ((X, !b) : C × Bool) ≠ otherPassage p.1 := fun h => h1 (congrArg Prod.fst h)
  have e2 : ((X, !b) : C × Bool) ≠ otherPassage p.2 := fun h => h2 (congrArg Prod.fst h)
  have e3 : p.2 ≠ (X, b) := fun h => h2 (congrArg Prod.fst h).symm
  have e4 : p.2 ≠ p.1 := fun h => h12 (congrArg Prod.fst h).symm
  unfold throughSwap
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne e1 e2,
    Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne e3 e4]

/-- After the triangle move at the outermost through strand of a threaded kink, the crossing is
a threaded kink with the remaining through strands. -/
theorem IsThreadedKink.conj_throughSwap {G : GaussCode C} {X : C} {b : Bool}
    {p : (C × Bool) × (C × Bool)} {l : List ((C × Bool) × (C × Bool))}
    (h : G.IsThreadedKink X b (p :: l)) : (G.conj (throughSwap X b p)).IsThreadedKink X b l := by
  obtain ⟨hX1, hX2, h12, hnd, hl⟩ := h.ne
  obtain ⟨⟨hA, hB, hin⟩, -, hthrough⟩ := h
  have hτ1 : throughSwap X b p p.1 = (X, b) := throughSwap_first X b p hX1 h12
  have hτ2 : throughSwap X b p p.2 = (X, !b) := throughSwap_second X b p hX1 h12
  have hinv1 : (throughSwap X b p)⁻¹ (X, b) = p.1 := by
    rw [Equiv.Perm.inv_eq_iff_eq, hτ1]
  have hfix : ∀ q ∈ l, throughSwap X b p q.1 = q.1 ∧ throughSwap X b p q.2 = q.2 ∧
      throughSwap X b p (otherPassage q.1) = otherPassage q.1 ∧
      throughSwap X b p (otherPassage q.2) = otherPassage q.2 := fun q hq =>
    ⟨throughSwap_apply_of_ne X b p (hl q hq).1.1 (hl q hq).1.2.1 (hl q hq).1.2.2,
      throughSwap_apply_of_ne X b p (hl q hq).2.1 (hl q hq).2.2.1 (hl q hq).2.2.2,
      throughSwap_apply_of_ne X b p (hl q hq).1.1 (hl q hq).1.2.1 (hl q hq).1.2.2,
      throughSwap_apply_of_ne X b p (hl q hq).2.1 (hl q hq).2.2.1 (hl q hq).2.2.2⟩
  refine ⟨?_, hnd, fun q hq => ?_⟩
  · cases l with
    | nil =>
      have hin' : G.nxt p.1 = p.2 := hin
      change throughSwap X b p (G.nxt ((throughSwap X b p)⁻¹ (X, b))) = (X, !b)
      rw [hinv1, hin', hτ2]
    | cons q l' =>
      obtain ⟨hq1, hq2, hq3⟩ := hin
      have fq := hfix q List.mem_cons_self
      refine ⟨?_, ?_, hq3.conj fq.1 fq.2.1 fun r hr =>
        ⟨(hfix r (List.mem_cons_of_mem q hr)).1, (hfix r (List.mem_cons_of_mem q hr)).2.1⟩⟩
      · change throughSwap X b p (G.nxt ((throughSwap X b p)⁻¹ (X, b))) = q.1
        rw [hinv1, hq1, fq.1]
      · have hinvq : (throughSwap X b p)⁻¹ q.2 = q.2 := by
          rw [Equiv.Perm.inv_eq_iff_eq, fq.2.1]
        change throughSwap X b p (G.nxt ((throughSwap X b p)⁻¹ q.2)) = (X, !b)
        rw [hinvq, hq2, hτ2]
  · obtain ⟨d, hd, a1, a2, s1, s2⟩ := hthrough q (List.mem_cons_of_mem p hq)
    have fq := hfix q hq
    refine ⟨d, ?_, a1, a2, s1, s2⟩
    cases d
    · have hd' : G.nxt (otherPassage q.1) = otherPassage q.2 := hd
      have e : (G.conj (throughSwap X b p)).nxt (otherPassage q.1) = otherPassage q.2 :=
        (G.conj_nxt_apply_of_fixed _ fq.2.2.1 (by rw [hd', fq.2.2.2])).trans hd'
      exact e
    · have hd' : G.nxt (otherPassage q.2) = otherPassage q.1 := hd
      have e : (G.conj (throughSwap X b p)).nxt (otherPassage q.2) = otherPassage q.1 :=
        (G.conj_nxt_apply_of_fixed _ fq.2.2.2 (by rw [hd', fq.2.2.1])).trans hd'
      exact e

/-- Removing the crossing of a threaded kink after the triangle move at its outermost through
strand gives the code with the crossing removed in which the two passages of the through strand
have changed places. -/
theorem IsThreadedKink.kill_conj_throughSwap {G : GaussCode C} {X : C} {b : Bool}
    {p : (C × Bool) × (C × Bool)} {l : List ((C × Bool) × (C × Bool))}
    (h : G.IsThreadedKink X b (p :: l)) :
    (G.conj (throughSwap X b p)).kill X =
      (G.kill X).conj (Equiv.swap (otherPassage p.1) (otherPassage p.2)) := by
  obtain ⟨hX1, hX2, h12, -, -⟩ := h.ne
  obtain ⟨⟨hA, hB, -⟩, -, -⟩ := h
  have n1 : ∀ (b' : Bool) (q : C × Bool), q.1 = p.1.1 → ((X, b') : C × Bool) ≠ q :=
    fun _ q hq h => hX1 ((congrArg Prod.fst h).trans hq)
  have n2 : ∀ (b' : Bool) (q : C × Bool), q.1 = p.2.1 → ((X, b') : C × Bool) ≠ q :=
    fun _ q hq h => hX2 ((congrArg Prod.fst h).trans hq)
  have n3 : ∀ q q' : C × Bool, q.1 = p.1.1 → q'.1 = p.2.1 → q ≠ q' :=
    fun q q' hq hq' h => h12 (hq.symm.trans ((congrArg Prod.fst h).trans hq'))
  have n4 : ∀ q : C × Bool, q ≠ otherPassage q := fun q h => by
    have h' := congrArg Prod.snd h
    simp [otherPassage] at h'
  have n5 : ∀ b' : Bool, ((X, b') : C × Bool) ≠ (X, !b') := fun b' h => by
    have h' := congrArg Prod.snd h
    simp at h'
  have hAR : Commute (Equiv.swap ((X, b) : C × Bool) p.1)
      (Equiv.swap (otherPassage p.1) (otherPassage p.2)) :=
    (Equiv.Perm.disjoint_swap_swap (nodup_four (a := (X, b)) (b := p.1)
      (c := otherPassage p.1) (d := otherPassage p.2) (n1 _ _ rfl) (n1 _ _ rfl) (n2 _ _ rfl)
      (n4 _) (n3 _ _ rfl rfl) (n3 _ _ rfl rfl))).commute
  have hBR : Commute (Equiv.swap p.2 ((X, !b) : C × Bool))
      (Equiv.swap (otherPassage p.1) (otherPassage p.2)) :=
    (Equiv.Perm.disjoint_swap_swap (nodup_four (a := p.2) (b := (X, !b))
      (c := otherPassage p.1) (d := otherPassage p.2) (n2 _ _ rfl).symm
      (n3 (otherPassage p.1) p.2 rfl rfl).symm (n4 _) (n1 _ _ rfl) (n2 _ _ rfl)
      (n3 _ _ rfl rfl))).commute
  have hAB : Commute (Equiv.swap ((X, b) : C × Bool) p.1)
      (Equiv.swap p.2 ((X, !b) : C × Bool)) :=
    (Equiv.Perm.disjoint_swap_swap (nodup_four (a := (X, b)) (b := p.1) (c := p.2)
      (d := (X, !b)) (n1 _ _ rfl) (n2 _ _ rfl) (n5 _)
      (n3 _ _ rfl rfl) (n1 _ _ rfl).symm (n2 _ _ rfl).symm)).commute
  have hR : ∀ b' : Bool, Equiv.swap (otherPassage p.1) (otherPassage p.2) (X, b') = (X, b') :=
    fun b' => Equiv.swap_apply_of_ne_of_ne (n1 _ _ rfl) (n2 _ _ rfl)
  have hconj : throughSwap X b p * G.nxt * (throughSwap X b p)⁻¹ =
      Equiv.swap (otherPassage p.1) (otherPassage p.2) *
        (Equiv.swap (X, b) p.1 * Equiv.swap p.2 (X, !b) * G.nxt * Equiv.swap p.2 (X, !b) *
          Equiv.swap (X, b) p.1) * (Equiv.swap (otherPassage p.1) (otherPassage p.2))⁻¹ := by
    unfold throughSwap
    rw [(hAR.mul_left hBR).eq, mul_inv_rev, mul_inv_rev, Equiv.swap_inv (X, b) p.1,
      Equiv.swap_inv p.2 (X, !b)]
    group
  have hK : skipTwo (Equiv.swap (X, b) p.1 * Equiv.swap p.2 (X, !b) * G.nxt *
      Equiv.swap p.2 (X, !b) * Equiv.swap (X, b) p.1) (X, false) (X, true) =
      skipTwo G.nxt (X, false) (X, true) := by
    cases b
    · have key := skipTwo_swap_mul_swap G.nxt (q₁ := (X, false)) (a₁ := p.1) (q₂ := (X, true))
        (a₂ := p.2) (nodup_four (n1 _ _ rfl) (n5 false) (n2 _ _ rfl) (n1 _ _ rfl).symm
          (n3 _ _ rfl rfl) (n2 _ _ rfl)) (Or.inl hA) (Or.inr hB)
      rw [Equiv.swap_comm (X, true) p.2] at key
      exact key
    · have key := skipTwo_swap_mul_swap G.nxt (q₁ := (X, false)) (a₁ := p.2) (q₂ := (X, true))
        (a₂ := p.1) (nodup_four (n2 _ _ rfl) (n5 false) (n1 _ _ rfl) (n2 _ _ rfl).symm
          (n3 _ _ rfl rfl).symm (n1 _ _ rfl)) (Or.inr hB) (Or.inl hA)
      rw [Equiv.swap_comm (X, false) p.2] at key
      rw [mul_mul_mul_mul_comm_of_commute hAB]
      exact key
  have hτ1 : throughSwap X b p p.1 = (X, b) := throughSwap_first X b p hX1 h12
  have hτ2 : throughSwap X b p p.2 = (X, !b) := throughSwap_second X b p hX1 h12
  have hτ3 : throughSwap X b p (X, !b) = p.2 := throughSwap_end X b p hX1 hX2 h12
  have hinv1 : (throughSwap X b p)⁻¹ (X, b) = p.1 := by
    rw [Equiv.Perm.inv_eq_iff_eq, hτ1]
  have hinv2 : (throughSwap X b p)⁻¹ (X, !b) = p.2 := by
    rw [Equiv.Perm.inv_eq_iff_eq, hτ2]
  have F1 : G.nxt (X, b) ≠ (X, b) := fun h => hX1 (congrArg Prod.fst (h.symm.trans hA))
  have F2 : G.nxt (X, !b) ≠ (X, !b) := fun h =>
    hX2 (congrArg Prod.fst (G.nxt.injective (h.trans hB.symm)))
  have F3 : G.nxt (X, b) ≠ (X, !b) := fun h => hX1 (congrArg Prod.fst (h.symm.trans hA))
  have F1' : (G.conj (throughSwap X b p)).nxt (X, b) ≠ (X, b) := by
    intro h
    rw [conj_nxt_apply, hinv1, ← Equiv.Perm.eq_inv_iff_eq, hinv1] at h
    exact hX1 (congrArg Prod.fst (G.nxt.injective (hA.trans h.symm)))
  have F2' : (G.conj (throughSwap X b p)).nxt (X, !b) = p.2 := by
    rw [conj_nxt_apply, hinv2, hB, hτ3]
  have F3' : ∀ b' : Bool, (G.conj (throughSwap X b p)).nxt (X, !b) ≠ (X, b') := by
    intro b'
    rw [F2']
    exact (n2 _ _ rfl).symm
  refine GaussCode.ext ?_ rfl ?_
  · change skipTwo (throughSwap X b p * G.nxt * (throughSwap X b p)⁻¹) (X, false) (X, true) =
      Equiv.swap (otherPassage p.1) (otherPassage p.2) * skipTwo G.nxt (X, false) (X, true) *
        (Equiv.swap (otherPassage p.1) (otherPassage p.2))⁻¹
    rw [hconj, skipTwo_conj _ _ (hR false) (hR true), hK]
  · rw [kill_loops, conj_loops, conj_loops, kill_loops]
    cases b
    · have g1 : ¬ ((G.conj (throughSwap X false p)).nxt (X, true) = (X, true) ∨
          ((G.conj (throughSwap X false p)).nxt (X, true) = (X, false) ∧
            (G.conj (throughSwap X false p)).nxt (X, false) = (X, true))) :=
        fun h => h.elim (F3' true) fun h' => F3' false h'.1
      have g2 : ¬ (G.nxt (X, true) = (X, true) ∨
          (G.nxt (X, true) = (X, false) ∧ G.nxt (X, false) = (X, true))) :=
        fun h => h.elim F2 fun h' => F3 h'.2
      rw [if_neg F1', if_neg g1, if_neg F1, if_neg g2]
    · have g1 : ¬ ((G.conj (throughSwap X true p)).nxt (X, true) = (X, true) ∨
          ((G.conj (throughSwap X true p)).nxt (X, true) = (X, false) ∧
            (G.conj (throughSwap X true p)).nxt (X, false) = (X, true))) :=
        fun h => h.elim F1' fun h' => F3' true h'.2
      have g2 : ¬ (G.nxt (X, true) = (X, true) ∨
          (G.nxt (X, true) = (X, false) ∧ G.nxt (X, false) = (X, true))) :=
        fun h => h.elim F1 fun h' => F3 h'.1
      have g0 : (G.conj (throughSwap X true p)).nxt (X, false) ≠ (X, false) := F3' false
      have g3 : G.nxt (X, false) ≠ (X, false) := F2
      rw [if_neg g0, if_neg g1, if_neg g3, if_neg g2]

/-- **The triangle move at the outermost through strand of a threaded kink.**  The through strand
bounds a triangle with the two strands at the crossing of the kink; after the triangle move the
crossing is a threaded kink with the remaining through strands; and removing the crossing after
the move gives the code with the crossing removed in which the two passages of the through strand
have changed places. -/
theorem IsThreadedKink.step {G : GaussCode C} {X : C} {b : Bool} {p : (C × Bool) × (C × Bool)}
    {l : List ((C × Bool) × (C × Bool))} (h : G.IsThreadedKink X b (p :: l)) :
    ∃ x y z dT dM dB, G.IsTriangle x y z dT dM dB ∧
      (G.triangleFlip x y z).IsThreadedKink X b l ∧
      (G.triangleFlip x y z).kill X =
        (G.kill X).conj (Equiv.swap (otherPassage p.1) (otherPassage p.2)) := by
  obtain ⟨hX1, hX2, h12, -, -⟩ := h.ne
  obtain ⟨dH, hH, hac1, hac2, hs1, hs2⟩ := h.2.2 p List.mem_cons_self
  obtain ⟨x, y, z, dT, dM, dB, htri, hswap⟩ :=
    G.exists_isTriangle_of_through (c := p.1.1) (c' := p.2.1) (β := p.1.2) (β' := p.2.2)
      hX1 hX2 h12 h.1.1 h.1.2.1 hH hac1 hac2 hs1 hs2
  have hflip : G.triangleFlip x y z = G.conj (throughSwap X b p) := by
    rw [triangleFlip_eq_conj G htri.1 htri.2.1 htri.2.2.1, hswap]
    rfl
  refine ⟨x, y, z, dT, dM, dB, htri, ?_, ?_⟩
  · rw [hflip]
    exact h.conj_throughSwap
  · rw [hflip]
    exact h.kill_conj_throughSwap

end Thread

end GaussCode

end Reidemeister
