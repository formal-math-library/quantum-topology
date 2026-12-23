import Canon.Lemmas.GaussDiagram.ThirdMove
import Canon.Lemmas.GaussDiagram.ToLinkGauss
import Canon.Lemmas.Perm.DeletePoint
import Canon.Published3.Virtual.GaussMoves

/-!
# Adding two arrows to a Gauss diagram

Some proofs add to a Gauss diagram two arrows of opposite signs, with the tails next to a given end
and the heads next to a given end of another arrow. The official second Reidemeister move deletes
them again. Conversely, every second move whose two arrows have their tails next to an end and their
heads next to an end of another arrow is undone in this way.

## Main results

* `Published3.Links.AddedPair.isSecondMove_addPair`
* `Published3.Links.AddedPair.exists_isIso_addPair`
-/

open Equiv GaussDiagramB

namespace Published3.Links.AddedPair

/-! ### Permutations that agree after the deletion of points -/

section Perm

variable {α : Type*} [DecidableEq α]

/-- A permutation is determined by the deletion of a point and the point after it, or the point
before it. -/
theorem eq_of_deletePoint_eq {f g : Perm α} {x : α} (h : f.deletePoint x = g.deletePoint x)
    (hx : f x = g x ∨ ∃ y, f y = x ∧ g y = x) : f = g := by
  have key : ∀ f : Perm α, f = swap x (f x) * f.deletePoint x := fun f => by
    rw [Perm.deletePoint, ← mul_assoc, swap_mul_self, one_mul]
  have hfg : f x = g x := by
    rcases hx with hx | ⟨y, hf, hg⟩
    · exact hx
    · by_cases hy : y = x
      · subst hy
        rw [hf, hg]
      · have := congrFun (congrArg DFunLike.coe h) y
        rwa [Perm.deletePoint_apply_of_ne f hy, Perm.deletePoint_apply_of_ne g hy, if_pos hf,
          if_pos hg] at this
  rw [key f, key g, h, hfg]

/-- The points `b`, `a`, `u` follow each other in this order, for `d = 1`, or in the opposite
order, for `d = -1`. -/
def IsBlock (f : Perm α) (d : ℤˣ) (b a u : α) : Prop :=
  (d = 1 ∧ f b = a ∧ f a = u) ∨ (d = -1 ∧ f u = a ∧ f a = b)

/-- A permutation is determined by the deletion of two points that stand next to a third one. -/
theorem eq_of_isBlock {f g : Perm α} {d : ℤˣ} {b a u : α} (hba : b ≠ a) (hbu : b ≠ u)
    (hf : IsBlock f d b a u) (hg : IsBlock g d b a u)
    (h : (f.deletePoint b).deletePoint a = (g.deletePoint b).deletePoint a) : f = g := by
  have hd : (1 : ℤˣ) ≠ -1 := by decide
  rcases hf with ⟨rfl, hf, hf'⟩ | ⟨rfl, hf, hf'⟩ <;> rcases hg with ⟨hg0, hg, hg'⟩ | ⟨hg0, hg, hg'⟩
  · refine eq_of_deletePoint_eq (x := b) (eq_of_deletePoint_eq h (Or.inl ?_))
      (Or.inl (by rw [hf, hg]))
    rw [Perm.deletePoint_apply_of_ne _ hba.symm, Perm.deletePoint_apply_of_ne _ hba.symm, hf', hg',
      if_neg hbu.symm, if_neg hbu.symm]
  · exact absurd hg0 hd
  · exact absurd hg0.symm hd
  · refine eq_of_deletePoint_eq (x := b) (eq_of_deletePoint_eq h (Or.inr ⟨u, ?_, ?_⟩))
      (Or.inr ⟨a, hf', hg'⟩)
    · rw [Perm.deletePoint_apply_of_ne _ hbu.symm, hf, if_neg hba.symm]
    · rw [Perm.deletePoint_apply_of_ne _ hbu.symm, hg, if_neg hba.symm]

/-- Deleting another point keeps three points in a row. -/
theorem IsBlock.deletePoint {f : Perm α} {d : ℤˣ} {b a u x : α} (h : IsBlock f d b a u)
    (hb : b ≠ x) (ha : a ≠ x) (hu : u ≠ x) : IsBlock (f.deletePoint x) d b a u := by
  rcases h with ⟨hd, h, h'⟩ | ⟨hd, h, h'⟩
  · exact Or.inl ⟨hd, by rw [Perm.deletePoint_apply_of_ne _ hb, h, if_neg ha],
      by rw [Perm.deletePoint_apply_of_ne _ ha, h', if_neg hu]⟩
  · exact Or.inr ⟨hd, by rw [Perm.deletePoint_apply_of_ne _ hu, h, if_neg ha],
      by rw [Perm.deletePoint_apply_of_ne _ ha, h', if_neg hb]⟩

/-- Some steps of `f` lead from `y` to `z`, at least one, and pass only points of `S`. -/
def Reaches (f : Perm α) (S : Finset α) (y z : α) : Prop :=
  ∃ k > 0, (f ^ k) y = z ∧ ∀ j, 0 < j → j < k → (f ^ j) y ∈ S

/-- A path through the points of a set can be shortened by the deletion of one of them. -/
theorem Reaches.deletePoint {f : Perm α} {S : Finset α} {x y z : α} (hy : y ≠ x) (hz : z ≠ x)
    (h : Reaches f (insert x S) y z) : Reaches (f.deletePoint x) S y z := by
  obtain ⟨k, hk, hkz, hkS⟩ := h
  induction k using Nat.strong_induction_on generalizing y with
  | _ k ih =>
    have hcons : ∀ {y' : α}, f.deletePoint x y = y' → y' ∈ S → Reaches (f.deletePoint x) S y' z →
        Reaches (f.deletePoint x) S y z := by
      rintro _ rfl hS ⟨l, hl, hlz, hlS⟩
      refine ⟨l + 1, by omega, by rw [pow_succ, Perm.mul_apply, hlz], fun j hj hjl => ?_⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      rw [Nat.succ_eq_add_one, pow_succ, Perm.mul_apply]
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact hS
      · exact hlS j hj0 (by omega)
    have hdel := Perm.deletePoint_apply_of_ne f hy
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Nat.succ_eq_add_one, pow_succ, Perm.mul_apply] at hkz
    by_cases h1 : f y = x
    · rw [if_pos h1] at hdel
      have hk0 : k ≠ 0 := by
        rintro rfl
        exact hz (hkz.symm.trans h1)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      rw [Nat.succ_eq_add_one, pow_succ, Perm.mul_apply, h1] at hkz
      have hfx : f x ≠ x := fun e => hy (f.injective (h1.trans e.symm))
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact ⟨1, one_pos, by rw [pow_one, hdel]; exact hkz, fun j hj hj1 => by omega⟩
      · have hS2 : f x ∈ S := by
          have := hkS 2 (by omega) (by omega)
          rw [pow_two, Perm.mul_apply, h1] at this
          exact Finset.mem_of_mem_insert_of_ne this hfx
        refine hcons hdel hS2 (ih k (by omega) hfx hk0 hkz fun j hj hjk => ?_)
        have := hkS (j + 2) (by omega) (by omega)
        rwa [pow_add, pow_two, Perm.mul_apply, Perm.mul_apply, h1] at this
    · rw [if_neg h1] at hdel
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact ⟨1, one_pos, by rw [pow_one, hdel]; exact hkz, fun j hj hj1 => by omega⟩
      · have hS1 : f y ∈ S := by
          have := hkS 1 (by omega) (by omega)
          rw [pow_one] at this
          exact Finset.mem_of_mem_insert_of_ne this h1
        refine hcons hdel hS1 (ih k (by omega) h1 hk0 hkz fun j hj hjk => ?_)
        have := hkS (j + 1) (by omega) (by omega)
        rwa [pow_succ, Perm.mul_apply] at this

/-- A fixed point stays fixed when a point is deleted. -/
theorem deletePoint_apply_of_apply_eq {f : Perm α} (x : α) {y : α} (h : f y = y) :
    f.deletePoint x y = y := by
  by_cases hy : y = x
  · rw [hy, Perm.deletePoint_apply_self]
  · rw [Perm.deletePoint_apply_of_ne f hy, if_neg (by rwa [h]), h]

/-- Two permutations agree if two pairs of points stand in both next to the same further points, in
the same order, and if both have the same first returns to the other points. -/
theorem eq_of_isBlock_of_reaches {f g : Perm α} {d d' : ℤˣ} {b a u b' a' u' : α}
    (hn : [b, a, b', a'].Nodup) (hu : u ∉ ({b, a, b', a'} : Finset α))
    (hu' : u' ∉ ({b, a, b', a'} : Finset α)) (hf : IsBlock f d b a u) (hf' : IsBlock f d' b' a' u')
    (hg : IsBlock g d b a u) (hg' : IsBlock g d' b' a' u')
    (h : ∀ y ∉ ({b, a, b', a'} : Finset α), ∃ z ∉ ({b, a, b', a'} : Finset α),
      Reaches f {b, a, b', a'} y z ∧ Reaches g {b, a, b', a'} y z) : f = g := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hn
  obtain ⟨⟨hba, hbb', hba'⟩, ⟨hab', haa'⟩, hb'a'⟩ := hn
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu hu' h
  obtain ⟨hub, hua, hub', hua'⟩ := hu
  obtain ⟨hu'b, hu'a, hu'b', hu'a'⟩ := hu'
  have hF : ∀ {f : Perm α} {y z : α}, (¬y = b ∧ ¬y = a ∧ ¬y = b' ∧ ¬y = a') →
      (¬z = b ∧ ¬z = a ∧ ¬z = b' ∧ ¬z = a') → Reaches f {b, a, b', a'} y z →
        (((f.deletePoint b).deletePoint a).deletePoint b').deletePoint a' y = z := by
    rintro f y z ⟨h1, h2, h3, h4⟩ ⟨k1, k2, k3, k4⟩ hr
    obtain ⟨k, hk, hkz, hkS⟩ := (((hr.deletePoint h1 k1).deletePoint h2 k2).deletePoint h3
      k3).deletePoint (S := ∅) h4 k4
    have hk1 : k = 1 := by
      by_contra hne
      exact absurd (hkS 1 one_pos (by omega)) (Finset.notMem_empty _)
    rwa [hk1, pow_one] at hkz
  refine eq_of_isBlock hba (Ne.symm hub) hf hg (eq_of_isBlock hb'a' (Ne.symm hu'b')
    ((hf'.deletePoint (Ne.symm hbb') (Ne.symm hba') hu'b).deletePoint (Ne.symm hab') (Ne.symm haa')
      hu'a)
    ((hg'.deletePoint (Ne.symm hbb') (Ne.symm hba') hu'b).deletePoint (Ne.symm hab') (Ne.symm haa')
      hu'a) (Equiv.ext fun y => ?_))
  have hfix : ∀ f : Perm α, y = b ∨ y = a ∨ y = b' ∨ y = a' →
      (((f.deletePoint b).deletePoint a).deletePoint b').deletePoint a' y = y := by
    rintro f (rfl | rfl | rfl | rfl)
    · exact deletePoint_apply_of_apply_eq _ (deletePoint_apply_of_apply_eq _
        (deletePoint_apply_of_apply_eq _ (Perm.deletePoint_apply_self _ _)))
    · exact deletePoint_apply_of_apply_eq _ (deletePoint_apply_of_apply_eq _
        (Perm.deletePoint_apply_self _ _))
    · exact deletePoint_apply_of_apply_eq _ (Perm.deletePoint_apply_self _ _)
    · exact Perm.deletePoint_apply_self _ _
  by_cases hy : y = b ∨ y = a ∨ y = b' ∨ y = a'
  · rw [hfix f hy, hfix g hy]
  · have hy' : ¬y = b ∧ ¬y = a ∧ ¬y = b' ∧ ¬y = a' := by tauto
    obtain ⟨z, hz, h1, h2⟩ := h y hy'
    rw [hF hy' hz h1, hF hy' hz h2]

omit [DecidableEq α] in
/-- First returns are carried along a bijection. -/
theorem Reaches.permCongr {β : Type*} [DecidableEq β] {f : Perm α} {S : Finset α} {y z : α}
    (h : Reaches f S y z) (σ : α ≃ β) {T : Finset β} (hT : ∀ x ∈ S, σ x ∈ T) :
    Reaches (σ.permCongr f) T (σ y) (σ z) := by
  have hpow : ∀ k : ℕ, (σ.permCongr f ^ k) (σ y) = σ ((f ^ k) y) := fun k => by
    rw [show σ.permCongr f ^ k = σ.permCongr (f ^ k) from (map_pow σ.permCongrHom f k).symm,
      permCongr_apply, symm_apply_apply]
  obtain ⟨k, hk, hkz, hkS⟩ := h
  exact ⟨k, hk, by rw [hpow, hkz], fun j hj hjk => by rw [hpow]; exact hT _ (hkS j hj hjk)⟩

omit [DecidableEq α] in
/-- Two neighbours, the first of which stands next to a third point, form a row. -/
theorem exists_isBlock {f : Perm α} {b a u : α} (hbu : b ≠ u) (h : f a = b ∨ f b = a)
    (h' : f a = u ∨ f u = a) : ∃ d, IsBlock f d b a u := by
  rcases h' with h' | h'
  · exact ⟨1, Or.inl ⟨rfl, h.resolve_left fun e => hbu (e.symm.trans h'), h'⟩⟩
  · exact ⟨-1, Or.inr ⟨rfl, h', h.resolve_right fun e => hbu (f.injective (e.trans h'.symm))⟩⟩

omit [DecidableEq α] in
/-- Rows are carried along a bijection. -/
theorem IsBlock.permCongr {β : Type*} {f : Perm α} {d : ℤˣ} {b a u : α} (h : IsBlock f d b a u)
    (σ : α ≃ β) : IsBlock (σ.permCongr f) d (σ b) (σ a) (σ u) := by
  simpa only [IsBlock, permCongr_apply, symm_apply_apply, EmbeddingLike.apply_eq_iff_eq] using h

end Perm

/-! ### The second move -/

/-- The two last arrows are those that are not among the first ones. -/
theorem mem_last_two_iff {m : ℕ} (x : Fin (m + 2)) :
    x ∈ ({Fin.natAdd m 0, Fin.natAdd m 1} : Finset (Fin (m + 2))) ↔
      ¬∃ y, Fin.castAdd 2 y = x := by
  rw [Finset.mem_insert, Finset.mem_singleton]
  induction x using Fin.addCases with
  | left y => simp [castAdd_two_ne_natAdd]
  | right j =>
    refine ⟨fun _ ⟨y, hy⟩ => castAdd_two_ne_natAdd y j hy, fun _ => ?_⟩
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr rfl

variable {n : ℕ} (D : GaussDiagramB n)

/-- **Adding two arrows is a second move.**  The official second Reidemeister move deletes the two
arrows that `addPair` adds to a Gauss diagram. -/
theorem isSecondMove_addPair (z : Fin D.arrows) {x₁ x₂ : Fin D.arrows} (β₁ β₂ : Bool) (d₁ d₂ : ℤˣ)
    (h12 : x₁ ≠ x₂) :
    GaussDiagram.IsSecondMove (D.addPair z β₁ β₂ d₁ d₂ h12).toLinkGauss D.toLinkGauss := by
  refine ⟨Fin.natAdd D.arrows 0, Fin.natAdd D.arrows 1, natAdd_zero_ne_natAdd_one, ?_,
    D.addPair_adjacent_tail z β₁ β₂ d₁ d₂ h12, D.addPair_adjacent_head z β₁ β₂ d₁ d₂ h12,
    toLinkGauss_isDeletion_of_isSubdiagram (D.isSubdiagram_addPair z β₁ β₂ d₁ d₂ h12)
      mem_last_two_iff⟩
  show D.addPairSign z _ = -D.addPairSign z _
  rw [addPairSign_zero, addPairSign_one]

/-- The rows of ends in the diagram with the two new arrows. -/
theorem isBlock_addPair (z : Fin D.arrows) {x₁ x₂ : Fin D.arrows} (β₁ β₂ : Bool) (d₁ d₂ : ℤˣ)
    (h12 : x₁ ≠ x₂) :
    IsBlock (D.addPair z β₁ β₂ d₁ d₂ h12).next d₁ (Fin.natAdd D.arrows 1, false)
        (Fin.natAdd D.arrows 0, false) (Fin.castAdd 2 x₁, β₁) ∧
      IsBlock (D.addPair z β₁ β₂ d₁ d₂ h12).next d₂ (Fin.natAdd D.arrows 1, true)
        (Fin.natAdd D.arrows 0, true) (Fin.castAdd 2 x₂, β₂) := by
  have hne : ∀ (x : Fin D.arrows) (β β' : Bool),
      ((Fin.natAdd D.arrows 1, β) : Fin (D.arrows + 2) × Bool) ≠ (Fin.castAdd 2 x, β') :=
    fun x _ _ h => castAdd_two_ne_natAdd x 1 (congrArg Prod.fst h).symm
  have key : ∀ {f : Perm (Fin (D.arrows + 2) × Bool)} {d : ℤˣ} {b a u}, b ≠ u →
      (f a = b ∨ f b = a) → ((-d = 1 ∧ f u = a) ∨ (-d = -1 ∧ f a = u)) → IsBlock f d b a u := by
    intro f d b a u hbu h h'
    rcases h' with ⟨hd, h'⟩ | ⟨hd, h'⟩
    · exact Or.inr ⟨neg_eq_iff_eq_neg.1 hd, h',
        h.resolve_right fun e => hbu (f.injective (e.trans h'.symm))⟩
    · exact Or.inl ⟨neg_injective hd, h.resolve_left fun e => hbu (e.symm.trans h'), h'⟩
  exact ⟨key (hne _ _ _) (D.addPair_adjacent_tail z β₁ β₂ d₁ d₂ h12)
      (D.addPair_follows_left z β₁ β₂ d₁ d₂ h12),
    key (hne _ _ _) (D.addPair_adjacent_head z β₁ β₂ d₁ d₂ h12)
      (D.addPair_follows_right z β₁ β₂ d₁ d₂ h12)⟩

/-- **Which second moves add two arrows in this way.**  Let `D` be left when two arrows `a`, `b` of
opposite signs, with adjacent tails and adjacent heads, are deleted from `A`.  If the tail of `a`
stands next to an end `p` and its head next to an end `q` of another arrow, and some further arrow
has the sign of `b`, then `A` is the diagram that `addPair` makes from `D`. -/
theorem exists_isIso_addPair (A : LinkGaussDiagram) {a b c : Fin A.m} {p q : Fin A.m × Bool}
    (hab : a ≠ b) (hs : A.sign a = -A.sign b) (ht : A.Adjacent (a, false) (b, false))
    (hh : A.Adjacent (a, true) (b, true)) (hdel : A.IsDeletion {a, b} D.toLinkGauss)
    (hp : p.1 ≠ a ∧ p.1 ≠ b) (hq : q.1 ≠ a ∧ q.1 ≠ b) (hpq : p.1 ≠ q.1)
    (hap : A.Adjacent (a, false) p) (haq : A.Adjacent (a, true) q) (hc : c ≠ a ∧ c ≠ b)
    (hcb : A.sign c = A.sign b) :
    ∃ (z x₁ x₂ : Fin D.arrows) (β₁ β₂ : Bool) (d₁ d₂ : ℤˣ) (h12 : x₁ ≠ x₂),
      GaussDiagram.IsIso (D.addPair z β₁ β₂ d₁ d₂ h12).toLinkGauss A := by
  obtain ⟨e, he, hes, hen, hcirc⟩ := hdel
  have hr : ∀ x, x ∈ Set.range e ↔ x ≠ a ∧ x ≠ b := fun x => by
    rw [he]
    simp [and_comm]
  have hmem : ∀ {x : Fin A.m}, x ≠ a ∧ x ≠ b → ∃ y, e y = x := fun {x} hx => (hr x).2 hx
  have hout : ∀ y, e y ≠ a ∧ e y ≠ b := fun y => (hr _).1 ⟨y, rfl⟩
  obtain ⟨p, β₁⟩ := p
  obtain ⟨q, β₂⟩ := q
  obtain ⟨x₁, rfl⟩ := hmem hp
  obtain ⟨x₂, rfl⟩ := hmem hq
  obtain ⟨z, rfl⟩ := hmem hc
  have h12 : x₁ ≠ x₂ := fun h => hpq (congrArg e h)
  obtain ⟨d₁, hd₁⟩ := exists_isBlock (f := A.next) (b := (b, false)) (a := (a, false))
    (u := (e x₁, β₁)) (fun h => (hout x₁).2 (congrArg Prod.fst h).symm) ht hap
  obtain ⟨d₂, hd₂⟩ := exists_isBlock (f := A.next) (b := (b, true)) (a := (a, true))
    (u := (e x₂, β₂)) (fun h => (hout x₂).2 (congrArg Prod.fst h).symm) hh haq
  refine ⟨z, x₁, x₂, β₁, β₂, d₁, d₂, h12, ?_⟩
  -- the bijection between the arrows
  let s : Fin (D.arrows + 2) → Fin A.m := Fin.addCases e ![a, b]
  have hs0 : ∀ y, s (Fin.castAdd 2 y) = e y := fun y => Fin.addCases_left y
  have hsa : s (Fin.natAdd D.arrows 0) = a := Fin.addCases_right 0
  have hsb : s (Fin.natAdd D.arrows 1) = b := Fin.addCases_right 1
  have hbij : Function.Bijective s := by
    constructor
    · intro x y hxy
      induction x using Fin.addCases with
      | left x =>
        induction y using Fin.addCases with
        | left y => rw [e.injective ((hs0 x).symm.trans (hxy.trans (hs0 y)))]
        | right j =>
          rw [hs0] at hxy
          fin_cases j
          · exact absurd (hxy.trans hsa) (hout x).1
          · exact absurd (hxy.trans hsb) (hout x).2
      | right i =>
        induction y using Fin.addCases with
        | left y =>
          rw [hs0] at hxy
          fin_cases i
          · exact absurd (hxy.symm.trans hsa) (hout y).1
          · exact absurd (hxy.symm.trans hsb) (hout y).2
        | right j =>
          fin_cases i <;> fin_cases j
          · rfl
          · exact absurd (hsa.symm.trans (hxy.trans hsb)) hab
          · exact absurd (hsa.symm.trans (hxy.symm.trans hsb)) hab
          · rfl
    · intro x
      by_cases hx : x ≠ a ∧ x ≠ b
      · obtain ⟨y, rfl⟩ := hmem hx
        exact ⟨_, hs0 y⟩
      · by_cases hxa : x = a
        · exact ⟨_, hsa.trans hxa.symm⟩
        · exact ⟨_, hsb.trans (by tauto)⟩
  let σ : Fin (D.arrows + 2) ≃ Fin A.m := Equiv.ofBijective s hbij
  let τ : Fin (D.arrows + 2) × Bool ≃ Fin A.m × Bool := σ.prodCongr (Equiv.refl Bool)
  have hτ : ∀ x, τ x = Prod.map s id x := fun _ => rfl
  obtain ⟨f, hf⟩ : ∃ f : Perm (Fin (D.arrows + 2) × Bool),
      f = (D.addPair z β₁ β₂ d₁ d₂ h12).next := ⟨_, rfl⟩
  have hb₁ : IsBlock f d₁ (Fin.natAdd D.arrows 1, false) (Fin.natAdd D.arrows 0, false)
      (Fin.castAdd 2 x₁, β₁) := hf ▸ (isBlock_addPair D z β₁ β₂ d₁ d₂ h12).1
  have hb₂ : IsBlock f d₂ (Fin.natAdd D.arrows 1, true) (Fin.natAdd D.arrows 0, true)
      (Fin.castAdd 2 x₂, β₂) := hf ▸ (isBlock_addPair D z β₁ β₂ d₁ d₂ h12).2
  let N : Finset (Fin A.m × Bool) := {(b, false), (a, false), (b, true), (a, true)}
  have hN : ∀ y : Fin A.m × Bool, y ∈ N ↔ y.1 = a ∨ y.1 = b := by
    rintro ⟨x, β⟩
    cases β <;> simp [N, or_comm]
  have heN : ∀ y : Fin D.arrows × Bool, Prod.map e id y ∉ N := fun y h =>
    ((hN _).1 h).elim (hout y.1).1 (hout y.1).2
  have hnext : τ.permCongr f = A.next := by
    have h1 := hb₁.permCongr τ
    have h2 := hb₂.permCongr τ
    simp only [hτ, Prod.map_apply, id, hs0, hsa, hsb] at h1 h2
    refine eq_of_isBlock_of_reaches ?_ (heN (x₁, β₁)) (heN (x₂, β₂)) h1 h2 hd₁ hd₂ fun y hy => ?_
    · simp [hab.symm]
    · obtain ⟨y, β⟩ := y
      have hy' : y ≠ a ∧ y ≠ b := not_or.1 fun h => hy ((hN (y, β)).2 h)
      obtain ⟨y, rfl⟩ := hmem hy'
      refine ⟨Prod.map e id (D.next (y, β)), heN _, ?_, ?_⟩
      · obtain ⟨k, hk, hkz, hkS⟩ := exists_pow_next_of_isSubdiagram
          (D.isSubdiagram_addPair z β₁ β₂ d₁ d₂ h12) (y, β)
        have hr : Reaches f (Finset.univ.filter fun x => ¬∃ y, Fin.castAdd 2 y = x.1)
            (Fin.castAdd 2 y, β) (Prod.map (Fin.castAdd 2) id (D.next (y, β))) :=
          hf ▸ ⟨k, hk, hkz, fun j hj hjk =>
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hkS j hjk hj⟩⟩
        have := hr.permCongr τ (T := N) fun x hx => (hN _).2 ?_
        · simpa only [hτ, Prod.map_apply, Prod.map, id, hs0] using this
        · have hx' := (Finset.mem_filter.1 hx).2
          rw [← mem_last_two_iff, Finset.mem_insert, Finset.mem_singleton] at hx'
          rcases hx' with h | h
          · exact Or.inl ((congrArg s h).trans hsa)
          · exact Or.inr ((congrArg s h).trans hsb)
      · obtain ⟨k, hk, hkz, hkS⟩ := (hen (y, β) (D.next (y, β))).1 rfl
        refine ⟨k, hk, hkz, fun j hj hjk => (hN _).2 ?_⟩
        simpa using hkS j hj hjk
  have hstep : ∀ x, A.next (Prod.map σ id x) = Prod.map σ id (f x) := fun x => by
    have := DFunLike.congr_fun hnext (τ x)
    rw [permCongr_apply, symm_apply_apply] at this
    exact this.symm
  refine ⟨σ, fun x => ?_, fun x => (hstep x).trans (by rw [hf]; rfl), ?_⟩
  · show A.sign (s x) = D.addPairSign z x
    induction x using Fin.addCases with
    | left y => rw [hs0, addPairSign_castAdd]; exact (hes y).symm
    | right j =>
      fin_cases j
      · exact (congrArg A.sign hsa).trans (hs.trans ((congrArg Neg.neg
          (hcb.symm.trans (hes z).symm)).trans (D.addPairSign_zero z).symm))
      · exact (congrArg A.sign hsb).trans
          (hcb.symm.trans ((hes z).symm.trans (D.addPairSign_one z).symm))
  · have h1 := (numCircles_toLinkGauss (D.addPair z β₁ β₂ d₁ d₂ h12)).trans
      ((numCircles_toLinkGauss D).symm.trans hcirc)
    have h2 := Perm.card_cycles_eq_of_equiv τ (f := f) (g := A.next) fun x => (hstep x).symm
    rw [LinkGaussDiagram.numCircles, LinkGaussDiagram.numCircles, ← h2, hf] at h1
    exact Nat.add_left_cancel h1

end Published3.Links.AddedPair
