/-
Artin's characterisation of the action of braids on a free group.
-/
import Canon.Lemmas.Braid.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.Group

/-!
# Artin's characterisation of the action of braids on a free group
-/

section
namespace PlanarMatching.Artin

open Braid (BraidGroup)
open Braid.BraidGroup (σ lift lift_σ)
open FreeGroup

variable {n : ℕ}

/-- A property of braids that holds at one and is kept by left multiplication with the generators
and their inverses holds of all braids. -/
theorem induction_on_letters {C : BraidGroup n → Prop} (β : BraidGroup n) (one : C 1)
    (σ_mul : ∀ i β, C β → C (σ i * β)) (inv_σ_mul : ∀ i β, C β → C ((σ i)⁻¹ * β)) : C β := by
  have h : β ∈ Subgroup.closure (Set.range (σ (n := n))) :=
    (Braid.BraidGroup.closure_range_σ n).symm ▸ Subgroup.mem_top β
  induction h using Subgroup.closure_induction_left with
  | one => exact one
  | mul_left x hx y _ ih =>
    obtain ⟨i, rfl⟩ := hx
    exact σ_mul i y ih
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨i, rfl⟩ := hx
    exact inv_σ_mul i y ih

/-- The position of the left strand at a generator. -/
def left (i : Fin (n - 1)) : Fin n := ⟨i, by omega⟩

/-- The position of the right strand at a generator. -/
def right (i : Fin (n - 1)) : Fin n := ⟨i + 1, by omega⟩

/-- The image of a letter under the automorphism attached to a generator. -/
def artinImage (i : Fin (n - 1)) (c : Fin n) : FreeGroup (Fin n) :=
  if c = left i then of (left i) * of (right i) * (of (left i))⁻¹
  else if c = right i then of (left i) else of c

/-- The image of a letter under the inverse automorphism. -/
def artinImageInv (i : Fin (n - 1)) (c : Fin n) : FreeGroup (Fin n) :=
  if c = left i then of (right i)
  else if c = right i then (of (right i))⁻¹ * of (left i) * of (right i) else of c

/-- The two positions at a generator differ. -/
theorem left_ne_right (i : Fin (n - 1)) : left i ≠ right i := by
  simp [left, right, Fin.ext_iff]

/-- The automorphism attached to a generator. -/
def artinAut (i : Fin (n - 1)) : MulAut (FreeGroup (Fin n)) :=
  MonoidHom.toMulEquiv (FreeGroup.lift (artinImage i)) (FreeGroup.lift (artinImageInv i))
    (by
      ext c
      have := left_ne_right i
      by_cases h₁ : c = left i
      · subst h₁
        simp [artinImage, artinImageInv, this.symm]
        group
      · by_cases h₂ : c = right i
        · subst h₂; simp [artinImage, artinImageInv, h₁]
        · simp [artinImage, artinImageInv, h₁, h₂])
    (by
      ext c
      have := left_ne_right i
      by_cases h₁ : c = left i
      · subst h₁; simp [artinImage, artinImageInv, this.symm]
      · by_cases h₂ : c = right i
        · subst h₂
          simp [artinImage, artinImageInv, h₁]
          group
        · simp [artinImage, artinImageInv, h₁, h₂])

/-- The automorphism of a generator on a letter. -/
@[simp]
theorem artinAut_of (i : Fin (n - 1)) (c : Fin n) : artinAut i (of c) = artinImage i c :=
  FreeGroup.lift_apply_of

/-- Automorphisms of a free group that agree on the letters are equal. -/
theorem mulAut_ext {f g : MulAut (FreeGroup (Fin n))} (h : ∀ c, f (of c) = g (of c)) : f = g :=
  MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ h)

/-- Artin's action of the braid group on the free group. -/
def artinAction : BraidGroup n →* MulAut (FreeGroup (Fin n)) :=
  lift artinAut
    (fun i j h => mulAut_ext fun c => by
      simp only [MulAut.mul_apply, artinAut_of, artinImage]
      split_ifs <;> simp [artinAut_of, artinImage, left, right, Fin.ext_iff] at * <;>
        grind)
    (fun i j h => mulAut_ext fun c => by
      have hj : left j = right i := by ext; simp [left, right, h]
      have e₁ := left_ne_right i
      have e₂ : left i ≠ right j := by simp [left, right, Fin.ext_iff]; omega
      have e₃ : right i ≠ right j := by simp [right, Fin.ext_iff]; omega
      by_cases h₁ : c = left i <;> by_cases h₂ : c = right i <;> by_cases h₃ : c = right j <;>
        simp_all [artinImage, e₁.symm, e₂.symm, e₃.symm] <;> group)

/-- A generator acts by its automorphism. -/
@[simp]
theorem artinAction_σ (i : Fin (n - 1)) : artinAction (σ i) = artinAut i := lift_σ _ _ _ i

end PlanarMatching.Artin

end

section
namespace PlanarMatching.Artin

open Braid (BraidGroup)
open Braid.BraidGroup (σ lift lift_σ)
open FreeGroup hiding map_mul map_inv map_one

variable {n : ℕ} {α : Type*}

/-- A word that may stand to the left of the letter `i` of either sign in a reduced word. -/
def IsConjugator (a : List (α × Bool)) (i : α) : Prop :=
  IsReduced a ∧ ∀ x ∈ a.getLast?, x.1 ≠ i

/-- The generator `i` conjugated by a word. -/
def conjLetter (a : List (α × Bool)) (i : α) : FreeGroup α :=
  mk a * of i * (mk a)⁻¹

/-- One of two neighbouring conjugating words absorbs the middle letter of the other one. -/
def Absorbs (p q : List (α × Bool) × α) : Prop :=
  (∃ r, q.1 = p.1 ++ (p.2, false) :: r) ∨ ∃ r, p.1 = q.1 ++ (q.2, true) :: r

variable [DecidableEq α]

/-- The inverse of a reduced word is reduced. -/
lemma isReduced_invRev {a : List (α × Bool)} (h : IsReduced a) : IsReduced (invRev a) :=
  .of_reduce_eq (by rw [reduce_invRev, h.reduce_eq])

/-- Every conjugate of a generator is one by a conjugator that is no longer. -/
lemma exists_isConjugator (a : List (α × Bool)) (i : α) :
    ∃ b, IsConjugator b i ∧ b.length ≤ a.length ∧ conjLetter b i = conjLetter a i := by
  induction h : a.length using Nat.strong_induction_on generalizing a with
  | _ m ih =>
  subst h
  have hle : (reduce a).length ≤ a.length := (reduce.red (L := a)).length_le
  have hc : conjLetter (reduce a) i = conjLetter a i := by simp [conjLetter, reduce.self]
  by_cases hgood : ∀ x ∈ (reduce a).getLast?, x.1 ≠ i
  · exact ⟨reduce a, ⟨.of_reduce_eq reduce.idem, hgood⟩, hle, hc⟩
  · push Not at hgood
    obtain ⟨⟨j, b⟩, hx, hj : j = i⟩ := hgood
    subst hj
    obtain ⟨c, hc'⟩ := List.getLast?_eq_some_iff.1 hx
    have hlt : c.length < a.length := by
      rw [hc', List.length_append, List.length_singleton] at hle
      omega
    obtain ⟨b', hb', hlen, he⟩ := ih _ hlt c rfl
    refine ⟨b', hb', hlen.trans hlt.le, he.trans (Eq.trans ?_ hc)⟩
    rw [hc', conjLetter, conjLetter, ← mul_mk]
    cases b
    · rw [show mk [(j, false)] = (of j)⁻¹ by simp [of, invRev]]
      group
    · rw [show mk [(j, true)] = of j from rfl]
      group

omit [DecidableEq α] in
/-- Two words with their longest common prefix taken off. -/
lemma exists_prefix (a b : List (α × Bool)) : ∃ p a' b', a = p ++ a' ∧ b = p ++ b' ∧
    ∀ x ∈ a'.head?, ∀ y ∈ b'.head?, x ≠ y := by
  classical
  induction a generalizing b with
  | nil => exact ⟨[], [], b, rfl, rfl, by simp⟩
  | cons x a ih =>
    cases b with
    | nil => exact ⟨[], x :: a, [], rfl, rfl, by simp⟩
    | cons y b =>
      by_cases hxy : x = y
      · subst hxy
        obtain ⟨p, a', b', rfl, rfl, h⟩ := ih b
        exact ⟨x :: p, a', b', rfl, rfl, h⟩
      · exact ⟨[], x :: a, y :: b, rfl, rfl, by simpa using hxy⟩

/-- Between two middle letters that are not absorbed stands a reduced word that cancels with
neither of them. -/
lemma exists_joint {a b : List (α × Bool)} {i j : α} (ha : IsConjugator a i)
    (hb : IsConjugator b j) (h : ¬Absorbs (a, i) (b, j)) :
    ∃ u, mk u = (mk a)⁻¹ * mk b ∧ IsReduced ((i, true) :: u ++ [(j, true)]) := by
  obtain ⟨p, a', b', rfl, rfl, hne⟩ := exists_prefix a b
  simp only [Absorbs, not_or, not_exists, List.append_assoc] at h
  have hra : IsReduced a' := ha.1.infix (List.suffix_append p a').isInfix
  have hrb : IsReduced b' := hb.1.infix (List.suffix_append p b').isInfix
  refine ⟨invRev a' ++ b', ?_, List.isChain_append.2 ⟨List.isChain_cons.2 ⟨?_,
    List.isChain_append.2 ⟨isReduced_invRev hra, hrb, ?_⟩⟩, .singleton _, ?_⟩⟩
  · rw [← mul_mk, ← inv_mk, ← mul_mk, ← mul_mk]
    group
  · -- after the letter `i`
    rintro ⟨k, c⟩ hy rfl
    rcases List.eq_nil_or_concat' a' with rfl | ⟨a'', ⟨k', c'⟩, rfl⟩
    · cases c
      · simp only [invRev_empty, List.nil_append] at hy
        obtain ⟨r, rfl⟩ := List.head?_eq_some_iff.1 hy
        exact absurd (by simp) (h.1 r)
      · rfl
    · simp [invRev] at hy
      exact absurd hy.1 (ha.2 (k', c') (by simp))
  · -- at the cancelled prefix
    rintro ⟨k, c⟩ hx ⟨k', c'⟩ hy (rfl : k = k')
    cases a' with
    | nil => simp at hx
    | cons x a'' =>
      obtain ⟨kx, cx⟩ := x
      have hx' : (kx, !cx) = (k, c) := by simpa [invRev] using hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx'
      have := hne (kx, cx) rfl (kx, c') hy
      cases cx <;> cases c' <;> simp_all
  · -- before the letter `j`
    rintro ⟨k, c⟩ hx y hy (hk : k = y.1)
    obtain rfl : y = (j, true) := by simpa [eq_comm] using hy
    obtain rfl : k = j := hk
    rcases List.eq_nil_or_concat' b' with rfl | ⟨b'', ⟨k', c'⟩, rfl⟩
    · cases a' with
      | nil =>
        have hx' : (i, true) = (k, c) := by simpa using hx
        exact (congrArg Prod.snd hx').symm
      | cons x a'' =>
        obtain ⟨kx, cx⟩ := x
        rw [invRev, List.map_cons, List.reverse_cons, List.append_nil, ← List.cons_append,
          List.getLast?_concat] at hx
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx)
        cases cx
        · rfl
        · exact absurd (by simp) (h.2 a'')
    · have hx' : (k', c') = (k, c) := by simpa [List.getLast?_cons, List.getLast?_append] using hx
      exact absurd (congrArg Prod.fst hx') (hb.2 (k', c') (by simp))

/-- If no middle letter is absorbed, the product of a non-empty family of conjugates of generators
is at least as long as the family, and as long only when every conjugating word is empty. -/
lemma toWord_prod_of_not_absorbs :
    ∀ (rest : List (List (α × Bool) × α)) (p : List (α × Bool) × α),
      (∀ q ∈ p :: rest, IsConjugator q.1 q.2) →
      List.IsChain (fun x y => ¬Absorbs x y) (p :: rest) →
      ∃ t, ((p :: rest).map fun q => conjLetter q.1 q.2).prod.toWord =
          p.1 ++ (p.2, true) :: t ∧ rest.length ≤ t.length ∧
        (p.1 = [] → t.length = rest.length → ∀ q ∈ p :: rest, q.1 = [])
  | [], (a, i), hc, _ => by
    obtain ⟨ha, hlast⟩ := hc (a, i) List.mem_cons_self
    have hred : IsReduced (a ++ (i, true) :: invRev a) := by
      refine List.isChain_append.2 ⟨ha, List.isChain_cons.2 ⟨?_, isReduced_invRev ha⟩, ?_⟩
      · rintro ⟨k, c⟩ hy rfl
        rcases List.eq_nil_or_concat' a with rfl | ⟨a', ⟨k', c'⟩, rfl⟩
        · simp at hy
        · simp [invRev] at hy
          exact absurd hy.1 (hlast (k', c') (by simp))
      · rintro x hx y hy e
        obtain rfl : y = (i, true) := by simpa [eq_comm] using hy
        exact absurd e (hlast x hx)
    refine ⟨invRev a, ?_, Nat.zero_le _, fun h _ => by simpa using h⟩
    rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, conjLetter, inv_mk,
      show (of i : FreeGroup α) = mk [(i, true)] from rfl, mul_mk, mul_mk, toWord_mk]
    simpa using hred.reduce_eq
  | (b, j) :: rest, (a, i), hc, hchain => by
    rw [List.isChain_cons_cons] at hchain
    obtain ⟨t, ht, hlen, heq⟩ := toWord_prod_of_not_absorbs rest (b, j)
      (fun q hq => hc q (List.mem_cons_of_mem _ hq)) hchain.2
    have ha := hc (a, i) List.mem_cons_self
    have hb := hc (b, j) (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨u, hu, hred⟩ := exists_joint ha hb hchain.1
    have hbt : IsReduced (b ++ (j, true) :: t) := ht ▸ isReduced_toWord
    have hit : IsReduced ((i, true) :: u ++ (j, true) :: t) := by
      simpa using IsReduced.append_overlap (L₂ := [(j, true)]) hred
        (hbt.infix (List.suffix_append b _).isInfix) (by simp)
    have hall : IsReduced (a ++ (i, true) :: u ++ (j, true) :: t) := by
      rw [List.append_assoc]
      refine List.isChain_append.2 ⟨ha.1, hit, fun x hx y hy e => ?_⟩
      obtain rfl : y = (i, true) := by simpa [eq_comm] using hy
      exact absurd e (ha.2 x hx)
    refine ⟨u ++ (j, true) :: t, ?_, by simp; omega, fun hanil hl => ?_⟩
    · rw [← mk_toWord (x := ((((b, j) :: rest).map fun q =>
        conjLetter q.1 q.2).prod : FreeGroup α))] at ht
      rw [List.map_cons, List.prod_cons, ← mk_toWord (x := ((((b, j) :: rest).map fun q =>
        conjLetter q.1 q.2).prod : FreeGroup α))]
      rw [toWord_mk, IsReduced.reduce_eq isReduced_toWord] at ht
      rw [ht, conjLetter, ← mul_mk (L₁ := b), mul_assoc (mk a * of i), ← mul_assoc (mk a)⁻¹,
        ← hu, show (of i : FreeGroup α) = mk [(i, true)] from rfl, mul_mk, mul_mk, mul_mk,
        toWord_mk]
      simpa using hall.reduce_eq
    · simp only [List.length_append, List.length_cons] at hl
      have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by omega)
      dsimp only at hanil hu
      rw [hu0, hanil, ← one_eq_mk, inv_one, one_mul] at hu
      have hb0 : b = [] := by
        rw [← (show IsReduced b from hb.1).reduce_eq, ← toWord_mk, ← hu, toWord_one]
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hanil
      · exact heq hb0 (by omega) q hq

omit [DecidableEq α] in
/-- Products of families that differ only in two neighbours with the same product are equal. -/
lemma prod_ofFn_eq_of_pair {M : Type*} [Monoid M] :
    ∀ {n : ℕ} (i : Fin (n - 1)) {f g : Fin n → M},
      (∀ c, c ≠ left i → c ≠ right i → f c = g c) →
      f (left i) * f (right i) = g (left i) * g (right i) →
      (List.ofFn f).prod = (List.ofFn g).prod
  | 0, i, _, _, _, _ => i.elim0
  | 1, i, _, _, _, _ => i.elim0
  | n + 2, ⟨0, _⟩, f, g, hne, h => by
    have hl : left (⟨0, by omega⟩ : Fin (n + 2 - 1)) = (0 : Fin (n + 2)) := rfl
    have hr : right (⟨0, by omega⟩ : Fin (n + 2 - 1)) = (1 : Fin (n + 2)) := rfl
    simp only [List.ofFn_succ, List.prod_cons, ← mul_assoc]
    rw [hl, hr] at h
    simp only [Fin.succ_zero_eq_one, h]
    congr 2
    refine List.ofFn_inj.2 (funext fun c => hne _ ?_ ?_) <;> simp [left, right, Fin.ext_iff]
  | n + 2, ⟨i + 1, hi⟩, f, g, hne, h => by
    simp only [List.ofFn_succ (n := n + 1), List.prod_cons]
    have hf : ∀ c : Fin (n + 1), c ≠ left ⟨i, by omega⟩ → c ≠ right ⟨i, by omega⟩ →
        f c.succ = g c.succ := fun c h₁ h₂ => hne _
      (fun e => h₁ (Fin.ext (by have := congrArg Fin.val e; simp [left] at this ⊢; omega)))
      fun e => h₂ (Fin.ext (by have := congrArg Fin.val e; simp [right] at this ⊢; omega))
    rw [hne 0 (by simp [left, Fin.ext_iff]) (by simp [right, Fin.ext_iff]),
      prod_ofFn_eq_of_pair (n := n + 1) ⟨i, by omega⟩ (f := fun c => f c.succ)
        (g := fun c => g c.succ) hf h]

/-- Artin's action fixes the product of the generators. -/
lemma artinAut_prod (i : Fin (n - 1)) :
    artinAut i (List.ofFn fun c : Fin n => of c).prod = (List.ofFn fun c : Fin n => of c).prod := by
  rw [map_list_prod, List.map_ofFn]
  refine prod_ofFn_eq_of_pair i (fun c h₁ h₂ => ?_) ?_
  · simp [artinImage, h₁, h₂]
  · simp [artinImage, (left_ne_right i).symm]

/-- One step of Artin's reduction: composing with a generator or its inverse shortens the
conjugating words. -/
lemma exists_shorter {φ : FreeGroup (Fin n) →* FreeGroup (Fin n)}
    {w : Fin n → List (Fin n × Bool)} {π : Fin n → Fin n} (hw : ∀ c, IsConjugator (w c) (π c))
    (hφ : ∀ c, φ (of c) = conjLetter (w c) (π c)) (i : Fin (n - 1))
    (h : Absorbs (w (left i), π (left i)) (w (right i), π (right i))) :
    ∃ β : BraidGroup n, ∃ (w' : Fin n → List (Fin n × Bool)) (π' : Fin n → Fin n),
      (∀ c, IsConjugator (w' c) (π' c)) ∧
      (∀ c, φ (artinAction β (of c)) = conjLetter (w' c) (π' c)) ∧
      artinAction β (List.ofFn fun c : Fin n => of c).prod =
        (List.ofFn fun c : Fin n => of c).prod ∧
      ∑ c, (w' c).length < ∑ c, (w c).length := by
  have hlr := left_ne_right i
  have key : ∀ (f g : Fin n → ℕ), (∀ c, c ≠ left i → c ≠ right i → f c = g c) →
      f (left i) + f (right i) < g (left i) + g (right i) → ∑ c, f c < ∑ c, g c := by
    intro f g hfg hlt
    have hsub := Finset.subset_univ ({left i, right i} : Finset (Fin n))
    have ef := Finset.sum_sdiff (f := f) hsub
    have eg := Finset.sum_sdiff (f := g) hsub
    rw [Finset.sum_pair hlr] at ef eg
    have hc : ∑ c ∈ Finset.univ \ {left i, right i}, f c =
        ∑ c ∈ Finset.univ \ {left i, right i}, g c := Finset.sum_congr rfl fun c hc => hfg c
      (fun e => (Finset.mem_sdiff.1 hc).2 (by simp [e]))
      fun e => (Finset.mem_sdiff.1 hc).2 (by simp [e])
    omega
  rcases h with ⟨r, hr⟩ | ⟨r, hr⟩ <;> dsimp only at hr
  · obtain ⟨b, hb, hlen, he⟩ := exists_isConjugator (w (left i) ++ r) (π (right i))
    refine ⟨σ i, Function.update (Function.update w (right i) (w (left i))) (left i) b,
      Function.update (Function.update π (right i) (π (left i))) (left i) (π (right i)),
      fun c => ?_, fun c => ?_, by rw [artinAction_σ, artinAut_prod], key _ _
        (fun c h₁ h₂ => by simp [h₁, h₂]) ?_⟩
    · by_cases h₁ : c = left i <;> by_cases h₂ : c = right i <;>
        simp_all [hlr.symm]
    · rw [artinAction_σ, artinAut_of]
      by_cases h₁ : c = left i
      · subst h₁
        rw [show artinImage i (left i) = of (left i) * of (right i) * (of (left i))⁻¹ from
          if_pos rfl, Function.update_self, Function.update_self, map_mul, map_mul, map_inv, hφ,
          hφ, he]
        rw [conjLetter, conjLetter, conjLetter, hr, ← mul_mk, ← mul_mk,
          ← List.singleton_append, ← mul_mk,
          show mk [(π (left i), false)] = (of (π (left i)))⁻¹ by simp [of, invRev]]
        group
      · by_cases h₂ : c = right i
        · subst h₂
          simp [artinImage, h₁, hφ]
        · simp [artinImage, h₁, h₂, hφ]
    · simp only [Function.update_self, Function.update_of_ne hlr.symm]
      rw [List.length_append] at hlen
      rw [hr, List.length_append, List.length_cons]
      omega
  · obtain ⟨a, ha, hlen, he⟩ := exists_isConjugator (w (right i) ++ r) (π (left i))
    refine ⟨(σ i)⁻¹, Function.update (Function.update w (right i) a) (left i) (w (right i)),
      Function.update (Function.update π (right i) (π (left i))) (left i) (π (right i)),
      fun c => ?_, fun c => ?_, ?_, key _ _ (fun c h₁ h₂ => by simp [h₁, h₂]) ?_⟩
    · by_cases h₁ : c = left i <;> by_cases h₂ : c = right i <;>
        simp_all [hlr.symm]
    · rw [map_inv, artinAction_σ, MulAut.inv_def]
      show φ (FreeGroup.lift (artinImageInv i) (of c)) = _
      rw [FreeGroup.lift_apply_of]
      by_cases h₁ : c = left i
      · subst h₁
        simp [artinImageInv, hφ]
      · by_cases h₂ : c = right i
        · subst h₂
          rw [show artinImageInv i (right i) =
              (of (right i))⁻¹ * of (left i) * of (right i) from (if_neg h₁).trans (if_pos rfl),
            Function.update_of_ne h₁, Function.update_of_ne h₁, Function.update_self,
            Function.update_self, map_mul, map_mul, map_inv, hφ, hφ, he]
          rw [conjLetter, conjLetter, conjLetter, hr, ← mul_mk, ← mul_mk,
            ← List.singleton_append, ← mul_mk,
            show mk [(π (right i), true)] = of (π (right i)) from rfl]
          group
        · simp [artinImageInv, h₁, h₂, hφ]
    · rw [map_inv, artinAction_σ, MulAut.inv_def, MulEquiv.symm_apply_eq, artinAut_prod]
    · simp only [Function.update_self, Function.update_of_ne hlr.symm]
      rw [List.length_append] at hlen
      rw [hr, List.length_append, List.length_cons]
      omega

/-- Artin's characterisation: an endomorphism of the free group that sends every generator to a
conjugate of some generator and fixes the product of the generators is the action of a braid. -/
theorem exists_artinAction_eq (φ : FreeGroup (Fin n) →* FreeGroup (Fin n))
    (hφ : ∀ c, ∃ i g, φ (of c) = g * of i * g⁻¹)
    (hprod : φ (List.ofFn fun c : Fin n => of c).prod = (List.ofFn fun c : Fin n => of c).prod) :
    ∃ β : BraidGroup n, ∀ a, artinAction β a = φ a := by
  suffices ∀ (m : ℕ) (φ : FreeGroup (Fin n) →* FreeGroup (Fin n))
      (w : Fin n → List (Fin n × Bool)) (π : Fin n → Fin n), ∑ c, (w c).length = m →
      (∀ c, IsConjugator (w c) (π c)) → (∀ c, φ (of c) = conjLetter (w c) (π c)) →
      φ (List.ofFn fun c : Fin n => of c).prod = (List.ofFn fun c : Fin n => of c).prod →
      ∃ β : BraidGroup n, ∀ a, artinAction β a = φ a by
    choose π g hg using hφ
    choose w hw _ he using fun c => exists_isConjugator (g c).toWord (π c)
    exact this _ φ w π rfl hw (fun c => by rw [he c, conjLetter, mk_toWord, hg]) hprod
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro φ w π hm hw hφ hprod
  by_cases hab : ∃ i : Fin (n - 1), Absorbs (w (left i), π (left i)) (w (right i), π (right i))
  · obtain ⟨i, hi⟩ := hab
    obtain ⟨β, w', π', hw', hφ', hfix, hlt⟩ := exists_shorter hw hφ i hi
    obtain ⟨γ, hγ⟩ := ih _ (hm ▸ hlt) (φ.comp (artinAction β).toMonoidHom) w' π' rfl hw' hφ'
      (by simp [hfix, hprod])
    refine ⟨γ * β⁻¹, fun a => ?_⟩
    rw [map_mul, MulAut.mul_apply, hγ, map_inv]
    exact congrArg φ ((artinAction β).apply_symm_apply a)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨1, fun a => DFunLike.congr_fun
        (FreeGroup.ext_hom (artinAction (1 : BraidGroup 0)).toMonoidHom φ fun c => c.elim0) a⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    push Not at hab
    obtain ⟨t, ht, hle, heq⟩ := toWord_prod_of_not_absorbs
      (List.ofFn fun c : Fin k => (w c.succ, π c.succ)) (w 0, π 0)
      (by
        rw [← List.ofFn_succ (f := fun c => (w c, π c))]
        simp only [List.mem_ofFn, forall_exists_index]
        rintro q c rfl
        exact hw c)
      (by
        rw [← List.ofFn_succ (f := fun c => (w c, π c)), List.isChain_iff_getElem]
        intro j hj
        simp only [List.getElem_ofFn]
        exact hab ⟨j, by simpa using hj⟩)
    rw [← List.ofFn_succ (f := fun c => (w c, π c)), List.map_ofFn] at ht
    rw [map_list_prod, List.map_ofFn] at hprod
    have hlist : ∀ (l : List (Fin (k + 1))),
        (l.map of).prod.toWord = l.map fun c => (c, true) := fun l => by
      rw [show (l.map of).prod = mk (l.map fun c => (c, true)) from ?_, toWord_mk,
        IsReduced.reduce_eq ?_]
      · exact List.isChain_iff_getElem.2 fun j hj _ => by simp
      · induction l with
        | nil => rfl
        | cons c l il =>
          rw [List.map_cons, List.map_cons, List.prod_cons, il, of, mul_mk, List.singleton_append]
    have hid : (List.ofFn fun c : Fin (k + 1) => of c).prod.toWord =
        List.ofFn fun c => (c, true) := by
      have := hlist (List.ofFn fun c => c)
      rwa [List.map_ofFn, List.map_ofFn] at this
    have hprod' : (List.ofFn fun c => conjLetter (w c) (π c)).prod =
        (List.ofFn fun c : Fin (k + 1) => of c).prod := by
      rw [← hprod]
      congr 2
      exact funext fun c => (hφ c).symm
    rw [show (List.ofFn ((fun q : List (Fin (k + 1) × Bool) × Fin (k + 1) =>
      conjLetter q.1 q.2) ∘ fun c => (w c, π c))) = List.ofFn fun c => conjLetter (w c) (π c)
      from rfl, hprod', hid] at ht
    have hlen := congrArg List.length ht
    simp only [List.length_ofFn, List.length_append, List.length_cons] at hlen hle heq
    have hnil : ∀ c, w c = [] := fun c => by
      refine heq (List.eq_nil_of_length_eq_zero (by omega)) (by omega) (w c, π c) ?_
      rw [← List.ofFn_succ (f := fun c => (w c, π c))]
      exact List.mem_ofFn.2 ⟨c, rfl⟩
    have hw1 : (List.ofFn fun c : Fin (k + 1) => of (π c)).prod.toWord =
        List.ofFn fun c => (π c, true) := by
      have := hlist (List.ofFn π)
      rwa [List.map_ofFn, List.map_ofFn] at this
    have hπ : ∀ c, π c = c := fun c => by
      rw [show (List.ofFn fun c => conjLetter (w c) (π c)) = List.ofFn fun c => of (π c) from
        congrArg List.ofFn (funext fun c => by simp [hnil, conjLetter, ← one_eq_mk])] at hprod'
      rw [hprod', hid] at hw1
      exact congrArg Prod.fst (congrFun (List.ofFn_inj.1 hw1) c).symm
    refine ⟨1, fun a => ?_⟩
    rw [map_one]
    exact DFunLike.congr_fun (FreeGroup.ext_hom (MonoidHom.id _) φ fun c => by
      simp [hφ, hnil, hπ, conjLetter, ← one_eq_mk]) a

/-- An endomorphism of the free group that sends every generator to a conjugate of some generator
and the product of the generators to a conjugate of itself is the action of a braid followed by
an inner automorphism. -/
theorem exists_artinAction_eq_conj (φ : FreeGroup (Fin n) →* FreeGroup (Fin n))
    (hφ : ∀ c, ∃ i g, φ (of c) = g * of i * g⁻¹) {g : FreeGroup (Fin n)}
    (hprod : φ (List.ofFn fun c : Fin n => of c).prod =
      g * (List.ofFn fun c : Fin n => of c).prod * g⁻¹) :
    ∃ β : BraidGroup n, ∀ a, φ a = g * artinAction β a * g⁻¹ := by
  obtain ⟨β, hβ⟩ := exists_artinAction_eq ((MulAut.conj g⁻¹).toMonoidHom.comp φ)
    (fun c => by
      obtain ⟨i, h, e⟩ := hφ c
      exact ⟨i, g⁻¹ * h, by simp [e]; group⟩)
    (by simp [hprod]; group)
  exact ⟨β, fun a => by rw [hβ]; simp; group⟩

end PlanarMatching.Artin

end
