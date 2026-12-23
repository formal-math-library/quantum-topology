import Canon.GroupTheory.Coxeter.Exchange
import Canon.Lemmas.Coxeter.ArtinKPiOne.Dihedral
import Canon.Lemmas.Soergel.Cartan.Dihedral
import Canon.RepresentationTheory.Soergel.Bimodule

/-!
# Bruhat intervals of dihedral groups

For two elements `p` and `q` of a monoid the set `Soergel.GraphBimodule.ball p q l` of the proofs
consists of the alternating products of length less than `l` and the one of length `l` that begins
with `p`.

## Main results

* `Published3.Links.DihedralInterval.ball_eq`: for two generators of a Coxeter group and `l` at most
  the order of their product these are the elements below the alternating product of length `l` in
  the Bruhat order.
* `Published3.Links.DihedralInterval.image_ball`: a homomorphism maps these sets to each other.
-/

open Soergel.GraphBimodule CoxeterSystem

namespace Published3.Links.DihedralInterval

/-- A homomorphism, for example the action of a Coxeter group on a ring of polynomials, maps the
set of alternating products of `p` and `q` to that of their images. -/
theorem image_ball {M N : Type*} [Monoid M] [Monoid N] (f : M →* N) (p q : M) (l : ℕ) :
    f '' ball p q l = ball (f p) (f q) l := by
  have h : ∀ (j : ℕ) (p q : M), f (altProd p q j) = altProd (f p) (f q) j := fun j => by
    induction j with
    | zero => exact fun _ _ => map_one f
    | succ j ih => exact fun p q => by rw [altProd_succ, map_mul, ih, altProd_succ]
  ext w
  simp only [ball, Set.mem_image, Set.mem_ofPred_eq, ← h]
  aesop

/-- An alternating product grows at the right by one of its two factors. -/
theorem exists_altProd_succ {M : Type*} [Monoid M] (l : ℕ) (p q : M) :
    altProd p q (l + 1) = altProd p q l * p ∨ altProd p q (l + 1) = altProd p q l * q := by
  induction l generalizing p q with
  | zero => exact Or.inl (by simp [altProd_succ])
  | succ l ih =>
    rw [altProd_succ p q (l + 1), altProd_succ p q l, mul_assoc, mul_assoc]
    exact (ih q p).symm.imp (congrArg (p * ·)) (congrArg (p * ·))

/-- Multiplication by one of the two factors gives an alternating product again. -/
theorem exists_mul_altProd {M : Type*} [Monoid M] {p q x : M} (hp : p * p = 1) {l : ℕ}
    (h : ∃ k ≤ l, x = altProd p q k ∨ x = altProd q p k) :
    ∃ k ≤ l + 1, p * x = altProd p q k ∨ p * x = altProd q p k := by
  obtain ⟨k, hk, rfl | rfl⟩ := h
  · obtain _ | k := k
    · exact ⟨1, by omega, Or.inl rfl⟩
    · exact ⟨k, by omega, Or.inr (by rw [altProd_succ, ← mul_assoc, hp, one_mul])⟩
  · exact ⟨k + 1, by omega, Or.inl rfl⟩

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {i j : B}

/-- The words in two generators give alternating products of at most their length. -/
theorem exists_wordProd_eq {ω : List B} (hω : ∀ a ∈ ω, a = i ∨ a = j) :
    ∃ k ≤ ω.length, cs.wordProd ω = altProd (cs.simple i) (cs.simple j) k ∨
      cs.wordProd ω = altProd (cs.simple j) (cs.simple i) k := by
  induction ω with
  | nil => exact ⟨0, le_rfl, Or.inl (by simp)⟩
  | cons a ω ih =>
    have h := ih fun b hb => hω b (List.mem_cons_of_mem a hb)
    rw [wordProd_cons, List.length_cons]
    rcases hω a List.mem_cons_self with rfl | rfl
    · exact exists_mul_altProd (cs.simple_mul_simple_self a) h
    · obtain ⟨k, hk, h⟩ := h
      obtain ⟨k', hk', h'⟩ := exists_mul_altProd (cs.simple_mul_simple_self a) ⟨k, hk, h.symm⟩
      exact ⟨k', hk', h'.symm⟩

/-- An alternating product is the value of a word in the two generators. -/
theorem exists_word (l : ℕ) (i j : B) : ∃ ω : List B, (∀ a ∈ ω, a = i ∨ a = j) ∧ ω.length = l ∧
    cs.wordProd ω = altProd (cs.simple i) (cs.simple j) l := by
  induction l generalizing i j with
  | zero => exact ⟨[], by simp, rfl, by simp⟩
  | succ l ih =>
    obtain ⟨ω, h1, h2, h3⟩ := ih j i
    refine ⟨i :: ω, fun a ha => ?_, by simp [h2], by rw [wordProd_cons, h3, altProd_succ]⟩
    exact (List.mem_cons.1 ha).elim Or.inl fun h => (h1 a h).symm

/-- The isomorphism with the group of the Coxeter matrix preserves lengths. -/
theorem length_mulEquiv (w : W) : M.toCoxeterSystem.length (cs.mulEquiv w) = cs.length w := by
  have h : ∀ ω, cs.mulEquiv (cs.wordProd ω) = M.toCoxeterSystem.wordProd ω := fun ω => by
    simp only [wordProd, map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i _ => cs.mulEquiv.apply_symm_apply _)
  refine le_antisymm ?_ ?_
  · obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
    rw [h, hω.eq]
    exact length_wordProd_le _ _
  · obtain ⟨ω, hω, hw⟩ := M.toCoxeterSystem.exists_isReduced (cs.mulEquiv w)
    rw [hw, hω.eq, cs.mulEquiv.injective (hw.trans (h ω).symm)]
    exact length_wordProd_le _ _

variable [Finite B]

/-- An alternating product of two generators has the length of its word, up to the order of the
product of the two. -/
theorem length_altProd (hij : i ≠ j) {l : ℕ} (hl : M i j = 0 ∨ l ≤ M i j) :
    cs.length (altProd (cs.simple i) (cs.simple j) l) = l := by
  classical
  have := Fintype.ofFinite B
  have h : ∀ (l : ℕ) (i j : B), cs.mulEquiv (altProd (cs.simple i) (cs.simple j) l) =
      (M.toCoxeterSystem.wordProd (alternatingWord j i l))⁻¹ := fun l => by
    induction l with
    | zero => simp [alternatingWord]
    | succ l ih =>
      intro i j
      rw [altProd_succ, map_mul, ih, alternatingWord_succ, List.concat_eq_append, wordProd_append,
        wordProd_singleton, mul_inv_rev, inv_simple]
      exact congrArg (· * _) (cs.mulEquiv.apply_symm_apply _)
  rw [← length_mulEquiv, h, length_inv,
    M.length_alternatingWord_eq hij.symm (by rwa [M.symmetric j i])]

/-- **Bruhat intervals.** Let `s` and `t` be two generators of a Coxeter group and `l` at most the
order of `s t`. The alternating products of length less than `l` and the one of length `l` that
begins with `s` are the elements below the latter in the Bruhat order. -/
theorem ball_eq (hij : i ≠ j) {l : ℕ} (hl : M i j = 0 ∨ l ≤ M i j) :
    ball (cs.simple i) (cs.simple j) l =
      {w | cs.BruhatLE w (altProd (cs.simple i) (cs.simple j) l)} := by
  have hlen : ∀ k ≤ l, cs.length (altProd (cs.simple i) (cs.simple j) k) = k := fun k hk =>
    length_altProd cs hij (by omega)
  have hlen' : ∀ k ≤ l, cs.length (altProd (cs.simple j) (cs.simple i) k) = k := fun k hk =>
    length_altProd cs hij.symm (by rw [M.symmetric j i]; omega)
  have up : ∀ d k, k + d = l → cs.BruhatLE (altProd (cs.simple i) (cs.simple j) k)
      (altProd (cs.simple i) (cs.simple j) l) := fun d => by
    induction d with
    | zero => exact fun k hk => hk ▸ .refl
    | succ d ih =>
      refine fun k hk => .head ?_ (ih (k + 1) (by omega))
      have h : cs.length (altProd (cs.simple i) (cs.simple j) k) <
          cs.length (altProd (cs.simple i) (cs.simple j) (k + 1)) := by
        rw [hlen k (by omega), hlen (k + 1) (by omega)]
        exact k.lt_succ_self
      rcases exists_altProd_succ k (cs.simple i) (cs.simple j) with h' | h'
      · exact ⟨_, cs.isReflection_simple i, h', h⟩
      · exact ⟨_, cs.isReflection_simple j, h', h⟩
  ext w
  constructor
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact up (l - k) k (by omega)
    · refine .head ⟨(altProd (cs.simple j) (cs.simple i) k)⁻¹ * cs.simple i *
        altProd (cs.simple j) (cs.simple i) k, ⟨_, i, by rw [inv_inv]⟩, ?_, ?_⟩
        (up (l - (k + 1)) (k + 1) (by omega))
      · rw [altProd_succ]
        group
      · rw [hlen' k hk.le, hlen (k + 1) hk]
        exact k.lt_succ_self
  · intro h
    have key : w = altProd (cs.simple i) (cs.simple j) l ∨
        ∃ ω : List B, (∀ a ∈ ω, a = i ∨ a = j) ∧ ω.length < l ∧ cs.wordProd ω = w := by
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl => exact Or.inl rfl
      | @head a b hab _ ih =>
        obtain ⟨t, ht, rfl, hlt⟩ := hab
        obtain ⟨ω, h1, h2, h3⟩ : ∃ ω : List B, (∀ a ∈ ω, a = i ∨ a = j) ∧ ω.length ≤ l ∧
            cs.wordProd ω = a * t := by
          rcases ih with h | ⟨ω, h1, h2, h3⟩
          · obtain ⟨ω, h1, h2, h3⟩ := exists_word cs l i j
            exact ⟨ω, h1, h2.le, h3.trans h.symm⟩
          · exact ⟨ω, h1, h2.le, h3⟩
        have h4 : cs.wordProd ω * t = a := by rw [h3, mul_assoc, ht.mul_self, mul_one]
        obtain ⟨m, hm, hme⟩ := List.mem_iff_getElem.mp
          (cs.mem_rightInvSeq_of_isRightInversion ⟨ht, by rwa [h4, h3]⟩)
        have hm' : m < ω.length := by rwa [length_rightInvSeq] at hm
        refine Or.inr ⟨ω.eraseIdx m, fun a ha => h1 a (List.mem_of_mem_eraseIdx ha), ?_, ?_⟩
        · rw [List.length_eraseIdx_of_lt hm']
          omega
        · rw [← wordProd_mul_getD_rightInvSeq, List.getD_eq_getElem _ 1 hm, hme, h4]
    rcases key with rfl | ⟨ω, h1, h2, rfl⟩
    · exact Or.inl ⟨l, le_rfl, rfl⟩
    · obtain ⟨k, hk, h | h⟩ := exists_wordProd_eq cs h1
      · exact Or.inl ⟨k, by omega, h⟩
      · exact Or.inr ⟨k, by omega, h⟩

end Published3.Links.DihedralInterval
