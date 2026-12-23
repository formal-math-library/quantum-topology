import Canon.Lemmas.WFoam.Weight.Strands
import Canon.Lemmas.RingTheory.FreeAlgebraWords
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Weights of trees and wheels

For a weight system in which the tails act through the polynomials in the coordinates of
`ξ₀, …, ξ_{n-1} ∈ g`, the weight of the tree of a word with its heads on strand `j` above all
the tails is the sum over the colourings of the product of the coordinates followed by the
product of the head operators (`WFoamB.WeightSystem.diagramWeight_tree`), with the two factors
in the other order when the heads stand below the tails
(`WFoamB.WeightSystem.diagramWeight_lowerTree`).  The wheel of a cyclic word, cut at its last
letter, acts as the multiplication by the trace of the product of the adjoint matrices of the
`ξ`'s along the word (`WFoamB.WeightSystem.sum_diagramWeight_wheelTerms`): the iterated
bracket of heads is the head of the iterated bracket, and its commutator with the last tail is
the coadjoint action.
-/

namespace WFoamB

namespace StrandDiagram

variable {n : ℕ}

/-- The words of the tails of the first `L` letters of a word, the tail `p` on the strand of
the `p`-th letter, in increasing order. -/
def tailWords (v : List (Fin n)) (L : ℕ) (m : Fin n) : List (ℕ ⊕ ℕ) :=
  ((List.range L).filter fun p => v[p]? = some m).map Sum.inl

/-- The words with the letters `x` on the strand `l` and nothing elsewhere. -/
def wordsOn (l : Fin n) (x : List (ℕ ⊕ ℕ)) (m : Fin n) : List (ℕ ⊕ ℕ) :=
  if m = l then x else []

/-- All tails of the first `L` letters appear once. -/
theorem ends_tailWords_perm (v : List (Fin n)) {L : ℕ} (hL : L ≤ v.length) :
    (ArrowWord.ends (tailWords v L)).Perm ((List.range L).map Sum.inl) := by
  have hnd : (ArrowWord.ends (tailWords v L)).Nodup := by
    unfold ArrowWord.ends tailWords
    rw [List.nodup_flatMap]
    refine ⟨fun m _ => (List.nodup_range.filter _).map Sum.inl_injective, ?_⟩
    refine (List.nodup_finRange n).imp fun {a b} hab => ?_
    intro x hx hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    obtain ⟨q, hq, hqp⟩ := List.mem_map.1 hy
    obtain rfl := Sum.inl.inj hqp
    have h1 := of_decide_eq_true (List.mem_filter.1 hp).2
    have h2 := of_decide_eq_true (List.mem_filter.1 hq).2
    exact hab (Option.some.inj (h1.symm.trans h2))
  refine (List.perm_ext_iff_of_nodup hnd (List.nodup_range.map Sum.inl_injective)).2 fun x => ?_
  simp only [ArrowWord.ends, tailWords, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨m, p, ⟨hp, -⟩, rfl⟩
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨v[p]'(hp.trans_le hL), p, ⟨hp, List.getElem?_eq_getElem _⟩, rfl⟩

/-- All letters put on one strand appear once. -/
theorem ends_wordsOn_perm (l : Fin n) (x : List (ℕ ⊕ ℕ)) :
    (ArrowWord.ends (wordsOn l x)).Perm x := by
  obtain ⟨a, b, hab⟩ := List.append_of_mem (List.mem_finRange l)
  have hnd : (a ++ l :: b).Nodup := hab ▸ List.nodup_finRange n
  have hnd' := List.nodup_append.1 hnd
  unfold ArrowWord.ends
  rw [hab, List.flatMap_append, List.flatMap_cons]
  have h1 : a.flatMap (wordsOn l x) = [] := List.flatMap_eq_nil_iff.2 fun m hm =>
    if_neg fun h => hnd'.2.2 m hm l List.mem_cons_self h
  have h2 : b.flatMap (wordsOn l x) = [] := List.flatMap_eq_nil_iff.2 fun m hm =>
    if_neg fun (h : m = l) => (List.nodup_cons.1 hnd'.2.1).1 (h ▸ hm)
  rw [h1, h2, List.nil_append, List.append_nil, wordsOn, if_pos rfl]

/-- The tails and the heads of `d` arrows, listed together. -/
theorem allEnds_perm (d : ℕ) :
    ((List.range d).flatMap fun a => [(Sum.inl a : ℕ ⊕ ℕ), Sum.inr a]).Perm
      ((List.range d).map Sum.inl ++ (List.range d).map Sum.inr) := by
  induction List.range d with
  | nil => exact List.Perm.nil
  | cons a l ih =>
    rw [List.flatMap_cons, List.map_cons, List.map_cons, List.cons_append, List.cons_append,
      List.nil_append]
    exact List.Perm.cons _ ((List.Perm.cons _ ih).trans List.perm_middle.symm)

/-- Tails and one block of heads, in either order, form a diagram. -/
theorem isValid_tailWords_append (v : List (Fin n)) (l : Fin n) {L d : ℕ} (hL : L ≤ v.length)
    {x : List (ℕ ⊕ ℕ)}
    (hx : ((List.range L).map Sum.inl ++ x).Perm
      ((List.range d).map Sum.inl ++ (List.range d).map Sum.inr)) :
    (ArrowWord.degree (fun m => tailWords v L m ++ wordsOn l x m) = d ∧
      ArrowWord.IsValid fun m => tailWords v L m ++ wordsOn l x m) ∧
    (ArrowWord.degree (fun m => wordsOn l x m ++ tailWords v L m) = d ∧
      ArrowWord.IsValid fun m => wordsOn l x m ++ tailWords v L m) := by
  refine ⟨ArrowWord.isValid_of_perm ?_, ArrowWord.isValid_of_perm ?_⟩
  · refine (List.flatMap_append_perm _ _ _).symm.trans ?_
    exact (((ends_tailWords_perm v hL).append (ends_wordsOn_perm l x)).trans hx).trans
      (allEnds_perm d).symm
  · refine (List.flatMap_append_perm _ _ _).symm.trans ?_
    refine List.perm_append_comm.trans ?_
    exact (((ends_tailWords_perm v hL).append (ends_wordsOn_perm l x)).trans hx).trans
      (allEnds_perm d).symm

/-- The words and the degree of a tree. -/
theorem tree_val (j : Fin n) (w : List (Fin n)) :
    (tree j w).1 = (fun m => tailWords w w.length m ++
        wordsOn j ((List.range w.length).map Sum.inr) m) ∧ (tree j w).degree = w.length := by
  obtain ⟨⟨h1, h2⟩, -⟩ := isValid_tailWords_append w j le_rfl (d := w.length)
    (x := (List.range w.length).map Sum.inr) (List.Perm.refl _)
  have e : tree j w = ⟨_, h2⟩ := dif_pos h2
  exact ⟨congrArg Subtype.val e, (congrArg degree e).trans h1⟩

/-- The diagram of a word with its heads on strand `j` below all the tails. -/
def lowerTree (j : Fin n) (w : List (Fin n)) : StrandDiagram n :=
  ofWord fun m => wordsOn j ((List.range w.length).map Sum.inr) m ++ tailWords w w.length m

/-- The words and the degree of a lowered tree. -/
theorem lowerTree_val (j : Fin n) (w : List (Fin n)) :
    (lowerTree j w).1 = (fun m => wordsOn j ((List.range w.length).map Sum.inr) m ++
        tailWords w w.length m) ∧ (lowerTree j w).degree = w.length := by
  obtain ⟨-, h1, h2⟩ := isValid_tailWords_append w j le_rfl (d := w.length)
    (x := (List.range w.length).map Sum.inr) (List.Perm.refl _)
  have e : lowerTree j w = ⟨_, h2⟩ := dif_pos h2
  exact ⟨congrArg Subtype.val e, (congrArg degree e).trans h1⟩

/-- The orders of an iterated commutator are orders of its letters. -/
theorem combOrders_perm (k : ℕ) :
    ∀ so ∈ combOrders k, so.2.Perm (List.range (k + 1)) := by
  have h : ∀ l : List ℕ, ∀ so ∈ l.foldr (fun p acc => acc.flatMap fun so =>
      [(so.1, p :: so.2), (-so.1, so.2 ++ [p])]) [((1 : ℤ), [k])], so.2.Perm (l ++ [k]) := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      intro so hso
      rw [List.foldr_cons, List.mem_flatMap] at hso
      obtain ⟨t, ht, hs⟩ := hso
      rcases List.mem_cons.1 hs with rfl | hs
      · exact (ih t ht).cons p
      · obtain rfl := List.mem_singleton.1 hs
        exact List.perm_append_singleton p t.2 |>.trans ((ih t ht).cons p)
  intro so hso
  rw [List.range_succ]
  exact h _ so hso

/-- The signed sum of the products along the orders of an iterated commutator is the iterated
commutator. -/
theorem sum_combOrders {A : Type*} [Ring A] (f : ℕ → A) (k : ℕ) :
    ((combOrders k).map fun so => (so.1 : A) * (so.2.map f).prod).sum =
      (List.range k).foldr (fun p z => f p * z - z * f p) (f k) := by
  unfold combOrders
  induction List.range k with
  | nil => simp
  | cons p l ih =>
    rw [List.foldr_cons, List.foldr_cons, ← ih]
    generalize l.foldr (fun p acc => acc.flatMap fun so =>
      [(so.1, p :: so.2), (-so.1, so.2 ++ [p])]) [((1 : ℤ), [k])] = acc
    induction acc with
    | nil => simp
    | cons so acc ih' =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih', List.map_cons, List.sum_cons]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.map_append,
        List.prod_cons, List.prod_append, List.prod_nil, Int.cast_neg, neg_mul, add_zero, mul_one,
        mul_add, add_mul, ← mul_assoc, (Int.cast_commute so.1 (f p)).eq]
      abel

/-- The two diagrams of a wheel with given order of the heads, cut at its last letter. -/
theorem wheelTerms_append (u : List (Fin n)) (l : Fin n) :
    wheelTerms (u ++ [l]) = (combOrders u.length).flatMap fun so =>
      [(so.1, ofWord fun m => tailWords (u ++ [l]) u.length m ++
          wordsOn l (so.2.map Sum.inr ++ [Sum.inl u.length]) m),
        ((-1) * so.1, ofWord fun m => tailWords (u ++ [l]) u.length m ++
          wordsOn l (Sum.inl u.length :: so.2.map Sum.inr) m)] := by
  unfold wheelTerms
  rw [List.getLast?_concat]
  simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel, tailWords, wordsOn]

/-- The letters of a wheel with an order of its heads. -/
theorem wheel_letters_perm (u : List (Fin n)) {so : ℤ × List ℕ}
    (hso : so ∈ combOrders u.length) :
    ((List.range u.length).map Sum.inl ++ (so.2.map Sum.inr ++ [Sum.inl u.length])).Perm
      ((List.range (u.length + 1)).map Sum.inl ++ (List.range (u.length + 1)).map Sum.inr) := by
  have h := (combOrders_perm _ so hso).map (Sum.inr : ℕ → ℕ ⊕ ℕ)
  rw [List.range_succ (n := u.length), List.map_append, List.map_singleton, List.append_assoc]
  refine List.Perm.append_left _ ?_
  refine List.perm_append_comm.trans ?_
  exact (List.Perm.cons _ (by rwa [List.range_succ] at h))

end StrandDiagram

namespace WeightSystem

open MvPolynomial StrandDiagram

variable {n : ℕ} {K : Type*} [Field K] {κ : Type*} {A : Type*} [Ring A] [Algebra K A]

/-- The product of the operators of one block of letters on a strand. -/
theorem wordsProd_wordsOn (g : Fin n → ℕ ⊕ ℕ → A) (l : Fin n) (x : List (ℕ ⊕ ℕ)) :
    wordsProd g (wordsOn l x) = (x.map (g l)).prod := by
  obtain ⟨a, b, hab⟩ := List.append_of_mem (List.mem_finRange l)
  have hnd' := List.nodup_append.1 (hab ▸ List.nodup_finRange n : (a ++ l :: b).Nodup)
  unfold wordsProd
  rw [hab, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  have h1 : (a.map fun m => ((wordsOn l x m).map (g m)).prod).prod = 1 :=
    List.prod_eq_one fun y hy => by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hy
      simp [wordsOn, show m ≠ l from fun h => hnd'.2.2 m hm l List.mem_cons_self h]
  have h2 : (b.map fun m => ((wordsOn l x m).map (g m)).prod).prod = 1 :=
    List.prod_eq_one fun y hy => by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hy
      simp [wordsOn, show m ≠ l from fun h => (List.nodup_cons.1 hnd'.2.1).1 (h ▸ hm)]
  rw [h1, h2, one_mul, mul_one, wordsOn, if_pos rfl]

variable (τ : MvPolynomial (Fin n × κ) K →ₐ[K] A) (H : Fin n → κ → A)

/-- The product of the operators of the tails of a word: one polynomial. -/
theorem wordsProd_tailWords {d L : ℕ} (φ : Fin d → κ) (v : List (Fin n)) (hv : L ≤ v.length)
    (hd : L ≤ d) :
    wordsProd (letterOp (fun i a => τ (X (i, a))) H φ) (tailWords v L) =
      τ (∏ p : Fin L, X (v[(p : ℕ)]'(p.2.trans_le hv), φ ⟨p, p.2.trans_le hd⟩)) := by
  classical
  let x : Fin n × (ℕ ⊕ ℕ) → MvPolynomial (Fin n × κ) K := fun q => match q.2 with
    | Sum.inl p => if h : p < d then X (q.1, φ ⟨p, h⟩) else 1
    | Sum.inr _ => 1
  have hmem : ∀ q, q ∈ placedLetters (tailWords v L) ↔
      ∃ p, ∃ hp : p < L, q = (v[p]'(hp.trans_le hv), Sum.inl p) := by
    rintro ⟨m, e⟩
    simp only [placedLetters, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
      Prod.mk.injEq, tailWords, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨m', -, ⟨p, ⟨hp, hm⟩, rfl⟩, rfl, rfl⟩
      refine ⟨p, hp, ?_, rfl⟩
      rw [List.getElem?_eq_getElem (hp.trans_le hv)] at hm
      exact (Option.some.inj hm).symm
    · rintro ⟨p, hp, rfl, rfl⟩
      exact ⟨_, _, ⟨p, ⟨hp, List.getElem?_eq_getElem _⟩, rfl⟩, rfl, rfl⟩
  have hmap : (placedLetters (tailWords v L)).map
      (fun q => letterOp (fun i a => τ (X (i, a))) H φ q.1 q.2) =
      ((placedLetters (tailWords v L)).map x).map τ := by
    rw [List.map_map]
    refine List.map_congr_left fun q hq => ?_
    obtain ⟨p, hp, rfl⟩ := (hmem q).1 hq
    simp [x, letterOp, hp.trans_le hd]
  have hperm : (placedLetters (tailWords v L)).Perm
      (List.ofFn fun p : Fin L => (v[(p : ℕ)]'(p.2.trans_le hv), (Sum.inl (p : ℕ) : ℕ ⊕ ℕ))) := by
    refine (List.perm_ext_iff_of_nodup ?_ ?_).2 fun q => ?_
    · refine List.Nodup.of_map Prod.snd ?_
      unfold placedLetters
      rw [List.map_flatMap]
      simp only [List.map_map, Function.comp_def]
      simpa [ArrowWord.ends] using (List.Perm.nodup_iff (ends_tailWords_perm v hv)).2
        (List.nodup_range.map Sum.inl_injective)
    · exact List.nodup_ofFn.2 fun p q h => Fin.ext (Sum.inl.inj (congrArg Prod.snd h))
    · rw [hmem, List.mem_ofFn]
      exact ⟨fun ⟨p, hp, h⟩ => ⟨⟨p, hp⟩, h.symm⟩, fun ⟨p, h⟩ => ⟨p, p.2, h.symm⟩⟩
  rw [wordsProd_eq_prod, hmap, ← map_list_prod, (hperm.map x).prod_eq, List.map_ofFn,
    List.prod_ofFn]
  refine congrArg τ (Finset.prod_congr rfl fun p _ => ?_)
  simp [x, p.2.trans_le hd]

/-- The product of a list of arrow heads on a strand. -/
theorem prod_map_range_inr {d : ℕ} (φ : Fin d → κ) (j : Fin n) :
    (((List.range d).map Sum.inr).map (letterOp (fun i a => τ (X (i, a))) H φ j)).prod =
      (List.ofFn fun p => H j (φ p)).prod := by
  rw [List.map_map, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun p _ => ?_)
  simp [letterOp]

variable [Fintype κ] {τ H} {C : κ → κ → κ → K}

/-- The weight of the tree of a word. -/
theorem diagramWeight_tree (hR : IsRep (fun i a => τ (X (i, a))) H C) (j : Fin n)
    (w : List (Fin n)) :
    diagramWeight (fun i a => τ (X (i, a))) H (tree j w) = ∑ φ : Fin w.length → κ,
      τ (∏ p : Fin w.length, X (w[(p : ℕ)], φ p)) * (List.ofFn fun p => H j (φ p)).prod := by
  unfold diagramWeight wordWeight
  rw [(tree_val j w).2, (tree_val j w).1]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [wordsProd_append _ _ _ fun i k hik => commute_letterOp hR φ hik,
    wordsProd_tailWords τ H φ w le_rfl le_rfl, wordsProd_wordsOn, prod_map_range_inr]

/-- The weight of the lowered tree of a word. -/
theorem diagramWeight_lowerTree (hR : IsRep (fun i a => τ (X (i, a))) H C) (j : Fin n)
    (w : List (Fin n)) :
    diagramWeight (fun i a => τ (X (i, a))) H (lowerTree j w) = ∑ φ : Fin w.length → κ,
      (List.ofFn fun p => H j (φ p)).prod * τ (∏ p : Fin w.length, X (w[(p : ℕ)], φ p)) := by
  unfold diagramWeight wordWeight
  rw [(lowerTree_val j w).2, (lowerTree_val j w).1]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [wordsProd_append _ _ _ fun i k hik => commute_letterOp hR φ hik,
    wordsProd_tailWords τ H φ w le_rfl le_rfl, wordsProd_wordsOn, prod_map_range_inr]

variable {g : Type*} [LieRing g] [LieAlgebra K g] (bg : Module.Basis κ K g)

variable (H) in
/-- The head operator of an element of the Lie algebra on a strand. -/
noncomputable def headMap (i : Fin n) : g →ₗ[K] A :=
  bg.constr K (H i)

variable (hR : IsRep (fun i a => τ (X (i, a))) H fun c d b => bg.repr ⁅bg c, bg d⁆ b)
include hR

/-- The head operators represent the Lie algebra. -/
theorem headMap_lie (i : Fin n) (x y : g) :
    headMap H bg i ⁅x, y⁆ =
      headMap H bg i x * headMap H bg i y - headMap H bg i y * headMap H bg i x := by
  let l : g →ₗ[K] g →ₗ[K] A := LinearMap.mk₂ K (fun x y => headMap H bg i ⁅x, y⁆)
    (fun x x' y => by simp [add_lie]) (fun c x y => by simp [smul_lie])
    (fun x y y' => by simp [lie_add]) fun c x y => by simp [lie_smul]
  let r : g →ₗ[K] g →ₗ[K] A := LinearMap.mk₂ K (fun x y =>
      headMap H bg i x * headMap H bg i y - headMap H bg i y * headMap H bg i x)
    (fun x x' y => by simp only [map_add, add_mul, mul_add]; abel)
    (fun c x y => by simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_sub])
    (fun x y y' => by simp only [map_add, add_mul, mul_add]; abel)
    fun c x y => by simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_sub]
  have h : l = r := bg.ext fun c => bg.ext fun d => by
    change headMap H bg i ⁅bg c, bg d⁆ = _ - _
    rw [headMap, Module.Basis.constr_basis, Module.Basis.constr_basis, hR.lie_HH,
      Module.Basis.constr_apply_fintype]
    rfl
  exact LinearMap.congr_fun₂ h x y

/-- A head operator past a coordinate: the coadjoint action. -/
theorem headMap_mul_sub (i : Fin n) (a : κ) (z : g) :
    headMap H bg i z * τ (X (i, a)) - τ (X (i, a)) * headMap H bg i z =
      τ (∑ b, bg.repr ⁅bg b, z⁆ a • X (i, b)) := by
  have hz : ∀ b, bg.repr ⁅bg b, z⁆ a = ∑ c, bg.repr z c * bg.repr ⁅bg b, bg c⁆ a := by
    intro b
    conv_lhs => rw [← bg.sum_repr z]
    rw [lie_sum, map_sum, Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun c _ => by
      rw [lie_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
  simp only [headMap, Module.Basis.constr_apply_fintype, Module.Basis.equivFun_apply, map_sum,
    map_smul, hz, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Finset.sum_smul,
    ← Finset.sum_sub_distrib, ← smul_sub, hR.lie_HT, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

omit hR in
/-- A sum over the colourings of a word, the first letter split off. -/
theorem sum_cons_length {α M : Type*} [AddCommMonoid M] (i : α) (v : List α)
    (f : (Fin (i :: v).length → κ) → M) :
    ∑ φ, f φ = ∑ c, ∑ φ : Fin v.length → κ, f (Fin.cons c φ) :=
  ((Fin.consEquiv fun _ : Fin (v.length + 1) => κ).sum_comp f).symm.trans (Fintype.sum_prod_type _)

omit hR in
/-- The entries of a product of adjoint matrices of generic elements. -/
theorem prod_adjoint_apply [DecidableEq κ] (v : List (Fin n)) (b a : κ) :
    ((v.map fun i => Matrix.of fun b a =>
      ∑ c, (X (i, c) : MvPolynomial (Fin n × κ) K) * MvPolynomial.C (bg.repr ⁅bg c, bg a⁆ b)).prod
        b a) =
      ∑ φ : Fin v.length → κ, (∏ p : Fin v.length, X (v[(p : ℕ)], φ p)) *
        MvPolynomial.C
          (bg.repr ((List.ofFn fun p => bg (φ p)).foldr (fun x z => ⁅x, z⁆) (bg a)) b) := by
  induction v generalizing b a with
  | nil =>
    simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]
  | cons i v ih =>
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
    simp only [Matrix.of_apply, ih, Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [sum_cons_length]
    rw [Finset.sum_comm_cycle]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun φ _ => ?_
    simp only [List.length_cons, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ, List.ofFn_succ, List.foldr_cons]
    generalize (List.ofFn fun p => bg (φ p)).foldr (fun x z => ⁅x, z⁆) (bg a) = z
    have hz : bg.repr ⁅bg c, z⁆ b = ∑ y, bg.repr z y * bg.repr ⁅bg c, bg y⁆ b := by
      conv_lhs => rw [← bg.sum_repr z]
      rw [lie_sum, map_sum, Finsupp.finsetSum_apply]
      exact Finset.sum_congr rfl fun y _ => by
        rw [lie_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [hz, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [map_mul, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ]
    ring

/-- The weight of a wheel, cut at its last letter: the multiplication by the trace of the
product of the adjoint matrices along the word. -/
theorem sum_diagramWeight_wheelTerms [DecidableEq κ] (u : List (Fin n)) (l : Fin n) :
    ((wheelTerms (u ++ [l])).map fun t =>
        (t.1 : A) * diagramWeight (fun i a => τ (X (i, a))) H t.2).sum =
      τ (Matrix.trace ((l :: u).map fun i => Matrix.of fun b a =>
        ∑ c, (X (i, c) : MvPolynomial (Fin n × κ) K) *
          MvPolynomial.C (bg.repr ⁅bg c, bg a⁆ b)).prod) := by
  let P : (Fin (u.length + 1) → κ) → A :=
    fun φ => τ (∏ p : Fin u.length, X (u[(p : ℕ)], φ p.castSucc))
  let hd : (Fin (u.length + 1) → κ) → List ℕ → A := fun φ so =>
    ((so.map Sum.inr).map (letterOp (fun i a => τ (X (i, a))) H φ l)).prod
  have hterm : ∀ so ∈ combOrders u.length,
      diagramWeight (fun i a => τ (X (i, a))) H
          (ofWord fun m => tailWords (u ++ [l]) u.length m ++
            wordsOn l (so.2.map Sum.inr ++ [Sum.inl u.length]) m) =
        ∑ φ, P φ * (hd φ so.2 * τ (X (l, φ (Fin.last _)))) ∧
      diagramWeight (fun i a => τ (X (i, a))) H
          (ofWord fun m => tailWords (u ++ [l]) u.length m ++
            wordsOn l (Sum.inl u.length :: so.2.map Sum.inr) m) =
        ∑ φ, P φ * (τ (X (l, φ (Fin.last _))) * hd φ so.2) := by
    intro so hso
    have hp := wheel_letters_perm u hso
    have hp' : ((List.range u.length).map Sum.inl ++
        (Sum.inl u.length :: so.2.map Sum.inr)).Perm
        ((List.range (u.length + 1)).map Sum.inl ++ (List.range (u.length + 1)).map Sum.inr) :=
      (List.Perm.append_left _ (List.perm_append_singleton _ _).symm).trans hp
    obtain ⟨⟨hd1, hv1⟩, -⟩ := isValid_tailWords_append (u ++ [l]) l (by simp) hp
    obtain ⟨⟨hd2, hv2⟩, -⟩ := isValid_tailWords_append (u ++ [l]) l (by simp) hp'
    have e1 : ofWord _ = (⟨_, hv1⟩ : StrandDiagram n) := dif_pos hv1
    have e2 : ofWord _ = (⟨_, hv2⟩ : StrandDiagram n) := dif_pos hv2
    rw [e1, e2]
    unfold diagramWeight wordWeight StrandDiagram.degree
    rw [hd1, hd2]
    have hP : ∀ φ : Fin (u.length + 1) → κ,
        wordsProd (letterOp (fun i a => τ (X (i, a))) H φ) (tailWords (u ++ [l]) u.length) =
          P φ := by
      intro φ
      rw [wordsProd_tailWords τ H φ (u ++ [l]) (by simp) (Nat.le_succ _)]
      refine congrArg τ (Finset.prod_congr rfl fun p _ => ?_)
      rw [List.getElem_append_left p.2]
      rfl
    have hlast : ∀ φ : Fin (u.length + 1) → κ,
        letterOp (fun i a => τ (X (i, a))) H φ l (Sum.inl u.length) =
          τ (X (l, φ (Fin.last _))) := fun φ => by simp [letterOp, Fin.last]
    constructor <;> refine Finset.sum_congr rfl fun φ _ => ?_ <;>
      rw [wordsProd_append _ _ _ fun i k hik => commute_letterOp hR φ hik, hP, wordsProd_wordsOn]
    · simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
        hlast, hd]
    · simp only [List.map_cons, List.prod_cons, hlast, hd]
  have hsum : ((wheelTerms (u ++ [l])).map fun t =>
      (t.1 : A) * diagramWeight (fun i a => τ (X (i, a))) H t.2).sum =
      ∑ φ : Fin (u.length + 1) → κ, P φ *
        (((combOrders u.length).map fun so => (so.1 : A) * hd φ so.2).sum *
            τ (X (l, φ (Fin.last _))) -
          τ (X (l, φ (Fin.last _))) *
            ((combOrders u.length).map fun so => (so.1 : A) * hd φ so.2).sum) := by
    rw [wheelTerms_append]
    generalize hc : combOrders u.length = cs at hterm
    clear hc
    induction cs with
    | nil => simp
    | cons so cs ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append,
        ih fun s hs => hterm s (List.mem_cons_of_mem _ hs)]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        (hterm so List.mem_cons_self).1, (hterm so List.mem_cons_self).2, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun φ _ => ?_
      simp only [← zsmul_eq_mul, neg_one_mul, neg_smul, smul_mul_assoc, mul_smul_comm, mul_sub,
        add_mul, mul_add]
      abel
  have hnest : ∀ φ : Fin (u.length + 1) → κ,
      ((combOrders u.length).map fun so => (so.1 : A) * hd φ so.2).sum =
        headMap H bg l ((List.ofFn fun p : Fin u.length => bg (φ p.castSucc)).foldr
          (fun x z => ⁅x, z⁆) (bg (φ (Fin.last _)))) := by
    intro φ
    simp only [hd, List.map_map]
    rw [sum_combOrders, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.foldr_map,
      List.foldr_map]
    have hbase : (letterOp (fun i a => τ (X (i, a))) H φ l ∘ Sum.inr) u.length =
        headMap H bg l (bg (φ (Fin.last _))) := by
      simp [letterOp, headMap, Fin.last]
    rw [hbase]
    induction List.finRange u.length with
    | nil => rfl
    | cons p ps ih =>
      rw [List.foldr_cons, List.foldr_cons, ih, headMap_lie bg hR]
      have hp : (letterOp (fun i a => τ (X (i, a))) H φ l ∘ Sum.inr) (p : ℕ) =
          headMap H bg l (bg (φ p.castSucc)) := by
        simp [letterOp, headMap, Nat.lt_succ_of_lt p.2, Fin.castSucc, Fin.castAdd, Fin.castLE]
      rw [hp]
  rw [hsum]
  simp only [hnest, headMap_mul_sub bg hR, P, ← map_mul, ← map_sum]
  refine congrArg τ ?_
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, prod_adjoint_apply]
  rw [← (Fin.snocEquiv fun _ : Fin (u.length + 1) => κ).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Fin.snocEquiv_apply, Fin.snoc_castSucc, Fin.snoc_last, Finset.mul_sum]
  conv_rhs => rw [sum_cons_length, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun φ _ => ?_
  simp only [List.length_cons, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ, List.ofFn_succ, List.foldr_cons, Fin.val_zero, List.getElem_cons_zero,
    Fin.val_succ, List.getElem_cons_succ, MvPolynomial.smul_eq_C_mul]
  ring

end WeightSystem

end WFoamB
