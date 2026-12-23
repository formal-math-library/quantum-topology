/-
The labels of sl(N) at level K: their number and their involution.
-/
import Canon.TopologicalTheories.ConformalBlocks.Labels
import Canon.Lemmas.RootSystem.TypeAForm
import Canon.Lemmas.RootSystem.LongestWordWeights
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card

/-!
# The labels of `sl(N)` at level `K`

* `QuantisationTheory.LevelLabels.natCard_levelLabel`: there are `(N - 1 + K).choose K` labels.
* `QuantisationTheory.LevelLabels.weightWord_eq_neg_rev`: in type `A` a longest word of the Weyl
  group sends a weight to minus its coordinates in reverse order.
* `QuantisationTheory.LevelLabels.dual_eq_neg_weightWord`: hence the involution of the labels is
  `λ ↦ -w₀ λ` for every longest word of `w₀`.
-/

open QuantumGroup QuantumGroup.CartanDatum FarTopology.ConformalBlocks

namespace QuantisationTheory.LevelLabels

/-- The weights of level `K` of type `A` are the distributions of `K` over one more place. -/
theorem natCard_levelWeights_typeA {n : ℕ} (hn : 1 ≤ n) (K : ℕ) :
    Nat.card ((typeA n).levelWeights K) = (n + K).choose K := by
  let f : ((typeA n).levelWeights K) → {P : Fin (n + 1) → ℕ // ∑ i, P i = K} := fun x =>
    ⟨Fin.cons (K - ∑ i, (x.1 i).toNat) fun i => (x.1 i).toNat, by
      obtain ⟨h0, h1⟩ := (mem_levelWeights_typeA_iff hn).1 x.2
      have h2 : ((∑ i, (x.1 i).toNat : ℕ) : ℤ) = ∑ i, x.1 i := by
        rw [Nat.cast_sum]
        exact Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (h0 i)
      rw [Fin.sum_cons]
      omega⟩
  have hf : Function.Bijective f := by
    refine ⟨fun x y h => Subtype.ext (funext fun i => ?_), fun P => ?_⟩
    · have e := congrFun (congrArg Subtype.val h) i.succ
      simp only [f, Fin.cons_succ] at e
      have := ((mem_levelWeights_typeA_iff hn).1 x.2).1 i
      have := ((mem_levelWeights_typeA_iff hn).1 y.2).1 i
      omega
    · have hP := P.2
      rw [Fin.sum_univ_succ] at hP
      have hx : (fun i : Fin n => (P.1 i.succ : ℤ)) ∈ (typeA n).levelWeights K := by
        refine (mem_levelWeights_typeA_iff hn).2 ⟨fun i => Nat.cast_nonneg _, ?_⟩
        rw [← Nat.cast_sum]
        omega
      refine ⟨⟨_, hx⟩, Subtype.ext (funext fun j => ?_)⟩
      cases j using Fin.cases with
      | zero => simp only [f, Fin.cons_zero, Int.toNat_natCast]; omega
      | succ i => simp only [f, Fin.cons_succ, Int.toNat_natCast]
  rw [Nat.card_eq_of_bijective f hf,
    Nat.card_congr (Sym.equivNatSumOfFintype (Fin (n + 1)) K).symm, Nat.card_eq_fintype_card,
    Sym.card_sym_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq]
  congr 1
  omega

/-- There are `(N - 1 + K).choose K` labels. -/
theorem natCard_levelLabel {N : ℕ} (hN : 2 ≤ N) (K : ℕ) :
    Nat.card (LevelLabel hN K) = (N - 1 + K).choose K :=
  natCard_levelWeights_typeA (by omega) K

/-- A permutation of `0, …, n` that lowers the successor of each number by one is the reversal. -/
theorem eq_rev_of_succ {n : ℕ} (p : Equiv.Perm (Fin (n + 1)))
    (h : ∀ k : Fin n, (p k.succ : ℤ) = p k.castSucc - 1) (k : Fin (n + 1)) : p k = k.rev := by
  have h0 : ∀ j : Fin (n + 1), (p j : ℤ) = p 0 - j := by
    intro j
    induction j using Fin.induction with
    | zero => simp
    | succ i ih =>
      rw [h i, ih, Fin.val_succ, Fin.val_castSucc]
      push_cast
      omega
  have hlast := h0 (Fin.last n)
  rw [Fin.val_last] at hlast
  have hk := h0 k
  have := (p 0).isLt
  have := (p (Fin.last n)).isLt
  refine Fin.ext ?_
  rw [Fin.val_rev]
  omega

/-- In coordinates a word of simple reflections of type `A` permutes. -/
theorem exists_perm_weightWord_typeAWeight {n : ℕ} (w : List (Fin n)) :
    ∃ p : Equiv.Perm (Fin (n + 1)),
      ∀ f, (typeA n).weightWord w (typeAWeight n f) = typeAWeight n (f ∘ p) := by
  induction w with
  | nil => exact ⟨1, fun _ => rfl⟩
  | cons i w ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨(Equiv.swap i.castSucc i.succ).trans p, fun f => ?_⟩
    rw [weightWord_cons, hp, simpleReflection_typeAWeight]
    rfl

/-- In type `A` a longest word of the Weyl group sends a weight, in the coordinates at the
simple coroots, to minus its coordinates in reverse order. -/
theorem weightWord_eq_neg_rev {n : ℕ} {w : List (Fin n)} (hw : (typeA n).IsLongestWord w)
    (x : Fin n → ℤ) : (typeA n).weightWord w x = -(x ∘ Fin.rev) := by
  obtain ⟨p, hp⟩ := exists_perm_weightWord_typeAWeight w
  have hT := (isFiniteType_typeA n).toWeight_twoRho
  have h2ρ : typeAWeight n (fun i : Fin (n + 1) => (n : ℤ) - 2 * (i : ℕ)) =
      (typeA n).toWeight (⇑(typeA n).twoRho) := by
    rw [hT]
    funext i
    simp only [typeAWeight_apply, rho, Pi.smul_apply, Fin.val_castSucc, Fin.val_succ,
      nsmul_eq_mul]
    push_cast
    ring
  have hneg : (typeA n).weightWord w ((typeA n).toWeight (⇑(typeA n).twoRho)) =
      -(typeA n).toWeight (⇑(typeA n).twoRho) := by
    rw [← toWeight_wordProd, IsLongestWord.wordProd_twoRho _ hw, Finsupp.coe_neg, toWeight_neg]
  rw [← h2ρ, hp] at hneg
  have hrev := eq_rev_of_succ p fun k => by
    have e := congrFun hneg k
    simp only [typeAWeight_apply, Pi.neg_apply, Function.comp_apply, Fin.val_castSucc,
      Fin.val_succ] at e
    push_cast at e
    omega
  obtain ⟨f, rfl, -⟩ := exists_typeAWeight_eq x
  rw [hp]
  funext k
  simp only [typeAWeight_apply, Pi.neg_apply, Function.comp_apply, hrev, Fin.rev_castSucc,
    Fin.rev_succ]
  ring

/-- The involution of the labels is `λ ↦ -w₀ λ`, for every longest word of `w₀`. -/
theorem dual_eq_neg_weightWord {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {w : List (Fin (N - 1))}
    (hw : (typeA (N - 1)).IsLongestWord w) (a : LevelLabel hN K) :
    (ModularFunctor.LabelSet.dual a).weight.1 = -(typeA (N - 1)).weightWord w a.weight.1 := by
  rw [weightWord_eq_neg_rev hw, neg_neg]
  rfl

/-- A longest word exists, so the description of the involution is never empty. -/
theorem exists_isLongestWord_typeA (n : ℕ) : ∃ w, (typeA n).IsLongestWord w :=
  IsFiniteType.exists_isLongestWord _ (isFiniteType_typeA n)

end QuantisationTheory.LevelLabels
