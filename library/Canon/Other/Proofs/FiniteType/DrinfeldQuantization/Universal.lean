import Canon.Other.Proofs.FiniteType.DrinfeldQuantization.EnvelopingPower
import Canon.Other.Proofs.FiniteType.ChordDiagram
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Universal formulas in a symmetric invariant tensor

A chord word with `m` chords on `n` strands gives an element of `U(g)^{⊗n}`: a copy of `t` on
every chord, multiplied along the strands. A universal formula attaches to each `m` a linear
combination of such words, and its value at `t` is a series in `U(g)^{⊗n}[[ℏ]]`.
-/

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]

/-- A multilinear map in `2m` variables evaluated at `m` copies of `t`, the `a`-th copy in the
variables `2a` and `2a + 1`. -/
def contractPairs (t : g ⊗[k] g) {A : Type*} [AddCommGroup A] [Module k A] :
    ∀ m : ℕ, MultilinearMap k (fun _ : Fin (2 * m) ↦ g) A → A
  | 0, f => f fun i ↦ i.elim0
  | m + 1, f => contractPairs t m
      (TensorProduct.lift
        ({ toFun := fun x ↦ (f.curryLeft x).curryLeft
           map_add' := fun x y ↦ by ext; simp
           map_smul' := fun c x ↦ by ext; simp } :
          g →ₗ[k] g →ₗ[k] MultilinearMap k (fun _ : Fin (2 * m) ↦ g) A) t)

namespace ChordWord

variable {n m : ℕ}

/-- The chord ends, strand after strand. -/
def endList (w : ChordWord (Skeleton.strands n) (Fin m)) : List (Fin n × Fin m) :=
  (List.finRange n).flatMap fun s ↦ (w.word (.inr s)).map (Prod.mk s)

theorem count_endList (w : ChordWord (Skeleton.strands n) (Fin m)) (a : Fin m) :
    (w.endList.map Prod.snd).count a = 2 := by
  rw [endList, List.map_flatMap]
  simp only [List.map_map, Function.comp_def, List.map_id', List.count_flatMap]
  rw [← w.count_eq_two a, Fintype.sum_sum_type]
  simp [Fin.sum_univ_def]

theorem card_filter_get {α : Type*} [DecidableEq α] (a : α) :
    ∀ l : List α, (Finset.univ.filter fun i : Fin l.length ↦ l.get i = a).card = l.count a
  | [] => by simp
  | b :: l => by
    rw [List.count_cons, ← card_filter_get a l]
    exact (Fin.card_filter_univ_succ fun i ↦ (b :: l).get i = a).trans
      (by by_cases h : b = a <;> simp [h])

theorem card_endList_fibre (w : ChordWord (Skeleton.strands n) (Fin m)) (a : Fin m) :
    (Finset.univ.filter fun i : Fin w.endList.length ↦ (w.endList.get i).2 = a).card = 2 := by
  rw [← count_endList w a, ← card_filter_get a (w.endList.map Prod.snd)]
  refine Finset.card_equiv (finCongr (by simp)) fun i ↦ ?_
  simp

/-- The position of each chord end, the two ends of a chord in the order in which they occur. -/
def endEquiv (w : ChordWord (Skeleton.strands n) (Fin m)) :
    Fin (2 * m) ≃ Fin w.endList.length :=
  ((finCongr (mul_comm 2 m)).trans finProdFinEquiv.symm).trans <|
    ((Equiv.sigmaEquivProd (Fin m) (Fin 2)).symm.trans <|
      Equiv.sigmaCongrRight fun a ↦
        ((Finset.orderIsoOfFin _ (card_endList_fibre w a)).toEquiv.trans
          (Equiv.subtypeEquivRight fun _ ↦ by simp))).trans
      (Equiv.sigmaFiberEquiv fun i ↦ (w.endList.get i).2)

/-- The value of a chord word at `t`: a copy of `t` on each chord, its first factor at the end
met first, and the factors multiplied in the leg of their strand in the order of the strand.


-/
def evalTensor (w : ChordWord (Skeleton.strands n) (Fin m)) (t : g ⊗[k] g) :
    EnvelopingPower k g n :=
  contractPairs t m
    (((MultilinearMap.mkPiAlgebraFin k w.endList.length (EnvelopingPower k g n)).compLinearMap
      fun i ↦ (leg (w.endList.get i).1).toLinearMap).domDomCongr w.endEquiv.symm)

end ChordWord

variable (k) in
/-- A universal formula on `n` legs in a tensor `t`: for every `m` a linear combination of chord
words with `m` chords on `n` strands, independent of the Lie algebra.


-/
abbrev UniversalFormula (n : ℕ) : Type _ :=
  ∀ m, ChordWord (Skeleton.strands n) (Fin m) →₀ k

/-- The value of a universal formula at `t`, a series in `U(g)^{⊗n}[[ℏ]]`.

-/
def UniversalFormula.eval {n : ℕ} (c : UniversalFormula k n) (t : g ⊗[k] g) :
    PowerSeries (EnvelopingPower k g n) :=
  PowerSeries.mk fun m ↦ (c m).sum fun w r ↦ r • w.evalTensor t

end Canon.FiniteType
