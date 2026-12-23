/-
The commutator of the Laplacian with a primitive field as a sum of pairs.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.LeafShift.Master
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.PairList

/-!
# Primitives paired with dual representatives

The commutator of the Laplacian with the field of the primitives puts the coordinate of each
primitive and that of the dual of its target in front of the state, with the sign that makes them
the product of the two forms in the change of the propagator.

## Main definitions

* `QuantisationTheory.BVBFV.leafPairLeft`, `QuantisationTheory.BVBFV.leafPairRight`: its two
  coordinates.
* `QuantisationTheory.BVBFV.leafPairSign`: the sign.

## Main results

* `QuantisationTheory.BVBFV.laplacianCommutator_primitiveField`
* `QuantisationTheory.BVBFV.apply_composeField_primitiveField`: the leaves with the differentials.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)
  {T : Type} [Fintype T] {p : T → ℕ} {inA : T → Bool} {hp : ∀ t, p t ≤ n}
  {β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p t)]→L[ℝ] ℝ}
  (target : T → W.Res)
  (htarget : ∀ t, cond (inA t) (n + 1 - W.deg (target t)) (W.deg (target t)) = p t + 1)

/-- The coordinate of a pair on the side of the `A`-fields. -/
abbrev leafPairLeft (t : T) : (withTests W inA hp β).Res :=
  cond (inA t) (Sum.inl (target t)) (Sum.inr (t, false))

/-- The coordinate of a pair on the side of the `B`-fields. -/
abbrev leafPairRight (t : T) : (withTests W inA hp β).Res :=
  cond (inA t) (Sum.inr (t, false)) (Sum.inl (target t))

variable (n p inA) in
/-- The sign of the pair of `t`. -/
def leafPairSign (t : T) : ℤ :=
  ((cond (inA t) ((n : ℤ) + ((n : ℤ) + 1) * p t) (1 + (n : ℤ) * p t)).negOnePow : ℤˣ)

omit [Fintype T] in
include hp htarget in
/-- The sign is that of the Laplacian, of the field and of passing the dual coordinate. -/
theorem leafPairSign_eq (t : T) :
    (leafPairSign n p inA t : StateRing) =
      koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (W.deg (target t) : ℤ))) *
        (cond (inA t) 1 (koszulSign StateRing 1 ((W.deg (target t) : ℤ) - 2)) *
          (((cond (inA t) ((n : ℤ) - p t - 1) (1 - (p t : ℤ))).negOnePow : ℤ) :
            StateRing)) := by
  have h := htarget t
  have := hp t
  have := W.deg_le (target t)
  cases hb : inA t <;> simp only [hb, cond_true, cond_false] at h ⊢ <;>
    simp only [leafPairSign, hb, cond_true, cond_false, koszulSign, one_mul, ← Int.cast_mul,
      ← Units.val_mul, ← Int.negOnePow_add] <;>
    refine congrArg (fun u : ℤˣ => ((u : ℤ) : StateRing)) ((Int.negOnePow_eq_iff _ _).2 ?_)
  · rw [show (W.deg (target t) : ℤ) = (p t : ℤ) + 1 by omega]
    exact ⟨(n : ℤ) * p t, by ring⟩
  · rw [show (W.deg (target t) : ℤ) = (n : ℤ) - (p t : ℤ) by omega]
    obtain ⟨a, ha⟩ := Int.even_mul_pred_self (n : ℤ)
    exact ⟨a + p t, by linear_combination ha⟩

open Classical in
/-- The images of a coordinate of the space. -/
theorem apply_primitiveField_inl {ι : Type} (b : Bool) (j : ι) (r : W.Res) (v : ℝ) :
    (primitiveField W (β := β) (hp := hp) target htarget ι).apply
        ⟨Sum.inl (b, j, Sum.inl r), v⟩ =
      ((Finset.univ.filter fun t => target t = r ∧ b = !inA t).toList).map fun t =>
        (⟨Sum.inl (b, j, Sum.inr (t, false)),
          (((((withTests W inA hp β).variables ι).degree
            (Sum.inl (b, j, Sum.inr (t, false)))).negOnePow : ℤ) : ℝ) * v⟩ :
          ((withTests W inA hp β).variables ι).Point) :=
  List.map_map ..

variable {ι : Type} [Fintype ι]

/-- **The commutator is the sum of the pairs.** -/
theorem laplacianCommutator_primitiveField
    {ψ : List ((withTests W inA hp β).variables ι).Point → StateRing}
    (hψ : ψ ∈ formalFunctionals ((withTests W inA hp β).variables ι) StateRing)
    (m : List ((withTests W inA hp β).variables ι).Point) :
    laplacianCommutator (primitiveField W (β := β) (hp := hp) target htarget ι) ψ m =
      ∑ i, ∑ t, (leafPairSign n p inA t : StateRing) *
        ψ (pairList m i (leafPairLeft W target t) (leafPairRight W target t)) := by
  classical
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (Fintype.sum_sum_type _).trans ?_
  rw [Finset.sum_eq_zero (s := (Finset.univ : Finset (T × Bool))) fun te _ => ?_, add_zero]
  swap
  · have hnil : ∀ b, (primitiveField W (β := β) (hp := hp) target htarget ι).apply
        (residualPoint (withTests W inA hp β) b i (Sum.inr te)) = [] := fun b => rfl
    rw [hnil false, hnil true]
    simp
  have hint : ∀ (z : ℤ) (u : StateRing), ((z : ℝ)) • u = (z : StateRing) * u :=
    fun z u => by
    rw [Int.cast_smul_eq_zsmul, zsmul_eq_mul]
  set σ : Bool → T → ℤ := fun b t =>
    ((((withTests W inA hp β).variables ι).degree
      (Sum.inl (b, i, Sum.inr (t, false)))).negOnePow : ℤˣ)
  have hA : ∀ r, (((primitiveField W (β := β) (hp := hp) target htarget ι).apply
        (residualPoint (withTests W inA hp β) false i (Sum.inl r))).map fun y =>
          ψ (y :: residualPoint (withTests W inA hp β) true i (Sum.inl r) :: m)).sum =
      ∑ t, if target t = r ∧ false = !inA t then (σ false t : StateRing) *
        ψ (pairList m i (Sum.inl r) (Sum.inr (t, false))) else 0 := by
    intro r
    refine Eq.trans ?_ ((Finset.sum_map_toList _ _).trans (Finset.sum_filter _ _))
    refine (congrArg (fun xs => (List.map _ xs).sum)
      (apply_primitiveField_inl W target htarget false i r (1 : ℝ))).trans ?_
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    exact ((apply_residual_cons hψ []
      (residualPoint (withTests W inA hp β) true i (Sum.inl r) :: m) false i
      (Sum.inr (t, false)) _).trans (congrArg (· • _) (mul_one _))).trans (hint _ _)
  have hB : ∀ r, (((primitiveField W (β := β) (hp := hp) target htarget ι).apply
        (residualPoint (withTests W inA hp β) true i (Sum.inl r))).map fun y =>
          ψ (residualPoint (withTests W inA hp β) false i (Sum.inl r) :: y :: m)).sum =
      ∑ t, if target t = r ∧ true = !inA t then (σ true t : StateRing) *
        ψ (pairList m i (Sum.inr (t, false)) (Sum.inl r)) else 0 := by
    intro r
    refine Eq.trans ?_ ((Finset.sum_map_toList _ _).trans (Finset.sum_filter _ _))
    refine (congrArg (fun xs => (List.map _ xs).sum)
      (apply_primitiveField_inl W target htarget true i r (1 : ℝ))).trans ?_
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    exact ((apply_residual_cons hψ
      [residualPoint (withTests W inA hp β) false i (Sum.inl r)] m true i
      (Sum.inr (t, false)) _).trans (congrArg (· • _) (mul_one _))).trans (hint _ _)
  refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) (b := ∑ r : W.Res,
    koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (W.deg r : ℤ))) *
      ((∑ t, if target t = r ∧ false = !inA t then (σ false t : StateRing) *
          ψ (pairList m i (Sum.inl r) (Sum.inr (t, false))) else 0) +
        koszulSign StateRing 1 ((W.deg r : ℤ) - 2) *
          ∑ t, if target t = r ∧ true = !inA t then (σ true t : StateRing) *
            ψ (pairList m i (Sum.inr (t, false)) (Sum.inl r)) else 0)) ?_
  · rw [← hA r, ← hB r]
    rfl
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_eq_single (target t) fun r hr => by simp [Ne.symm hr]]
  rw [leafPairSign_eq W (hp := hp) target htarget t]
  cases hb : inA t
  · simp only [hb, Bool.not_false, and_true, and_false, Bool.false_eq_true, if_false, if_true,
      zero_add, cond_false, leafPairLeft, leafPairRight, mul_assoc]
    refine congrArg (_ * ·) (congrArg (_ * ·) (congrArg (· * _) ?_))
    refine congrArg (fun z : ℤ => ((z.negOnePow : ℤˣ) : ℤ) |> fun u => (u : StateRing)) ?_
    show (1 : ℤ) - (probeDegree n p inA (t, false) : ℤ) = _
    simp [probeDegree, hb]
  · simp only [hb, Bool.not_true, and_true, and_false, Bool.true_eq_false, if_false, if_true,
      add_zero, mul_zero, cond_true, one_mul, leafPairLeft, leafPairRight, mul_assoc]
    refine congrArg (_ * ·) (congrArg (· * _) ?_)
    refine congrArg (fun z : ℤ => ((z.negOnePow : ℤˣ) : ℤ) |> fun u => (u : StateRing)) ?_
    show (probeDegree n p inA (t, false) : ℤ) - 2 = _
    have := hp t
    simp [probeDegree, hb]
    omega

omit [Fintype ι] in
open Classical in
/-- **The leaves with the differentials**: after the differential, the field takes a coordinate
of the space to those of the `dβ t` of its side. -/
theorem apply_composeField_primitiveField (b : Bool) (j : ι) (r : W.Res) (v : ℝ) :
    (composeField (primitiveField W (β := β) (hp := hp) target htarget ι)
        (testsDifferential W inA hp β ι)).apply ⟨Sum.inl (b, j, Sum.inl r), v⟩ =
      ((Finset.univ.filter fun t => target t = r ∧ b = !inA t).toList).map fun t =>
        (⟨Sum.inl (b, j, Sum.inr (t, true)), v⟩ :
          ((withTests W inA hp β).variables ι).Point) := by
  rw [apply_composeField, apply_primitiveField_inl, List.flatMap_map, List.map_eq_flatMap]
  refine List.flatMap_congr fun t ht => ?_
  obtain ⟨-, rfl⟩ := (Finset.mem_filter.1 (Finset.mem_toList.1 ht)).2
  simp only [GradedMap.apply, testsDifferential, if_true, List.map_cons, List.map_nil]
  refine congrArg (fun w : ℝ => [(⟨Sum.inl (!inA t, j, Sum.inr (t, true)), w⟩ :
    ((withTests W inA hp β).variables ι).Point)]) ?_
  show (_ : ℝ) * (_ * v) = v
  rw [← mul_assoc, ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add, ← two_mul,
    Int.negOnePow_two_mul]
  simp

end QuantisationTheory.BVBFV
