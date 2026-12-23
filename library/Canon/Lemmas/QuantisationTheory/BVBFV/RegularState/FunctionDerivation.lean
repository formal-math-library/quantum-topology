/-
The derivation of the fields on one component of a functional.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogStates

/-!
# The derivation of the fields on functions of fields

The components of a functional on fields of given words are functions of these fields in all form
degrees.  The derivation of the functional by the de Rham differential of the fields acts on each
component by itself.

## Main definitions

* `QuantisationTheory.BVBFV.replaceField`: a function of fields with one field replaced.
* `QuantisationTheory.BVBFV.functionDerivation`: the derivation.

## Main results

* `QuantisationTheory.BVBFV.orderCoefficient_fieldDerivation`: the components of the derivation of a
  functional.

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ} {k : ℕ}
  {c : Fin k → WordKind ι}

/-- The value of a function of fields on the fields `β` with the field at `a` replaced by `α`, a
form of degree `p`. -/
def replaceField (Φ : FieldFunction n N aPart c) (q : Fin k → ℕ)
    (β : ∀ b, KindForms n N aPart ((c b).inDegree (q b))) (a : Fin k) (p : ℕ)
    (α : KindForms n N aPart ((c a).inDegree p)) : ℂ :=
  let x := update (fun b => (⟨q b, β b⟩ : Σ p, KindForms n N aPart ((c b).inDegree p))) a ⟨p, α⟩
  Φ (fun b => (x b).1) fun b => (x b).2

/-- The derivation by the de Rham differential of the fields on a function of fields. -/
def functionDerivation (Φ : FieldFunction n N aPart c) : FieldFunction n N aPart c := fun q β =>
  ∑ a, ((((∑ b ∈ Finset.univ.filter (fun b => b < a),
      (compositeDegree n (c b).1 (c b).2.1.length - (q b : ℤ))).negOnePow : ℤˣ) : ℤ) : ℂ) *
    replaceField Φ q β a (q a + 1) (signedDerivative (bif (c a).1 then aPart else aPartᶜ)
      (compositeDegree n (c a).1 (c a).2.1.length - q a) (q a) (β a))

/-- The derivation is additive. -/
theorem functionDerivation_add (Φ Ψ : FieldFunction n N aPart c) :
    functionDerivation (fun q β => Φ q β + Ψ q β) =
      fun q β => functionDerivation Φ q β + functionDerivation Ψ q β := by
  funext q β
  simp only [functionDerivation, replaceField, mul_add, Finset.sum_add_distrib]

/-- The derivation commutes with multiplication by scalars. -/
theorem functionDerivation_const_mul (z : ℂ) (Φ : FieldFunction n N aPart c) :
    functionDerivation (fun q β => z * Φ q β) = fun q β => z * functionDerivation Φ q β := by
  funext q β
  simp only [functionDerivation, replaceField, Finset.mul_sum, mul_left_comm z]

/-- The recursion of the derivation on a list given by a function. -/
theorem fieldDerivationAux_ofFn {R : Type} [CommRing R]
    (F : List (compositeSpace n N ι ρ aPart deg).Point → R) :
    ∀ {k : ℕ} (pre : List (compositeSpace n N ι ρ aPart deg).Point)
      (p : Fin k → (compositeSpace n N ι ρ aPart deg).Point),
      fieldDerivationAux F pre (List.ofFn p) = ∑ a,
        koszulSign R (-1) ((compositeSpace n N ι ρ aPart deg).listDegree pre +
          ∑ b ∈ Finset.univ.filter (fun b => b < a),
            (compositeSpace n N ι ρ aPart deg).degree (p b).1) *
        ((fieldDifferential (p a)).map fun y => F (pre ++ List.ofFn (update p a y))).sum
  | 0, pre, p => by simp [fieldDerivationAux]
  | k + 1, pre, p => by
    rw [List.ofFn_succ, fieldDerivationAux, Fin.sum_univ_succ, fieldDerivationAux_ofFn]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun a _ => ?_)
    · simp [List.ofFn_succ]
    · have hf : Finset.univ.filter (fun b : Fin (k + 1) => b < a.succ) =
          insert 0 ((Finset.univ.filter fun b : Fin k => b < a).map (Fin.succEmb k)) := by
        ext b
        cases b using Fin.cases with
        | zero => simp
        | succ b => simp
      rw [hf, Finset.sum_insert (by simp), Finset.sum_map]
      refine congrArg₂ (· * ·) (congrArg _ ?_)
        (congrArg List.sum (List.map_congr_left fun y _ => ?_))
      · simp [GradedSpace.listDegree, add_assoc]
      · rw [List.append_assoc, List.singleton_append, List.ofFn_succ (f := update p a.succ y),
          update_of_ne (Fin.succ_ne_zero a).symm]
        exact congrArg (fun f => F (pre ++ p 0 :: List.ofFn f)) (Fin.tail_update_succ p a y).symm

/-- **The components of the derivation of a functional** are, up to the sign of the residual
variables, the derivations of its components. -/
theorem orderCoefficient_fieldDerivation
    (F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ)
    (r : List ((Bool × ι × ρ) × ℝ)) (c : Fin k → WordKind ι) (e : ℤ) :
    orderCoefficient (fieldDerivation F) r c e = fun q β =>
      (((((compositeSpace n N ι ρ aPart deg).listDegree (r.map residualVariable)).negOnePow : ℤˣ) :
        ℤ) : ℂ) * functionDerivation (orderCoefficient F r c e) q β := by
  funext q β
  have h : ∀ (r : List ((Bool × ι × ρ) × ℝ))
      (pre l : List (compositeSpace n N ι ρ aPart deg).Point),
      fieldDerivationAux F pre (r.map residualVariable ++ l) =
        fieldDerivationAux F (pre ++ r.map residualVariable) l := by
    intro r
    induction r with
    | nil => simp
    | cons x r ih =>
      intro pre l
      rw [List.map_cons, List.cons_append, fieldDerivationAux, ih]
      simp [residualVariable, fieldDifferential]
  have hF : fieldDerivation F (variableList r (fun a => (c a).inDegree (q a)) β) = _ :=
    (h r [] _).trans (fieldDerivationAux_ofFn F _ _)
  rw [orderCoefficient, hF, HahnSeries.coeff_sum, functionDerivation, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hz : ∀ (m : ℤ) (x : LaurentSeries ℂ), (koszulSign (LaurentSeries ℂ) (-1) m * x).coeff e =
      (((m.negOnePow : ℤˣ) : ℤ) : ℂ) * x.coeff e := fun m x => by
    rw [koszulSign, neg_one_mul, Int.negOnePow_neg, ← zsmul_eq_mul, HahnSeries.coeff_smul,
      zsmul_eq_mul]
  rw [hz, Int.negOnePow_add, Units.val_mul, Int.cast_mul, mul_assoc]
  refine congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) rfl ?_)
  refine Eq.trans (congrArg (HahnSeries.coeff · e) (add_zero _)) ?_
  rw [replaceField, orderCoefficient, variableList]
  refine congrArg (fun l => (F (r.map residualVariable ++ List.ofFn l)).coeff e)
    (funext fun b => ?_)
  exact (apply_update (fun b (x : Σ p, KindForms n N aPart ((c b).inDegree p)) =>
    (⟨Sum.inr ((c b).inDegree x.1), x.2⟩ : (compositeSpace n N ι ρ aPart deg).Point))
      (fun b => ⟨q b, β b⟩) a ⟨q a + 1, _⟩ b).symm

end QuantisationTheory.BVBFV

end
