import Canon.Other.Proofs.FiniteType.KashiwaraVergne
import Canon.Other.Proofs.Lemmas.FiniteType.Associator.LowDegree
import Canon.Other.Proofs.Lemmas.FiniteType.KashiwaraVergne.ChordAction
import Canon.Other.Proofs.Lemmas.FiniteType.KashiwaraVergne.Divergence
import Canon.Other.Proofs.Lemmas.FiniteType.KashiwaraVergne.Group

/-!
# The pentagon solution of an associator

An associator `Φ` gives the tangential derivation `ψ = -(log Φ)(t¹², t²³)`: its exponential is
inverse to `Φ(t¹², t²³)`, it kills `x + y + z`, has divergence zero and starts with
`-[t¹², t²³] / 24`, and its exponential solves the pentagon equation.

## Main results

* `Canon.FiniteType.IsDrinfeldSeries.exists_pentagonSolution`
-/

namespace Canon

noncomputable section

open GradedCompletion FreeSeries Finset

attribute [local instance] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Y : Type*} {m n : ℕ}

namespace TangentialDerivation

/-- The exponential of the value of a Lie series is the value of its exponential. -/
theorem exp_lieEval_toLinearMap (U : Y → TangentialDerivation R n) {φ : FreeSeries R Y}
    (hφ : φ ∈ lieSeries R Y) :
    (lieEval U φ).exp.toLinearMap = evalOperators (fun y => (U y).toEnd)
      (GradedCompletion.exp φ (component_zero_of_mem_lieSeries hφ)) :=
  exp_toLinearMap_eq_evalOperators (raisesDegree_family U) φ _ (toEnd_lieEval U hφ).symm

omit [Algebra ℚ R] in
/-- A Lie series evaluated at derivations that kill a series kills it. -/
theorem toEnd_lieEval_apply_eq_zero (U : Y → TangentialDerivation R n) {φ : FreeSeries R Y}
    (hφ : φ ∈ lieSeries R Y) {s : FreeSeries R (Fin n)} (hs : ∀ y, (U y).toEnd s = 0) :
    (lieEval U φ).toEnd s = 0 := by
  have key : ∀ a ∈ lieWords R Y, FreeAlgebra.lift R (fun y => (U y).toEnd) a s = 0 := by
    intro a ha
    refine LieSubalgebra.lieSpan_induction
      (p := fun a _ => FreeAlgebra.lift R (fun y => (U y).toEnd) a s = 0) R ?_ ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨y, rfl⟩; simpa using hs y
    · simp
    · intro a b _ _ h1 h2; simp [h1, h2]
    · intro r a _ h1; simp [h1]
    · intro a b _ _ h1 h2; simp [LieRing.of_associative_ring_bracket, h1, h2]
  rw [toEnd_lieEval U hφ, evalOperators_apply]
  exact GradedCompletion.ext fun k => by simp [seriesSum, key _ (mem_lieSeries.mp hφ _)]

/-- The derivations `t¹²` and `t²³` of series in three variables, as chords between neighbouring
strands. -/
def threeStrandChords : Fin 2 → TangentialDerivation R 3 :=
  ![chordDerivation 0 1, chordDerivation 1 2]

omit [Algebra ℚ R] in
theorem toEnd_threeStrandChords :
    (fun y => (threeStrandChords (R := R) y).toEnd) =
      ![(exchange.pullback ![some 0, some 1, none] : TangentialDerivation R 3).toEnd,
        (exchange.pullback ![none, some 0, some 1] : TangentialDerivation R 3).toEnd] := by
  funext y
  fin_cases y <;> simp [threeStrandChords, chordDerivation_zero_one, chordDerivation_one_two]

/-- The simplicial and coproduct images of a series in `t¹²` and `t²³` act as the images of the
series on three strands. -/
theorem exp_pullback_lieEval_threeStrandChords (f : Fin m → Option (Fin 3))
    {φ : FreeSeries R (Fin 2)} (hφ : φ ∈ lieSeries R (Fin 2)) :
    ((lieEval threeStrandChords φ).pullback f).exp.toLinearMap =
      HorizontalChordAlgebra.seriesAction (HorizontalChordAlgebra.strandMapSeries f
        (FiniteType.onThreeStrands
          (GradedCompletion.exp φ (component_zero_of_mem_lieSeries hφ)))) := by
  rw [pullback_lieEval _ f hφ, exp_lieEval_toLinearMap _ hφ]
  have e : (fun y => ((threeStrandChords (R := R) y).pullback f).toEnd) =
      fun y => HorizontalChordAlgebra.action (![HorizontalChordAlgebra.blockChord f 0 1,
        HorizontalChordAlgebra.blockChord f 1 2] y) := by
    have h : ∀ i j : Fin 3, i ≠ j → ((chordDerivation (R := R) i j).pullback f).toEnd =
        HorizontalChordAlgebra.action (HorizontalChordAlgebra.blockChord f i j) := by
      intro i j hij
      rw [pullback_chordDerivation f hij, HorizontalChordAlgebra.blockChord, if_neg hij]
      simp only [map_sum, HorizontalChordAlgebra.action_chord]
      exact (map_sum toEndHom _ _).trans (sum_congr rfl fun a _ => map_sum toEndHom _ _)
    funext y
    fin_cases y <;> simp [threeStrandChords, h]
  rw [e]
  refine HorizontalChordAlgebra.evalOperators_action _ _ _ fun k => ?_
  rw [HorizontalChordAlgebra.strandMapSeries, component_map, FiniteType.component_onThreeStrands,
    ← AlgHom.comp_apply]
  refine AlgHom.congr_fun (FreeAlgebra.hom_ext (funext fun y => ?_)) _
  fin_cases y <;> simp

end TangentialDerivation

namespace FiniteType

open TangentialDerivation HorizontalChordAlgebra

variable {K : Type*} [CommRing K] [Algebra ℚ K] {Φ : FreeSeries K (Fin 2)}

theorem IsDrinfeldSeries.component_one_log (h : IsDrinfeldSeries Φ) :
    component 1 (GradedCompletion.log Φ h.isGroupLike.1) = 0 := by
  have e := congrArg (component 1) (GradedCompletion.exp_log Φ h.isGroupLike.1)
  rw [component_one_exp] at e
  rw [e, component_one_fin_two, h.linear_eq_zero.1, h.linear_eq_zero.2]
  simp

theorem IsDrinfeldSeries.component_two_log (h : IsDrinfeldSeries Φ) :
    component 2 (GradedCompletion.log Φ h.isGroupLike.1) =
      algebraMap ℚ K (1 / 24) •
        (FreeAlgebra.ι K 0 * FreeAlgebra.ι K 1 - FreeAlgebra.ι K 1 * FreeAlgebra.ι K 0) := by
  have hmem := log_mem_lieSeries h.isGroupLike
  have e := congrArg (component 2) (GradedCompletion.exp_log Φ h.isGroupLike.1)
  rw [component_two_exp, h.component_one_log] at e
  have e' : component 2 (GradedCompletion.log Φ h.isGroupLike.1) = component 2 Φ := by
    simpa using e
  have hd : ∀ i : Fin 2, FreeSeries.coeff [i, i] Φ = 0 := fun i => by
    have h0 := coeff_replicate_of_mem_lieSeries hmem i (k := 2) (by omega)
    simpa [FreeSeries.coeff, e'] using h0
  rw [e', component_two_fin_two, hd, hd, h.quadratic.1, h.quadratic.2]
  simp [sub_eq_add_neg]

theorem IsDrinfeldSeries.component_zero_neg_log (h : IsDrinfeldSeries Φ) :
    component 0 (-GradedCompletion.log Φ h.isGroupLike.1) = 0 := by
  simp [GradedCompletion.component_zero_log]

theorem IsDrinfeldSeries.mul_exp_neg_log (h : IsDrinfeldSeries Φ) :
    Φ * GradedCompletion.exp (-GradedCompletion.log Φ h.isGroupLike.1) h.component_zero_neg_log =
      1 := by
  conv_lhs => arg 1; rw [← GradedCompletion.exp_log Φ h.isGroupLike.1]
  rw [← GradedCompletion.exp_add_of_commute _ _
      (Commute.refl (GradedCompletion.log Φ h.isGroupLike.1)).neg_right,
    GradedCompletion.exp_congr (add_neg_cancel _), GradedCompletion.exp_zero]

theorem IsDrinfeldSeries.exp_neg_log_mul (h : IsDrinfeldSeries Φ) :
    GradedCompletion.exp (-GradedCompletion.log Φ h.isGroupLike.1) h.component_zero_neg_log * Φ =
      1 := by
  conv_lhs => arg 2; rw [← GradedCompletion.exp_log Φ h.isGroupLike.1]
  rw [← GradedCompletion.exp_add_of_commute _ _
      (Commute.refl (GradedCompletion.log Φ h.isGroupLike.1)).neg_left,
    GradedCompletion.exp_congr (neg_add_cancel _), GradedCompletion.exp_zero]

/-- An associator gives a special tangential derivation of divergence zero, starting with
`-[t¹², t²³] / 24`, whose exponential is inverse to `Φ(t¹², t²³)` and solves the pentagon
equation. -/
theorem IsDrinfeldSeries.exists_pentagonSolution (h : IsDrinfeldSeries Φ) :
    ∃ ψ : TangentialDerivation K 3,
      (exchangeEval Φ : Module.End K (FreeSeries K (Fin 3))) * ψ.exp.toLinearMap = 1 ∧
      ψ.toEnd (FreeSeries.var 0 + FreeSeries.var 1 + FreeSeries.var 2) = 0 ∧
      ψ.divergence = 0 ∧
      ψ ∈ filtration 2 ∧
      ψ + algebraMap ℚ K (1 / 24) •
          ⁅(exchange.pullback ![some 0, some 1, none] : TangentialDerivation K 3),
            (exchange.pullback ![none, some 0, some 1] : TangentialDerivation K 3)⁆ ∈
        filtration 3 ∧
      (⟨ψ.pullback ![some 0, some 0, some 1, some 2]⟩ : TangentialAut K 4) *
          ⟨ψ.pullback ![some 0, some 1, some 2, some 2]⟩ =
        ⟨ψ.pullback ![some 0, some 1, some 2, none]⟩ *
            ⟨ψ.pullback ![some 0, some 1, some 1, some 2]⟩ *
          ⟨ψ.pullback ![none, some 0, some 1, some 2]⟩ := by
  have hL := neg_mem (log_mem_lieSeries h.isGroupLike)
  set L := GradedCompletion.log Φ h.isGroupLike.1
  set U := threeStrandChords (R := K)
  refine ⟨lieEval U (-L), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [exchangeEval, ← toEnd_threeStrandChords, exp_lieEval_toLinearMap U hL,
      ← evalOperators_mul (raisesDegree_family U), h.mul_exp_neg_log]
    exact LinearMap.ext fun s => evalOperators_one _ s
  · refine toEnd_lieEval_apply_eq_zero U hL fun y => ?_
    rw [← Fin.sum_univ_three (f := fun l => (var l : FreeSeries K (Fin 3)))]
    fin_cases y <;> exact toEnd_chordDerivation_sum _ _
  · refine divergence_lieEval_eq_zero U hL fun y => ?_
    fin_cases y <;> simp [U, threeStrandChords, divergence, divergenceSeries_chordDerivation]
  · refine lieEval_mem_filtration U hL fun k hk => ?_
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact h.component_zero_neg_log
    · simp [L, h.component_one_log]
  · have hb : var 0 * var 1 - var 1 * var 0 ∈ lieSeries K (Fin 2) :=
      commutator_mem_lieSeries (var_mem_lieSeries 0) (var_mem_lieSeries 1)
    have hχ := add_mem hL (Submodule.smul_mem _ (algebraMap ℚ K (1 / 24)) hb)
    have e : lieEval U (-L + algebraMap ℚ K (1 / 24) • (var 0 * var 1 - var 1 * var 0)) =
        lieEval U (-L) + algebraMap ℚ K (1 / 24) •
          ⁅(exchange.pullback ![some 0, some 1, none] : TangentialDerivation K 3),
            (exchange.pullback ![none, some 0, some 1] : TangentialDerivation K 3)⁆ := by
      rw [lieEval_add U hL (Submodule.smul_mem _ _ hb), lieEval_smul U _ hb]
      congr 2
      refine toEnd_injective ?_
      rw [toEnd_lieEval U hb, toEnd_lie, ← evalOperatorsHom_apply _ (raisesDegree_family U),
        map_sub, map_mul, map_mul]
      simp only [evalOperatorsHom_apply, evalOperators_var (raisesDegree_family U)]
      simp [U, threeStrandChords,
        chordDerivation_zero_one, chordDerivation_one_two]
    rw [← e]
    refine lieEval_mem_filtration U hχ fun k hk => ?_
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · simp [L, component_mul, component_var, GradedCompletion.component_zero_log]
    · simp [L, h.component_one_log, component_mul, component_var,
        Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ]
    · simp [L, h.component_two_log, component_mul, component_var,
        Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ]
  · set E := GradedCompletion.exp (-L) h.component_zero_neg_log
    set x := onThreeStrands Φ
    set y := onThreeStrands E
    have hxy : x * y = 1 := by rw [← map_mul, h.mul_exp_neg_log, map_one]
    have hyx : y * x = 1 := by rw [← map_mul, h.exp_neg_log_mul, map_one]
    have hP : ∀ f : Fin 4 → Option (Fin 3),
        strandMapSeries (R := K) f x * strandMapSeries f y = 1 ∧
          strandMapSeries (R := K) f y * strandMapSeries f x = 1 := fun f =>
      ⟨by rw [← map_mul, hxy, map_one], by rw [← map_mul, hyx, map_one]⟩
    have hp : pentagonLeft x = pentagonRight x := h.pentagon
    rw [pentagonLeft, pentagonRight] at hp
    have key : strandMapSeries (R := K) ![some 0, some 0, some 1, some 2] y *
          strandMapSeries ![some 0, some 1, some 2, some 2] y =
        strandMapSeries ![some 0, some 1, some 2, none] y *
            strandMapSeries ![some 0, some 1, some 1, some 2] y *
          strandMapSeries ![none, some 0, some 1, some 2] y := by
      have l : ∀ (a : Fin 4 → Option (Fin 3)) (z : gradedCompletion (degree K 4)),
          strandMapSeries a y * (strandMapSeries a x * z) = z := fun a z => by
        rw [← mul_assoc, (hP a).2, one_mul]
      have r : ∀ (a : Fin 4 → Option (Fin 3)) (z : gradedCompletion (degree K 4)),
          strandMapSeries a x * (strandMapSeries a y * z) = z := fun a z => by
        rw [← mul_assoc, (hP a).1, one_mul]
      refine left_inv_eq_right_inv
        (a := strandMapSeries (R := K) ![some 0, some 1, some 2, some 2] x *
          strandMapSeries ![some 0, some 0, some 1, some 2] x) ?_ ?_
      · simp [mul_assoc, (hP _).2, l]
      · rw [← hp]
        simp [mul_assoc, (hP _).1, r]
    have hψ := fun f : Fin 4 → Option (Fin 3) => exp_pullback_lieEval_threeStrandChords f hL
    refine TangentialAut.ext_exp (AlgHom.toLinearMap_injective ?_)
    simp only [TangentialAut.exp_log_mul, AlgHom.comp_toLinearMap, U, hψ]
    rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul,
      ← map_mul, ← map_mul]
    exact congrArg seriesAction key

end FiniteType

end

end Canon
