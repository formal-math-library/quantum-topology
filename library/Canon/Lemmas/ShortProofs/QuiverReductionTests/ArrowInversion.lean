/-
An involution that exchanges the two values of the moment map of an arrow.
-/
import Canon.Lemmas.ChainFactorization.Quiver.LocusPoints
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.FrobeniusInjective
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ReflectionLastRow
import Canon.Lemmas.ShortProofs.QuiverMoment.MomentIdeal
import Canon.Lemmas.ShortProofs.QuiverReduction.ChartMoment
import Canon.QuantumGroup.QuantumQuiver.HamiltonianLocus
import Mathlib.Tactic.LinearCombination

/-!
# The moment map of an arrow between lines, inverted

For an arrow `x` between two lines and its reverse `y` the moment map is `1 + y x` at one vertex and
its inverse at the other.  The involution `(x, y) ↦ (x, -y / (1 + x y))` exchanges them.

* `Supplements.locusTwist_arrowMomentMap`: the involution exchanges the values.
* `ShortProofs.QuiverReductionTests.arrowMomentMap_ne`: the two values are different.
-/

noncomputable section

open QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver ShortProofs.QuiverReduction

namespace ShortProofs.QuiverReductionTests

/-- The functions on `M_fr(Q, d)°` for an arrow between two lines. -/
abbrev ArrowRing : Type := FramedLocusRing ℂ oneArrow (fun _ => 1)

/-- The moment map of an arrow between two lines. -/
abbrev arrowMomentMap (v : Fin 2) : ArrowRing :=
  FramedLocusRing.momentMap ℂ oneArrow (fun _ => 1) v (0 : Fin 1) (0 : Fin 1)

/-- The arrow and its reverse. -/
abbrev arrowGen (a : Fin 1 ⊕ Fin 1) : ArrowRing :=
  FramedLocusRing.gen ℂ oneArrow (fun _ => 1) a (0 : Fin 1) (0 : Fin 1)

/-- At one vertex the moment map is `1 + y x`. -/
theorem arrowMomentMap_zero : arrowMomentMap 0 = 1 + arrowGen (.inr 0) * arrowGen (.inl 0) := by
  let X : Matrix (Fin 1) (Fin 1) ArrowRing := FramedLocusRing.gen ℂ oneArrow (fun _ => 1) (.inl 0)
  let Y : Matrix (Fin 1) (Fin 1) ArrowRing := FramedLocusRing.gen ℂ oneArrow (fun _ => 1) (.inr 0)
  have h : FramedLocusRing.momentMap ℂ oneArrow (fun _ => 1) (0 : Fin 2) = 1 + X * Y := by
    ext i j
    simp [FramedLocusRing.momentMap, atVertexMatrix, momentFactor, X, Y]
  refine (congrFun (congrFun h 0) 0).trans ?_
  simp [Matrix.mul_apply, X, Y, mul_comm]

/-- At the other vertex it is the inverse. -/
theorem arrowMomentMap_mul : arrowMomentMap 1 * arrowMomentMap 0 = 1 := by
  let X : Matrix (Fin 1) (Fin 1) ArrowRing := FramedLocusRing.gen ℂ oneArrow (fun _ => 1) (.inl 0)
  let Y : Matrix (Fin 1) (Fin 1) ArrowRing := FramedLocusRing.gen ℂ oneArrow (fun _ => 1) (.inr 0)
  have h : FramedLocusRing.momentMap ℂ oneArrow (fun _ => 1) (1 : Fin 2) = (1 + Y * X)⁻¹ := by
    ext i j
    simp [FramedLocusRing.momentMap, atVertexMatrix, momentFactor, X, Y]
  have hu : IsUnit (1 + Y * X).det := by
    rw [Matrix.det_one_add_mul_comm]
    exact isUnit_det_locus (k := ℂ) (Q := oneArrow) (d := fun _ => 1) 0
  have e := congrFun (congrFun (Matrix.nonsing_inv_mul _ hu) 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_one, ← h] at e
  refine Eq.trans (congrArg (arrowMomentMap 1 * ·) (arrowMomentMap_zero.trans ?_)) e
  simp [Matrix.mul_apply, X, Y]

/-- The values of the moment map are invertible matrices. -/
theorem _root_.Supplements.isUnit_arrowMomentMap (v : Fin 2) :
    IsUnit (FramedLocusRing.momentMap ℂ oneArrow (fun _ => 1) v :
      Matrix (Fin 1) (Fin 1) ArrowRing) := by
  refine (Matrix.isUnit_iff_isUnit_det _).2 ?_
  rw [Matrix.det_fin_one]
  exact (Fin.forall_fin_two (p := fun v => IsUnit (arrowMomentMap v))).2
    ⟨.of_mul_eq_one_right _ arrowMomentMap_mul, .of_mul_eq_one _ arrowMomentMap_mul⟩ v

/-- The two values are different. -/
theorem arrowMomentMap_ne : arrowMomentMap 0 ≠ arrowMomentMap 1 := by
  intro h
  obtain ⟨p, hp⟩ := exists_locusPoint (k := ℂ) (Q := oneArrow) (d := fun _ => 1)
    (fun _ => Matrix.of fun _ _ => (1 : ℂ)) fun e => by
      simp [startDeterminant, Matrix.mul_apply]
  have e := arrowMomentMap_mul
  rw [← h, arrowMomentMap_zero] at e
  have := congrArg p e
  norm_num [hp] at this

/-- The equivariant involution `(x, y) ↦ (x, -y / (1 + x y))` exchanges the two values of the moment
map. -/
theorem _root_.Supplements.locusTwist_arrowMomentMap :
    (locusTwist : ArrowRing →ₐ[ℂ] ArrowRing) (arrowMomentMap 0) = arrowMomentMap 1 := by
  let X : Matrix (Fin 1) (Fin 1) ArrowRing := FramedLocusRing.gen ℂ oneArrow (fun _ => 1) (.inl 0)
  let Y : Matrix (Fin 1) (Fin 1) ArrowRing := FramedLocusRing.gen ℂ oneArrow (fun _ => 1) (.inr 0)
  have hm : arrowMomentMap 0 = (1 + X * Y) 0 0 := by
    rw [arrowMomentMap_zero]
    simp [Matrix.mul_apply, X, Y, mul_comm]
  have h : (locusTwist : ArrowRing →ₐ[ℂ] ArrowRing) (arrowMomentMap 0) = (1 + X * Y)⁻¹ 0 0 :=
    (congrArg _ hm).trans (congrFun (congrFun
      (map_momentFactor_locusTwist (Q := oneArrow) (d := fun _ => 1) 0).1 0) 0)
  have e := congrFun (congrFun (Matrix.nonsing_inv_mul (1 + X * Y)
    (isUnit_det_locus (k := ℂ) (Q := oneArrow) (d := fun _ => 1) 0)) 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_one, ← h, ← hm, Matrix.one_apply_eq] at e
  linear_combination arrowMomentMap 1 * e - locusTwist (arrowMomentMap 0) * arrowMomentMap_mul

/-- A central embedding that takes the moment map to the `ℓ`-th power of the quantum one. -/
theorem exists_arrow_embedding {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ) :
    ∃ φ : ArrowRing →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q oneArrow (fun _ => 1),
      (∀ z a, φ z * a = a * φ z) ∧ Function.Injective φ ∧
        ∀ v : Fin 2, ∃ f : ReflectionAlgebra q 1 →ₐ[ℂ]
            DetLocalizedQuantumQuiverAlgebra q oneArrow (fun _ => 1),
          (reflGen q 1).map f =
              DetLocalizedQuantumQuiverAlgebra.momentMap q oneArrow (fun _ => 1) v ∧
            φ (arrowMomentMap v) = f (reflGen q 1 0 0) ^ ℓ := by
  let F := frobeniusEmbedding oneArrow (fun _ => 1) hℓ hℓ1 hq
  let χ := QuiverReduction.momentChart oneArrow fun _ => 1
  have hF : ∀ z, (F.comp χ) z = F (χ z) := fun _ => rfl
  refine ⟨F.comp χ, fun z a => ?_, fun a b h => ?_, fun v => ?_⟩
  · rw [hF]
    exact (Subalgebra.mem_center_iff.1 (frobeniusEmbedding_mem_center _ _ hℓ hℓ1 hq (χ z)) a).symm
  · rw [hF, hF] at h
    exact QuiverReduction.momentChart_injective
      (FurtherTheory.QuiverAzumaya.frobeniusEmbedding_injective hℓ hℓ1 hq h)
  · obtain ⟨f, hf, hC⟩ := QuiverMoment.exists_momentHom_frobeniusEmbedding (Q := oneArrow)
      (d := fun _ => 1) hℓ hℓ1 hq v
    refine ⟨f, hf, ?_⟩
    have e := congrFun (congrFun hC 0) 0
    rw [← QuiverReduction.map_momentMap (Q := oneArrow) (d := fun _ => 1)] at e
    have h : reflectionCoeff q 1 ℓ 0 0 = reflGen q 1 0 0 ^ ℓ :=
      reflectionCoeff_last hq hℓ hℓ1 (Fin.le_last (n := 0)) 0
    exact (hF _).trans (e.symm.trans ((congrArg f h).trans (map_pow f _ _)))

end ShortProofs.QuiverReductionTests

end
