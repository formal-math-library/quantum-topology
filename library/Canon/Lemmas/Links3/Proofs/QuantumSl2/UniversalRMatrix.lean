import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalTensorPower
import Canon.Lemmas.Links3.Proofs.QuantumSl2.FormalRMatrix

/-!
# The universal R-matrix of `U_ℏ(sl₂)` over formal power series

`Canon.FormalQuantumGroup.RankOne.rMatrix` is a series over the tensor square of the free algebra on
the three symbols `H`, `E`, `F`.  The completed tensor powers of `U_ℏ(sl₂)` that are quotients of
such series are the official ones, and the class of the series is the official R-matrix.

## Main definitions and results

* `power`, `power_gen`: the isomorphism of the completed tensor powers, on the generators.
* `power_rMatrix`: the R-matrix.
-/

noncomputable section

namespace Published3.Links.FormalSlTwo

open PowerSeries _root_.QuantumSl2 Canon.FormalQuantumGroup Canon.FormalQuantumGroup.RankOne
open FormalRMatrix
open Canon (commute_singleAlgHom legSeries)
open scoped TensorProduct

variable {n : ℕ}

variable (n) in
/-- The class, in the tensor power of the quantum group, of an official series. -/
def toPower : (Words n)⟦X⟧ →ₐ[ℚ⟦X⟧] Canon.FormalQuantumGroup.TensorPower cartan scaling n where
  toRingHom := ((tensorMk cartan scaling).comp (wordSeries n)).toRingHom
  commutes' u := congrArg (tensorMk cartan scaling) (wordSeries_algebraMap u)

/-- The value on the variable. -/
theorem toPower_X : toPower n X = (X : ℚ⟦X⟧) • 1 :=
  (congrArg (tensorMk cartan scaling) wordSeries_X).trans FormalQuantumGroup.tensorMk_X

/-- A relator of the quantum group in a leg is zero. -/
theorem tensorMk_legSeries {r : PowerSeries Sym} (hr : Rel scaling cartan r) (i : Fin n) :
    tensorMk cartan scaling (legSeries i r) = 0 := by
  rw [← map_zero (tensorMk cartan scaling), tensorMk_eq_tensorMk_iff, sub_zero]
  exact Canon.HAdic.subset_closedSpan _ ⟨i, r, hr, rfl⟩

/-- The two classes of an official series vanish together. -/
theorem toPower_eq_zero_iff (p : (Words n)⟦X⟧) : toPower n p = 0 ↔ TensorPower.mk n p = 0 := by
  constructor
  · intro h
    have h0 := tensorMk_eq_tensorMk_iff.1 (Eq.trans h (map_zero (tensorMk cartan scaling)).symm)
    rw [← seriesValue_wordSeries]
    refine Hadic.eq_zero_of_mem_iInf_span_sup (X : ℚ⟦X⟧)
      {x | ∃ (i : Fin n) (r : _), Rel scaling cartan r ∧ legSeries i r = x} _
      (Hadic.seriesEval_X _ _) ?_ _ ?_
    · rintro _ ⟨i, r, hr, rfl⟩
      exact seriesValue_legSeries hr i
    · simp only [Canon.FormalQuantumGroup.relationIdeal, Canon.HAdic.closedSpan,
        Bridge.UhFormal.span_union_eq_sup, sub_zero] at h0
      exact h0
  · rw [TensorPower.mk_eq_zero_iff]
    refine Hadic.eq_zero_of_mem_iInf_span_sup (X : ℚ⟦X⟧) (relations n) (toPower n).toRingHom
      toPower_X ?_ p
    rintro _ (⟨i, rfl | rfl | rfl⟩ | ⟨i, j, g, g', hij, rfl⟩)
    · exact (congrArg _ (wordSeries_H_E i)).trans (tensorMk_legSeries (.H_E () ()) i)
    · exact (congrArg _ (wordSeries_H_F i)).trans (tensorMk_legSeries (.H_F () ()) i)
    · have h := Rel.E_F (a := cartan) (d := scaling) () ()
      rw [if_pos rfl] at h
      exact (congrArg _ (wordSeries_E_F i)).trans (tensorMk_legSeries h i)
    · refine (map_sub (toPower n) _ _).trans (sub_eq_zero.2 ?_)
      have h : ∀ l g, toPower n (wordGen l g) =
          tensorLeg cartan scaling l (mk _ _ (C (letter g))) := fun l g =>
        congrArg _ ((wordSeries_wordGen l g).trans (legSeries_C_apply l _).symm)
      rw [map_mul, map_mul, h, h]
      exact commute_tensorLeg_of_ne hij _ _

variable (n) in
/-- **The completed tensor powers** of the quantum group are the official ones. -/
def power : _root_.QuantumSl2.TensorPower n ≃ₐ[ℚ⟦X⟧]
    Canon.FormalQuantumGroup.TensorPower cartan scaling n :=
  AlgEquiv.ofBijective (RingQuot.liftAlgHom ℚ⟦X⟧ ⟨toPower n, fun x y h => by
    rw [← sub_eq_zero, ← map_sub, toPower_eq_zero_iff, TensorPower.mk_eq_zero_iff]
    exact h⟩) ⟨(injective_iff_map_eq_zero _).2 fun x hx => by
      obtain ⟨p, rfl⟩ := TensorPower.mk_surjective x
      exact (toPower_eq_zero_iff p).1 ((RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).symm.trans hx),
    fun x => by
      obtain ⟨u, rfl⟩ := tensorMk_surjective x
      obtain ⟨p, rfl⟩ := wordSeries_surjective u
      exact ⟨TensorPower.mk n p, RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _⟩⟩

/-- The isomorphism on the class of a series. -/
theorem power_mk (p : (Words n)⟦X⟧) :
    power n (TensorPower.mk n p) = tensorMk cartan scaling (wordSeries n p) :=
  RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _

/-- The isomorphism on the generators. -/
theorem power_gen (i : Fin n) (g : Generator) :
    power n (gen i g) = tensorLeg cartan scaling i (mk cartan scaling (C (letter g))) :=
  (power_mk _).trans (congrArg _ ((wordSeries_wordGen i g).trans (legSeries_C_apply i _).symm))

/-- The series of the official R-matrix. -/
theorem wordSeries_rMatrixWord : wordSeries 2 (rMatrixWord 0 1) = RankOne.rMatrix := by
  rw [rMatrixWord, map_mul, wordSeries_cartanWord, RankOne.rMatrix]
  refine congrArg (_ * ·) (PowerSeries.ext fun k => ?_)
  rw [FormalRMatrix.wordSeries, mapAlgHom_apply, coeff_map, thetaWord, coeff_mk, thetaSeries,
    coeff_mk, RingHom.coe_coe, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, map_mul, map_pow, map_pow, word_ι, word_ι, coef_eq]
  exact congrArg _ (Commute.mul_pow (commute_singleAlgHom (by decide) _ _) m).symm

/-- **The R-matrix.**  The class of the series `RankOne.rMatrix` in the completed tensor square is
the official R-matrix. -/
theorem power_rMatrix :
    power 2 (_root_.QuantumSl2.rMatrix 0 1) = tensorMk cartan scaling RankOne.rMatrix :=
  (power_mk _).trans (congrArg _ wordSeries_rMatrixWord)

end Published3.Links.FormalSlTwo
