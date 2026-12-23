import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Canon.Lemmas.WFoam.LoopCode
import Canon.Lemmas.WFoam.UnknotInvariant
import Canon.WFoam.Compatible

/-!
# The value `e^{-c/4} ν^{1/2}` on the noose

`WFoamB.IsNooseValue` names the series `n = e^{-c/4} ν^{1/2}` of Bar-Natan and Dancso by
`n² e^{c/2} = ν`, and its chord diagrams on the loop of the noose by codes. The series is the
product of the exponential of `-c/4` with that of half the logarithm of `ν`, and all codes give the
same element of the chord diagrams on the noose.

## Main results

* `WFoamB.IsNooseValue.isRoot_iff`: the series is `exp (-c / 4) exp (log ν / 2)`.
* `WFoamB.isNooseValue_iff`: the value on the noose is that series on its loop.
-/

namespace WFoamB

open ChordDiagram
open ChordDiagram.Space.Completed (equivGradedCompletion)
open GradedCompletion (component exp log)

variable {K : Type*} [Field K] [CharZero K]

namespace IsNooseValue

omit [CharZero K] in
private theorem component_zero_thetaSeries (z : K) :
    component (Space.degree K 1) 0 (thetaSeries K z) = 0 :=
  (PowerSeries.coeff_monomial ..).trans (if_neg zero_ne_one)

private theorem expTheta_mul (a b : K) : expTheta K a * expTheta K b = expTheta K (a + b) := by
  have h : thetaSeries K (a + b) = thetaSeries K a + thetaSeries K b :=
    Subtype.ext ((congrArg _ (add_smul a b _)).trans (map_add _ _ _))
  rw [expTheta, expTheta, expTheta, h, GradedCompletion.exp_add (component_zero_thetaSeries a)
    (component_zero_thetaSeries b) (Commute.all _ _)]

/-- The series named by its square is `e^{-c/4} ν^{1/2}`, the exponential of `-c / 4` times that of
half the logarithm of `ν`. -/
theorem isRoot_iff {ν n : Space.Completed K 1} (h : (ν 0 : Space K 1) = 1) :
    IsRoot K ν n ↔ equivGradedCompletion n =
      expTheta K (-(1 / 4)) * exp ((1 / 2 : K) • log (equivGradedCompletion ν)) := by
  set e := equivGradedCompletion (R := K)
  set S := exp ((1 / 2 : K) • log (e ν)) with hS
  set R := expTheta K (-(1 / 4)) * S with hR
  have hν : component (Space.degree K 1) 0 (e ν) = 1 :=
    (Space.Completed.component_equivGradedCompletion ν 0).trans h
  have hl : component (Space.degree K 1) 0 ((1 / 2 : K) • log (e ν)) = 0 := by
    rw [map_smul, GradedCompletion.component_zero_log, smul_zero]
  have hSS : S * S = e ν := by
    rw [hS, ← GradedCompletion.exp_add hl hl (Commute.refl _), ← add_smul,
      show (1 / 2 : K) + 1 / 2 = 1 by norm_num, one_smul, GradedCompletion.exp_log hν]
  have h0 : thetaSeries K 0 = 0 :=
    Subtype.ext ((congrArg _ (zero_smul K _)).trans (map_zero _))
  have hRR : R * R * expTheta K (1 / 2) = e ν := by
    calc R * R * expTheta K (1 / 2)
        = expTheta K (-(1 / 4)) * expTheta K (-(1 / 4)) * expTheta K (1 / 2) * (S * S) := by
          rw [hR]; ring
      _ = e ν := by
          rw [expTheta_mul, expTheta_mul, show (-(1 / 4) + -(1 / 4) + 1 / 2 : K) = 0 by ring,
            expTheta, h0, GradedCompletion.exp_zero, one_mul, hSS]
  have hR0 : component (Space.degree K 1) 0 R = 1 := by
    rw [hR, GradedCompletion.component_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      expTheta, hS, GradedCompletion.component_zero_exp, GradedCompletion.component_zero_exp,
      one_mul]
  have hx : e (expChord K (1 / 2)) = expTheta K (1 / 2) := e.apply_symm_apply _
  have hn : component (Space.degree K 1) 0 (e n) = (n 0 : Space K 1) :=
    Space.Completed.component_equivGradedCompletion n 0
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : e n * e n * expTheta K (1 / 2) = R * R * expTheta K (1 / 2) := by
      rw [hRR, ← hx, ← map_mul, ← map_mul, h2]
    have hu : IsUnit (expTheta K (1 / 2)) :=
      GradedCompletion.isUnit_of_component_zero_eq_one _ (GradedCompletion.component_zero_exp _)
    have hv : IsUnit ((1 / 2 : K) • (e n + R)) :=
      GradedCompletion.isUnit_of_component_zero_eq_one _ (by
        rw [map_smul, map_add, hn, h1, hR0, ← two_smul K (1 : Space K 1), smul_smul]
        norm_num)
    have hz : (e n - R) * ((1 / 2 : K) • (e n + R)) = 0 := by
      rw [mul_smul_comm, show (e n - R) * (e n + R) = e n * e n - R * R by ring,
        hu.mul_right_cancel h3, sub_self, smul_zero]
    exact sub_eq_zero.1 (hv.mul_left_eq_zero.1 hz)
  · intro hnR
    refine ⟨hn.symm.trans (hnR ▸ hR0), e.injective ?_⟩
    rw [map_mul, map_mul, hx, hnR, hRR]

end IsNooseValue

/-- **The value on the noose is `e^{-c/4} ν^{1/2}` on its loop**: in every degree, however the term
of the series `exp (-c / 4) exp (log ν / 2)` is written in codes of chord diagrams on a circle, the
same combination of the codes on the loop is the value. -/
theorem isNooseValue_iff {Z : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m}
    {ν : Space.Completed K 1} (hν : IsNooseValue.IsUnknotInvariant K ν) :
    IsNooseValue K Z ↔ ∀ (m : ℕ) (c : {w : Fin 1 → List ℕ // IsCode w} →₀ K),
      component (Space.degree K 1) m
          (expTheta K (-(1 / 4)) * exp ((1 / 2 : K) • log (equivGradedCompletion ν))) =
        c.sum (fun w a => a • Space.of K (OnCircles.mk w.1 w.2)) →
      (Z sKTG.noose.1 sKTG.noose.2 m).1 =
        c.sum fun w a => a • ChordSpace.of K (IsNooseValue.codeDiagram (w.1 0)) := by
  have h0 : (ν 0 : Space K 1) = 1 := Kontsevich.RationalHump.apply_zero hν
  set R := expTheta K (-(1 / 4)) * exp ((1 / 2 : K) • log (equivGradedCompletion ν))
  constructor
  · rintro ⟨ν', n, hν', hn, ht⟩ m c hc
    obtain rfl := Kontsevich.RationalHump.existsUnique.unique hν hν'
    obtain ⟨L, hL⟩ := LoopCode.exists_linearMap K
    have hL' : ∀ w : {w : Fin 1 → List ℕ // IsCode w}, L (Space.of K (OnCircles.mk w.1 w.2)) =
        ChordSpace.of K (IsNooseValue.codeDiagram (w.1 0)) := fun w => hL w.1 w.2
    obtain ⟨c', -, h1, h2⟩ := ht m
    have hR : equivGradedCompletion n = R := (IsNooseValue.isRoot_iff h0).1 hn
    rw [← hR, Space.Completed.component_equivGradedCompletion, h1] at hc
    have := congrArg L hc
    rw [h2]
    simpa only [map_finsuppSum, map_smul, hL'] using this
  · intro H
    let n := equivGradedCompletion.symm R
    refine ⟨ν, n, hν, (IsNooseValue.isRoot_iff h0).2 (AlgEquiv.apply_symm_apply _ _), fun m => ?_⟩
    obtain ⟨l, hl, hl'⟩ := (Finsupp.mem_span_image_iff_linearCombination K).1 (n m).2
    choose w hw hD using fun D : OnCircles 1 => D.exists_mk
    let code : OnCircles 1 → {w : Fin 1 → List ℕ // IsCode w} := fun D => ⟨w D, hw D⟩
    have hsum : (n m : Space K 1) =
        (l.mapDomain code).sum fun w a => a • Space.of K (OnCircles.mk w.1 w.2) := by
      have e := Finsupp.linearCombination_mapDomain (R := K)
        (v' := fun w : {w : Fin 1 → List ℕ // IsCode w} => Space.of K (OnCircles.mk w.1 w.2))
        (f := code) l
      simp only [Function.comp_def, code, ← hD] at e
      exact hl'.symm.trans e.symm
    refine ⟨l.mapDomain code, fun w hw => ?_, hsum, H m _ ?_⟩
    · classical
      obtain ⟨D, hD', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hw)
      exact (hD D ▸ hl hD' :)
    · rw [← hsum, ← Space.Completed.component_equivGradedCompletion, AlgEquiv.apply_symm_apply]

end WFoamB
