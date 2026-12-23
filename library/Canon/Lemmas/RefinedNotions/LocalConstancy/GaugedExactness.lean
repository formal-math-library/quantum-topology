/-
Closed observables of the theory of gauged translations with a given first coefficient.
-/
import Canon.Lemmas.RefinedNotions.LocalConstancy.ClosedObservable
import Canon.Lemmas.RefinedNotions.LocalConstancy.ConstantGhosts
import Canon.Lemmas.RefinedNotions.LocalConstancy.GaugedTranslations

/-!
# Closed observables of gauged translations

In the theory of gauged translations of the plane the linear bracket is the exterior derivative on
the ghosts, so that every closed coefficient of degree two on a ball is the first coefficient of a
closed observable.

## Main results

* `RefinedNotions.LocalConstancy.isExteriorOn_ghost`: the ghosts are differential forms.
* `RefinedNotions.LocalConstancy.exists_closed_observable`: closed observables with a given first
  coefficient.
-/

open BVTheory FurtherNotions.PolyDifferential TopologicalSpace
open scoped ContDiff

noncomputable section

namespace RefinedNotions.LocalConstancy

/-- An operator of first order with one argument, on a smooth field. -/
theorem toFieldOp_firstOrderOp_apply {n N : ℕ} {deg : Fin N → ℤ}
    (L : Fin N → List (FirstOrderTerm n N 1)) {u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
    (hu : ContDiff ℝ ∞ u) (x : EuclideanSpace ℝ (Fin n)) (a : Fin N) :
    (firstOrderOp (deg := deg) L).toFieldOp u x a = ((L a).map fun t => (t.coeff : ℝ) *
      fderiv ℝ (fun y => u y (t.word 0)) x (EuclideanSpace.single t.dir 1)).sum := by
  rw [MultiOp.toFieldOp, firstOrderOp]
  congr 2
  funext t
  have hd : ∀ c, HasFDerivAt (fun y => u y c) (fderiv ℝ (fun y => u y c) x) x := fun c =>
    ((contDiff_pi.1 hu c).differentiable (by simp) x).hasFDerivAt
  have h : HasFDerivAt (fun (y : Fin 1 → EuclideanSpace ℝ (Fin n)) (α : Fin 1 → Fin N) =>
      u (y 0) (α 0)) (ContinuousLinearMap.pi fun α : Fin 1 → Fin N =>
        (fderiv ℝ (fun y => u y (α 0)) x).comp (ContinuousLinearMap.proj 0)) fun _ => x :=
    hasFDerivAt_pi.2 fun α => HasFDerivAt.comp (g := fun y => u y (α 0)) (fun _ => x) (hd (α 0))
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => EuclideanSpace ℝ (Fin n))
        0).hasFDerivAt
  rw [slotDeriv, h.fderiv, Subsingleton.elim t.place 0]
  simp

/-- **The ghosts are differential forms**: the linear bracket is the exterior derivative on them. -/
theorem isExteriorOn_ghost :
    IsExteriorOn (firstOrderOp (deg := degree) linearTable).toFieldOp ghost := by
  have h : ∀ u : EuclideanSpace ℝ (Fin 2) → Fin 24 → ℝ, ContDiff ℝ ∞ u → ∀ x a,
      (firstOrderOp (deg := degree) linearTable).toFieldOp u x a = ((linearTable a).map fun t =>
        (t.coeff : ℝ) * fderiv ℝ (fun y => u y (t.word 0)) x (EuclideanSpace.single t.dir 1)).sum :=
    fun u hu x a => toFieldOp_firstOrderOp_apply linearTable hu x a
  refine ⟨?_, fun i k => ?_, fun u hu x i => ?_, fun u hu x i => ?_, fun u hu x i => ?_,
    fun u hu x i => ?_, fun u hu h0 x b hb => ?_⟩
  · rintro ⟨i, k⟩ ⟨i', k'⟩ e
    simp only [Function.uncurry, ghost, Fin.mk.injEq] at e
    ext <;> simp <;> omega
  · fin_cases i <;> fin_cases k <;> rfl
  · rw [h u hu]
    fin_cases i <;> simp [ghost, linearTable]
  · rw [h u hu]
    fin_cases i <;> simp [ghost, linearTable]
  · rw [h u hu]
    fin_cases i <;> simp [ghost, linearTable]
  · rw [h u hu]
    fin_cases i <;> simp [ghost, linearTable] <;> ring
  · have hmem : ∀ c : Fin 24, c ∈ Set.range (Function.uncurry ghost) ↔ (c : ℕ) < 8 := fun c => by
      refine ⟨?_, fun hc => ⟨(⟨c / 4, by omega⟩, ⟨c % 4, by omega⟩), Fin.ext ?_⟩⟩
      · rintro ⟨⟨i, k⟩, rfl⟩
        simp only [Function.uncurry, ghost]
        omega
      · simp only [Function.uncurry, ghost]
        omega
    have hz : ∀ c : Fin 24, 8 ≤ (c : ℕ) → (fun y => u y c) = fun _ => 0 := fun c hc =>
      funext fun y => h0 y c (by rw [hmem]; omega)
    rw [hmem, not_lt] at hb
    rw [h u hu]
    refine List.sum_eq_zero fun r hr => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
    have hw : 8 ≤ (t.word 0 : ℕ) := (by decide : ∀ b : Fin 24, 8 ≤ (b : ℕ) →
      ∀ t ∈ linearTable b, 8 ≤ (t.word 0 : ℕ)) b hb t ht
    simp [hz _ hw]

/-- **Closed observables with a given first coefficient.** -/
theorem exists_closed_observable {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (hU : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin 2)))) {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ U)
    {k : ℕ} {G : Functional gaugedTranslations.bundle k}
    (hG : G ∈ observableTerms gaugedTranslations.bundle k (U : Set (EuclideanSpace ℝ (Fin 2))) 2)
    (hQ : opDerivationSmooth (gaugedTranslations.bracket 1).toFieldOp G = 0) :
    ∃ O ∈ gaugedTranslations.observables U 2, (∀ j < k, O j = 0) ∧ O k = G ∧
      gaugedTranslations.ceDifferential O = 0 :=
  gaugedTranslations.exists_ceDifferential_eq_zero (fun _ _ hF hdF =>
    isExteriorOn_ghost.exists_opDerivationSmooth_eq
      (by decide : ∀ b : Fin 24, b ∉ Set.range (fun i => ghost i 0) → 0 ≤ degree b)
      gaugedTranslations.isEllipticComplex.isFieldOperator
      gaugedTranslations.isEllipticComplex.apply_apply (fun _ => rfl) hU U.isOpen ha hF hdF) hG hQ

end RefinedNotions.LocalConstancy
