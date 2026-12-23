/-
The densities of forms with logarithmic corners in the last bulk point.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Global.BulkFubini
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Global.PointStep

/-!
# Slices of forms with logarithmic corners

Finitely many distinct points, interior points and boundary points, lie in one patch.  So the
densities of a form with logarithmic corners in the last bulk point are integrable there, and,
since such forms stay such when a point is integrated out, also at every later step.

## Main results

* `QuantisationTheory.BVBFV.hasIntegrableSlices_of_isBulkLogForm`
-/

open Set Function MeasureTheory
open BVBFV (ConfigurationVector PolarisedManifold horizontalPart horizontalLift
  horizontalLift_horizontalPart)
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n K m D : ℕ} {Q : PolarisedManifold n}

/-- **Interior points and boundary points, all distinct, lie in one patch.** -/
theorem exists_patch_configuration (hn : 1 ≤ n) (hN : Nonempty Q.N) {x : Fin K → Q.M}
    {y : Fin m → Q.N} (hx : Injective x) (hxi : ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v))
    (hy : Injective y) :
    ∃ (C : Patch Q) (X : Fin K ⊕ Fin m → EuclideanSpace ℝ (Fin (n + 1))),
      (∀ i, X i ∈ C.domain ∧ 0 ≤ X i 0) ∧ (∀ v, 0 < X (Sum.inl v) 0) ∧
        (∀ b, X (Sum.inr b) 0 = 0) ∧ Injective X ∧ C.bulkPoints X = x ∧
          C.boundaryPoints X = y := by
  classical
  obtain ⟨C, hC⟩ := exists_patch hn hN (Finset.univ.image (Sum.elim x (Q.incl ∘ y)))
  choose X hXd hX0 hXe using fun i => hC _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hbd : ∀ i, X i 0 = 0 ↔ (𝓡∂ (n + 1)).IsBoundaryPoint (C.toM (X i)) := fun i => by
    obtain ⟨x₀, w, O, -, huO, hw, hO⟩ := C.exists_chart _ (hXd i) (hX0 i)
    obtain ⟨ht, he⟩ := hO _ huO (hX0 i)
    rw [he, ← _root_.BVBFV.extChartAt_apply_zero_eq_zero_iff ((extChartAt _ _).map_target ht),
      (extChartAt _ _).right_inv ht]
    simp [hw]
  have hpos : ∀ v, 0 < X (Sum.inl v) 0 := fun v => (hX0 _).lt_of_ne' fun h => by
    refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hxi v) ?_
    simpa [hXe] using (hbd (Sum.inl v)).1 h
  have hwall : ∀ b, X (Sum.inr b) 0 = 0 := fun b => (hbd _).2 <| by
    rw [hXe]
    exact Q.isBoundary.2.2.1.le (mem_range_self (y b))
  refine ⟨C, X, fun i => ⟨hXd i, hX0 i⟩, hpos, hwall, fun i j h => ?_, funext fun v => hXe _,
    funext fun b => Q.isBoundary.2.1.injective ?_⟩
  · have he : Sum.elim x (Q.incl ∘ y) i = Sum.elim x (Q.incl ∘ y) j := by rw [← hXe i, h, hXe j]
    rcases i with v | b <;> rcases j with w | b'
    · exact congrArg _ (hx he)
    · exact absurd (hpos v) (by rw [h, hwall]; exact lt_irrefl _)
    · exact absurd (hpos w) (by rw [← h, hwall]; exact lt_irrefl _)
    · exact congrArg _ (hy (Q.isBoundary.2.1.injective he))
  · refine (C.incl_toN _ ?_).trans ?_ <;> rw [horizontalLift_horizontalPart (hwall b)]
    · exact hXd _
    · exact hXe _

/-- **Forms with logarithmic corners have integrable slices.** -/
theorem hasIntegrableSlices_of_isBulkLogForm (hn : 1 ≤ n) (hN : Nonempty Q.N) {y : Fin m → Q.N}
    (hy : Injective y) : ∀ {K : ℕ} {γ : (Fin K → Q.M) → (Fin m → Q.N) →
      ConfigurationVector n K m [⋀^Fin (bulkDegree n D K)]→L[ℝ] ℝ},
    IsBulkLogForm γ → HasIntegrableSlices K γ y
  | 0, _, _ => trivial
  | K + 1, γ, hγ => by
      refine ⟨fun x hx hxi => ?_,
        hasIntegrableSlices_of_isBulkLogForm hn hN hy (hγ.pointFibre hn hN)⟩
      obtain ⟨C, X, hX, hpos, hwall, hinj, hbulk, hbdry⟩ :=
        exists_patch_configuration hn hN hx hxi hy
      obtain ⟨_, _, _, O, _, hAO, _, h⟩ := Patch.exists_pointFibre_eq (K := K) (m := m) hn hN hγ C
        (A := range X) (finite_range X) (by rintro _ ⟨i, rfl⟩; exact hX i)
      rw [← hbulk, ← hbdry]
      exact (h X (fun i => hAO (mem_range_self i)) hpos hwall hinj).1

end QuantisationTheory.BVBFV

end
