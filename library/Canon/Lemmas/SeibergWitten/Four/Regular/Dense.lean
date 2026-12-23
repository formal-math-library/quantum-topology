/-
The regular perturbations are dense.
-/
import Canon.Lemmas.SeibergWitten.Four.Compactness.Representatives
import Canon.Lemmas.SeibergWitten.Four.Regular.Perturbed
import Canon.Lemmas.SeibergWitten.Four.Slice.Solutions

/-!
# Density of the regular perturbations

Solutions on the slice that are bounded in square mean have one-forms with bounded harmonic part,
so over convergent perturbations they subconverge in every order.  Hence for a dense set of smooth
self-dual forms `η` all irreducible solutions of the equations of `η` on the slice are regular.

## Main results

* `Manifold.SpincStructureFour.DeterminantConnection.dense_setOf_forall_isRegularAt_equationAt`.
-/

open Module Set Filter Topology
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Manifold.SpincStructureFour.DeterminantConnection

private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o} (A : DeterminantConnection S)
  [T2Space M] [CompactSpace M]

omit A in
/-- The products of the one-form of a section are bounded by its norm. -/
theorem abs_formInner_sliceForm_le (p : S.sliceCharts.sections)
    {h : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ} (hh : IsSmoothForm (𝓡 4) h) :
    |formInner g o (S.sliceForm p) h| ≤ ‖p‖ * Real.sqrt (formInner g o h h) := by
  set s := S.slicePoint 0 (S.isSmoothForm_sliceForm p)
  set t := S.slicePoint 0 hh
  have hst : ⟪s, t⟫ = formInner g o (S.sliceForm p) h := by
    rw [inner_slicePoint_zero_left, sliceForm_slicePoint]
  have htt : ⟪t, t⟫ = formInner g o h h := by rw [inner_slicePoint_zero_left, sliceForm_slicePoint]
  have hs : ‖s‖ ≤ ‖p‖ := by
    have h1 : ⟪s, s⟫ = ⟪s, p⟫ := by
      rw [inner_slicePoint_zero_left, inner_slicePoint_zero_left, sliceForm_slicePoint]
    rcases (norm_nonneg s).eq_or_lt with h0 | h0
    · exact h0 ▸ norm_nonneg p
    · refine le_of_mul_le_mul_left ?_ h0
      rw [← pow_two, ← real_inner_self_eq_norm_sq, h1]
      exact real_inner_le_norm s p
  rw [← hst, ← htt, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg t)]
  exact (abs_real_inner_le_norm s t).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg t))

/-- **Bounded solutions subconverge** in order four over convergent perturbations. -/
theorem exists_subseq_tendsto_of_norm_le {R : ℝ} {η : ℕ → SelfDualForms g o}
    {η₀ : SelfDualForms g o} (hlim : Tendsto η atTop (𝓝 η₀)) {p : ℕ → S.sliceCharts.sections}
    (hp : ∀ n, (A.equationAt (η n).isSmooth (η n).isSelfDual).IsSolution (p n))
    (hR : ∀ n, ‖p n‖ ≤ R) :
    ∃ (φ : ℕ → ℕ) (p₀ : S.sliceCharts.sections), StrictMono φ ∧
      Tendsto (fun n => A.solvable_sliceOperator.embed 4 (p (φ n))) atTop
        (𝓝 (A.solvable_sliceOperator.embed 4 p₀)) := by
  refine (A.exists_subseq_tendsto_slicePoint_of_isMonopole (φ := fun n => S.sliceSpinor (p n))
    (fun n => S.isSmoothForm_sliceForm (p n)) ((norm_nonneg _).trans (hR 0))
    (fun n => (A.isMonopole_sliceConfiguration _ _ (hp n)).2)
    (fun n h hh => (abs_formInner_sliceForm_le (p n) hh.1).trans
      (mul_le_mul_of_nonneg_right (hR n) (Real.sqrt_nonneg _)))
    (η := fun n => (η n).form) (fun n => (η n).isSmooth) (fun n => (η n).isSelfDual)
    η₀.isSmooth η₀.isSelfDual (SelfDualForms.tendsto_nhds.1 hlim)
    fun n => (A.isMonopole_sliceConfiguration _ _ (hp n)).1).elim fun ψ h =>
      h.elim fun a₀ h => h.elim fun ha₀ h => h.elim fun φ₀ h => ?_
  refine ⟨ψ, S.slicePoint φ₀ ha₀, h.1, ?_⟩
  exact (h.2.2.2.2 4).congr fun n => congrArg (A.solvable_sliceOperator.embed 4)
    (A.eq_slicePoint_of_isSolution _ _ (hp (ψ n))).symm

/-- **Regular perturbations are dense**: for a dense set of smooth self-dual forms `η` every
irreducible solution on the slice of the equations of `η` is regular. -/
theorem dense_setOf_forall_isRegularAt_equationAt [PreconnectedSpace M] :
    Dense {η : SelfDualForms g o | ∀ p, (A.equationAt η.isSmooth η.isSelfDual).IsSolution p →
      (A.sliceConfiguration p).IsIrreducible →
        (A.equationAt η.isSmooth η.isSelfDual).IsRegularAt p} := by
  refine (A.dense_setOf_forall_isRegularAt_sub A.isSmoothForm_selfDualPart_curvature
    (isSelfDual_selfDualPart _) fun R η η₀ p hlim hp =>
      A.exists_subseq_tendsto_of_norm_le hlim (fun n => ⟨(hp n).1, (hp n).2.2⟩)
        fun n => (hp n).2.1).mono ?_
  intro η hη p hp hirr
  refine hη p hp.1 ?_ hp.2
  by_contra h
  exact hirr (Subtype.ext (funext fun x => not_not.1 fun hx => h ⟨x, hx⟩))

end Manifold.SpincStructureFour.DeterminantConnection

end
