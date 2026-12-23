/-
The smooth structure of the irreducible moduli space of a regular perturbation.
-/
import Canon.Lemmas.SeibergWitten.Four.Compactness.Representatives
import Canon.Lemmas.SeibergWitten.Four.Regular.Perturbed
import Canon.Lemmas.SeibergWitten.Four.Slice.ModuliStructure
import Canon.Lemmas.SeibergWitten.Four.Slice.Quotient

/-!
# The moduli space of a regular perturbation

Let every irreducible solution of the equations on the slice at `A` perturbed by `η` be regular
and let the index be `n + 1`.  As the monopoles of `η` subconverge on the slice after gauge
transformations and gauge equivalent solutions differ by the residual group, the irreducible part
of the moduli space is an open quotient of the irreducible zeros, and so a smooth manifold of
dimension `n` with the smooth moduli structure.  If the index is not positive it is empty.

## Main results

* `Manifold.SpincStructureFour.DeterminantConnection.exists_subseq_isSolution`: subconvergence to
  the slice.
* `Manifold.SpincStructureFour.DeterminantConnection.isEmpty_irreducibleModuliSpace`: no irreducible
  monopoles if the index is not positive.
* `Manifold.SpincStructureFour.DeterminantConnection.exists_isSmoothModuliStructure`: the manifold.
-/

open Module Set Filter Topology
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.SpincStructureFour.DeterminantConnection

private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o} (A : DeterminantConnection S)
  [T2Space M] [CompactSpace M] {η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
  (hη : IsSmoothForm (𝓡 4) η) (hsd : IsSelfDual g o η)

/-- **Monopoles subconverge on the slice** after gauge transformations, in every order. -/
theorem exists_subseq_isSolution (c : ℕ → {c : Configuration S // c.IsMonopole η}) :
    ∃ (φ : ℕ → ℕ) (p : ℕ → S.sliceCharts.sections) (p₀ : S.sliceCharts.sections),
      StrictMono φ ∧ (∀ n, (A.equationAt hη hsd).IsSolution (p n)) ∧
        (A.equationAt hη hsd).IsSolution p₀ ∧
        (∀ n, Configuration.GaugeEquivalent (c (φ n)).1 (A.sliceConfiguration (p n))) ∧
        ∀ m, Tendsto (fun n => A.solvable_sliceOperator.embed m (p n)) atTop
          (𝓝 (A.solvable_sliceOperator.embed m p₀)) := by
  refine (A.exists_subseq_gauge_tendsto_slicePoint (c := fun n => (c n).1) (η := fun _ => η)
    (fun _ => hη) (fun _ => hsd) hη hsd
    (@tendsto_const_nhds _ (smoothFormTopology (𝓡 4) M ℝ 2) _ η atTop) fun n => (c n).2).elim
    fun ψ h => h.elim fun a h => h.elim fun ha h => h.elim fun φ h => h.elim fun a₀ h =>
      h.elim fun ha₀ h => h.elim fun φ₀ h => ?_
  exact ⟨ψ, fun n => S.slicePoint (φ n) (ha n), S.slicePoint φ₀ ha₀, h.1,
    fun n => (A.isSolution_slicePoint_iff hη hsd _ _).2
      ⟨(h.2.1 n).1.isMonopole (c (ψ n)).2, (h.2.1 n).2⟩,
    (A.isSolution_slicePoint_iff hη hsd _ _).2 ⟨h.2.2.1, h.2.2.2.1⟩,
    fun n => (h.2.1 n).1, h.2.2.2.2⟩

/-- **No irreducible monopoles in negative dimension**: if all irreducible solutions on the slice
are regular and the index is not positive, the irreducible part of the moduli space is empty. -/
theorem isEmpty_irreducibleModuliSpace
    (hindex : (finrank ℝ ↥(LinearMap.ker A.sliceOperator ⊓
          LinearMap.range (A.equationAt hη hsd).P) : ℤ) -
        finrank ℝ ↥(LinearMap.ker A.sliceOperator ⊓
          LinearMap.range (A.equationAt hη hsd).Q) ≤ 0)
    (hreg : ∀ p, (A.equationAt hη hsd).IsSolution p → (A.sliceConfiguration p).IsIrreducible →
      (A.equationAt hη hsd).IsRegularAt p) :
    IsEmpty (S.irreducibleModuliSpace η) := by
  refine ⟨fun u => ?_⟩
  obtain ⟨c, hc, -⟩ := u.2
  refine (A.exists_subseq_isSolution hη hsd fun _ => c).elim fun φ h => h.elim fun p h =>
    h.elim fun p₀ h => ?_
  have hirr : (A.sliceConfiguration (p 0)).IsIrreducible := (h.2.2.2.1 0).isIrreducible_iff.1 hc
  refine absurd hindex (not_le.2 (A.index_pos_of_isRegularAt _ _ (h.2.1 0).1 ?_ (h.2.1 0).2
    (hreg _ (h.2.1 0) hirr)))
  by_contra h'
  exact hirr (Subtype.ext (funext fun x => not_not.1 fun hx => h' ⟨x, hx⟩))

/-- **The manifold of irreducible solutions modulo gauge.**  If all irreducible solutions on the
slice are regular and the index is `n + 1`, the irreducible part of the moduli space is a manifold
of dimension `n` with the smooth moduli structure. -/
theorem exists_isSmoothModuliStructure [ConnectedSpace M] {n : ℕ}
    (hindex : (finrank ℝ ↥(LinearMap.ker A.sliceOperator ⊓
          LinearMap.range (A.equationAt hη hsd).P) : ℤ) -
        finrank ℝ ↥(LinearMap.ker A.sliceOperator ⊓
          LinearMap.range (A.equationAt hη hsd).Q) = n + 1)
    (hreg : ∀ p, (A.equationAt hη hsd).IsSolution p → (A.sliceConfiguration p).IsIrreducible →
      (A.equationAt hη hsd).IsRegularAt p) :
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (S.irreducibleModuliSpace η),
      IsManifold (𝓡 n) ∞ (S.irreducibleModuliSpace η) ∧ S.IsSmoothModuliStructure η n := by
  have hξ := A.isSmoothForm_selfDualPart_curvature.sub hη
  have hξsd := A.isSelfDual_selfDualPart_curvature_sub hsd
  -- the types of irreducible zeros agree at reducible transparency, and not quickly above it
  refine ((A.equationAt hη hsd).exists_isManifold_zerosWith (A.isScaleBounded_phaseGenerator 3)
    (A.sliceEquation_P_phaseGenerator hξ hξsd) phaseGenerator_cube
    (Q := fun p => (A.sliceConfiguration p).IsIrreducible)
    (fun p _ => phaseGenerator_eq_zero_iff.not) (N := S.irreducibleModuliSpace η)
    (by with_reducible exact A.toModuli hη hsd)
    (R := fun p p' => Configuration.GaugeEquivalent (A.sliceConfiguration p)
      (A.sliceConfiguration p'))
    (by with_reducible exact fun y z => A.toModuli_eq_iff hη hsd) hindex
    (fun p hp hp0 hne c hc => (congrArg (fun q => S.phaseGenerator q ≠ 0 ∧
        A.sliceOperator q + (A.equationAt hη hsd).B q q + (A.equationAt hη hsd).src = 0)
      (rotatePhase_phaseGenerator c hp)).mpr (A.phase_solution hξ hξsd hc hp hp0 hne))
    (by with_reducible exact hreg)
    (fun p _ _ c hc => A.gaugeEquivalent_rotate p hc)
    (by
      have hd := A.exists_pos_eq_rotate (hξ := hξ) (hsd := hξsd)
      refine hd.elim fun δ h => ⟨δ, h.1, fun p p' hp hp' h0 h0' hR hn => ?_⟩
      have hr := h.2 p p' hp hp' h0 h0' hR
      with_reducible_and_instances exact hr hn)
    (fun p p' hp hp' h0 h0' h => A.exists_gauge_affine rfl hsd hp hp' h0 h0' h)
    (by
      with_reducible
        exact A.isOpenQuotientMap_toModuli hη hsd (A.exists_subseq_isSolution hη hsd))).imp
    fun cs h => ⟨h.1, ?_⟩
  have := h.1
  exact isSmoothModuliStructure_of_toModuli A hη hsd
    (by with_reducible_and_instances exact h.2.1) (by with_reducible_and_instances exact h.2.2)

end Manifold.SpincStructureFour.DeterminantConnection

end
