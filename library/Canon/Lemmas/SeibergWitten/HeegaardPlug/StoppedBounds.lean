/-
Values and derivatives of stopped fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckJets
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StoppedField
import Canon.Lemmas.SeibergWitten.MovingPath.DerivSize

/-!
# Bounds for stopped fields

A moving field that is stopped at a late time has derivatives with bounds that do not depend on this
time, and its values are between those of the moving field.

## Main results

* `SeibergWitten.VortexSurface.HasBoundedDerivs.exists_derivSize_le`
* `SeibergWitten.HeegaardPlug.IsMovingField.stoppedField_mem`: the values of a stopped field.
* `SeibergWitten.HeegaardPlug.IsMovingField.exists_derivSize_stoppedField_le`: its derivatives.
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Bounds for all derivatives up to some order. -/
theorem VortexSurface.HasBoundedDerivs.exists_derivSize_le [IsManifold (𝓡 3) ∞ Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {f : ℝ → Y → V}
    (hf : HasBoundedDerivs e f) (k : ℕ) : ∃ C, ∀ t y, derivSize e k f t y ≤ C := by
  induction k generalizing f with
  | zero => exact hf.exists_norm_le []
  | succ k ih =>
    obtain ⟨C, hC⟩ := hf.exists_norm_le []
    have h (i : Option (Fin 3)) :
        ∃ C, ∀ t y, derivSize e k (FurtherProofs.MonopoleKnot.pathDeriv e i f) t y ≤ C := by
      cases i with
      | none =>
        have h1 := hf.pathDeriv he 0
        simp only [pathDeriv_unit_zero] at h1
        exact ih h1
      | some i =>
        have h1 := hf.pathDeriv he i.succ
        simp only [pathDeriv_unit_succ] at h1
        exact ih h1
    choose C' hC' using h
    exact ⟨C + ∑ i, C' i, fun t y => add_le_add (hC t y)
      (Finset.sum_le_sum fun i _ => hC' i t y)⟩

/-- The derivatives of a function of the time. -/
private theorem derivSize_time (c : ℝ → V) (k : ℕ) (t : ℝ) (y : Y) :
    derivSize e k (fun t _ => c t) t y = ∑ i ∈ Finset.range (k + 1), ‖iteratedDeriv i c t‖ := by
  have h1 (v : ℝ → V) (i : Fin 3) :
      FurtherProofs.MonopoleKnot.pathDeriv e (some i) (fun t (_ : Y) => v t) = fun _ _ => 0 :=
    funext fun t => funext fun y => FrameHodge.frameDeriv_constant ..
  have h0 (k : ℕ) : derivSize e k (fun _ _ => (0 : V)) t y = 0 := by
    induction k with
    | zero => exact norm_zero
    | succ k ih =>
      rw [derivSize, norm_zero, zero_add]
      refine Finset.sum_eq_zero fun i _ => ?_
      cases i with
      | none => exact (congrArg (fun f => derivSize e k f t y)
          (funext fun t => funext fun y => deriv_const t (0 : V))).trans ih
      | some i => rw [h1, ih]
  induction k generalizing c with
  | zero => simp [derivSize]
  | succ k ih =>
    rw [derivSize, Fintype.sum_option, Finset.sum_range_succ', iteratedDeriv_zero, add_comm]
    simp only [iteratedDeriv_succ', h1, h0, Finset.sum_const_zero, add_zero]
    exact congrArg (· + _) (ih (deriv c))

/-- The switches have derivatives with bounds that do not depend on their times. -/
private theorem exists_derivSize_switch_le (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (k : ℕ) :
    ∃ C, ∀ R t y, derivSize e k (fun t _ => Real.smoothTransition (-t - R)) t y ≤ C ∧
      derivSize e k (fun t _ => Real.smoothTransition (t - R)) t y ≤ C := by
  choose B hB using HeegaardPlug.exists_abs_iteratedDeriv_smoothTransition_le
  refine ⟨∑ i ∈ Finset.range (k + 1), B i, fun R t y => ?_⟩
  rw [derivSize_time, derivSize_time]
  refine ⟨Finset.sum_le_sum fun i _ => ?_, Finset.sum_le_sum fun i _ => ?_⟩
  · have h1 : (fun t => Real.smoothTransition (-t - R)) = fun t => Real.smoothTransition (-R - t) :=
      funext fun t => congrArg _ (by ring)
    rw [h1, iteratedDeriv_comp_const_sub, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact hB i _
  · rw [iteratedDeriv_comp_sub_const]
    exact hB i _

end

namespace HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {F : ℝ → ExactField o} {A : Set M} {G G' : ExactField o} (hF : IsMovingField F A G G')

include hF

/-- **The derivatives of a stopped field** have bounds that do not depend on the time after which
it stops. -/
theorem IsMovingField.exists_derivSize_stoppedField_le (k : ℕ) : ∃ C, ∀ R,
    IsSmoothFunctionFamily (stoppedField F G G' R) ∧
      ∀ t y, derivSize G.frame k (stoppedField F G G' R) t y ≤ C := by
  have he := G.isFrame
  have hs := hF.isSteady.1
  have hG := ((IsSteady.const he G.contMDiff).sub he hs).toHasBoundedDerivs
  have hG' := ((IsSteady.const he G'.contMDiff).sub he hs).toHasBoundedDerivs
  obtain ⟨C₀, h0⟩ := hs.toHasBoundedDerivs.exists_derivSize_le he k
  obtain ⟨C₁, h1⟩ := hG.exists_derivSize_le he k
  obtain ⟨C₂, h2⟩ := hG'.exists_derivSize_le he k
  obtain ⟨C, hC⟩ := exists_derivSize_switch_le G.frame k
  set L := ContinuousLinearMap.lsmul ℝ ℝ (E := Fin 3 → ℝ)
  set K : ℝ := (2 ^ (k + 1) - 1) * ‖L‖
  have hK : 0 ≤ K := mul_nonneg (sub_nonneg.2 (one_le_pow₀ one_le_two)) (norm_nonneg _)
  refine ⟨C₀ + K * (C * C₁) + K * (C * C₂), fun R => ?_⟩
  have hc {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) : IsSmoothFunctionFamily fun t (_ : M) => c t :=
    hc.contMDiff.comp contMDiff_fst
  have h3 : IsSmoothFunctionFamily fun t (_ : M) => Real.smoothTransition (-t - R) :=
    hc (Real.smoothTransition.contDiff.comp (contDiff_neg.sub contDiff_const))
  have h4 : IsSmoothFunctionFamily fun t (_ : M) => Real.smoothTransition (t - R) :=
    hc (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  have h5 : IsSmoothFunctionFamily fun t x => G.field x - (F t).field x := hG.contMDiff
  have h6 : IsSmoothFunctionFamily fun t x => G'.field x - (F t).field x := hG'.contMDiff
  have h7 : IsSmoothFunctionFamily fun t => (F t).field := hs.contMDiff
  have h8 := isSmoothFunctionFamily_bilin L h3 h5
  have h9 := isSmoothFunctionFamily_bilin L h4 h6
  have h10 : IsSmoothFunctionFamily fun t x =>
      (F t).field x + L (Real.smoothTransition (-t - R)) (G.field x - (F t).field x) :=
    ContMDiff.add h7 h8
  refine ⟨ContMDiff.add h10 h9, fun t y => (derivSize_add_le he k h10 h9 t y).trans
    (add_le_add ((derivSize_add_le he k h7 h8 t y).trans (add_le_add (h0 t y) ?_)) ?_)⟩
  · exact (derivSize_bilin_le he L k h3 h5 t y).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (hC R t y).1 (h1 t y) (derivSize_nonneg _ _ _ _)
        ((derivSize_nonneg _ _ _ _).trans (hC R t y).1)) hK)
  · exact (derivSize_bilin_le he L k h4 h6 t y).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (hC R t y).2 (h2 t y) (derivSize_nonneg _ _ _ _)
        ((derivSize_nonneg _ _ _ _).trans (hC R t y).2)) hK)

/-- **The values of a stopped field** lie in each closed convex set that contains those of the
moving field. -/
theorem IsMovingField.stoppedField_mem {K : Set (Fin 3 → ℝ)} (hK : Convex ℝ K) (hK' : IsClosed K)
    {x : M} (h : ∀ t, (F t).field x ∈ K) {R : ℝ} (hR : 0 ≤ R) (t : ℝ) :
    stoppedField F G G' R t x ∈ K := by
  obtain ⟨h1, h2⟩ := hF.isSteady.2 x
  have h3 := hK'.mem_of_tendsto h1 (.of_forall h)
  have h4 := hK'.mem_of_tendsto h2 (.of_forall h)
  rcases le_total t 0 with ht | ht
  · rw [stoppedField, Real.smoothTransition.zero_of_nonpos (x := t - R) (by linarith), zero_smul,
      add_zero]
    exact hK.add_smul_sub_mem (h t) h3 ⟨Real.smoothTransition.nonneg _,
      Real.smoothTransition.le_one _⟩
  · rw [stoppedField, Real.smoothTransition.zero_of_nonpos (x := -t - R) (by linarith), zero_smul,
      add_zero]
    exact hK.add_smul_sub_mem (h t) h4 ⟨Real.smoothTransition.nonneg _,
      Real.smoothTransition.le_one _⟩

end HeegaardPlug

end SeibergWitten
