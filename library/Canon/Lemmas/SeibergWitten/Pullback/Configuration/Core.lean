/-
Configurations, gauge transformations and perturbations pulled back by a diffeomorphism.
-/
import Canon.Lemmas.Manifold.FrameDiffeomorph
import Canon.Lemmas.Manifold.FrameIdentification.Diffeomorph
import Canon.Lemmas.SeibergWitten.Cylinder.CutOff.Direction
import Canon.SeibergWitten.Count

/-!
# Fields and directions along a diffeomorphism

* `SeibergWitten.field_symm_of_diffeomorph`: the inverse carries the second field to the first.
* `SeibergWitten.contMDiff_ne_zero_iff_of_diffeomorph`: smooth fields without zeros correspond.
* `SeibergWitten.direction_eq_of_diffeomorph`: the directions correspond.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory Filter

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I' N] [SigmaCompactSpace N]
  {e : Fin 3 → (x : M) → TangentSpace I x} {e' : Fin 3 → (x : N) → TangentSpace I' x}
  {he : IsLocalFrameOn I E ∞ e univ} {he' : IsLocalFrameOn I' E ∞ e' univ}
  {F : N ≃ₘ^∞⟮I', I⟯ M}
  {u : (x : M) → TangentSpace I x} {u' : (x : N) → TangentSpace I' x}
  {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
  {η' : (x : N) → TangentSpace I' x [⋀^Fin 2]→L[ℝ] ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I' N]
  [SigmaCompactSpace N] in
/-- The inverse carries the second field to the first. -/
theorem field_symm_of_diffeomorph (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x))
    (hu : ∀ x, mfderiv I' I F x (u' x) = u (F x)) (y : M) :
    mfderiv I I' F.symm y (u y) = u' (F.symm y) := by
  obtain ⟨x, rfl⟩ : ∃ x, F x = y := ⟨F.symm y, F.apply_symm_apply y⟩
  rw [← hu x, F.symm_apply_apply]
  exact (isFrameIdentification_of_diffeomorph hF).mfderiv_symm_mfderiv (mem_univ x) _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold I' N] [SigmaCompactSpace N] in
/-- **Smooth fields without zeros correspond.** -/
theorem contMDiff_ne_zero_iff_of_diffeomorph
    (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x))
    (hu : ∀ x, mfderiv I' I F x (u' x) = u (F x)) :
    (ContMDiff I' I'.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I' N)) ∧ ∀ x, u' x ≠ 0) ↔
      (ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0) := by
  have hu' := field_symm_of_diffeomorph hF hu
  refine and_congr ⟨fun h => ?_, fun h => ?_⟩ ⟨fun h y h0 => ?_, fun h x h0 => ?_⟩
  · refine (contMDiff_pushFrame F (fun _ : Unit => u') () h).congr fun y => ?_
    obtain ⟨x, rfl⟩ : ∃ x, F x = y := ⟨F.symm y, F.apply_symm_apply y⟩
    rw [pushFrame_apply, hu]
  · refine (contMDiff_pushFrame F.symm (fun _ : Unit => u) () h).congr fun x => ?_
    obtain ⟨y, rfl⟩ : ∃ y, F.symm y = x := ⟨F x, F.symm_apply_apply x⟩
    rw [pushFrame_apply, hu']
  · exact h (F.symm y) (by rw [← hu', h0, map_zero])
  · exact h (F x) (by rw [← hu, h0, map_zero])

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold I' N] [SigmaCompactSpace N] in
/-- The directions correspond. -/
theorem direction_eq_of_diffeomorph (hF : ∀ x i, mfderiv I' I F x (e' i x) = e i (F x))
    (hu : ∀ x, mfderiv I' I F x (u' x) = u (F x)) (x : N) :
    direction he' u' x = direction he u (F x) :=
  Cylinder.direction_eq_of_identification (he := he) (he' := he')
    (isFrameIdentification_of_diffeomorph hF) (mem_univ x) (hu x)

end SeibergWitten
