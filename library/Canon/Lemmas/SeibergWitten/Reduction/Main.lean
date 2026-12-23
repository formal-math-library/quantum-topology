/-
Reduction of the invariance of the count to one vector field and symmetric changes of frame.
-/
import Canon.Lemmas.SeibergWitten.ClosedFormsFrames
import Canon.Lemmas.SeibergWitten.Reduction.Conjugation
import Canon.Lemmas.SeibergWitten.Reduction.GaugeInvariance
import Canon.Lemmas.SeibergWitten.Reduction.PolarFrame
import Canon.Lemmas.SeibergWitten.Reduction.Rotation
import Canon.Lemmas.SeibergWitten.RestrictedPerturbationsRotation

/-!
# Reduction of the invariance of the count

The count does not change when the frame is rotated or the field is replaced by a homologous one.
So to compare the counts of `(e, u)` and `(e', u')`, for frames of one orientation and homologous
fields, it is enough to compare those of `(e, u)` and `(e'', u)` for the frames `e''` with
positive definite symmetric matrix in `e`.

## Main results

* `SeibergWitten.isSuitable_and_isMonopoleCount_iff_of_rotation`: rotations of the frame.
* `SeibergWitten.det_frameMatrix_pos_of_orientation_eq`: frames of one orientation.
* `SeibergWitten.exists_count_eq_of_posDef`: the reduction.
-/

open scoped Manifold ContDiff Matrix
open Set Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}

/-- **Suitability and the count do not depend on the orthonormal frame.** -/
theorem isSuitable_and_isMonopoleCount_iff_of_rotation
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) (k : ℕ) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (IsSuitable he u k η ↔ IsSuitable he' u k η) ∧
      ∀ n, IsMonopoleCount he u η n ↔ IsMonopoleCount he' u η n := by
  obtain ⟨R, hR⟩ := exists_rotationEquiv he he' hA hdet hu hu0
  have hg := fun c c' => gaugeEquivalent_iff_of_rotatedJet he he' hA hdet u (hR c) (hR c')
  have hm := fun c => isMonopole_iff_of_rotatedJet he he' hA hdet hu hu0 η (hR c)
  exact ⟨isSuitable_iff_of_equiv R ⟨hu, hu0⟩ ⟨hu, hu0⟩
      (by rw [restrictedPerturbations_eq_of_rotation he he' hA hdet hu hu0])
      hm (fun c => isNondegenerate_rotation_iff he he' hA hdet hu hu0 η (hR c)) hg,
    isMonopoleCount_iff_of_equiv R ⟨hu, hu0⟩ ⟨hu, hu0⟩ hm hg
      fun c => monopoleSign_rotation he he' hA hdet hu hu0 (hR c)⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- The matrix between two frames of one orientation has positive determinant. -/
theorem det_frameMatrix_pos_of_orientation_eq (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) {m : ℕ} (σ : Fin 3 ≃ Fin m) (x : M)
    (h : ((he.toBasisAt (mem_univ x)).reindex σ).orientation =
      ((he'.toBasisAt (mem_univ x)).reindex σ).orientation) :
    0 < (frameMatrix he e' x).det := by
  have h1 := (Basis.orientation_eq_iff_det_pos _ _).1 h
  rw [Basis.det_reindex] at h1
  have h2 : (⇑((he'.toBasisAt (mem_univ x)).reindex σ) ∘ ⇑σ) = fun i => e' i x := by
    funext i
    simp [IsLocalFrameOn.toBasisAt_coe]
  rw [h2, Basis.det_apply, ← Matrix.det_transpose] at h1
  have h3 : frameMatrix he e' x =
      ((he.toBasisAt (mem_univ x)).toMatrix fun i => e' i x)ᵀ := by
    ext i j
    rw [Matrix.transpose_apply, Basis.toMatrix_apply]
    exact he.coeff_apply_of_mem (mem_univ x) (e' i) j
  rwa [h3]

/-- **The reduction of the invariance of the count.**  If the counts of `(e, u, η)` and of
`(e'', u, η'')` agree for every frame `e''` with positive definite symmetric matrix in `e` and
every suitable `η''`, then for every frame `e'` of the orientation of `e` and every field `u'`
homologous to `u` the counts of suitable perturbations are defined and agree. -/
theorem exists_count_eq_of_posDef (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (hdet : ∀ x, 0 < (frameMatrix he e' x).det)
    {u u' : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0)
    (hu' : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I M)))
    (hu'0 : ∀ x, u' x ≠ 0) (huu' : SmoothEulerStructure.Homologous I u u') {k : ℕ}
    {η η' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : IsSuitable he u k η) (hη' : IsSuitable he' u' k η')
    (H : ∀ (e'' : Fin 3 → (x : M) → TangentSpace I x) (he'' : IsLocalFrameOn I E ∞ e'' univ)
      (η'' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ),
      (∀ x, (frameMatrix he e'' x).PosDef) → IsSuitable he'' u k η'' →
      ∀ n n' : ℤ, IsMonopoleCount he u η n → IsMonopoleCount he'' u η'' n' → n = n') :
    ∃ n : ℤ, (∀ m : ℤ, IsMonopoleCount he u η m ↔ m = n) ∧
      ∀ m : ℤ, IsMonopoleCount he' u' η' m ↔ m = n := by
  obtain ⟨n, hn⟩ := hη.exists_isMonopoleCount_iff hE
  obtain ⟨n', hn'⟩ := hη'.exists_isMonopoleCount_iff hE
  refine ⟨n, hn, fun m => ?_⟩
  obtain ⟨e'', he'', hpos, horth, hdet''⟩ := exists_posDef_rotated_frame he he' hdet
  obtain ⟨h1, h2⟩ := isSuitable_and_isMonopoleCount_iff_of_homologous (he := he') hE hu hu0 hu'
    hu'0 huu' k η'
  obtain ⟨h3, h4⟩ :=
    isSuitable_and_isMonopoleCount_iff_of_rotation he' he'' horth hdet'' hu hu0 k η'
  have h := H e'' he'' η' hpos (h3.1 (h1.2 hη')) n n' ((hn n).2 rfl)
    ((h4 n').1 ((h2 n').2 ((hn' n').2 rfl)))
  rw [hn' m, h]

end SeibergWitten
