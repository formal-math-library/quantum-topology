/-
The monopoles of two orthonormal frames of one metric and one orientation.
-/
import Canon.Lemmas.SeibergWitten.ClosedFormsFrameChange
import Canon.Lemmas.SeibergWitten.FrameMatrixOfSum
import Canon.Lemmas.SeibergWitten.FrameRotation.Dirac
import Canon.Lemmas.SeibergWitten.FrameRotation.Jets

/-!
# Monopoles and rotations of the frame

Let `e` and `e'` be smooth frames of a three-manifold such that the matrix `A` of `e'` in `e`
is a rotation at every point: the two frames are orthonormal for one metric and define one
orientation.  Let `u` be a smooth vector field without zeros.

* `SeibergWitten.seibergWittenAt_rotatedJet`: at the rotated jet
  (`SeibergWitten.rotatedJet`) the Seiberg-Witten map of `e'` is the rotation of the
  Seiberg-Witten map of `e`.
* `SeibergWitten.isMonopole_iff_of_rotatedJet`,
  `SeibergWitten.exists_configuration_isMonopole_iff_of_rotation`,
  `SeibergWitten.exists_isMonopole_iff_of_rotation`: on a compact Hausdorff manifold a
  configuration of `e` is a monopole if and only if its rotation is a monopole of `e'`; so the
  Seiberg-Witten equations of the frame model do not depend on the choice of the orthonormal
  frame.
* `SeibergWitten.frameMatrix_of_specialOrthogonalGroup`: the hypotheses hold for
  `e' i = ∑ j, A i j • e j` with `A` a map into the rotation group `SO(3)`.
-/

open Set Manifold MeasureTheory Matrix Quaternion
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] in
/-- For a frame `e` and the fields `e' i = ∑ j, A i j • e j` with `A` a map into the rotation
group `SO(3)`, the matrix of `e'` in `e` is `A`: it is orthogonal of determinant one at every
point. -/
theorem frameMatrix_of_specialOrthogonalGroup (he : IsLocalFrameOn I E ∞ e univ)
    {A : M → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ x, A x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hAe : ∀ i x, e' i x = ∑ j, A x i j • e j x) :
    (∀ x, frameMatrix he e' x = A x) ∧
      (∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1) ∧
        ∀ x, (frameMatrix he e' x).det = 1 := by
  have hM : ∀ x, frameMatrix he e' x = A x := fun x =>
    frameMatrix_eq_of_forall_eq_sum_smul he fun i => hAe i x
  refine ⟨hM, fun x => ?_, fun x => ?_⟩
  · rw [hM x]
    exact (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1
      (Matrix.mem_specialOrthogonalGroup_iff.1 (hA x)).1
  · rw [hM x]
    exact (Matrix.mem_specialOrthogonalGroup_iff.1 (hA x)).2

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- **The Seiberg-Witten map in a rotated frame.**  Let the matrix `A` of the smooth frame `e'`
in the smooth frame `e` be a rotation at every point and let `u` be a smooth vector field
without zeros.  At the rotated jet (`SeibergWitten.rotatedJet`) the Seiberg-Witten map of `e'`
is the rotation of the Seiberg-Witten map of `e`: the spinor component is rotated by
`SeibergWitten.rotQ` and the components of the one-form are multiplied by `A`. -/
theorem seibergWittenAt_rotatedJet (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    seibergWittenAt he' u η x (rotatedJet he e' u x J) =
      (rotQ (frameMatrix he e' x) (seibergWittenAt he u η x J).1,
        fun i => ∑ l, frameMatrix he e' x i l * (seibergWittenAt he u η x J).2 l) := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · exact dirac_of_rotation he he' hA hdet hu hu0 x J.1.2 J.1.1 (fun i => (J.2 i).1)
  · -- the quadratic term
    have hq := quadratic_rotQ_single (hA x) (hdet x) (direction he u x) J.1.1 i
    rw [← direction_eq_mulVec he he' (hA x) u] at hq
    -- the curvature
    have hc := curvature_of_frames he he' hA hdet hu hu0 x
      (fun n => J.1.2 n - frameRotationForm he e' u n x)
      (fun k l => (J.2 k).2 l - frameDeriv e k (frameRotationForm he e' u l) x) (i + 1) (i + 2)
    have hs : ∀ k l, curvature he u x (fun n => J.1.2 n - frameRotationForm he e' u n x)
        (fun k l => (J.2 k).2 l - frameDeriv e k (frameRotationForm he e' u l) x) k l
        + (frameDeriv e k (frameRotationForm he e' u l) x
          - frameDeriv e l (frameRotationForm he e' u k) x
          - ∑ m, structureFunction he k l m x * frameRotationForm he e' u m x) =
        curvature he u x J.1.2 (fun i => (J.2 i).2) k l := by
      intro k l
      have h := curvature_sub he u x J.1.2 (fun n => frameRotationForm he e' u n x)
        (fun i => (J.2 i).2) (fun k l => frameDeriv e k (frameRotationForm he e' u l) x) k l
      have h' : curvature he u x (fun n => J.1.2 n - frameRotationForm he e' u n x)
          (fun k l => (J.2 k).2 l - frameDeriv e k (frameRotationForm he e' u l) x) k l =
          curvature he u x J.1.2 (fun i => (J.2 i).2) k l
            - (frameDeriv e k (frameRotationForm he e' u l) x
              - frameDeriv e l (frameRotationForm he e' u k) x
              - ∑ m, structureFunction he k l m x * frameRotationForm he e' u m x) := h
      rw [h']
      ring
    simp only [hs] at hc
    -- the perturbation
    have hη : η x ![e' (i + 1) x, e' (i + 2) x] =
        ∑ k, ∑ l, frameMatrix he e' x (i + 1) k * frameMatrix he e' x (i + 2) l
          * η x ![e k x, e l x] := by
      conv_lhs =>
        rw [← sum_frameMatrix_smul he e' (i + 1) x, ← sum_frameMatrix_smul he e' (i + 2) x]
      exact apply_sum_smul_sum_smul (η x) (fun k => e k x) _ _
    -- the two-form is antisymmetric
    have hswap : ∀ (v w : TangentSpace I x), η x ![w, v] = -η x ![v, w] := by
      intro v w
      have h1 := (η x).map_swap ![v, w] (i := 0) (j := 1) (by decide)
      have h2 : ![v, w] ∘ (Equiv.swap (0 : Fin 2) 1) = ![w, v] := by
        funext i
        fin_cases i <;> simp
      rw [h2] at h1
      exact h1
    have hG := sum_mul_mul_of_rotation (hA x) (hdet x)
      (G := fun k l => curvature he u x J.1.2 (fun i => (J.2 i).2) k l + η x ![e k x, e l x])
      (fun k l => by
        rw [curvature_swap he u x _ _ k l, hswap (e k x) (e l x)]
        ring) i
    change (1 / 2) * (quadratic (direction he' u x) (rotQ (frameMatrix he e' x) J.1.1)
        (Pi.single i 1)).im
      - (curvature he' u x
          (fun m => ∑ n, frameMatrix he e' x m n * (J.1.2 n - frameRotationForm he e' u n x))
          (fun i j => ∑ l, (frameDeriv e' i (fun y => frameMatrix he e' y j l) x
              * (J.1.2 l - frameRotationForm he e' u l x)
            + frameMatrix he e' x j l * ∑ k, frameMatrix he e' x i k
              * ((J.2 k).2 l - frameDeriv e k (frameRotationForm he e' u l) x)))
          (i + 1) (i + 2)
        + η x ![e' (i + 1) x, e' (i + 2) x]) =
      ∑ l, frameMatrix he e' x i l
        * ((1 / 2) * (quadratic (direction he u x) J.1.1 (Pi.single l 1)).im
          - (curvature he u x J.1.2 (fun i => (J.2 i).2) (l + 1) (l + 2)
            + η x ![e (l + 1) x, e (l + 2) x]))
    rw [hq, hc, hη, ← Finset.sum_add_distrib]
    have h3 : ∀ k, ∑ l, frameMatrix he e' x (i + 1) k * frameMatrix he e' x (i + 2) l
          * curvature he u x J.1.2 (fun i => (J.2 i).2) k l
        + ∑ l, frameMatrix he e' x (i + 1) k * frameMatrix he e' x (i + 2) l
          * η x ![e k x, e l x] =
        ∑ l, frameMatrix he e' x (i + 1) k * frameMatrix he e' x (i + 2) l
          * (curvature he u x J.1.2 (fun i => (J.2 i).2) k l + η x ![e k x, e l x]) := by
      intro k
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    simp only [h3]
    rw [hG, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring

/-- **The monopoles of a rotated frame.**  Let the matrix `A` of the smooth frame `e'` in the
smooth frame `e` of a compact Hausdorff three-manifold without boundary be a rotation at every
point, and let `u` be a smooth vector field without zeros.  If the configuration `c'` of `e'`
has almost everywhere the jet of the rotation of the configuration `c` of `e`
(`SeibergWitten.rotatedJet`), then `c` is a monopole of `e` if and only if `c'` is a monopole
of `e'`. -/
theorem isMonopole_iff_of_rotatedJet [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    {c : Configuration he} {c' : Configuration he'}
    (hc : ∀ᵐ x ∂frameVolume e', c'.1 x = rotatedJet he e' u x (c.1 x)) :
    IsMonopole he u η c ↔ IsMonopole he' u η c' := by
  constructor
  · intro h
    filter_upwards [hc, (frameVolume_absolutelyContinuous_of_frames he he').ae_le h] with x hx hx'
    rw [hx, seibergWittenAt_rotatedJet he he' hA hdet hu hu0 η x, hx']
    refine Prod.ext (rotQ_zero _) (funext fun i => ?_)
    simp
  · intro h
    have h1 : ∀ᵐ x ∂frameVolume e', seibergWittenAt he u η x (c.1 x) = 0 := by
      filter_upwards [hc, h] with x hx hx'
      rw [hx, seibergWittenAt_rotatedJet he he' hA hdet hu hu0 η x] at hx'
      have h2 : (frameMatrix he e' x)ᵀ * frameMatrix he e' x = 1 := mul_eq_one_comm.mp (hA x)
      refine Prod.ext ((rotQ_eq_zero_iff (hA x)).1 (congrArg Prod.fst hx')) ?_
      have h3 : frameMatrix he e' x *ᵥ (seibergWittenAt he u η x (c.1 x)).2 = 0 :=
        congrArg Prod.snd hx'
      have h4 := congrArg (fun v => (frameMatrix he e' x)ᵀ *ᵥ v) h3
      simp only [mulVec_mulVec, h2, one_mulVec, mulVec_zero] at h4
      exact h4
    -- the volume of `e` is the volume of `e'` with a positive density
    exact (frameVolume_absolutelyContinuous_of_frames he' he).ae_le h1

/-- **The monopoles do not depend on the orthonormal frame.**  Let the matrix of the smooth
frame `e'` in the smooth frame `e` of a compact Hausdorff three-manifold without boundary be a
rotation at every point: both frames are orthonormal for one metric and define one orientation.
Let `u` be a smooth vector field without zeros.  Every configuration `c` of `e` has a rotation
`c'`, a configuration of `e'` with the jet `SeibergWitten.rotatedJet` almost everywhere, and
`c` is a monopole of `e` if and only if `c'` is a monopole of `e'`. -/
theorem exists_configuration_isMonopole_iff_of_rotation [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (c : Configuration he) :
    ∃ c' : Configuration he', (∀ᵐ x ∂frameVolume e', c'.1 x = rotatedJet he e' u x (c.1 x)) ∧
      (IsMonopole he u η c ↔ IsMonopole he' u η c') := by
  obtain ⟨c', hc'⟩ := exists_configuration_rotatedJet he he' hA hu hu0 c
  exact ⟨c', hc', isMonopole_iff_of_rotatedJet he he' hA hdet hu hu0 η hc'⟩

/-- **Existence of monopoles does not depend on the orthonormal frame.**  For two smooth frames
of a compact Hausdorff three-manifold without boundary which differ by a rotation at every
point, and a smooth vector field `u` without zeros, there is an `η`-monopole for one frame if
and only if there is one for the other. -/
theorem exists_isMonopole_iff_of_rotation [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (∃ c : Configuration he, IsMonopole he u η c) ↔
      ∃ c' : Configuration he', IsMonopole he' u η c' := by
  have hT : ∀ x, frameMatrix he' e x = (frameMatrix he e' x)ᵀ :=
    fun x => frameMatrix_eq_transpose he he' (hA x)
  have hA' : ∀ x, frameMatrix he' e x * (frameMatrix he' e x)ᵀ = 1 := by
    intro x
    rw [hT x, transpose_transpose]
    exact mul_eq_one_comm.mp (hA x)
  have hdet' : ∀ x, (frameMatrix he' e x).det = 1 := by
    intro x
    rw [hT x, det_transpose]
    exact hdet x
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨c', -, h⟩ := exists_configuration_isMonopole_iff_of_rotation he he' hA hdet hu hu0 η c
    exact ⟨c', h.1 hc⟩
  · rintro ⟨c', hc'⟩
    obtain ⟨c, -, h⟩ :=
      exists_configuration_isMonopole_iff_of_rotation he' he hA' hdet' hu hu0 η c'
    exact ⟨c, h.1 hc'⟩

end SeibergWitten
