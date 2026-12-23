/-
The gauge action for two orthonormal frames of one metric and one orientation.
-/
import Canon.SeibergWitten.Gauge
import Canon.Lemmas.SeibergWitten.FrameRotation.Monopole

/-!
# The gauge action and rotations of the frame

Let `e` and `e'` be smooth frames of a compact Hausdorff three-manifold without boundary such
that the matrix of `e'` in `e` is a rotation at every point.  The rotation of configurations
(`SeibergWitten.rotatedJet`) commutes with the gauge action:

* `SeibergWitten.isGaugeImage_iff_of_rotatedJet`,
  `SeibergWitten.gaugeCarries_iff_of_rotatedJet`: a gauge transformation carries `c₁` to `c₂`
  for `e` if and only if it carries their rotations for `e'`;
* `SeibergWitten.gaugeEquivalent_iff_of_rotatedJet`,
  `SeibergWitten.isIrreducible_iff_of_rotatedJet`: gauge equivalence and irreducibility do not
  depend on the choice of the orthonormal frame.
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

/-- **The gauge action commutes with the rotation of the frame.**  Let the matrix of the smooth
frame `e'` in the smooth frame `e` of a compact Hausdorff three-manifold without boundary be a
rotation at every point.  If the configurations `c₁'` and `c₂'` of `e'` have almost everywhere
the jets of the rotations of the configurations `c₁` and `c₂` of `e`
(`SeibergWitten.rotatedJet`), then `c₂` is given from `c₁` by the formula of the gauge action
for `γ` if and only if `c₂'` is given from `c₁'` by it. -/
theorem isGaugeImage_iff_of_rotatedJet [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) (u : (x : M) → TangentSpace I x) (γ : M → ℂ)
    {c₁ c₂ : Configuration he} {c₁' c₂' : Configuration he'}
    (h₁ : ∀ᵐ x ∂frameVolume e', c₁'.1 x = rotatedJet he e' u x (c₁.1 x))
    (h₂ : ∀ᵐ x ∂frameVolume e', c₂'.1 x = rotatedJet he e' u x (c₂.1 x)) :
    IsGaugeImage he u γ c₁ c₂ ↔ IsGaugeImage he' u γ c₁' c₂' := by
  have him : ∀ (z : ℂ) (r : Fin 3 → ℝ) (w : Fin 3 → ℂ),
      (z * ∑ k, r k • w k).im = ∑ k, r k * (z * w k).im := by
    intro z r w
    rw [Finset.mul_sum, Complex.im_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_smul_comm, Complex.smul_im, smul_eq_mul]
  constructor
  · rintro ⟨dγ, hdγ, hae⟩
    refine ⟨fun i x => ∑ k, frameMatrix he e' x i k • dγ k x,
      fun i => IsWeakFrameDeriv.of_frames he he' hdγ i, ?_⟩
    filter_upwards [h₁, h₂, (frameVolume_absolutelyContinuous_of_frames he he').ae_le hae]
      with x hx1 hx2 hx
    obtain ⟨hs, ha⟩ := hx
    rw [hx1, hx2]
    constructor
    · change rotQ (frameMatrix he e' x) (c₂.1 x).1.1 =
        spinorSMul (direction he' u x) (γ x)⁻¹ (rotQ (frameMatrix he e' x) (c₁.1 x).1.1)
      rw [hs, direction_eq_mulVec he he' (hA x) u, rotQ_spinorSMul (hA x) (hdet x)]
    · intro i
      change ∑ n, frameMatrix he e' x i n * ((c₂.1 x).1.2 n - frameRotationForm he e' u n x) =
        ∑ n, frameMatrix he e' x i n * ((c₁.1 x).1.2 n - frameRotationForm he e' u n x)
          + 2 * ((γ x)⁻¹ * ∑ k, frameMatrix he e' x i k • dγ k x).im
      rw [him, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [ha n]
      ring
  · rintro ⟨dγ, hdγ, hae⟩
    refine ⟨fun k x => ∑ j, frameMatrix he' e x k j • dγ j x,
      fun k => IsWeakFrameDeriv.of_frames he' he hdγ k, ?_⟩
    refine (frameVolume_absolutelyContinuous_of_frames he' he).ae_le ?_
    filter_upwards [h₁, h₂, hae] with x hx1 hx2 hx
    rw [hx1, hx2] at hx
    obtain ⟨hs, ha⟩ := hx
    have h2 : (frameMatrix he e' x)ᵀ * frameMatrix he e' x = 1 := mul_eq_one_comm.mp (hA x)
    constructor
    · apply rotQ_injective (hA x)
      rw [rotQ_spinorSMul (hA x) (hdet x), ← direction_eq_mulVec he he' (hA x) u]
      exact hs
    · intro k
      -- the difference of the two one-forms, in the frame `e'`
      have hd : frameMatrix he e' x *ᵥ (fun n => (c₂.1 x).1.2 n - (c₁.1 x).1.2 n) =
          fun i => 2 * ((γ x)⁻¹ * dγ i x).im := by
        funext i
        have h3 : ∑ n, frameMatrix he e' x i n
              * ((c₂.1 x).1.2 n - frameRotationForm he e' u n x) =
            ∑ n, frameMatrix he e' x i n * ((c₁.1 x).1.2 n - frameRotationForm he e' u n x)
              + 2 * ((γ x)⁻¹ * dγ i x).im := ha i
        simp only [mulVec, dotProduct]
        have h4 : ∑ n, frameMatrix he e' x i n * ((c₂.1 x).1.2 n - (c₁.1 x).1.2 n) =
            ∑ n, frameMatrix he e' x i n * ((c₂.1 x).1.2 n - frameRotationForm he e' u n x)
              - ∑ n, frameMatrix he e' x i n
                * ((c₁.1 x).1.2 n - frameRotationForm he e' u n x) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun n _ => by ring
        rw [h4, h3]
        ring
      have h5 := congrArg (fun v => ((frameMatrix he e' x)ᵀ *ᵥ v) k) hd
      simp only [mulVec_mulVec, h2, one_mulVec] at h5
      rw [frameMatrix_eq_transpose he he' (hA x), him]
      simp only [mulVec, dotProduct, transpose_apply] at h5
      have h6 : (c₂.1 x).1.2 k = (c₁.1 x).1.2 k
          + ∑ j, frameMatrix he e' x j k * (2 * ((γ x)⁻¹ * dγ j x).im) := by
        linarith
      rw [h6, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by
        rw [transpose_apply]
        ring

/-- **Gauge transformations carry the rotated configurations.**  For two smooth frames of a
compact Hausdorff three-manifold without boundary which differ by a rotation at every point,
the gauge transformation `γ` carries `c₁` to `c₂` for the frame `e` if and only if it carries
their rotations `c₁'` to `c₂'` for the frame `e'`. -/
theorem gaugeCarries_iff_of_rotatedJet [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) (u : (x : M) → TangentSpace I x) (γ : M → ℂ)
    {c₁ c₂ : Configuration he} {c₁' c₂' : Configuration he'}
    (h₁ : ∀ᵐ x ∂frameVolume e', c₁'.1 x = rotatedJet he e' u x (c₁.1 x))
    (h₂ : ∀ᵐ x ∂frameVolume e', c₂'.1 x = rotatedJet he e' u x (c₂.1 x)) :
    GaugeCarries he u γ c₁ c₂ ↔ GaugeCarries he' u γ c₁' c₂' := by
  have hg : IsGaugeTransformation he γ ↔ IsGaugeTransformation he' γ :=
    ⟨fun h => ⟨h.1.of_frames he he',
        (frameVolume_absolutelyContinuous_of_frames he he').ae_le h.2⟩,
      fun h => ⟨h.1.of_frames he' he,
        (frameVolume_absolutelyContinuous_of_frames he' he).ae_le h.2⟩⟩
  exact and_congr hg (and_congr Iff.rfl (isGaugeImage_iff_of_rotatedJet he he' hA hdet u γ h₁ h₂))

/-- **Gauge equivalence does not depend on the orthonormal frame.**  For two smooth frames of a
compact Hausdorff three-manifold without boundary which differ by a rotation at every point,
two configurations of `e` are gauge equivalent if and only if their rotations, configurations
of `e'`, are. -/
theorem gaugeEquivalent_iff_of_rotatedJet [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) (u : (x : M) → TangentSpace I x)
    {c₁ c₂ : Configuration he} {c₁' c₂' : Configuration he'}
    (h₁ : ∀ᵐ x ∂frameVolume e', c₁'.1 x = rotatedJet he e' u x (c₁.1 x))
    (h₂ : ∀ᵐ x ∂frameVolume e', c₂'.1 x = rotatedJet he e' u x (c₂.1 x)) :
    GaugeEquivalent he u c₁ c₂ ↔ GaugeEquivalent he' u c₁' c₂' :=
  exists_congr fun γ => gaugeCarries_iff_of_rotatedJet he he' hA hdet u γ h₁ h₂

/-- **Irreducibility does not depend on the orthonormal frame.**  For two smooth frames of a
compact Hausdorff three-manifold without boundary which differ by a rotation at every point, a
configuration of `e` is irreducible if and only if its rotation, a configuration of `e'`,
is. -/
theorem isIrreducible_iff_of_rotatedJet [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) (u : (x : M) → TangentSpace I x)
    {c : Configuration he} {c' : Configuration he'}
    (h : ∀ᵐ x ∂frameVolume e', c'.1 x = rotatedJet he e' u x (c.1 x)) :
    IsIrreducible he u c ↔ IsIrreducible he' u c' := by
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun γ => imp_congr
    (gaugeCarries_iff_of_rotatedJet he he' hA hdet u γ h h) ?_))
  exact ⟨fun h1 => (frameVolume_absolutelyContinuous_of_frames he he').ae_le h1,
    fun h1 => (frameVolume_absolutelyContinuous_of_frames he' he).ae_le h1⟩

end SeibergWitten
