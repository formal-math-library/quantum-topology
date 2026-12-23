/-
Conjugations of configurations in a rotated frame.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndSolutions
import Canon.Lemmas.SeibergWitten.FrameRotation.Bounds
import Canon.Lemmas.SeibergWitten.FrameRotation.Field
import Canon.Lemmas.SeibergWitten.FrameRotation.Inverse
import Canon.Lemmas.SeibergWitten.FrameRotation.SmoothJets
import Canon.Lemmas.SeibergWitten.Reduction.Conjugation

/-!
# Rotations of conjugations

For two frames which differ by a rotation `A` at every point, conjugation by a map `g` to the unit
quaternions in the first frame becomes conjugation by `rotQ A g` in the second: the rotated
configurations of conjugate configurations are conjugate by it.

## Main results

* `SeibergWitten.conjugationForm_rotQ`: the one-form of the rotated map.
* `SeibergWitten.rotated_conjugation`: the rotated conjugation.
* `SeibergWitten.isConjugate_rotatedConfiguration_iff`: conjugate pairs in the two frames.
-/

open scoped Manifold ContDiff Matrix Quaternion
open Set Filter Quaternion Manifold

noncomputable section

namespace SeibergWitten

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- Conjugation by a unit is adjoint to conjugation by its inverse. -/
private theorem imVec_mul_imQ_mul_dotProduct (g : ℍ[ℝ]) (w n : Fin 3 → ℝ) :
    imVec (g * imQ w * star g) ⬝ᵥ n = w ⬝ᵥ imVec (star g * imQ n * g) := by
  simp [imVec, dotProduct, Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}

/-- The rotated map to the unit quaternions is smooth with values of unit norm. -/
theorem contMDiff_rotQ_frameMatrix (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) {g : M → ℍ[ℝ]} (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => rotQ (frameMatrix he e' x) (g x) := by
  simp only [rotQ_eq_reQL_add_rotImL]
  exact (reQL.contMDiff.comp hg).add
    (contMDiff_bilin rotImL (contMDiff_frameMatrix_pi he he') hg)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] in
/-- **The one-form of a rotated conjugation**: the rotated one-form, corrected by the difference
of the forms of the rotation for the two fields. -/
theorem conjugationForm_rotQ (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) {u v : (x : M) → TangentSpace I x}
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) {g : M → ℍ[ℝ]} (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g)
    (hg1 : ∀ x, normSq (g x) = 1)
    (hgc : ∀ x, imQ (direction he v x) = star (g x) * imQ (direction he u x) * g x) (x : M)
    (i : Fin 3) :
    conjugationForm he' u (fun y => rotQ (frameMatrix he e' y) (g y)) x i =
      ∑ k, frameMatrix he e' x i k * (conjugationForm he u g x k +
        frameRotationForm he e' u k x - frameRotationForm he e' v k x) := by
  let A := frameMatrix he e' x
  set n := direction he u x
  have hD : frameDeriv e' i (fun y => rotQ (frameMatrix he e' y) (g y)) x =
      ∑ k, A i k • rotQ A (frameDeriv e k g x + (1 / 2 : ℝ) •
        (imQ (frameAngularVelocity he e' k x) * g x -
          g x * imQ (frameAngularVelocity he e' k x))) := by
    have hw : ContMDiff I 𝓘(ℝ, C₇) ∞ fun y => ((g y, 0) : C₇) :=
      hg.prodMk_space contMDiff_const
    have h1 : frameDeriv e' i (fun y => rotQ (frameMatrix he e' y) (g y)) x =
        ((rotatedJet he e' u x
          ((g x, 0), fun k => frameDeriv e k (fun y => ((g y, 0) : C₇)) x)).2 i).1 := by
      rw [← frameDeriv_rotatedConfiguration he he' hA hu hu0 (hw x) i]
      exact frameDeriv_clm_apply e' i (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ))
        ((contMDiffAt_rotatedConfiguration he he' hu hu0 (hw x)).mdifferentiableAt (by simp))
    rw [h1]
    have hd : ∀ k, (frameDeriv e k (fun y => ((g y, 0) : C₇)) x).1 = frameDeriv e k g x :=
      fun k => (frameDeriv_clm_apply e k (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ))
        ((hw x).mdifferentiableAt (by simp))).symm
    simp only [rotatedJet, hd, A]
  have hgg : g x * star (g x) = 1 := by
    rw [Quaternion.self_mul_star, hg1, Quaternion.coe_one]
  have hterm : ∀ k, imVec ((frameDeriv e k g x + (1 / 2 : ℝ) •
      (imQ (frameAngularVelocity he e' k x) * g x -
        g x * imQ (frameAngularVelocity he e' k x))) * star (g x)) ⬝ᵥ n * 2 =
      conjugationForm he u g x k + frameRotationForm he e' u k x -
        frameRotationForm he e' v k x := fun k => by
    set W := frameAngularVelocity he e' k x
    have hv : W ⬝ᵥ imVec (star (g x) * imQ n * g x) = frameRotationForm he e' v k x := by
      rw [← hgc x, imVec_imQ, dotProduct_comm]
      rfl
    have hu' : W ⬝ᵥ n = frameRotationForm he e' u k x := by
      rw [dotProduct_comm]
      rfl
    have hθ : conjugationForm he u g x k = 2 * imVec (frameDeriv e k g x * star (g x)) ⬝ᵥ n := rfl
    rw [hθ, ← hu', ← hv, ← imVec_mul_imQ_mul_dotProduct (g x) W n, add_mul, smul_mul_assoc,
      sub_mul, mul_assoc (imQ W), hgg, mul_one, imVec_add, imVec_smul, sub_eq_add_neg (imQ W),
      imVec_add, imVec_imQ, add_dotProduct, smul_dotProduct, add_dotProduct,
      show imVec (-(g x * imQ W * star (g x))) = -imVec (g x * imQ W * star (g x)) by
        ext j; fin_cases j <;> simp [imVec],
      neg_dotProduct, smul_eq_mul]
    ring
  rw [conjugationForm, mulFrameVec, hD, Finset.sum_mul, direction_eq_mulVec he he' (hA x)]
  have hmul : ∀ a b, rotQ A a * rotQ A b = rotQ A (a * b) := fun a b =>
    (rotQ_mul (hA x) (hdet x) a b).symm
  simp only [A] at hmul ⊢
  simp only [smul_mul_assoc, ← rotQ_star, hmul, ← rotQ_smul, ← rotQ_sum, imVec_rotQ]
  rw [dotProduct_mulVec_mulVec (mul_eq_one_comm.1 (hA x))]
  simp only [← hterm, Fin.sum_univ_three, imVec_add, imVec_smul, add_dotProduct, smul_dotProduct,
    smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] in
/-- **A conjugation read in a rotated frame.**  The rotations of conjugate configurations are
conjugate by the rotated map. -/
theorem rotated_conjugation (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) {u v : (x : M) → TangentSpace I x}
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) {g : M → ℍ[ℝ]} (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g)
    (hg1 : ∀ x, normSq (g x) = 1)
    (hgc : ∀ x, imQ (direction he v x) = star (g x) * imQ (direction he u x) * g x)
    {f f' : M → C₇} (hgf : ∀ x, f' x = ((f x).1 * g x, (f x).2 + conjugationForm he u g x))
    (x : M) :
    normSq (rotQ (frameMatrix he e' x) (g x)) = 1 ∧
      imQ (direction he' v x) = star (rotQ (frameMatrix he e' x) (g x)) *
        imQ (direction he' u x) * rotQ (frameMatrix he e' x) (g x) ∧
      rotatedConfiguration he e' v (fun y => (f' y).1) (fun y => (f' y).2) x =
        ((rotatedConfiguration he e' u (fun y => (f y).1) (fun y => (f y).2) x).1 *
            rotQ (frameMatrix he e' x) (g x),
          (rotatedConfiguration he e' u (fun y => (f y).1) (fun y => (f y).2) x).2 +
            conjugationForm he' u (fun y => rotQ (frameMatrix he e' y) (g y)) x) := by
  refine ⟨?_, ?_, Prod.ext ?_ (funext fun i => ?_)⟩
  · rw [Quaternion.normSq_eq_norm_mul_self, norm_rotQ (hA x),
      ← Quaternion.normSq_eq_norm_mul_self, hg1]
  · rw [direction_eq_mulVec he he' (hA x), direction_eq_mulVec he he' (hA x), ← rotQ_imQ,
      ← rotQ_imQ, hgc x, rotQ_mul (hA x) (hdet x), rotQ_mul (hA x) (hdet x), rotQ_star]
  · simp only [rotatedConfiguration, hgf x, rotQ_mul (hA x) (hdet x)]
  · simp only [rotatedConfiguration, hgf x, Pi.add_apply,
      conjugationForm_rotQ he he' hA hdet hu hu0 hg hg1 hgc x i, Fin.sum_univ_three]
    ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] in
/-- **Conjugation does not depend on the orthonormal frame.** -/
theorem isConjugate_rotatedConfiguration_iff (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) {u v : (x : M) → TangentSpace I x}
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) {f f' : M → C₇} :
    Cylinder.IsConjugate he' (u, rotatedConfiguration he e' u (fun x => (f x).1) fun x => (f x).2)
        (v, rotatedConfiguration he e' v (fun x => (f' x).1) fun x => (f' x).2) ↔
      Cylinder.IsConjugate he (u, f) (v, f') := by
  refine ⟨fun ⟨g, hg, hg1, hgc, hgf⟩ => ?_, fun ⟨g, hg, hg1, hgc, hgf⟩ => ?_⟩
  · have hT := fun x => frameMatrix_eq_transpose he he' (hA x)
    have h := rotated_conjugation he' he (fun x => by
      rw [hT x, Matrix.transpose_transpose, mul_eq_one_comm.mp (hA x)])
      (fun x => by rw [hT x, Matrix.det_transpose, hdet x]) hu hu0 hg hg1 hgc hgf
    refine ⟨_, contMDiff_rotQ_frameMatrix he' he hg, fun x => (h x).1, fun x => (h x).2.1,
      fun x => ?_⟩
    have hback : ∀ (w : (x : M) → TangentSpace I x) (f : M → C₇),
        rotatedConfiguration he' e w
          (fun x => (rotatedConfiguration he e' w (fun x => (f x).1) (fun x => (f x).2) x).1)
          (fun x => (rotatedConfiguration he e' w (fun x => (f x).1) (fun x => (f x).2) x).2) =
        f := fun w f => funext fun x => fst_rotatedJet_rotatedJet he he' hA hdet w x (f x, 0)
    have h3 := (h x).2.2
    rwa [hback v f', hback u f] at h3
  · have h := rotated_conjugation he he' hA hdet hu hu0 hg hg1 hgc hgf
    exact ⟨_, contMDiff_rotQ_frameMatrix he he' hg, fun x => (h x).1, fun x => (h x).2.1,
      fun x => (h x).2.2⟩

end SeibergWitten

end
