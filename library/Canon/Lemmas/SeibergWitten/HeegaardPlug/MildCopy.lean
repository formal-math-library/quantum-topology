/-
Isometric copies of exact fields with mild zeros.
-/
import Canon.Lemmas.Manifold.FrameIdentification.Diffeomorph
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Coordinates
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FrameMetric
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Growing
import Canon.Lemmas.SeibergWitten.HeegaardPlug.IsometricCopy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PushedFrame

/-!
# Copies of fields with mild zeros

An isometric copy of an exact field has the same lengths, volumes and integrals. So its zeros are
mild if those of the field are.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.IsCopy.measurePreserving`: the volumes are the same.
* `SeibergWitten.HeegaardPlug.ExactField.IsCopy.hasMildZeros`: the zeros are mild.
-/

open Manifold MeasureTheory Set
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug.ExactField

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {G G' : ExactField o}
  {Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

variable (G G' Φ) in
/-- Each vector at `Φ x` is the image of a vector at `x`. -/
theorem exists_mfderiv_eq (x : M) (v : Fin 3 → ℝ) :
    ∃ u, mfderiv (𝓡 3) (𝓡 3) Φ x (G.vector u x) = G'.vector v (Φ x) := by
  obtain ⟨u, hu⟩ := (Φ.mfderivToContinuousLinearEquiv (by simp) (x := x)).surjective
    (G'.vector v (Φ x))
  exact ⟨G.coord x u, by rwa [G.vector_coord]⟩

namespace IsCopy

variable (h : G.IsCopy G' Φ)
include h

/-- The field has the length of its copy. -/
theorem dotProduct_field (x : M) :
    G'.field (Φ x) ⬝ᵥ G'.field (Φ x) = G.field x ⬝ᵥ G.field x :=
  (h.dotProduct_eq x _ _ (h.mfderiv_field x)).symm

/-- Zeros are carried to zeros. -/
theorem field_eq_zero_iff (x : M) : G'.field (Φ x) = 0 ↔ G.field x = 0 := by
  rw [← dotProduct_self_eq_zero, h.dotProduct_field, dotProduct_self_eq_zero]

/-- The values of the one-forms on the fields are the same. -/
theorem density_apply (x : M) : G'.density (Φ x) = G.density x := by
  rw [density, density, ← h.mfderiv_field, h.form_apply]

/-- **The volumes are the same.** -/
theorem measurePreserving [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] :
    MeasurePreserving Φ (frameVolume G.frame) (frameVolume G'.frame) := by
  let φ : OpenPartialHomeomorph M M := Φ.symm.toHomeomorph.toOpenPartialHomeomorph
  have hφ : IsSmoothChart (𝓡 3) (𝓡 3) φ :=
    ⟨Φ.symm.contMDiff.contMDiffOn, Φ.contMDiff.contMDiffOn⟩
  set e := pushedFrame (𝓡 3) (𝓡 3) φ G'.frame
  have he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ := by
    have h1 := hφ.isLocalFrameOn_pushedFrame G'.isFrame (subset_univ univ)
    have h2 : φ '' univ = univ := image_univ.trans Φ.symm.surjective.range_eq
    rwa [h2] at h1
  have h1 (x : M) (k : Fin 3) : mfderiv (𝓡 3) (𝓡 3) Φ x (e k x) = G'.frame k (Φ x) :=
    mfderiv_symm_of_diffeomorph (F := Φ.symm) (e := e) (e' := G'.frame)
      (fun y i => (pushedFrame_apply (φ := φ) (mem_univ y) i).symm) x k
  have h2 (x : M) : HasSameLengths G.frame e x := fun a b hab => by
    refine h.dotProduct_eq x a b ?_
    rw [vector, hab, map_sum]
    simp only [map_smul, h1]
    rfl
  have h3 (x : M) : frameRatio G.isFrame e x = 1 := by
    have h3 : frameMatrix G.isFrame G.frame x = 1 :=
      frameMatrix_eq_of_forall_eq_sum_smul G.isFrame fun i => by simp [Matrix.one_apply]
    have h4 := (hasSameLengths_iff G.isFrame (by simp [h3])
      (isUnit_det_frameMatrix G.isFrame he x).ne_zero).1 (h2 x)
    have h5 := congrArg Matrix.det h4
    rw [h3, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_transpose,
      Matrix.det_one, one_mul] at h5
    rw [frameRatio, inv_eq_one, ← sq_eq_sq₀ (abs_nonneg _) one_pos.le, sq_abs, sq, ← h5, one_pow]
  have h4 : frameVolume e = frameVolume G.frame := by
    rw [frameVolume_eq_withDensity_frameRatio G.isFrame he]
    simp [h3]
  have h5 : MeasurePreserving Φ (frameVolume e) (frameVolume G'.frame) :=
    measurePreserving_of_diffeomorph (F := Φ) h1
  rwa [h4] at h5

/-- The sets on which the fields are small have the same volume. -/
theorem frameVolume_eq [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] (ε : ℝ) :
    (frameVolume G'.frame).real {x | √(G'.field x ⬝ᵥ G'.field x) ≤ ε} =
      (frameVolume G.frame).real {x | √(G.field x ⬝ᵥ G.field x) ≤ ε} := by
  have h1 : IsClosed {x | √(G'.field x ⬝ᵥ G'.field x) ≤ ε} :=
    have := G'.contMDiff.continuous
    isClosed_le (by fun_prop) continuous_const
  rw [measureReal_def, ← h.measurePreserving.measure_preimage h1.measurableSet.nullMeasurableSet]
  simp only [preimage_ofPred_eq, h.dotProduct_field]
  rfl

/-- If the function `f` is carried along, the one-forms with the differential of `f` added have the
same values. -/
theorem form_add_mfderiv {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {x : M}
    {u v : Fin 3 → ℝ} (huv : mfderiv (𝓡 3) (𝓡 3) Φ x (G.vector u x) = G'.vector v (Φ x)) :
    G'.form (Φ x) (fun _ => G'.vector v (Φ x)) +
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (f ∘ Φ.symm) (Φ x) (G'.vector v (Φ x))) =
      G.form x (fun _ => G.vector u x) +
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x (G.vector u x)) := by
  have h1 := mfderiv_comp x ((hf.comp Φ.symm.contMDiff).mdifferentiableAt (x := Φ x) (by simp))
    (Φ.contMDiff.mdifferentiableAt (x := x) (by simp))
  have h2 : (f ∘ Φ.symm) ∘ Φ = f := funext fun y => congrArg f (Φ.symm_apply_apply y)
  rw [h2] at h1
  rw [← huv, h.form_apply, h1]
  rfl

/-- **Copies of fields with mild zeros** have mild zeros. -/
theorem hasMildZeros [SigmaCompactSpace M] (hG : G.HasMildZeros) : G'.HasMildZeros where
  density_pos y hy := by
    obtain ⟨x, rfl⟩ : ∃ x, Φ x = y := Φ.surjective y
    rw [h.density_apply]
    exact hG.density_pos x fun h0 => hy ((h.field_eq_zero_iff x).2 h0)
  form_eq_zero y hy := by
    obtain ⟨x, rfl⟩ : ∃ x, Φ x = y := Φ.surjective y
    ext v
    obtain ⟨u, hu⟩ := (Φ.mfderivToContinuousLinearEquiv (by simp) (x := x)).surjective (v 0)
    have h1 : v = fun _ => mfderiv (𝓡 3) (𝓡 3) Φ x u :=
      funext fun i => (congrArg v (Fin.eq_zero i)).trans hu.symm
    rw [h1, h.form_apply, hG.form_eq_zero x ((h.field_eq_zero_iff x).1 hy)]
    rfl
  exists_volume_le := by
    obtain ⟨C, p, hp, h1⟩ := hG.exists_volume_le
    borelize M
    exact ⟨C, p, hp, fun ε hε => (h.frameVolume_eq ε).trans_le (h1 ε hε)⟩
  exists_energy := by
    obtain ⟨K, k, hk, h1⟩ := hG.exists_energy
    refine ⟨K, k, hk, fun ε hε => ?_⟩
    obtain ⟨f, hf, h2⟩ := h1 ε hε
    refine ⟨f ∘ Φ.symm, hf.comp Φ.symm.contMDiff, fun y v hv => ?_⟩
    obtain ⟨x, rfl⟩ : ∃ x, Φ x = y := Φ.surjective y
    obtain ⟨u, hu⟩ := exists_mfderiv_eq G G' Φ x v
    intro l
    simp only [l, h.form_add_mfderiv hf hu, h.form_add_mfderiv hf (h.mfderiv_field x),
      h.dotProduct_field]
    exact h2 x u (by rwa [h.dotProduct_eq x u v hu])

end IsCopy

end SeibergWitten.HeegaardPlug.ExactField
