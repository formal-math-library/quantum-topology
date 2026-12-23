/-
Exact fields of a three-manifold with a given frame and a given one-form.
-/
import Canon.Lemmas.Manifold.DifferentialForm.ApplyFields
import Canon.Lemmas.Manifold.FrameIdentification.LocalPullback
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Field
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FrameMetric
import Canon.Lemmas.SeibergWitten.Reduction.PolarFrame

/-!
# Exact fields with a given frame

An exact field is given by its frame and its one-form.

## Main results

* `SeibergWitten.HeegaardPlug.exists_exactField`: a positive frame and a one-form make a field.
* `SeibergWitten.HeegaardPlug.ExactField.field_apply`: its components.
* `SeibergWitten.HeegaardPlug.ExactField.eq_of_form_eq`: the frame and the one-form determine a
  field.
-/

open Manifold Matrix Module Set
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- Combinations of a positive frame with positive determinant are positive frames. -/
theorem IsPositiveFrame.sum_smul {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsPositiveFrame o e) {R : M → Matrix (Fin 3) (Fin 3) ℝ}
    (hR : ∀ i j, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => R x i j) (h : ∀ x, 0 < (R x).det) :
    IsPositiveFrame o (fun i x => ∑ j, R x i j • e j x) := by
  have he' := isLocalFrameOn_sum_smul he.isFrame hR fun x => (h x).ne'.isUnit
  refine ⟨he', fun x =>
    (orientation_eq_of_det_frameMatrix_pos _ he.isFrame he' ?_).trans (he.orientation x)⟩
  rw [frameMatrix_eq_of_forall_eq_sum_smul he.isFrame fun i => rfl]
  exact h x

/-- A positive frame and a one-form make an exact field. -/
theorem exists_exactField {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (he : IsPositiveFrame o e)
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hα : IsSmoothForm (𝓡 3) α) :
    ∃ F : ExactField o, F.frame = e ∧ F.form = α :=
  ⟨{
    frame := e
    field x k := extDeriv (𝓡 3) α x ![e (k + 1) x, e (k + 2) x]
    form := α
    isPositiveFrame := he
    contMDiff := contMDiff_pi_space.2 fun _ => hα.extDeriv.contMDiff_apply_vectorFields
      (contMDiffOn_univ.1 (he.isFrame.contMDiffOn _))
      (contMDiffOn_univ.1 (he.isFrame.contMDiffOn _))
    isSmoothForm := hα
    extDeriv_apply x := twoForm_sum_smul (E := EuclideanSpace ℝ (Fin 3)) _ fun k => e k x },
    rfl, rfl⟩

/-- The components of an exact field. -/
theorem ExactField.field_apply (F : ExactField o) (x : M) (k : Fin 3) :
    F.field x k = extDeriv (𝓡 3) F.form x ![F.frame (k + 1) x, F.frame (k + 2) x] := by
  have h1 := F.extDeriv_apply x (Pi.single (k + 1) 1) (Pi.single (k + 2) 1)
  have h2 (j : Fin 3) : ∑ i, (Pi.single j (1 : ℝ) : Fin 3 → ℝ) i • F.frame i x = F.frame j x := by
    simp [Pi.single_apply]
  rw [h2, h2] at h1
  rw [h1]
  fin_cases k <;> simp [cross_apply, dotProduct, Fin.sum_univ_three]

/-- An exact field is determined by its frame and its one-form. -/
theorem ExactField.eq_of_form_eq {F G : ExactField o} (h : F.frame = G.frame)
    (h' : F.form = G.form) : F = G := by
  have h1 : F.field = G.field := by
    funext x k
    rw [F.field_apply, G.field_apply, h, h']
  cases F
  cases G
  simp_all

end SeibergWitten.HeegaardPlug
