/-
The lines of an exact field whose one-form is carried by a diffeomorphism.
-/
import Canon.Lemmas.Manifold.DifferentialForm.DiffeomorphDeriv
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldCopy

/-!
# Carried lines

A diffeomorphism that carries the one-form of an exact field to that of another one carries its
lines, too. The metrics need not be related.

## Main result

* `SeibergWitten.HeegaardPlug.ExactField.exists_mfderiv_vector_eq`
-/

open Manifold
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}

/-- **Carried lines**: if a diffeomorphism carries the one-form of an exact field to that of another
one, then it carries the field to a positive multiple of the other one. -/
theorem ExactField.exists_mfderiv_vector_eq {E G : ExactField o} {Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (ho : o.Preserves o Φ) (h : pullback (𝓡 3) (𝓡 3) Φ G.form = E.form) (y : M) :
    ∃ c : ℝ, 0 < c ∧ mfderiv (𝓡 3) (𝓡 3) Φ y (E.vector (E.field y) y) =
      c • G.vector (G.field (Φ y)) (Φ y) := by
  obtain ⟨f, -, hf, hfk⟩ := E.isPositiveFrame.exists_carriedFrame (Φ := fun _ => Φ)
    (Φ.contMDiff.comp contMDiff_snd) fun _ => ho
  refine ⟨_, G.isPositiveFrame.det_frameMatrix_pos (hf 0) (Φ y), ?_⟩
  have h1 (k : Fin 3) : E.field y k = extDeriv (𝓡 3) G.form (Φ y)
      ![f 0 (k + 1) (Φ y), f 0 (k + 2) (Φ y)] := by
    rw [E.field_apply, ← h, extDeriv_pullback_diffeomorph, pullback_apply, ← hfk, ← hfk]
    exact congrArg (extDeriv (𝓡 3) G.form (Φ y)) (funext fun i => by fin_cases i <;> rfl)
  have h2 : mfderiv (𝓡 3) (𝓡 3) Φ y (E.vector (E.field y) y) =
      ∑ k, E.field y k • f 0 k (Φ y) := by
    simp only [← hfk 0]
    exact (map_sum (mfderiv (𝓡 3) (𝓡 3) Φ y) _ _).trans
      (Finset.sum_congr rfl fun k _ => map_smul _ _ _)
  simp only [h2, h1]
  refine (sum_twoForm_smul G.isFrame _ (f 0) _).trans (congrArg (_ • ·) ?_)
  exact Finset.sum_congr rfl fun k _ => by rw [G.field_apply]

end SeibergWitten.HeegaardPlug
