/-
Brieskorn manifolds are determined by their exponents.
-/
import Canon.Lemmas.Manifold.EmbeddingImage
import Canon.Lemmas.Manifold3.Brieskorn

/-!
# Uniqueness of Brieskorn manifolds

The Brieskorn manifold of three positive exponents exists (`Manifold3.exists_isBrieskornManifold`).
Here it is shown that it is unique up to an orientation preserving diffeomorphism.

## Main result

* `Manifold3.IsBrieskornManifold.exists_preserves`
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Manifold3

variable {p : Fin 3 → ℕ} {M M' : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) M'}

/-- **The Brieskorn manifold of given exponents is unique** up to an orientation preserving
diffeomorphism. -/
theorem IsBrieskornManifold.exists_preserves (h : IsBrieskornManifold p M o)
    (h' : IsBrieskornManifold p M' o') : ∃ φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M', o.Preserves o' φ := by
  obtain ⟨-, F, hF, hr, ho⟩ := h
  obtain ⟨-, F', hF', hr', ho'⟩ := h'
  obtain ⟨φ, hφ⟩ := hF.exists_diffeomorph_of_range_eq hF' (hr.trans hr'.symm)
  obtain rfl : F' ∘ φ = F := funext hφ
  refine ⟨φ, fun x => ?_⟩
  let A : TangentSpace (𝓡 3) x ≃ₗ[ℝ] TangentSpace (𝓡 3) (φ x) :=
    (φ.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
  let f : TangentSpace (𝓡 3) (φ x) [⋀^Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))]→ₗ[ℝ] ℝ :=
    ((kahlerForm.curryLeft (brieskornOutward p (F' (φ x)))).compLinearMap
      (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) F' (φ x)).toLinearMap).domDomCongr
        (finCongr finrank_euclideanSpace_fin.symm)
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) := ⟨⟨0, by simp⟩⟩
  have hex (θ : Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))))) :
      ∃ b : Basis _ ℝ (EuclideanSpace ℝ (Fin 3)), b.orientation = θ :=
    ⟨θ.someBasis (Fintype.card_fin _), θ.someBasis_orientation _⟩
  obtain ⟨b, hb⟩ : ∃ b : Basis _ ℝ (TangentSpace (𝓡 3) x), b.orientation = o.toFun x := hex _
  obtain ⟨b', hb'⟩ : ∃ b : Basis _ ℝ (TangentSpace (𝓡 3) (φ x)), b.orientation = o'.toFun (φ x) :=
    hex _
  have h1 : 0 < f b' := ho' (φ x) b' hb'
  have h2 : 0 < f (b.map A) := by
    have h3 := ho x b hb
    rw [mfderiv_comp x (hF'.contMDiff.mdifferentiableAt (by simp))
      (φ.contMDiff.mdifferentiableAt (by simp))] at h3
    exact h3
  rw [f.eq_smul_basis_det b'] at h2
  have h3 : Orientation.map _ A (o.toFun x) = o'.toFun (φ x) := by
    rw [← hb, ← Basis.orientation_map, ← hb']
    exact ((Basis.orientation_eq_iff_det_pos b' _).2 (pos_of_mul_pos_right h2 h1.le)).symm
  exact ⟨A, fun v => rfl, (congrArg _ h3).trans
    (congrArg (· (o'.toFun (φ x))) (Orientation.reindex_refl ℝ (TangentSpace (𝓡 3) (φ x))))⟩

end Manifold3

end
