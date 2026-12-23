/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.MatrixFactorization.Equivariant.CoordinateRing

/-!
# Affine spaces and retracts

## Main results

* `MatrixFactorization.isCoordinateRing_pi`: the polynomials on an affine space.
* `MatrixFactorization.IsCoordinateRing.retract`: a retract of an affine variety under regular maps
  is an affine variety.
-/

open Function

namespace MatrixFactorization

variable {Y Z : Type*} {R : Subalgebra ℂ (Z → ℂ)} {R' : Subalgebra ℂ (Y → ℂ)}

/-- The polynomials on an affine space are its coordinate ring. -/
theorem isCoordinateRing_pi (σ : Type*) [Finite σ] :
    IsCoordinateRing (Algebra.adjoin ℂ (Set.range fun (i : σ) (z : σ → ℂ) => z i)) := by
  refine isCoordinateRing_adjoin (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩)
    (fun z z' h => funext fun i => h _ ⟨i, rfl⟩) fun χ =>
      ⟨fun i => χ ⟨_, Algebra.subset_adjoin ⟨i, rfl⟩⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  rfl

/-- A retract of an affine variety under regular maps is an affine variety. -/
theorem IsCoordinateRing.retract (hR : IsCoordinateRing R) {i : Y → Z} {r : Z → Y}
    (hi : ∀ a ∈ R, (fun y => a (i y)) ∈ R') (hr : ∀ b ∈ R', (fun z => b (r z)) ∈ R)
    (h : LeftInverse r i) : IsCoordinateRing R' := by
  let ψ : (Z → ℂ) →ₐ[ℂ] (Y → ℂ) := AlgHom.pi fun y => Pi.evalAlgHom ℂ (fun _ => ℂ) (i y)
  let φ : R →ₐ[ℂ] R' := (ψ.comp R.val).codRestrict R' fun a => hi a a.2
  have hφ (b : R') : φ ⟨_, hr b b.2⟩ = b := Subtype.ext (funext fun y => congrArg b.1 (h y))
  refine ⟨?_, fun y y' e => ?_, fun χ => ?_⟩
  · have : R.map ψ = R' := le_antisymm (Subalgebra.map_le.2 hi) fun b hb =>
      ⟨_, hr b hb, funext fun y => congrArg b (h y)⟩
    exact this ▸ hR.1.map ψ
  · have : i y = i y' := hR.2.1 (AlgHom.ext fun a => DFunLike.congr_fun e (φ a))
    rw [← h y, this, h]
  · obtain ⟨z, hz⟩ := hR.2.2 (χ.comp φ)
    exact ⟨r z, AlgHom.ext fun b => (DFunLike.congr_fun hz ⟨_, hr b b.2⟩).trans
      (congrArg χ (hφ b))⟩

end MatrixFactorization
