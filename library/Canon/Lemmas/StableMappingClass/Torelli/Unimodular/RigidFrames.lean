/-
A rigid form carries one symplectic frame to any other by an isometry of the standard form.
-/
import Canon.Lemmas.Algebra.BilinearFrame
import Canon.Lemmas.Algebra.SymplecticGenerators
import Canon.Lemmas.StableMappingClass.Torelli.Unimodular.RigidForm

/-!
# Symplectic frames of a rigid form

An alternating form which on the images of one symplectic frame under the isometries of the
standard form is symplectic up to signs is plus or minus the standard form.  So an isometry of
the standard form carries this frame to any other symplectic frame of the form.

## Main results

* `StableMappingClass.Unimodular.exists_isometry_map_eq`: the isometry.
-/

open Matrix

noncomputable section

namespace StableMappingClass.Unimodular

open Surface.Johnson

variable {g : ℕ}

/-- An alternating form that has a symplectic shape, up to signs, on all images of the frame `v`
under isometries of the standard form is a nonzero multiple of the standard form. -/
theorem exists_ne_zero_eq_smul_form (hg : 1 ≤ g) {B : Homology g →ₗ[ℤ] Homology g →ₗ[ℤ] ℤ}
    (hB : ∀ x, B x x = 0) (v : Module.Basis (Fin g ⊕ Fin g) ℤ (Homology g))
    (h : ∀ A ∈ isometries (form (g := g)), ∃ σ : Fin g → ℤ, (∀ k, σ k = 1 ∨ σ k = -1) ∧
      ∀ x y, B (A (v x)) (A (v y)) = fromBlocks 0 (diagonal σ) (-diagonal σ) 0 x y) :
    ∃ c : ℤ, c ≠ 0 ∧ B = c • form := by
  classical
  let shape : (Fin g → Bool) → (Homology g →ₗ[ℤ] Homology g →ₗ[ℤ] ℤ) := fun s =>
    (LinearMap.toMatrix₂ v v).symm
      (fromBlocks 0 (diagonal fun k => if s k then 1 else -1)
        (-diagonal fun k => if s k then 1 else -1) 0)
  obtain ⟨c, hc⟩ := exists_eq_smul_form_of_finite B hB (Set.finite_range shape) fun A hA => by
    obtain ⟨σ, hσ, hval⟩ := h A hA
    refine ⟨fun k => decide (σ k = 1), ?_⟩
    have hσ' : (fun k => if decide (σ k = 1) then (1 : ℤ) else -1) = σ := funext fun k => by
      rcases hσ k with h1 | h1 <;> simp [h1]
    simp only [shape, hσ']
    rw [LinearEquiv.symm_apply_eq]
    ext x y
    rw [LinearMap.toMatrix₂_apply]
    exact (hval x y).symm
  refine ⟨c, fun h0 => ?_, hc⟩
  obtain ⟨σ, hσ, hval⟩ := h 1 (one_mem _)
  have h1 := hval (.inl ⟨0, hg⟩) (.inr ⟨0, hg⟩)
  rw [hc, h0] at h1
  rcases hσ ⟨0, hg⟩ with e | e <;> simp [e] at h1

/-- **Symplectic frames of a rigid form.**  In the situation of `exists_ne_zero_eq_smul_form` an
isometry of the standard form carries a symplectic frame `v` of `B` to any other, `w`. -/
theorem exists_isometry_map_eq (hg : 1 ≤ g) {B : Homology g →ₗ[ℤ] Homology g →ₗ[ℤ] ℤ}
    (hB : ∀ x, B x x = 0) (v w : Fin g ⊕ Fin g → Homology g)
    (hv : ∀ x y, B (v x) (v y) =
      (fromBlocks 0 1 (-1) 0 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) x y)
    (hw : ∀ x y, B (w x) (w y) =
      (fromBlocks 0 1 (-1) 0 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) x y)
    (h : ∀ A ∈ isometries (form (g := g)), ∃ σ : Fin g → ℤ, (∀ k, σ k = 1 ∨ σ k = -1) ∧
      ∀ x y, B (A (v x)) (A (v y)) = fromBlocks 0 (diagonal σ) (-diagonal σ) 0 x y) :
    ∃ A ∈ isometries (form (g := g)), ∀ x, A (v x) = w x := by
  classical
  have basis_of : ∀ u : Fin g ⊕ Fin g → Homology g,
      (∀ x y, B (u x) (u y) =
        (fromBlocks 0 1 (-1) 0 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) x y) →
      ∃ U : Module.Basis (Fin g ⊕ Fin g) ℤ (Homology g), ⇑U = u := fun u hu => by
    refine Finsupp.basisSingleOne.exists_eq_of_isUnit_det B u ?_
    rw [show (of fun x y => B (u x) (u y)) = fromBlocks 0 (diagonal fun _ => 1)
        (-diagonal fun _ => 1) 0 from Matrix.ext fun x y => by rw [of_apply, hu, diagonal_one],
      det_fromBlocks_zero_diagonal_neg_diagonal_zero _ fun _ => one_mul 1]
    exact isUnit_one
  obtain ⟨V, rfl⟩ := basis_of v hv
  obtain ⟨W, rfl⟩ := basis_of w hw
  obtain ⟨c, hc0, hc⟩ := exists_ne_zero_eq_smul_form hg hB V h
  refine ⟨V.equiv W (Equiv.refl _), fun x y => ?_, fun x => by simp⟩
  have heq : B.compl₁₂ (V.equiv W (Equiv.refl _) : Homology g →ₗ[ℤ] Homology g)
      (V.equiv W (Equiv.refl _)) = B := LinearMap.ext_basis V V fun i j => by
    simp [hv, hw]
  have := LinearMap.congr_fun₂ heq x y
  rw [hc] at this
  simpa [hc0] using this

end StableMappingClass.Unimodular
