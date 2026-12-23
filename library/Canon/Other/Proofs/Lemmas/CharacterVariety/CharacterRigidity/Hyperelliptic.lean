import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterRigidity.SurfaceGroup

/-!
# The hyperelliptic endomorphism of the genus two group fixes every character

At a representation with curve `C` the matrix `1 - C⁻¹` carries the four generators to their
images. Its determinant `2 - tr C` is not zero in the representation algebra, which is a domain.

## Main results

* `Canon.CharacterVariety.CharacterRigidity.fixesCharacters_hyperelliptic`
-/

open Matrix Canon.SurfaceWord Canon.CharacterVariety.HandlebodyDensity
open scoped MatrixGroups commutatorElement

namespace Canon.CharacterVariety.CharacterRigidity

variable {R : Type*} [CommRing R]

/-- A matrix of `SL₂` plus its inverse is the scalar of its trace. -/
lemma add_inv_eq_sTr_smul (Z : SL(2, R)) :
    (Z : Matrix (Fin 2) (Fin 2) R) + (Z⁻¹ : SL(2, R)) = sTr Z • 1 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, sTr_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [add_comm]

/-- One minus the commutator intertwines the inversion of both matrices, conjugated by their
product. -/
lemma sub_commutator_intertwines (X Y : SL(2, R)) :
    let M : Matrix (Fin 2) (Fin 2) R := 1 - (Y * X * Y⁻¹ * X⁻¹ : SL(2, R))
    (Y * X * X⁻¹ * (Y * X)⁻¹ : SL(2, R)).1 * M = M * X.1 ∧
      (Y * X * Y⁻¹ * (Y * X)⁻¹ : SL(2, R)).1 * M = M * Y.1 := by
  intro M
  simp only [M, mul_sub, sub_mul, mul_one, one_mul, sub_eq_sub_iff_add_eq_add,
    ← Matrix.SpecialLinearGroup.coe_mul]
  constructor
  · have h1 := add_inv_eq_sTr_smul (Y * X * Y⁻¹)
    rw [sTr_conj, ← add_inv_eq_sTr_smul X] at h1
    simpa [mul_assoc, add_comm] using h1
  · have h1 := congrArg (fun N => (Y * X * Y⁻¹ * X⁻¹ : SL(2, R)).1 * N) (add_inv_eq_sTr_smul Y)
    have h2 := congrArg (fun N => (Y * X * Y⁻¹ : SL(2, R)).1 * N * (X⁻¹ : SL(2, R)).1)
      (add_inv_eq_sTr_smul Y)
    simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
      ← Matrix.SpecialLinearGroup.coe_mul] at h1 h2
    simpa [mul_assoc, add_comm] using h1.trans h2.symm

/-- Intertwined matrices have one trace when the intertwiner has a non-zero determinant. -/
lemma sTr_eq_of_intertwines [IsDomain R] {A B : SL(2, R)} {M : Matrix (Fin 2) (Fin 2) R}
    (h : A.1 * M = M * B.1) (hM : M.det ≠ 0) : sTr A = sTr B := by
  refine mul_left_cancel₀ hM ?_
  have h' := congrArg (fun N => Matrix.trace (N * M.adjugate)) h
  rw [mul_assoc, Matrix.mul_adjugate, Matrix.trace_mul_comm (M * B.1), ← mul_assoc,
    Matrix.adjugate_mul,
    Matrix.smul_mul, one_mul, Matrix.mul_smul, mul_one, Matrix.trace_smul, Matrix.trace_smul] at h'
  simpa [sTr] using h'

/-- The hyperelliptic endomorphism of the surface group of genus two. -/
def hyperelliptic : SurfaceGroup 2 →* SurfaceGroup 2 :=
  PresentedGroup.toGroup (f := hyperellipticImage) fun r hr => by
    obtain rfl := Set.mem_singleton_iff.1 hr
    refine (congrArg (FreeGroup.lift _) orientableWord_two).trans ?_
    refine Eq.trans ?_ commutator_mul_commutator
    simp only [commutatorElement_def, map_mul, map_inv, FreeGroup.lift_apply_of, hyperellipticImage,
      Fin.val_zero, Fin.val_one, one_ne_zero, if_true, if_false]
    group

@[simp] lemma hyperelliptic_of (p : Fin 2 × Fin 2) :
    hyperelliptic (.of p) = hyperellipticImage p := by
  simp [hyperelliptic]

/-- The hyperelliptic endomorphism fixes every character in `SL(2, ℂ)`. -/
theorem fixesCharacters_hyperelliptic : FixesCharacters hyperelliptic := by
  intro σ w
  have : IsDomain (representationRing (SurfaceGroup 2)) :=
    Relator.isDomain_representationRing_orientableWord (g := 2) le_rfl
  set ρ := universalRepresentation (SurfaceGroup 2)
  have he : ∀ (τ : SurfaceGroup 2 →* SL(2, ℂ)) (x : SurfaceGroup 2),
      evalRepresentation τ (sTr (ρ x)) = sTr (τ x) := fun τ x => by
    conv_rhs => rw [← map_evalRepresentation τ x, sTr_map]
    rfl
  set X₀ := ρ (.of ((0 : Fin 2), (0 : Fin 2)))
  set Y₀ := ρ (.of ((0 : Fin 2), (1 : Fin 2)))
  set X₁ := ρ (.of ((1 : Fin 2), (1 : Fin 2)))
  set Y₁ := ρ (.of ((1 : Fin 2), (0 : Fin 2)))
  set C := Y₀ * X₀ * Y₀⁻¹ * X₀⁻¹ with hC
  have hC' : C = Y₁ * X₁ * Y₁⁻¹ * X₁⁻¹ := by
    have h := congrArg ρ commutator_mul_commutator
    rw [map_mul, map_commutatorElement, map_commutatorElement, map_one,
      mul_eq_one_iff_inv_eq, commutatorElement_def, commutatorElement_def] at h
    rw [← h, hC]
    simp only [X₀, Y₀, _root_.mul_inv_rev, inv_inv]
    group
  set M : Matrix (Fin 2) (Fin 2) (representationRing (SurfaceGroup 2)) := 1 - C.1 with hMdef
  have hgen : ∀ p, (ρ (hyperelliptic (.of p))).1 * M = M * (ρ (.of p)).1 := by
    intro p
    obtain ⟨h0, h1⟩ := sub_commutator_intertwines X₀ Y₀
    obtain ⟨h2, h3⟩ := sub_commutator_intertwines X₁ Y₁
    rw [← hC] at h0 h1
    rw [← hC'] at h2 h3
    obtain ⟨i, j⟩ := p
    fin_cases i <;> fin_cases j <;>
      simp only [hyperelliptic_of, hyperellipticImage, map_mul, map_inv] <;>
      simp only [Fin.zero_eta, Fin.mk_one, one_ne_zero, if_true, if_false, map_mul]
    exacts [h0, h1, h3, h2]
  have hM : ∀ x, (ρ (hyperelliptic x)).1 * M = M * (ρ x).1 := by
    let H : Subgroup (SurfaceGroup 2) :=
      { carrier := {x | (ρ (hyperelliptic x)).1 * M = M * (ρ x).1}
        one_mem' := by simp
        mul_mem' := fun {x y} hx hy => by
          simp only [Set.mem_ofPred_eq, map_mul, Matrix.SpecialLinearGroup.coe_mul] at *
          rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
        inv_mem' := fun {x} hx => by
          simp only [Set.mem_ofPred_eq, map_inv] at *
          calc ((ρ (hyperelliptic x))⁻¹).1 * M
              = ((ρ (hyperelliptic x))⁻¹).1 * (M * (ρ x).1) * ((ρ x)⁻¹).1 := by
                rw [mul_assoc, mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul (ρ x),
                  mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, mul_one]
            _ = M * ((ρ x)⁻¹).1 := by
                rw [← hx, ← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
                  Matrix.SpecialLinearGroup.coe_one, one_mul] }
    exact PresentedGroup.generated_by _ H hgen
  have hdet : M.det ≠ 0 := by
    intro h0
    have h1 : M.det = 2 - sTr C := by
      rw [Matrix.det_fin_two, sTr_eq, hMdef]
      simp
      linear_combination det_eq C
    obtain ⟨r, hr, -⟩ := exists_retraction (m := 1) le_rfl
    obtain ⟨τ, hτ, -⟩ := exists_rep_handleCommutator
    have h2 := congrArg (evalRepresentation (τ.comp r)) (h1.symm.trans h0)
    rw [hC, show Y₀ * X₀ * Y₀⁻¹ * X₀⁻¹ = ρ (firstHandle 1 handleCommutator)⁻¹ by
        rw [handleCommutator, map_commutatorElement, firstHandle_of, firstHandle_of,
          commutatorElement_def]
        simp only [map_mul, map_inv, _root_.mul_inv_rev, inv_inv, mul_assoc]
        rfl,
      map_sub, map_ofNat, map_zero, he, map_inv, MonoidHom.comp_apply, hr, hτ, ← map_inv,
      sTr_diag] at h2
    simp at h2
    norm_num at h2
  have := congrArg (evalRepresentation σ) (sTr_eq_of_intertwines (hM w) hdet)
  rwa [he, he] at this

end Canon.CharacterVariety.CharacterRigidity
