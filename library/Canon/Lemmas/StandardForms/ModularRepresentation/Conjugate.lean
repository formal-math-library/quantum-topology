import Canon.Lemmas.TensorCat.GlobalDimRibbon
import Canon.Lemmas.TensorCat.ModularRepUnitary
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-!
# Unitary classes and the conjugate of the modular representation

For a modular category over `ℂ` every element of `SL(2, ℤ)` acts in the projective modular
representation by the class of a unitary matrix, and the representation is the entrywise
complex conjugate of the one given by the pair `(s_{a, b})`, `diag (θ_a⁻¹)`.

* `StandardForms.ModularRepresentation.map_starRingEnd_sMatrix`,
  `StandardForms.ModularRepresentation.map_starRingEnd_tMatrix`: conjugation carries the pair
  `(s_{a, b})`, `diag (θ_a⁻¹)` to the pair `(s_{a^*, b})`, `diag (θ_a)`.
* `StandardForms.ModularRepresentation.exists_pos_globalDim_eq`,
  `StandardForms.ModularRepresentation.norm_sq_eq_globalDim`: the global dimension is a positive
  real number and the squared absolute value of either of its square roots.
* `StandardForms.ModularRepresentation.exists_unitary_modularRep`: every element acts by the
  class of a unitary matrix.
* `StandardForms.ModularRepresentation.modularRep_eq_mk_map`: the conjugate representation.
-/

universe v u

namespace StandardForms.ModularRepresentation

open CategoryTheory MonoidalCategory Matrix MatrixGroups TensorCat
open scoped ComplexConjugate

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Fintype (SimpleClass C)]
  {θ : 𝟭 C ≅ 𝟭 C}

/-- The global dimension of a modular category over `ℂ` is a positive real number. -/
theorem exists_pos_globalDim_eq (h : IsModular ℂ θ) :
    ∃ r : ℝ, 0 < r ∧ globalDim ℂ C = (r : ℂ) := by
  have := h.1.1
  have hr := h.1.2
  rw [hr.globalDim_eq_sum ℂ]
  exact ModularData.exists_pos_eq_sum_dim_sq
    (N := fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
    (S := sMatrix ℂ θ) (d := fun x => ribbonScalarDim ℂ θ x.out)
    (one := SimpleClass.unit ℂ C) (dual := SimpleClass.dual ℂ) (SimpleClass.dual_involutive ℂ)
    (SimpleClass.fusionCoeff_dual_frobenius ℂ) (fun x y z => fusionCoeff_comm ℂ x.out y.out z.out)
    (sMatrix_mul_sMatrix ℂ θ hr.1) (sMatrix_symm ℂ θ) (sMatrix_unit_right ℂ θ)
    (hr.ribbonScalarDim_dual_out ℂ) (ribbonScalarDim_unit_out ℂ θ hr.1)

/-- The squared absolute value of a square root of the global dimension of a modular category
over `ℂ` is the global dimension. -/
theorem norm_sq_eq_globalDim (h : IsModular ℂ θ) {D : ℂ} (hD : D ^ 2 = globalDim ℂ C) :
    ((‖D‖ ^ 2 : ℝ) : ℂ) = globalDim ℂ C := by
  obtain ⟨r, hr, hdim⟩ := exists_pos_globalDim_eq h
  rw [← norm_pow, hD, hdim, Complex.norm_of_nonneg hr.le]

/-- The complex conjugate of `s_{a, b}` is `s_{a^*, b}`. -/
theorem map_starRingEnd_sMatrix (h : IsModular ℂ θ) :
    (sMatrix ℂ θ).map (starRingEnd ℂ) = dualSMatrix ℂ θ := by
  have := h.1.1
  have hr := h.1.2
  ext a b
  rw [Matrix.map_apply, hr.dualSMatrix_apply_eq_sMatrix_dual_right ℂ a b]
  exact ModularData.conj_S_apply
    (N := fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
    (d := fun x => ribbonScalarDim ℂ θ x.out) (one := SimpleClass.unit ℂ C)
    (SimpleClass.dual_involutive ℂ)
    (SimpleClass.fusionCoeff_dual_frobenius ℂ) (fun x y z => fusionCoeff_comm ℂ x.out y.out z.out)
    (sMatrix_mul_sMatrix ℂ θ hr.1) (sMatrix_symm ℂ θ) (sMatrix_unit_right ℂ θ)
    (fun x => ribbonScalarDim_ne_zero ℂ θ x.out)
    (hr.ribbonScalarDim_dual_out ℂ) (ribbonScalarDim_unit_out ℂ θ hr.1) a b

variable [DecidableEq (SimpleClass C)]

/-- The complex conjugate of the diagonal matrix of the inverse twists is the diagonal matrix of
the twists, the twists being roots of unity. -/
theorem map_starRingEnd_tMatrix (h : IsModular ℂ θ) :
    (tMatrix ℂ θ).map (starRingEnd ℂ) = twistMatrix ℂ θ := by
  rw [tMatrix, twistMatrix, Matrix.diagonal_map (map_zero _)]
  refine congrArg Matrix.diagonal (funext fun a => ?_)
  obtain ⟨n, hn, ha⟩ := h.exists_twistScalar_pow_eq_one ℂ a
  rw [Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one ha hn.ne'), Complex.conj_conj]

/-- In the projective modular representation of a modular category over `ℂ` every element of
`SL(2, ℤ)` acts by the class of a unitary matrix. -/
theorem exists_unitary_modularRep (h : IsModular ℂ θ) (g : SL(2, ℤ)) :
    ∃ U : GL (SimpleClass C) ℂ,
      (U : Matrix (SimpleClass C) (SimpleClass C) ℂ) ∈ Matrix.unitaryGroup (SimpleClass C) ℂ ∧
      modularRep ℂ θ g = ProjGenLinGroup.mk U := by
  obtain ⟨D, hD⟩ := IsAlgClosed.exists_pow_nat_eq
    (∑ x : SimpleClass C, ribbonScalarDim ℂ θ x.out ^ 2) (n := 2) (by norm_num)
  have hU := h.inv_smul_dualSMatrix_mem_unitaryGroup hD
  have := h.1.1
  have hD0 : D ≠ 0 := by
    rintro rfl
    have : Nonempty (SimpleClass C) := ⟨SimpleClass.unit ℂ C⟩
    simp [Matrix.mem_unitaryGroup_iff] at hU
  obtain ⟨A, B, hA, hB, hS, hT⟩ := h.exists_modularRep_smul ℂ (inv_ne_zero hD0)
  let H : Subgroup (GL (SimpleClass C) ℂ) :=
    { carrier := {X | (X : Matrix (SimpleClass C) (SimpleClass C) ℂ) ∈
        Matrix.unitaryGroup (SimpleClass C) ℂ}
      mul_mem' := fun hX hY => by simpa using mul_mem hX hY
      one_mem' := by simp [one_mem]
      inv_mem' := fun {X} hX => by
        have hinv : ((X⁻¹ : GL (SimpleClass C) ℂ) : Matrix (SimpleClass C) (SimpleClass C) ℂ) =
            star (X : Matrix (SimpleClass C) (SimpleClass C) ℂ) :=
          Units.inv_eq_of_mul_eq_one_right (Matrix.mem_unitaryGroup_iff.mp hX)
        show _ ∈ Matrix.unitaryGroup (SimpleClass C) ℂ
        rw [hinv]
        exact Unitary.star_mem hX }
  have hAH : A ∈ H := show _ ∈ Matrix.unitaryGroup _ ℂ by rw [hA]; exact hU
  have hBH : B ∈ H := show _ ∈ Matrix.unitaryGroup _ ℂ by
    rw [hB]; exact h.twistMatrix_mem_unitaryGroup
  have hg : g ∈ (H.map ProjGenLinGroup.mk).comap (modularRep ℂ θ) := by
    suffices hle : Subgroup.closure {ModularGroup.S, ModularGroup.T} ≤
        (H.map ProjGenLinGroup.mk).comap (modularRep ℂ θ) from
      hle (by rw [SpecialLinearGroup.SL2Z_generators]; exact Subgroup.mem_top g)
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact ⟨A, hAH, hS.symm⟩
    · exact ⟨B, hBH, hT.symm⟩
  obtain ⟨U, hUmem, hV⟩ := hg
  exact ⟨U, hUmem, hV.symm⟩

omit [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] in
/-- Entrywise complex conjugation gives a homomorphism of the projective general linear group
over `ℂ`. -/
theorem exists_conjClass (n : Type*) [Fintype n] [DecidableEq n] :
    ∃ c : ProjGenLinGroup n ℂ →* ProjGenLinGroup n ℂ, ∀ M : GL n ℂ,
      c (ProjGenLinGroup.mk M) =
        ProjGenLinGroup.mk (GeneralLinearGroup.map (starRingEnd ℂ) M) := by
  refine ⟨QuotientGroup.lift (Subgroup.center (GL n ℂ))
    (ProjGenLinGroup.mk.comp (GeneralLinearGroup.map (starRingEnd ℂ))) fun z hz => ?_,
    fun M => rfl⟩
  rw [GeneralLinearGroup.center_eq_range_scalar] at hz
  obtain ⟨u, rfl⟩ := hz
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, GeneralLinearGroup.map_scalar,
    ProjGenLinGroup.mk_scalar]

/-- The projective modular representation of a modular category over `ℂ` is the entrywise
complex conjugate of a homomorphism that sends `S` and `T` to the classes of `(s_{a, b})` and of
`diag (θ_a⁻¹)`: at every element it is the class of the conjugate of every representing
matrix. -/
theorem modularRep_eq_mk_map (h : IsModular ℂ θ)
    {ρ : SL(2, ℤ) →* ProjGenLinGroup (SimpleClass C) ℂ} {A B : GL (SimpleClass C) ℂ}
    (hA : (A : Matrix (SimpleClass C) (SimpleClass C) ℂ) = sMatrix ℂ θ)
    (hB : (B : Matrix (SimpleClass C) (SimpleClass C) ℂ) = tMatrix ℂ θ)
    (hS : ρ ModularGroup.S = ProjGenLinGroup.mk A) (hT : ρ ModularGroup.T = ProjGenLinGroup.mk B)
    {g : SL(2, ℤ)} {M : GL (SimpleClass C) ℂ} (hM : ρ g = ProjGenLinGroup.mk M) :
    modularRep ℂ θ g = ProjGenLinGroup.mk (GeneralLinearGroup.map (starRingEnd ℂ) M) := by
  obtain ⟨c, hc⟩ := exists_conjClass (SimpleClass C)
  obtain ⟨A', B', hA', hB', hS', hT'⟩ := h.exists_modularRep ℂ
  have hAA : GeneralLinearGroup.map (starRingEnd ℂ) A = A' := Units.ext <| by
    rw [hA', ← map_starRingEnd_sMatrix h, ← hA]
    rfl
  have hBB : GeneralLinearGroup.map (starRingEnd ℂ) B = B' := Units.ext <| by
    rw [hB', ← map_starRingEnd_tMatrix h, ← hB]
    rfl
  have hρ : c.comp ρ = modularRep ℂ θ := by
    apply ModularGroup.monoidHom_ext
    · rw [MonoidHom.comp_apply, hS, hc, hAA, hS']
    · rw [MonoidHom.comp_apply, hT, hc, hBB, hT']
  rw [← hρ, MonoidHom.comp_apply, hM, hc]

end StandardForms.ModularRepresentation
