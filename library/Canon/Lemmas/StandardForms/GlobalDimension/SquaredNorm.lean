import Canon.FieldTheory.MaxCyclotomicReal
import Canon.Lemmas.StandardForms.GlobalDimension.Cyclotomic
import Canon.Lemmas.TensorCat.GlobalDimPositive

/-!
# The squared norm of a simple object is a totally positive algebraic integer

Over an algebraically closed field `k` of characteristic zero, for a simple object `X` of a
fusion category:

* `StandardForms.GlobalDimension.isIntegral_squaredNorm`: `|X|²` is an algebraic integer;
* `StandardForms.GlobalDimension.isTotallyPositiveB_squaredNorm`: it is totally positive;
* `StandardForms.GlobalDimension.squaredNorm_mem_maxCyclotomicReal`: it lies in `k_cyc^R`;
* `StandardForms.GlobalDimension.squaredNorm_ne_zero`: it is not zero.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w v u

namespace StandardForms.GlobalDimension

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [IsFusion k C]

/-- The squared norm of a simple object of a fusion category is a root of a monic integer
polynomial whose complex roots are non-negative real numbers. -/
theorem exists_monic_aeval_squaredNorm (X : C) [Simple X] :
    ∃ P : Polynomial ℤ, P.Monic ∧ Polynomial.aeval (squaredNorm k X) P = 0 ∧
      ∀ z : ℂ, Polynomial.aeval z P = 0 → ∃ r : ℝ, 0 ≤ r ∧ z = r := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let ψ : ∀ a : SimpleClass C, a.out ≅ ((a.outᘁ : C)ᘁ : C) := fun a =>
    (nonempty_iso_rightDual_rightDual k a.out).some
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  rw [← squaredNorm_eq_of_iso k e, squaredNorm_eq_squaredNormOf k _ (ψ (SimpleClass.mk X))]
  exact exists_monic_aeval_squaredNormOf_out k C ψ (SimpleClass.mk X)

omit [CharZero k] in
/-- The squared norm of a simple object of a fusion category over an algebraically closed field
is not zero. -/
theorem squaredNorm_ne_zero (X : C) [Simple X] : squaredNorm k X ≠ 0 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨ψ⟩ := nonempty_iso_rightDual_rightDual k X
  rw [squaredNorm_eq_squaredNormOf k X ψ, squaredNormOf_eq]
  exact endScalar_quantumTrace_mul_ne_zero k ψ

/-- The squared norm of a simple object of a fusion category over an algebraically closed field
of characteristic zero is an algebraic integer. -/
theorem isIntegral_squaredNorm (X : C) [Simple X] : IsIntegral ℤ (squaredNorm k X) := by
  obtain ⟨P, hP, hroot, -⟩ := exists_monic_aeval_squaredNorm k X
  exact ⟨P, hP, hroot⟩

/-- **The squared norms are totally positive**: every complex root of the minimal polynomial of
the squared norm of a simple object is a positive real number. -/
theorem isTotallyPositiveB_squaredNorm (X : C) [Simple X] :
    IsTotallyPositiveB (squaredNorm k X) := by
  intro z hz
  obtain ⟨P, hP, hroot, hnonneg⟩ := exists_monic_aeval_squaredNorm k X
  have hxi : IsIntegral ℚ (squaredNorm k X) :=
    (isIntegral_squaredNorm k X).tower_top
  have h1 : Polynomial.aeval (squaredNorm k X) (P.map (algebraMap ℤ ℚ)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]
    exact hroot
  have h2 : Polynomial.aeval z P = 0 := by
    rw [← Polynomial.aeval_map_algebraMap ℚ]
    exact MinpolyRoots.aeval_eq_zero_of_aeval_minpoly h1 hz
  obtain ⟨r, hr, rfl⟩ := hnonneg z h2
  refine ⟨r, lt_of_le_of_ne hr fun h0 => squaredNorm_ne_zero k X ?_, rfl⟩
  obtain ⟨φ, hφ⟩ := MinpolyRoots.exists_ringHom_algebraicClosure hxi hz
  rw [← h0, Complex.ofReal_zero] at hφ
  exact congrArg Subtype.val (φ.injective (hφ.trans (map_zero φ).symm))

omit [IsAlgClosed k] [RightRigidCategory C] [IsFusion k C] in
/-- A totally positive element of the maximal cyclotomic subfield lies in its real part. -/
theorem mem_maxCyclotomicReal_of_isTotallyPositiveB {x : k} (hmem : x ∈ maxCyclotomic k)
    (hpos : IsTotallyPositiveB x) : x ∈ maxCyclotomicReal k := by
  obtain ⟨ι⟩ := maxCyclotomic.nonempty_ringHom_complex (k := k)
  unfold maxCyclotomicReal
  rw [Subfield.mem_map]
  refine ⟨⟨x, hmem⟩, ?_, rfl⟩
  refine cyclotomicConj.apply_eq_self_of_conj_eq ι ?_
  obtain ⟨r, -, hr⟩ := hpos _ (MinpolyRoots.aeval_apply_minpoly_coe ι ⟨x, hmem⟩)
  rw [hr, Complex.conj_ofReal]

/-- **The squared norms are real cyclotomic numbers**: the squared norm of a simple object of a
fusion category over an algebraically closed field of characteristic zero lies in the subfield
`k_cyc^R`. -/
theorem squaredNorm_mem_maxCyclotomicReal (X : C) [Simple X] :
    squaredNorm k X ∈ maxCyclotomicReal k := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  exact mem_maxCyclotomicReal_of_isTotallyPositiveB k (squaredNorm_mem_maxCyclotomic k X)
    (isTotallyPositiveB_squaredNorm k X)

end StandardForms.GlobalDimension
