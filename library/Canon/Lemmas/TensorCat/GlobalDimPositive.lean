/-
The global dimension of a fusion category over an algebraically closed field of characteristic
zero is totally positive.
-/
import Canon.Lemmas.NumberTheory.MinpolyRoots
import Canon.Lemmas.SquaredNorm.Fusion
import Canon.Lemmas.TensorCat.GlobalDimSpherical
import Canon.NumberTheory.TotallyPositive

/-!
# The global dimension is totally positive

* `TensorCat.globalDim_eq_sum_squaredNormOf`: the global dimension of a fusion category over an
  algebraically closed field is the sum of the scalars `d₊ d₋` of the simple objects, for any
  isomorphisms with the double duals.
* `TensorCat.isTotallyPositive_globalDim`: in characteristic zero the global dimension is
  totally positive.  No pivotal structure is used: each scalar `d₊ d₋` is a nonzero root of a
  monic integer polynomial whose complex roots are nonnegative real numbers
  (`TensorCat.exists_monic_aeval_squaredNormOf_out`).
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- The global dimension of a fusion category over an algebraically closed field is the sum of
the scalars `d₊ d₋` of the representatives of the classes of simple objects, for any
isomorphisms with the double duals. -/
theorem globalDim_eq_sum_squaredNormOf (k : Type w) [Field k] [IsAlgClosed k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [RightRigidCategory C] [IsFusion k C] [Fintype (SimpleClass C)]
    (ψ : ∀ a : SimpleClass C, a.out ≅ ((a.outᘁ : C)ᘁ : C)) :
    globalDim k C = ∑ a : SimpleClass C, squaredNormOf k (ψ a) := by
  rw [globalDim_eq_finsum, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun a _ => squaredNorm_eq_squaredNormOf k a.out (ψ a)

/-- The scalar `d₊ d₋` of a representative of a class of simple objects of a fusion category
over an algebraically closed field of characteristic zero is a root of a monic integer
polynomial whose complex roots are nonnegative real numbers. -/
theorem exists_monic_aeval_squaredNormOf_out (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [RightRigidCategory C] [IsFusion k C] [Fintype (SimpleClass C)]
    (ψ : ∀ a : SimpleClass C, a.out ≅ ((a.outᘁ : C)ᘁ : C)) (a : SimpleClass C) :
    ∃ P : Polynomial ℤ, P.Monic ∧ Polynomial.aeval (squaredNormOf k (ψ a)) P = 0 ∧
      ∀ z : ℂ, Polynomial.aeval z P = 0 → ∃ r : ℝ, 0 ≤ r ∧ z = r := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  rw [squaredNormOf_eq]
  exact exists_monic_aeval_endScalar_quantumTrace_mul_out k ψ a

/-- **The global dimension is totally positive.**  The global dimension of a fusion category
over an algebraically closed field of characteristic zero is totally positive: every complex
root of its minimal polynomial over `ℚ` is a positive real number (Drinfeld, Gelaki, Nikshych,
Ostrik, §2.4.2). -/
theorem isTotallyPositive_globalDim (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [RightRigidCategory C] [IsFusion k C] : IsTotallyPositiveB (globalDim k C) := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hsimple : Simple (𝟙_ C) := IsFusion.simple_unit k C
  let ψ₀ : ∀ a : SimpleClass C, a.out ≅ ((a.outᘁ : C)ᘁ : C) := fun a =>
    (nonempty_iso_rightDual_rightDual k a.out).some
  unfold IsTotallyPositiveB
  rw [globalDim_eq_sum_squaredNormOf k C ψ₀]
  refine Finset.sum_induction_nonempty (fun a => squaredNormOf k (ψ₀ a))
    (fun x : k => ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ x) = 0 → ∃ r : ℝ, 0 < r ∧ z = r)
    (fun x y hx hy => MinpolyRoots.forall_root_add (S := {z : ℂ | ∃ r : ℝ, 0 < r ∧ z = r})
      (fun a ⟨r, hr, ha⟩ b ⟨s, hs, hb⟩ => ⟨r + s, add_pos hr hs, by
        rw [ha, hb, Complex.ofReal_add]⟩) hx hy)
    ⟨SimpleClass.mk (𝟙_ C), Finset.mem_univ _⟩ fun a _ z hz => ?_
  obtain ⟨P, hP, hroot, hnonneg⟩ := exists_monic_aeval_squaredNormOf_out k C ψ₀ a
  have hxi : IsIntegral ℚ (squaredNormOf k (ψ₀ a)) :=
    (show IsIntegral ℤ (squaredNormOf k (ψ₀ a)) from ⟨P, hP, hroot⟩).tower_top
  have h1 : Polynomial.aeval (squaredNormOf k (ψ₀ a)) (P.map (algebraMap ℤ ℚ)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]
    exact hroot
  have h2 : Polynomial.aeval z P = 0 := by
    rw [← Polynomial.aeval_map_algebraMap ℚ]
    exact MinpolyRoots.aeval_eq_zero_of_aeval_minpoly h1 hz
  obtain ⟨r, hr, rfl⟩ := hnonneg z h2
  refine ⟨r, lt_of_le_of_ne hr fun h0 => ?_, rfl⟩
  obtain ⟨φ, hφ⟩ := MinpolyRoots.exists_ringHom_algebraicClosure hxi hz
  rw [← h0, Complex.ofReal_zero] at hφ
  have h3 : (⟨squaredNormOf k (ψ₀ a), hxi⟩ : (algebraicClosure ℚ k).toSubfield) = 0 :=
    φ.injective (hφ.trans (map_zero φ).symm)
  exact endScalar_quantumTrace_mul_ne_zero k (ψ₀ a)
    ((squaredNormOf_eq k (ψ₀ a)).symm.trans (congrArg Subtype.val h3))

end TensorCat
