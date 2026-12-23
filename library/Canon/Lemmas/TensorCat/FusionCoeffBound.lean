/-
The fusion multiplicities of a fusion category are bounded by its Frobenius–Perron dimension.
-/
import Canon.Lemmas.Grothendieck.SimpleClassBasis
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.SimpleClass

/-!
# Fusion multiplicities and the Frobenius–Perron dimension

In a fusion category over an algebraically closed field the Frobenius–Perron dimension is a
character of the Grothendieck ring that is at least `1` on the simple objects.  So the fusion
multiplicity `N_{ab}^c` is at most `FPdim a * FPdim b`, and hence at most the Frobenius–Perron
dimension of the category.
-/

namespace TensorCat

namespace FrobeniusPerron

open CategoryTheory MonoidalCategory

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- The fusion multiplicity `N_{ab}^c` is at most `FPdim a * FPdim b`. -/
theorem fusionCoeff_le_FPdim_mul (a b c : SimpleClass C) :
    (fusionCoeff k a.out b.out c.out : ℝ) ≤ FPdim a.out * FPdim b.out := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  obtain ⟨χ, hχ⟩ := exists_ringHom_eq_FPdim k (C := C)
  have h := congrArg χ (GrothendieckRing.mk_out_mul_mk_out k a b)
  rw [map_mul, hχ, hχ, map_sum] at h
  rw [h]
  have hterm : ∀ x : SimpleClass C,
      χ ((fusionCoeff k a.out b.out x.out : ℤ) • GrothendieckRing.mk x.out) =
        (fusionCoeff k a.out b.out x.out : ℝ) * FPdim x.out := fun x => by
    rw [map_zsmul, hχ, zsmul_eq_mul]
    norm_cast
  calc (fusionCoeff k a.out b.out c.out : ℝ)
      ≤ (fusionCoeff k a.out b.out c.out : ℝ) * FPdim c.out :=
        le_mul_of_one_le_right (Nat.cast_nonneg _)
          (one_le_FPdim k c.out (Simple.not_isZero c.out))
    _ = χ ((fusionCoeff k a.out b.out c.out : ℤ) • GrothendieckRing.mk c.out) := (hterm c).symm
    _ ≤ ∑ x : SimpleClass C,
          χ ((fusionCoeff k a.out b.out x.out : ℤ) • GrothendieckRing.mk x.out) :=
        Finset.single_le_sum (f := fun x : SimpleClass C =>
            χ ((fusionCoeff k a.out b.out x.out : ℤ) • GrothendieckRing.mk x.out))
          (fun x _ => by
            rw [hterm x]
            exact mul_nonneg (Nat.cast_nonneg _) (FPdim_nonneg _))
          (Finset.mem_univ c)

/-- The square of the Frobenius–Perron dimension of a simple object is at most the
Frobenius–Perron dimension of the category. -/
theorem sq_FPdim_le_FPdimCat (a : SimpleClass C) : FPdim a.out ^ 2 ≤ FPdimCat k C := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  rw [FPdimCat, finsum_eq_sum_of_fintype]
  exact Finset.single_le_sum (f := fun x : SimpleClass C => FPdim x.out ^ 2)
    (fun x _ => sq_nonneg _) (Finset.mem_univ a)

/-- The fusion multiplicities of a fusion category are at most its Frobenius–Perron
dimension. -/
theorem fusionCoeff_le_FPdimCat (a b c : SimpleClass C) :
    (fusionCoeff k a.out b.out c.out : ℝ) ≤ FPdimCat k C := by
  have h1 := fusionCoeff_le_FPdim_mul k a b c
  have h2 := sq_FPdim_le_FPdimCat k a
  have h3 := sq_FPdim_le_FPdimCat k b
  nlinarith [sq_nonneg (FPdim a.out - FPdim b.out)]

end FrobeniusPerron

end TensorCat
