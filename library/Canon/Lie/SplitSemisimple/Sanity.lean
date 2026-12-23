import Canon.Lie.SplitSemisimple
import Canon.Lemmas.Lie.Split.Weight
import Canon.Lemmas.Lie.Sl3Chevalley
import Canon.Lemmas.Lie.Sp4Chevalley
import Canon.Lemmas.Lie.Sp4Roots
import Canon.Lemmas.Lie.Split.SplitSemisimple
import Canon.Lemmas.RootSystem.FiniteTypeExamples
import Mathlib.Algebra.Lie.Basis.Base
import Mathlib.Algebra.Lie.CartanCriterion

/-!
# Tests for split semisimple Lie algebras with Chevalley generators

The notion holds for `sl₃` with the Cartan matrix of type `A₂` and for `sp₄` with the
non-symmetric matrix of type `C₂`; it fails for these generators with the Cartan matrix of
`A₁ × A₁` or with the transposed matrix.  The Cartan numbers are determined by the generators,
with `2` on the diagonal, and are the values `α_j (h_i)`.  A split semisimple algebra is
semisimple, its Cartan subalgebra is abelian, its datum is of finite type, and conversely over
a field of characteristic zero generators with the Cartan matrix of a datum make an algebra of
finite dimension split semisimple.
-/

namespace LieAlgebra.IsSplitSemisimpleWith

open LieModule QuantumGroup

attribute [local instance 100] LieRing.ofAssociativeRing

section General

variable {ι K g : Type*} [Fintype ι] [Field K] [CharZero K] [LieRing g] [LieAlgebra K g]
  [FiniteDimensional K g] {H : LieSubalgebra K g} {b : Basis ι H} {C : CartanDatum ι}

/-- The Cartan numbers are those of the generators, transposed to `a i j = α_j (h_i)`. -/
theorem cartan_eq (hs : IsSplitSemisimpleWith b C) (i j : ι) : C.cartan i j = b.A j i := by
  by_contra hne
  have h : ((C.cartan i j - b.A j i : ℤ) : K) • b.e j = 0 := by
    rw [Int.cast_smul_eq_zsmul, sub_smul, ← b.lie_h_e j i, hs.lie_h_e, sub_self]
  exact (b.sl2 j).e_ne_zero
    ((smul_eq_zero.1 h).resolve_left (Int.cast_ne_zero.2 (sub_ne_zero.2 hne)))

/-- The generators determine the Cartan matrix. -/
theorem cartan_unique {C' : CartanDatum ι} (hs : IsSplitSemisimpleWith b C)
    (hs' : IsSplitSemisimpleWith b C') : C.cartan = C'.cartan :=
  Matrix.ext fun i j => (hs.cartan_eq i j).trans (hs'.cartan_eq i j).symm

/-- The datum consists of Chevalley generators in the sense of the literature: nonzero `e i`
with `⁅e i, f i⁆ = h i`, the `h i` independent and spanning `H`, `e` and `f` generating `g`, and
all Chevalley relations for the Cartan numbers of `C`. -/
theorem generators (hs : IsSplitSemisimpleWith b C) (i j : ι) :
    b.e i ≠ 0 ∧ ⁅b.e i, b.f i⁆ = b.h i ∧ (i ≠ j → ⁅b.e i, b.f j⁆ = 0) ∧
      ⁅b.h i, b.h j⁆ = 0 ∧ ⁅b.h i, b.e j⁆ = C.cartan i j • b.e j ∧
      ⁅b.h i, b.f j⁆ = -C.cartan i j • b.f j ∧ C.cartan i i = 2 ∧
      LinearIndependent K b.h ∧ (H : Submodule K g) = Submodule.span K (Set.range b.h) ∧
      LieSubalgebra.lieSpan K g (Set.range b.e ∪ Set.range b.f) = ⊤ :=
  ⟨(b.sl2 i).e_ne_zero, (b.sl2 i).lie_e_f, b.lie_e_f_ne i j, b.lie_h_h i j, hs.lie_h_e i j,
    by rw [b.lie_h_f, hs.cartan_eq], C.cartan_diag i, b.linInd, b.coe_cartan_eq_span, b.span_ef⟩

/-- A split semisimple Lie algebra of finite dimension is semisimple, its Cartan subalgebra is
abelian, and its Cartan matrix is of finite type. -/
theorem isSemisimple [DecidableEq ι] (hs : IsSplitSemisimpleWith b C) :
    IsSemisimple K g ∧ IsLieAbelian H ∧ C.IsFiniteType :=
  have := hs.isKilling
  ⟨inferInstance, b.isLieAbelian_cartan,
    b.isFiniteType_of_field C fun i j => (hs.cartan_eq j i).symm⟩

/-- Chevalley generators with the Cartan matrix of a datum over a field of characteristic zero
give a split semisimple Lie algebra: no algebra of the literature is left out. -/
theorem of_cartan [DecidableEq ι] (C : CartanDatum ι)
    (hb : ∀ i j, b.A i j = C.cartan j i) : IsSplitSemisimpleWith b C := by
  refine ⟨b.isKilling C hb (b.isFiniteType_of_field C hb), b.isCartanSubalgebra, ⟨fun y => ?_⟩,
    fun i j => by rw [b.lie_h_e, hb]⟩
  have hy : (y : g) ∈ Submodule.span K (Set.range b.h) := by
    rw [← b.coe_cartan_eq_span]
    exact y.2
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hy
  rw [eq_top_iff, ← b.iSup_weightSpace]
  refine iSup_le fun β =>
    le_iSup_of_le (∑ j, c j * ((∑ i, β i * b.A i j : ℤ) : K)) fun x hx => ?_
  rw [Module.End.mem_maxGenEigenspace]
  refine ⟨1, ?_⟩
  rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
    toEnd_apply_apply]
  have hyx : ⁅y, x⁆ = ⁅(y : g), x⁆ := rfl
  rw [hyx, ← hc, sum_lie, Finset.sum_smul, sub_eq_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_lie, b.mem_weightSpace_iff.mp hx j, mul_smul, Int.cast_smul_eq_zsmul]

end General

/-- The example `sl₃`, of type `A₂`. -/
theorem sl3 : IsSplitSemisimpleWith Sl3Chevalley.basis (CartanDatum.typeA 2) :=
  of_cartan (CartanDatum.typeA 2) (fun i j => by fin_cases i <;> fin_cases j <;> decide)

/-- The example `sp₄`, whose Cartan matrix `a i j = α_j (h_i)` is not symmetric: the first root
is short. -/
theorem sp4 : IsSplitSemisimpleWith Sp4Chevalley.basis (CartanDatum.FiniteTypes.typeC 2) where
  isKilling := inferInstance
  isCartanSubalgebra := Sp4Chevalley.isCartanSubalgebra
  isTriangularizable := Sp4Chevalley.isTriangularizable
  lie_h_e i j := by
    rw [Sp4Chevalley.basis.lie_h_e j i]
    fin_cases i <;> fin_cases j <;> rfl

/-- The transposed matrix is not the Cartan matrix of `sp₄`. -/
theorem not_sp4_transpose : ¬ IsSplitSemisimpleWith Sp4Chevalley.basis (CartanDatum.FiniteTypes.typeB 2) :=
  fun h => absurd (congrFun (congrFun (sp4.cartan_unique h) 0) 1) (by decide)

/-- `sl₃` is not split semisimple of type `A₁ × A₁`. -/
theorem not_sl3_diagonal : ¬ IsSplitSemisimpleWith Sl3Chevalley.basis (CartanDatum.FiniteTypes.typeD 2) :=
  fun h => absurd (congrFun (congrFun (sl3.cartan_unique h) 0) 1) (by decide)

end LieAlgebra.IsSplitSemisimpleWith
