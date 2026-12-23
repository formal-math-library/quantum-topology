import Canon.Other.Proofs.Lemmas.Category.Center.Induction.Modular
import Canon.Other.Proofs.Lemmas.Category.Center.SquaredDimension
import Canon.Other.Proofs.Lemmas.Category.Modular.CyclotomicConj
import Canon.Other.Proofs.Lemmas.Category.Modular.IndicatorTrace
import Canon.Other.Proofs.Lemmas.Category.Modular.MuegerCriterion
import Canon.Other.Proofs.Lemmas.Category.Modular.Vafa
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Dimensions lie in the maximal cyclotomic subfield

In a modular category the indicator of an object at a common multiple of the orders of the twists
is its dimension and the trace of an operator of finite order, hence a sum of roots of unity. A
pre-modular category sits, with the same dimensions, in its centre, which is modular.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

/-- The trace of an endomorphism `f` with `f ^ n = 1` of a finite-dimensional space lies in
every subfield containing the `n`-th roots of unity. -/
theorem trace_mem_of_pow_eq_one {k : Type*} [Field k] [IsAlgClosed k] (K : Subfield k) {V : Type*}
    [AddCommGroup V] [Module k V] [Module.Finite k V] (f : Module.End k V) {n : ℕ}
    (hK : ∀ μ : k, μ ^ n = 1 → μ ∈ K) (hf : f ^ n = 1) : LinearMap.trace k V f ∈ K := by
  classical
  let b := Module.finBasis k V
  rw [LinearMap.trace_eq_matrix_trace k b, Matrix.trace_eq_sum_roots_charpoly]
  refine multiset_sum_mem _ fun μ hμ => hK μ ?_
  have hμ' := Matrix.mem_spectrum_iff_isRoot_charpoly.2
    ((Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).1 hμ)
  have hne : Nonempty (Fin (Module.finrank k V)) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [Matrix.charpoly, Matrix.det_isEmpty] at hμ
  have hpow : LinearMap.toMatrix b b f ^ n = 1 := by
    change LinearMap.toMatrixAlgEquiv b f ^ n = 1
    rw [← map_pow, hf, map_one]
  have h := spectrum.subset_polynomial_aeval (LinearMap.toMatrix b b f)
    ((Polynomial.X : Polynomial k) ^ n) ⟨μ, hμ', rfl⟩
  rw [map_pow, Polynomial.aeval_X, hpow, spectrum.one_eq] at h
  simpa using h

section Ribbon

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C]
  [Finite (SimpleClass C)]

omit [CharZero k] in
/-- In a modular category every dimension lies in every subfield containing the `N`-th roots of
unity, if the `N`-th powers of the twists are `1`. -/
theorem qdim_mem_of_twistScalar_pow_eq_one (hS : IsUnit (sMatrix k C)) (K : Subfield k) {N : ℕ}
    (hN : 0 < N) (hθ : ∀ s : SimpleClass C, twistScalar k s.rep ^ N = 1)
    (hK : ∀ μ : k, μ ^ N = 1 → μ ∈ K) (X : C) : qdim k X ∈ K := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, (Nat.succ_pred_eq_of_pos hN).symm⟩
  rw [← trace_cyclicBraid_eq_qdim hS hθ X]
  exact trace_mem_of_pow_eq_one K _ hK (rightComp_cyclicBraid_pow X m)

/-- In a modular category every dimension is a sum of roots of unity. -/
theorem qdim_mem_maxCyclotomicSubfield_of_isUnit (hS : IsUnit (sMatrix k C)) (X : C) :
    qdim k X ∈ maxCyclotomicSubfield k := by
  classical
  have hN : 0 < ∏ s : SimpleClass C, orderOf (twistScalar k s.rep) :=
    Finset.prod_pos fun s _ => (isOfFinOrder_twistScalar s).orderOf_pos
  exact qdim_mem_of_twistScalar_pow_eq_one hS _ hN
    (fun s => orderOf_dvd_iff_pow_eq_one.1 (Finset.dvd_prod_of_mem _ (Finset.mem_univ s)))
    (fun μ hμ => mem_maxCyclotomicSubfield (isOfFinOrder_iff_pow_eq_one.2 ⟨_, hN, hμ⟩)) X

end Ribbon

/-- The dimension in a spherical fusion category of an object of its centre lies in the maximal
cyclotomic subfield. -/
theorem DrinfeldCenter.qdim_fst_mem_maxCyclotomicSubfield {k : Type w} [Field k] [IsAlgClosed k]
    [CharZero k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategory C]
    [IsFusionCategory k C] [IsSpherical C] (Y : DrinfeldCenter C) :
    qdim k Y.1 ∈ maxCyclotomicSubfield k := by
  have := IsMultifusionCategory.finite_simpleClass (k := k) (C := C)
  have hdim : globalDim k C ≠ 0 := globalDim_ne_zero_of_charZero k
  have hF := DrinfeldCenter.isFusionCategory_of_globalDim_ne_zero hdim
  have := IsMultifusionCategory.finite_simpleClass (k := k) (C := DrinfeldCenter C)
  let R := DrinfeldCenter.ribbonCategory (isNondegenerateSpherical_of_isFusionCategory k (C := C))
  have hP : (RibbonCategory.pivotalCategory : PivotalCategory (DrinfeldCenter C)) =
      DrinfeldCenter.pivotalCategory :=
    DrinfeldCenter.ribbonCategory_pivotalCategory _
  have hne : globalDim k (DrinfeldCenter C) ≠ 0 := by
    rw [DrinfeldCenter.globalDim_eq_sq (k := k) (C := C)]
    exact pow_ne_zero 2 hdim
  let P : PivotalCategory (DrinfeldCenter C) := RibbonCategory.pivotalCategory
  have : IsSpherical (DrinfeldCenter C) := RibbonCategory.isSpherical
  have hS : IsUnit (sMatrix k (DrinfeldCenter C)) :=
    (isUnit_sMatrix_iff k).2 ⟨by rwa [← globalDim_eq_sum_qdim_sq],
      DrinfeldCenter.hasTrivialMuegerCentre (k := k)⟩
  have h := qdim_mem_maxCyclotomicSubfield_of_isUnit hS Y
  convert h using 1
  refine (endScalar_eq_iff.2 ?_).symm
  refine DrinfeldCenter.hom_ext ?_
  rw [hP, DrinfeldCenter.catDim_f]
  exact (endScalar_smul_id _).symm

/-- In a pre-modular category every dimension lies in the maximal cyclotomic subfield. -/
theorem qdim_mem_maxCyclotomicSubfield {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [BraidedCategory C]
    [RibbonCategory C] [IsFusionCategory k C] [Finite (SimpleClass C)] (X : SimpleClass C) :
    qdim k X.rep ∈ maxCyclotomicSubfield k :=
  DrinfeldCenter.qdim_fst_mem_maxCyclotomicSubfield ((DrinfeldCenter.ofBraided C).obj X.rep)

end Canon
