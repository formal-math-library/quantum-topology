import Canon.Other.Proofs.Lemmas.Category.Fusion.IntegerDimension.PseudoUnitary
import Canon.Other.Proofs.Lemmas.Category.Modular.CharacterTable

/-!
# Rational dimensions make a fusion category weakly integral

If all quantum dimensions of a spherical fusion category are rational, so are those of its centre,
whose formal codegrees are then squares of rational numbers. The square of the Frobenius–Perron
dimension is a conjugate of one of these codegrees, hence equal to it, and the codegrees are
algebraic integers: the dimension is an integer.
-/

open CategoryTheory MonoidalCategory Module

namespace Canon

universe w v u

/-- A rational number whose square is an algebraic integer is an integer. -/
theorem exists_int_eq_of_isIntegral_sq {K : Type*} [Field K] [CharZero K] {q : ℚ}
    (h : IsIntegral ℤ ((q : K) ^ 2)) : ∃ z : ℤ, q = z := by
  have hq : IsIntegral ℤ q := by
    refine (isIntegral_algebraMap_iff (A := ℚ) (B := K) (algebraMap ℚ K).injective).1 ?_
    rw [eq_ratCast]
    exact h.of_pow two_pos
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hq
  exact ⟨z, by simpa using hz.symm⟩

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [IsFusionCategory k C] [PivotalCategory C] [IsSpherical C]

/-- A spherical fusion category all of whose simple objects have rational dimensions is weakly
integral. -/
theorem isWeaklyIntegralFusion_of_qdim_rat
    (h : ∀ s : SimpleClass C, ∃ q : ℚ, qdim k s.rep = (q : k)) : IsWeaklyIntegralFusion k C := by
  classical
  have := IsMultifusionCategory.finite_simpleClass (C := C) k
  let := Fintype.ofFinite (SimpleClass C)
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := C)
  have hdim : globalDim k C ≠ 0 := globalDim_ne_zero_of_charZero k
  have hF := DrinfeldCenter.isFusionCategory_of_globalDim_ne_zero hdim
  have hFin := IsMultifusionCategory.finite_simpleClass (k := k) (C := DrinfeldCenter C)
  let := Fintype.ofFinite (SimpleClass (DrinfeldCenter C))
  let R := DrinfeldCenter.ribbonCategory (isNondegenerateSpherical_of_isFusionCategory k (C := C))
  have hP : (RibbonCategory.pivotalCategory : PivotalCategory (DrinfeldCenter C)) =
      DrinfeldCenter.pivotalCategory :=
    DrinfeldCenter.ribbonCategory_pivotalCategory _
  let P : PivotalCategory (DrinfeldCenter C) := RibbonCategory.pivotalCategory
  have : IsSpherical (DrinfeldCenter C) := RibbonCategory.isSpherical
  have hS : IsUnit (sMatrix k (DrinfeldCenter C)) :=
    (isUnit_sMatrix_iff k).2 ⟨by
      rw [← globalDim_eq_sum_qdim_sq, DrinfeldCenter.globalDim_eq_sq (k := k) (C := C)]
      exact pow_ne_zero 2 hdim, DrinfeldCenter.hasTrivialMuegerCentre (k := k)⟩
  choose q hq using h
  have hX : ∀ X : DrinfeldCenter C, ∃ r : ℚ, qdim k X = (r : k) := by
    intro X
    refine ⟨∑ s : SimpleClass C, (multiplicity k X.1 s : ℚ) * q s, ?_⟩
    have e : qdim k X = qdim k X.1 := by
      refine endScalar_eq_iff.2 ?_
      refine DrinfeldCenter.hom_ext ?_
      rw [show P = DrinfeldCenter.pivotalCategory from hP, DrinfeldCenter.catDim_f]
      exact (endScalar_smul_id (k := k) (catDim X.1)).symm
    rw [e, (isSplittingFamily_simpleRep k).qdim_eq_sum_finrank X.1, Rat.cast_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Rat.cast_mul, Rat.cast_natCast, ← hq s, multiplicity_eq_finrank_hom]
  have : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ k) := algebraicClosure.isAlgebraic ℚ k
  obtain ⟨φ⟩ : Nonempty (algebraicClosure ℚ k →ₐ[ℚ] ℂ) := ⟨IsAlgClosed.lift⟩
  obtain ⟨W, hW⟩ := exists_map_rowCodegree_eq_fpDimCategory hS φ.toRingHom
  obtain ⟨r, hr⟩ := hX W.rep
  let t : ℚ := (∑ s : SimpleClass C, q s ^ 2) / r
  have ht : (rowCodegree (k := k) W : algebraicClosure ℚ k) =
      ((t ^ 2 : ℚ) : algebraicClosure ℚ k) := by
    refine Subtype.ext ?_
    rw [coe_rowCodegree hS, sphericalDim_eq_globalDim,
      DrinfeldCenter.globalDim_eq_sq (k := k) (C := C), globalDim_eq_sum_qdim_sq, hr]
    push_cast
    simp only [t, hq, Rat.cast_div, Rat.cast_sum, Rat.cast_pow, div_pow]
  have hint : IsIntegral ℤ ((t : algebraicClosure ℚ k) ^ 2) := by
    rw [← Rat.cast_pow, ← ht]
    exact isIntegral_rowCodegree W
  obtain ⟨z, hz⟩ := exists_int_eq_of_isIntegral_sq hint
  rw [ht, map_ratCast, DrinfeldCenter.fpDimCategory_eq_sq] at hW
  have hsq : fpDimCategory k C ^ 2 = ((z : ℝ)) ^ 2 := by
    have h1 : ((t ^ 2 : ℚ) : ℝ) = fpDimCategory k C ^ 2 := by exact_mod_cast hW
    rw [← h1, hz]
    push_cast
    rfl
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h1 | h1
  · exact ⟨z, h1⟩
  · exact ⟨-z, by rw [h1, Int.cast_neg]⟩

end Canon
