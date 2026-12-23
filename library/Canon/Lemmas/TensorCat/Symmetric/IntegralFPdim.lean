/-
Pre-modular categories with integral dimensions have an integral Frobenius–Perron dimension.
-/
import Canon.Lemmas.ModularData.Integrality
import Canon.Lemmas.TensorCat.CenterData
import Canon.Lemmas.TensorCat.RankBound

/-!
# Integral dimensions give an integral Frobenius–Perron dimension

Let `C` be a pre-modular category over an algebraically closed field `k` of characteristic zero:
a braided fusion category with a ribbon structure.  If the dimensions of its simple objects are
integers, of either sign, its Frobenius–Perron dimension is an integer
(`TensorCat.IsRibbon.exists_int_FPdimCat_eq`).

The Frobenius–Perron dimension is a character `χ` of the fusion rule, and `FPdim C` is its
codegree `∑ x, χ x * χ (dual x)`.  The push-forward of a character to the Drinfeld centre is a
row `S j / d j` of the `S`-matrix of the centre, whose codegree is `(∑ x, d x ^ 2) ^ 2 / d j ^ 2`,
the square of the codegree of `χ` (`ModularData.IsCenterData.exists_pushforward_eq_S_div`).
Here `∑ x, d x ^ 2` is an integer, and so is `d j`, the dimension of a simple object of the
centre, which is the sum of the dimensions of the simple constituents of its underlying
object.  So `FPdim C` is a rational number; it is an algebraic integer, hence an integer.

The character has real values, so the numbers of the centre are first read in `ℂ`: they are
algebraic, and the field of the algebraic numbers of `k` embeds into `ℂ`
(`ModularData.IsCenterData.exists_complex`).
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [IsFusion k C]

/-- **Integral dimensions give an integral Frobenius–Perron dimension.**  A pre-modular
category over an algebraically closed field of characteristic zero whose simple objects have
integral dimensions has an integral Frobenius–Perron dimension. -/
theorem IsRibbon.exists_int_FPdimCat_eq {θ : 𝟭 C ≅ 𝟭 C} (hR : IsRibbon θ)
    (hint : ∀ a : SimpleClass C, ∃ n : ℤ, ribbonScalarDim k θ a.out = n) :
    ∃ n : ℤ, FPdimCat k C = n := by
  classical
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  obtain ⟨J, _, _, M, dualJ, oneJ, S₁, dJ₁, Fm, g, h₁⟩ := hR.exists_isCenterData k
  choose m hm using hint
  -- the numbers of the centre, read in `ℂ`
  obtain ⟨K, φ, d₀, S₀, dJ₀, hd₀, -, -, h⟩ := h₁.exists_complex
  have hd : ∀ x, d₀ x = (m x : K) := fun x => Subtype.ext (by rw [hd₀, hm]; simp)
  have hfun : (fun x => φ (d₀ x)) = fun x => ((m x : ℤ) : ℂ) :=
    funext fun x => by rw [hd x, map_intCast]
  rw [hfun] at h
  -- the Frobenius–Perron dimension is a character of the fusion rule
  have hχ : ∀ x y : SimpleClass C, ((FPdim x.out : ℝ) : ℂ) * ((FPdim y.out : ℝ) : ℂ) =
      ∑ z : SimpleClass C, (fusionCoeff k x.out y.out z.out : ℂ) * ((FPdim z.out : ℝ) : ℂ) := by
    intro x y
    have h1 := congrArg (fun r : ℝ => (r : ℂ)) (FrobeniusPerron.FPdim_out_mul_out k x y)
    simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_natCast] at h1
    exact h1
  have hχ1 : ((FPdim (SimpleClass.unit k C).out : ℝ) : ℂ) = 1 := by
    rw [FrobeniusPerron.FPdim_unit_out, Complex.ofReal_one]
  obtain ⟨j, -, hj⟩ := h.exists_pushforward_eq_S_div hχ hχ1
  -- its codegree is the Frobenius–Perron dimension of the category
  have hcod : ∑ x : SimpleClass C,
      ((FPdim x.out : ℝ) : ℂ) * ((FPdim (SimpleClass.dual k x).out : ℝ) : ℂ) =
        ((FPdimCat k C : ℝ) : ℂ) := by
    rw [FPdimCat, finsum_eq_sum_of_fintype, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [FrobeniusPerron.FPdim_dual_out, Complex.ofReal_pow, sq]
  -- the dimension of the class and the sum of the squares of the dimensions are integers
  have hdJ : φ (dJ₀ j) = ((∑ x, (Fm j x : ℤ) * m x : ℤ) : ℂ) := by
    rw [h.hdJF, Int.cast_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [Int.cast_mul, Int.cast_natCast]
  have hD : ∑ x : SimpleClass C, ((m x : ℤ) : ℂ) ^ 2 = ((∑ x, m x ^ 2 : ℤ) : ℂ) := by
    rw [Int.cast_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [Int.cast_pow]
  have hc0 : (∑ x, (Fm j x : ℤ) * m x : ℤ) ≠ 0 := fun h0 => by
    apply h.hdJ j
    rw [hdJ, h0, Int.cast_zero]
  rw [hcod, hdJ, hD] at hj
  have hreal : (FPdimCat k C * ((∑ x, (Fm j x : ℤ) * m x : ℤ) : ℝ)) ^ 2 =
      (((∑ x, m x ^ 2 : ℤ) : ℤ) : ℝ) ^ 2 := by
    rw [mul_pow]
    exact_mod_cast hj
  -- the Frobenius–Perron dimension is a rational number
  have hrat : ∃ q : ℚ, FPdimCat k C = algebraMap ℚ ℝ q := by
    have hc0' : (((∑ x, (Fm j x : ℤ) * m x : ℤ) : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 hc0
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hreal with h1 | h1
    · refine ⟨(∑ x, m x ^ 2 : ℤ) / (∑ x, (Fm j x : ℤ) * m x : ℤ), ?_⟩
      rw [eq_ratCast, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, eq_div_iff hc0', h1]
    · refine ⟨-(∑ x, m x ^ 2 : ℤ) / (∑ x, (Fm j x : ℤ) * m x : ℤ), ?_⟩
      rw [eq_ratCast, Rat.cast_div, Rat.cast_neg, Rat.cast_intCast, Rat.cast_intCast,
        eq_div_iff hc0', h1]
  -- and an algebraic integer
  have hintF : IsIntegral ℤ (FPdimCat k C) := by
    rw [FPdimCat, finsum_eq_sum_of_fintype]
    refine IsIntegral.sum _ fun x _ => IsIntegral.pow ?_ 2
    exact ModularData.isIntegral_of_mul_eq_sum (FrobeniusPerron.FPdim_out_mul_out k (C := C))
      (fun h0 => by
        have h1 := congrFun h0 (SimpleClass.unit k C)
        rw [Pi.zero_apply, FrobeniusPerron.FPdim_unit_out] at h1
        exact one_ne_zero h1) x
  obtain ⟨q, hq⟩ := hrat
  rw [hq, isIntegral_algebraMap_iff (algebraMap ℚ ℝ).injective,
    IsIntegrallyClosed.isIntegral_iff] at hintF
  obtain ⟨n, hn⟩ := hintF
  refine ⟨n, ?_⟩
  rw [hq, ← hn]
  simp

end TensorCat
