/-
The Frobenius–Perron dimension of a braided fusion category is bounded in terms of its rank.
-/
import Canon.Lemmas.TensorCat.RankFiniteness.BraidedAssembly
import Canon.Lemmas.TensorCat.Symmetric.FPdimCatInt
import Canon.Lemmas.TensorCat.MugerCenterFPdim
import Canon.Lemmas.DrinfeldCenter.RankBound
import Canon.Lemmas.DrinfeldCenter.FPdimCatSq
import Canon.Lemmas.SphericalCover.Premodular

/-!
# The dimension of a braided fusion category is bounded by its rank

For every `r` the Frobenius–Perron dimensions of the braided fusion categories with `r` classes
of simple objects over an algebraically closed field `k` of characteristic zero are bounded.
The bound is reduced to the one for modular categories
(`TensorCat.exists_FPdimCat_le_of_rank_modular`) in three steps.

* The Müger centre `C'` of a braided fusion category `C` is a symmetric fusion category with at
  most as many classes of simple objects; its Frobenius–Perron dimension is an integer
  (`TensorCat.exists_int_FPdimCat_eq_of_symmetric`), so it is bounded in terms of the rank
  (`TensorCat.exists_FPdimCat_le_of_rank`): `TensorCat.exists_finsum_mugerCenter_le`.
* The Drinfeld centre of a pre-modular category `C` is modular, of dimension `FPdim(C)²`, and it
  has at most `(rank C)² FPdim(C')²` classes of simple objects (`TensorCat.rank_drinfeldCenter_le`):
  `TensorCat.exists_FPdimCat_le_of_rank_premodular`.
* A braided fusion category of rank `r` has a pre-modular cover of rank `2 r` and twice the
  dimension, its spherical cover: `TensorCat.exists_FPdimCat_le_of_rank_braided`.
-/

open CategoryTheory MonoidalCategory
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]

/-- The Frobenius–Perron dimension of the Müger centre of a braided fusion category with at
most `n` classes of simple objects, over an algebraically closed field of characteristic zero,
is bounded in terms of `n`. -/
theorem exists_finsum_mugerCenter_le (n : ℕ) :
    ∃ m : ℝ, ∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
      [BraidedCategory C] [IsFusion k C], rank C ≤ n →
      ∑ᶠ a : {a : SimpleClass C // mugerCenter C a.out}, FPdim a.1.out ^ 2 ≤ m := by
  choose L hL using fun N : ℕ => exists_FPdimCat_le_of_rank.{w, v, u} k N
  refine ⟨∑ N ∈ Finset.range (n + 1), (L N : ℝ), fun C _ _ _ _ _ _ hrank => ?_⟩
  have hF := isFusion_mugerCenter k (C := C)
  obtain ⟨h1, h2⟩ := FPdimCat_mugerCenter_eq_finsum k (C := C)
  rw [← h1]
  have hsym : ∀ X Y : (mugerCenter C).FullSubcategory,
      (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := fun X Y =>
    ObjectProperty.hom_ext _ (X.property Y.obj trivial)
  refine (hL _ (mugerCenter C).FullSubcategory rfl
    (exists_int_FPdimCat_eq_of_symmetric k hsym)).trans ?_
  exact Finset.single_le_sum (f := fun N => (L N : ℝ)) (fun N _ => Nat.cast_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le (h2.trans hrank)))

/-- The Frobenius–Perron dimension of a pre-modular category with at most `n` classes of simple
objects, over an algebraically closed field of characteristic zero, is bounded in terms of
`n`. -/
theorem exists_FPdimCat_le_of_rank_premodular (n : ℕ) :
    ∃ L : ℝ, ∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
      [BraidedCategory C] [RightRigidCategory C] [IsFusion k C] (θ : 𝟭 C ≅ 𝟭 C),
      IsRibbon θ → rank C ≤ n → FPdimCat k C ≤ L := by
  obtain ⟨m, hm⟩ := exists_finsum_mugerCenter_le.{w, v, u} k n
  choose Lm hLm using fun q : ℕ => exists_FPdimCat_le_of_rank_modular.{w, v, max u v} k q
  refine ⟨1 + ∑ q ∈ Finset.range (⌊(n : ℝ) ^ 2 * m ^ 2⌋₊ + 1), |Lm q|,
    fun C _ _ _ _ _ _ hC θ hR hrank => ?_⟩
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  let _ : RigidCategory C := BraidedCategory.rigidCategoryOfRightRigidCategory
  let _ : PivotalCategoryB C := twistPivotal θ hR.1
  have hsph : IsSpherical C := hR.isSpherical_twistPivotal
  have hdim : PivotalCategoryB.categoryDim k (fun a : SimpleClass C => a.out) ≠ 0 :=
    PivotalCategoryB.categoryDim_out_ne_zero k
  have hZ : IsFusion k (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion k hC hdim
  have hmod : IsModular k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) :=
    DrinfeldCenter.isModular_pivotalTwist k hC hdim
  -- the rank of the centre is bounded
  have hm0 : 0 ≤ ∑ᶠ a : {a : SimpleClass C // mugerCenter C a.out}, FPdim a.1.out ^ 2 :=
    finsum_nonneg fun _ => sq_nonneg _
  have hrk : (rank (DrinfeldCenter C) : ℝ) ≤ (n : ℝ) ^ 2 * m ^ 2 :=
    (rank_drinfeldCenter_le k hR).trans (mul_le_mul
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 hrank) 2)
      (pow_le_pow_left₀ hm0 (hm C hrank) 2) (sq_nonneg _) (sq_nonneg _))
  have hq : rank (DrinfeldCenter C) ∈ Finset.range (⌊(n : ℝ) ^ 2 * m ^ 2⌋₊ + 1) :=
    Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor hrk))
  -- so is its dimension, the square of the dimension of the category
  have h1 : FPdimCat k C ^ 2 ≤ ∑ q ∈ Finset.range (⌊(n : ℝ) ^ 2 * m ^ 2⌋₊ + 1), |Lm q| := by
    rw [← DrinfeldCenter.FPdimCat_eq_sq k]
    refine ((hLm _ (DrinfeldCenter C) _ hmod rfl).trans (le_abs_self _)).trans ?_
    exact Finset.single_le_sum (f := fun q => |Lm q|) (fun q _ => abs_nonneg _) hq
  nlinarith [sq_nonneg (FPdimCat k C - 1)]

/-- **The Frobenius–Perron dimension of a braided fusion category is bounded by its rank.**  For
every `r` there is a bound for the Frobenius–Perron dimension of the braided fusion categories
with `r` classes of simple objects over an algebraically closed field `k` of characteristic
zero. -/
theorem exists_FPdimCat_le_of_rank_braided (r : ℕ) :
    ∃ L : ℝ, ∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
      [BraidedCategory C] [IsFusion k C], rank C = r → FPdimCat k C ≤ L := by
  obtain ⟨L, hL⟩ := exists_FPdimCat_le_of_rank_premodular.{w, v, max u v} k (2 * r)
  refine ⟨L / 2, fun C _ _ _ _ _ _ hrank => ?_⟩
  obtain ⟨R⟩ := IsMultitensor.rigid (k := k) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hpre := SphericalCover.isPremodular_pivotalTwist (C := C) k
  have hE : IsFusion k (SphericalCover C) := hpre.1
  have hrk := SphericalCover.rank_eq_two_mul k two_ne_zero (C := C)
  have hFP := SphericalCover.FPdimCat_eq_two_mul k two_ne_zero (C := C)
  have h := hL (SphericalCover C) _ hpre.2 (by rw [hrk, hrank])
  rw [hFP] at h
  linarith

end TensorCat
