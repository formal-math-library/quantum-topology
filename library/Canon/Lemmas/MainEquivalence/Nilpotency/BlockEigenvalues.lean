/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Eigenvalues of the blocks of a triangular matrix

The blocks of a block triangular matrix have levels `ν`, and an additive map `ℓ` to the rational
numbers has values on the eigenvalues. The sum of the squares of the differences is expressed by
the trace with the levels. So a comparison of traces shows that `ℓ` takes the levels on the
eigenvalues of the blocks, and matrices that intertwine blocks of different levels vanish.

## Main results

* `Matrix.BlockTriangular.sum_sq_sub`: the sum of the squares.
* `Matrix.BlockTriangular.apply_eq_of_mem_roots`: the comparison of traces.
* `Matrix.eq_zero_of_mul_eq_mul`: intertwining matrices.
-/

namespace Matrix

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- A sum over the eigenvalues of a block triangular matrix is the sum over those of the blocks. -/
theorem BlockTriangular.sum_roots_charpoly {M : Matrix n n K} {ν : n → ℤ} (hM : M.BlockTriangular ν)
    (f : K → ℚ) : (M.charpoly.roots.map f).sum =
      ∑ j ∈ Finset.univ.image ν, ((M.toSquareBlock ν j).charpoly.roots.map f).sum := by
  rw [hM.charpoly, Polynomial.roots_prod _ _
    (Finset.prod_ne_zero_iff.2 fun j _ => (charpoly_monic _).ne_zero), Multiset.map_bind,
    Multiset.sum_bind]
  rfl

omit [DecidableEq n] in
/-- A sum over the indices is the sum over the blocks. -/
theorem sum_image_univ_eq (ν : n → ℤ) (f : ℤ → n → ℚ) :
    ∑ j ∈ Finset.univ.image ν, ∑ i : {i // ν i = j}, f j i = ∑ i, f (ν i) i := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image ν) (g := ν)
    fun i hi => Finset.mem_image_of_mem ν hi]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  exact Finset.sum_congr rfl fun i _ => by rw [i.2]

variable [IsAlgClosed K]

/-- The squares of the distances between the levels of the blocks and the values on the
eigenvalues. -/
theorem BlockTriangular.sum_sq_sub {M : Matrix n n K} {ν : n → ℤ} (hM : M.BlockTriangular ν)
    (ℓ : K →+ ℚ) : ∑ j ∈ Finset.univ.image ν,
      ((M.toSquareBlock ν j).charpoly.roots.map fun μ => (ℓ μ - j) ^ 2).sum =
    (M.charpoly.roots.map fun μ => ℓ μ ^ 2).sum - 2 * ℓ (∑ i, ν i * M i i) +
      ∑ i, (ν i : ℚ) ^ 2 := by
  have h1 : ∀ i, ℓ (ν i * M i i) = ν i * ℓ (M i i) := fun i => by
    rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
  rw [hM.sum_roots_charpoly, map_sum, ← sum_image_univ_eq ν fun j _ => (j : ℚ) ^ 2]
  simp only [h1]
  rw [← sum_image_univ_eq ν fun j i => j * ℓ (M i i), Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  set B := M.toSquareBlock ν j
  have h2 : ∑ i : {i // ν i = j}, (j : ℚ) * ℓ (M i i) = j * (B.charpoly.roots.map ℓ).sum := by
    rw [← Finset.mul_sum, ← map_sum, ← map_multiset_sum, ← trace_eq_sum_roots_charpoly]
    rfl
  have h3 : ∑ i : {i // ν i = j}, (j : ℚ) ^ 2 = B.charpoly.roots.card * (j : ℚ) ^ 2 := by
    rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  rw [h2, h3, ← nsmul_eq_mul, ← Multiset.sum_replicate, ← Multiset.map_const',
    ← Multiset.sum_map_mul_left, ← Multiset.sum_map_mul_left, ← Multiset.sum_map_sub,
    ← Multiset.sum_map_add]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun μ _ => by ring)

omit [IsAlgClosed K] in
/-- An eigenvalue of a block of a block diagonal matrix has an eigenvector in this block. -/
theorem exists_mulVec_eq_of_mem_roots {a : Matrix n n K} {w : n → ℤ}
    (ha : ∀ i j, w i ≠ w j → a i j = 0) {j : ℤ} {μ : K}
    (hμ : μ ∈ (a.toSquareBlock w j).charpoly.roots) :
    ∃ v : n → K, a *ᵥ v = μ • v ∧ ∃ i, v i ≠ 0 ∧ w i = j := by
  have h1 := (Polynomial.mem_roots'.1 hμ).2
  rw [Polynomial.IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff] at h1
  obtain ⟨v, hv0, hv⟩ := h1
  rw [sub_mulVec, sub_eq_zero] at hv
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hv0
  have hsum : ∀ i, (a *ᵥ fun i => if h : w i = j then v ⟨i, h⟩ else 0) i =
      ∑ l : {l // w l = j}, a i l * v l := fun i => by
    refine (Fintype.sum_subtype_add_sum_subtype (fun l => w l = j) _).symm.trans
      ((congrArg₂ _ (Finset.sum_congr rfl fun l _ => ?_)
        (Finset.sum_eq_zero fun l _ => ?_)).trans (add_zero _))
    · simp [l.2]
    · simp [l.2]
  refine ⟨fun i => if h : w i = j then v ⟨i, h⟩ else 0, funext fun i => ?_, i₀, ?_, i₀.2⟩
  · rw [hsum, Pi.smul_apply]
    split_ifs with hi
    · rw [scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec] at hv
      exact (congrFun hv ⟨i, hi⟩).symm
    · rw [smul_zero]
      exact Finset.sum_eq_zero fun l _ => by rw [ha i l fun he => hi (he.trans l.2), zero_mul]
  · simpa [i₀.2] using hi₀

/-- Let `y` intertwine `a` and `b`, `a` block diagonal for `w` and `b` block triangular for `ν`,
with eigenvalues of different kinds at `w i > ν k`. If `y` has entries only at such places, it is
zero. -/
theorem eq_zero_of_mul_eq_mul {a b y : Matrix n n K} {w ν : n → ℤ} {ℓ : K →+ ℚ}
    (hℓ : ∀ (μ : K) (v : n → K), a *ᵥ v = μ • v → ∀ i, v i ≠ 0 → ℓ μ = w i)
    (hb : ∀ i k, ν i < ν k → b i k = 0)
    (hν : ∀ k, ∀ μ ∈ (b.toSquareBlock ν (ν k)).charpoly.roots, ℓ μ = ν k)
    (hy : ∀ i k, y i k ≠ 0 → ν k < w i) (h : a * y = y * b) : y = 0 := by
  classical
  by_contra h0
  -- a non-zero column of the highest level
  have hne : (Finset.univ.filter fun k => ∃ i, y i k ≠ 0).Nonempty := by
    by_contra he
    refine h0 (Matrix.ext fun i k => by_contra fun hik => he ⟨k, ?_⟩)
    simpa using ⟨i, hik⟩
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image _ ν hne
  obtain ⟨i₀, hi₀⟩ := (Finset.mem_filter.1 hk₀).2
  set B := b.toSquareBlock ν (ν k₀)
  set Y : Matrix n {k // ν k = ν k₀} K := y.submatrix id Subtype.val
  have hzero : ∀ i k, ν k₀ < ν k → y i k = 0 := fun i k hk => by_contra fun hik =>
    absurd (hmax k (by simpa using ⟨i, hik⟩)) (not_le.2 hk)
  have hY : a * Y = Y * B := by
    ext i k
    have h1 := congrFun (congrFun h i) k
    rw [mul_apply, mul_apply] at h1 ⊢
    refine h1.trans ((Fintype.sum_subtype_add_sum_subtype (fun l => ν l = ν k₀) _).symm.trans
      ((congrArg _ (Finset.sum_eq_zero fun l _ => ?_)).trans (add_zero _)))
    rcases lt_or_gt_of_ne l.2 with hl | hl
    · rw [hb l k (hl.trans_eq k.2.symm), mul_zero]
    · rw [hzero i l hl, zero_mul]
  -- an eigenvector in its image
  have hW : ∀ v ∈ LinearMap.range Y.mulVecLin, a.mulVecLin v ∈ LinearMap.range Y.mulVecLin := by
    rintro _ ⟨z, rfl⟩
    exact ⟨B *ᵥ z, by simp [mulVec_mulVec, hY]⟩
  have : Nontrivial (LinearMap.range Y.mulVecLin) := by
    rw [Submodule.nontrivial_iff_ne_bot, Ne, LinearMap.range_eq_bot]
    intro h1
    have h2 := congrFun (LinearMap.congr_fun h1 (Pi.single ⟨k₀, rfl⟩ 1)) i₀
    exact hi₀ (by simpa [Y] using h2)
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (a.mulVecLin.restrict hW)
  obtain ⟨⟨_, z, rfl⟩, hz⟩ := hμ.exists_hasEigenvector
  have hz1 : a *ᵥ (Y *ᵥ z) = μ • (Y *ᵥ z) := congrArg Subtype.val hz.apply_eq_smul
  have hz0 : Y *ᵥ z ≠ 0 := fun h0 => hz.2 (Subtype.ext h0)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hz0
  -- its eigenvalue is one of the block
  have hp : ∀ p : Polynomial K, Polynomial.aeval a p * Y = Y * Polynomial.aeval B p := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, hp, hq]
    | monomial m c =>
      have hpow : a ^ m * Y = Y * B ^ m := by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, Matrix.mul_assoc, hY, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
      simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, hpow]
  have hroot : μ ∈ B.charpoly.roots := by
    have h1 := Module.End.aeval_apply_of_mem_apply_eq_smul (f := toLinAlgEquiv' a)
      (p := B.charpoly) hz1
    rw [Polynomial.aeval_algHom_apply, toLinAlgEquiv'_apply, mulVec_mulVec, hp, aeval_self_charpoly,
      Matrix.mul_zero, zero_mulVec] at h1
    exact (Polynomial.mem_roots (charpoly_monic B).ne_zero).2
      ((smul_eq_zero.1 h1.symm).resolve_right hz0)
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  have h1 := hy i k (left_ne_zero_of_mul hk)
  have h2 := (hℓ μ _ hz1 i hi).symm.trans (hν k₀ μ hroot)
  rw [k.2] at h1
  exact h1.ne' (by exact_mod_cast h2)

/-- If a function takes the levels on the eigenvalues of the blocks, then its sum over all
eigenvalues is the sum of the levels. -/
theorem BlockTriangular.sum_roots_eq {M : Matrix n n K} {ν : n → ℤ} (hM : M.BlockTriangular ν)
    {f : K → ℚ} (hf : ∀ k, ∀ μ ∈ (M.toSquareBlock ν (ν k)).charpoly.roots, f μ = ν k) :
    (M.charpoly.roots.map f).sum = ∑ i, (ν i : ℚ) := by
  rw [hM.sum_roots_charpoly, ← sum_image_univ_eq ν fun j _ => (j : ℚ)]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hj
  rw [Multiset.map_congr rfl (hf k), Multiset.map_const', Multiset.sum_replicate,
    IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, Finset.sum_const,
    Finset.card_univ]

/-- If the trace with the levels is as for a block diagonal matrix with the same eigenvalues, and
the levels are not longer, then the eigenvalues of the blocks have their levels. -/
theorem BlockTriangular.apply_eq_of_mem_roots {a c : Matrix n n K} {w ν : n → ℤ} {ℓ : K →+ ℚ}
    (ha : ∀ i j, w i ≠ w j → a i j = 0)
    (hℓ : ∀ (μ : K) (v : n → K), a *ᵥ v = μ • v → ∀ i, v i ≠ 0 → ℓ μ = w i)
    (hc : c.BlockTriangular ν) (hca : c.charpoly = a.charpoly)
    (htr : ∑ i, ν i * c i i = ∑ i, w i * a i i) (hν : ∑ i, ν i ^ 2 ≤ ∑ i, w i ^ 2) :
    (∀ k, ∀ μ ∈ (c.toSquareBlock ν (ν k)).charpoly.roots, ℓ μ = ν k) ∧ ∑ i, ν i = ∑ i, w i := by
  have haw : a.BlockTriangular w := fun i k hik => ha i k hik.ne'
  have hroots : ∀ j, ∀ μ ∈ (a.toSquareBlock w j).charpoly.roots, ℓ μ = j := fun j μ hμ => by
    obtain ⟨v, hv, i, hi, rfl⟩ := exists_mulVec_eq_of_mem_roots ha hμ
    exact hℓ μ v hv i hi
  have h1 := hc.sum_sq_sub ℓ
  have h2 := haw.sum_sq_sub ℓ
  have h3 : ∑ j ∈ Finset.univ.image w,
      ((a.toSquareBlock w j).charpoly.roots.map fun μ => (ℓ μ - j) ^ 2).sum = 0 :=
    Finset.sum_eq_zero fun j _ => Multiset.sum_eq_zero fun x hx => by
      obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.1 hx
      rw [hroots j μ hμ, sub_self, zero_pow two_ne_zero]
  have h4 : (∑ i, (ν i : ℚ) ^ 2) ≤ ∑ i, (w i : ℚ) ^ 2 := by exact_mod_cast hν
  have hnn : ∀ j : ℤ, ∀ x ∈ (c.toSquareBlock ν j).charpoly.roots.map fun μ => (ℓ μ - j) ^ 2,
      0 ≤ x := fun j x hx => by
    obtain ⟨μ, -, rfl⟩ := Multiset.mem_map.1 hx
    positivity
  have hroots' : ∀ k, ∀ μ ∈ (c.toSquareBlock ν (ν k)).charpoly.roots, ℓ μ = ν k := fun k μ hμ => by
    have h5 := Multiset.single_le_sum (hnn (ν k)) _ (Multiset.mem_map_of_mem _ hμ)
    have h6 := Finset.single_le_sum (f := fun j : ℤ =>
      ((c.toSquareBlock ν j).charpoly.roots.map fun μ => (ℓ μ - j) ^ 2).sum)
      (fun j _ => Multiset.sum_nonneg (hnn j)) (Finset.mem_image_of_mem ν (Finset.mem_univ k))
    refine sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))
    rw [hca, htr] at h1
    linarith
  refine ⟨hroots', ?_⟩
  have h5 := hc.sum_roots_eq hroots'
  rw [hca, haw.sum_roots_eq fun k => hroots (w k)] at h5
  exact_mod_cast h5.symm

end Matrix
