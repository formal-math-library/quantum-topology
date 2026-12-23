/-
A linear automorphism of `ℝ³` of positive determinant, on a ball, is the end of a compactly
supported isotopy.
-/
import Canon.Lemmas.Skein.Fibred.CompactShear
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Localised linear maps

A linear automorphism of `ℝ³` of positive determinant is, on any given ball, the end of a
compactly supported isotopy of `ℝ³`.

The matrices whose linear maps have this property are closed under products, since compactly
supported isotopies can be composed.  They contain the transvections, by the localised shears
of `Skein.Fibred.exists_isCompactIsotopy_shear`, and the positive multiples of the identity, by
the radial shrinking family and its inverse.  A diagonal matrix of determinant `1` is a product
of eight transvections, and every matrix is a product of transvections and a diagonal matrix.

* `Skein.Fibred.IsCompactIsotopy.comp`: the composition of two compactly supported isotopies.
* `Skein.Fibred.IsLocalisable`: the linear map of a matrix is, on every ball, the end of a
  compactly supported isotopy.
* `Skein.Fibred.isLocalisable_of_det_pos`: the matrices of positive determinant have this
  property.
* `Skein.Fibred.exists_isCompactIsotopy_linear`: the statement for a linear automorphism.
-/

open scoped ContDiff Topology

open Set Matrix

noncomputable section

namespace Skein.Fibred

open BallStandard

/-- The composition of two compactly supported isotopies, time by time, is a compactly supported
isotopy. -/
theorem IsCompactIsotopy.comp {D D' : ℝ → E3 → E3} {K K' : Set E3} (h : IsCompactIsotopy D K)
    (h' : IsCompactIsotopy D' K') : IsCompactIsotopy (fun s => D s ∘ D' s) (K ∪ K') := by
  obtain ⟨hD, h0, hbij, hder, hK, hsupp⟩ := h
  obtain ⟨hD', h0', hbij', hder', hK', hsupp'⟩ := h'
  refine ⟨hD.comp (contDiff_fst.prodMk hD'), fun x => ?_, fun s => (hbij s).comp (hbij' s),
    fun s x => ?_, hK.union hK', fun s x hx => ?_⟩
  · change D 0 (D' 0 x) = x
    rw [h0', h0]
  · obtain ⟨g', hg'⟩ := hder' s x
    obtain ⟨f', hf'⟩ := hder s (D' s x)
    exact ⟨g'.trans f', hf'.comp x hg'⟩
  · change D s (D' s x) = x
    rw [hsupp' s x fun hx' => hx (Or.inr hx'), hsupp s x fun hx' => hx (Or.inl hx')]

/-- The linear map of the matrix `A` is **localisable**: for every radius `R` some compactly
supported isotopy of `ℝ³` ends at a map which is the linear map of `A` on the ball of radius
`R`. -/
def IsLocalisable (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ R : ℝ, ∃ (D : ℝ → E3 → E3) (K : Set E3), IsCompactIsotopy D K ∧
    ∀ x : E3, ‖x‖ ≤ R → D 1 x = toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) A x

/-- The product of two localisable matrices is localisable: the isotopy of the right factor is
followed by the isotopy of the left factor, on a ball which contains the image of the given
ball. -/
theorem IsLocalisable.mul {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsLocalisable A)
    (hB : IsLocalisable B) : IsLocalisable (A * B) := by
  intro R
  obtain ⟨D', K', hD', hD'1⟩ := hB R
  obtain ⟨D, K, hD, hD1⟩ := hA (‖toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) B‖ * |R|)
  refine ⟨_, _, hD.comp hD', fun x hx => ?_⟩
  change D 1 (D' 1 x) = _
  rw [hD'1 x hx, hD1, map_mul, mul_apply_eq_comp]
  exact (ContinuousLinearMap.le_opNorm _ x).trans
    (mul_le_mul_of_nonneg_left (hx.trans (le_abs_self R)) (norm_nonneg _))

/-- A transvection is localisable, by the localised shears. -/
theorem isLocalisable_transvection {i j : Fin 3} (hij : i ≠ j) (c : ℝ) :
    IsLocalisable (transvection i j c) := by
  intro R
  obtain ⟨D, K, hD, hD1⟩ := exists_isCompactIsotopy_shear (c • EuclideanSpace.proj (𝕜 := ℝ) j)
    (EuclideanSpace.single i (1 : ℝ)) (by simp [hij]) R
  refine ⟨D, K, hD, fun x hx => ?_⟩
  rw [hD1 x hx]
  ext k
  simp [transvection, Matrix.mulVec, dotProduct, Matrix.single_apply, ite_and, eq_comm]

/-- A positive multiple of the identity is localisable: a contraction by the radial shrinking
family on a sublevel set of a gauge which contains the ball, a dilation by the inverses of the
maps of such a family. -/
theorem isLocalisable_smul_one {c : ℝ} (hc : 0 < c) :
    IsLocalisable (c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  intro R
  have hval : ∀ x : E3, toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (c • (1 : Matrix (Fin 3) (Fin 3) ℝ))
      x = c • x := fun x => by
    rw [map_smul, map_one, _root_.smul_apply, one_apply_eq_self]
  obtain ⟨m, a, b, -, hab, hcube, -, hK⟩ :=
    exists_gauge_between (ρ := max c 1 * |R| + 1) (by positivity) isOpen_univ (subset_univ _)
  have hball : ∀ x : E3, ‖x‖ ≤ max c 1 * |R| + 1 → gauge m x ≤ a := fun x hx =>
    hcube x fun k => (Real.norm_eq_abs (x k) ▸ PiLp.norm_apply_le x k).trans hx
  have hR : 0 ≤ |R| := abs_nonneg R
  rcases le_or_gt c 1 with hc1 | hc1
  · refine ⟨_, _, isCompactIsotopy_shrink (m := m) hab hc hc1 hK, fun x hx => ?_⟩
    have hx' : ‖x‖ ≤ max c 1 * |R| + 1 := by
      have h1 : 1 * |R| ≤ max c 1 * |R| := mul_le_mul_of_nonneg_right (le_max_right c 1) hR
      linarith [le_abs_self R]
    rw [hval, Real.smoothTransition.one, shrink_of_gauge_le hab (hball x hx')]
  · have hr0 : 0 < c⁻¹ := inv_pos.2 hc
    have hD := isCompactIsotopy_shrink (m := m) hab hr0 (inv_le_one_of_one_le₀ hc1.le) hK
    refine ⟨_, _, hD.symm, fun x hx => ?_⟩
    have hx' : ‖c • x‖ ≤ max c 1 * |R| + 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      have h1 : c * ‖x‖ ≤ max c 1 * |R| :=
        mul_le_mul (le_max_left c 1) (hx.trans (le_abs_self R)) (norm_nonneg x) (by positivity)
      linarith
    have h1 : shrink m a b c⁻¹ (Real.smoothTransition 1, c • x) = x := by
      rw [Real.smoothTransition.one, shrink_of_gauge_le hab (hball _ hx'), smul_smul,
        inv_mul_cancel₀ hc.ne', one_smul]
    rw [hval]
    conv_lhs => rw [← h1]
    exact Function.leftInverse_invFun (hD.2.2.1 1).1 (c • x)

/-- The diagonal matrix with the entries `a`, `a⁻¹`, `1` is a product of four transvections. -/
theorem transvection_mul_eq_diagonal₀₁ {a : ℝ} (ha : a ≠ 0) :
    transvection (1 : Fin 3) 0 (-a⁻¹) * transvection 0 1 (a - 1) * transvection 1 0 1 *
      transvection 0 1 ((1 - a) / a) = diagonal ![a, a⁻¹, 1] := by
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [transvection, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply,
      Matrix.one_apply] <;> field_simp <;> ring

/-- The diagonal matrix with the entries `1`, `a⁻¹`, `a` is a product of four transvections. -/
theorem transvection_mul_eq_diagonal₂₁ {a : ℝ} (ha : a ≠ 0) :
    transvection (1 : Fin 3) 2 (-a⁻¹) * transvection 2 1 (a - 1) * transvection 1 2 1 *
      transvection 2 1 ((1 - a) / a) = diagonal ![1, a⁻¹, a] := by
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [transvection, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply,
      Matrix.one_apply] <;> field_simp <;> ring

/-- A diagonal matrix of determinant `1` is localisable, as a product of eight transvections. -/
theorem isLocalisable_diagonal {d : Fin 3 → ℝ} (hd : d 0 * d 1 * d 2 = 1) :
    IsLocalisable (diagonal d) := by
  have h0 : d 0 ≠ 0 := by
    rintro h
    simp [h] at hd
  have h2 : d 2 ≠ 0 := by
    rintro h
    simp [h] at hd
  have h : diagonal d = diagonal ![d 0, (d 0)⁻¹, 1] * diagonal ![1, (d 2)⁻¹, d 2] := by
    rw [diagonal_mul_diagonal]
    congr 1
    ext k
    fin_cases k
    · simp
    · change d 1 = (d 0)⁻¹ * (d 2)⁻¹
      field_simp
      linarith
    · simp
  rw [h, ← transvection_mul_eq_diagonal₀₁ h0, ← transvection_mul_eq_diagonal₂₁ h2]
  exact ((((isLocalisable_transvection (by decide) _).mul
    (isLocalisable_transvection (by decide) _)).mul
    (isLocalisable_transvection (by decide) _)).mul
    (isLocalisable_transvection (by decide) _)).mul
    ((((isLocalisable_transvection (by decide) _).mul
    (isLocalisable_transvection (by decide) _)).mul
    (isLocalisable_transvection (by decide) _)).mul
    (isLocalisable_transvection (by decide) _))

/-- A matrix of positive determinant is localisable: it is a positive multiple of a matrix of
determinant `1`, and this is a product of transvections and a diagonal matrix. -/
theorem isLocalisable_of_det_pos {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : 0 < A.det) :
    IsLocalisable A := by
  obtain ⟨c, hc, hc3⟩ : ∃ c : ℝ, 0 < c ∧ c ^ 3 = A.det := by
    refine ⟨A.det ^ (3⁻¹ : ℝ), Real.rpow_pos_of_pos hA _, ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le]
    norm_num
  have hA' : A = (c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * (c⁻¹ • A) := by
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hc.ne', one_mul, one_smul]
  have hdet : (c⁻¹ • A).det = 1 := by
    rw [det_smul, Fintype.card_fin, inv_pow, hc3, inv_mul_cancel₀ hA.ne']
  rw [hA']
  refine (isLocalisable_smul_one hc).mul ?_
  refine diagonal_transvection_induction IsLocalisable _ (fun d hdd => ?_) (fun t => ?_)
    fun _ _ => IsLocalisable.mul
  · rw [hdet, det_diagonal, Fin.prod_univ_three] at hdd
    exact isLocalisable_diagonal hdd
  · exact isLocalisable_transvection t.hij t.c

/-- **Localised linear map.**  For a linear automorphism `N` of `ℝ³` of positive determinant
some compactly supported isotopy ends at a map which is `N` on the ball of radius `R`. -/
theorem exists_isCompactIsotopy_linear (N : E3 ≃L[ℝ] E3) (hN : 0 < (N : E3 →L[ℝ] E3).det)
    (R : ℝ) : ∃ (D : ℝ → E3 → E3) (K : Set E3), IsCompactIsotopy D K ∧
      ∀ x : E3, ‖x‖ ≤ R → D 1 x = N x := by
  obtain ⟨A, hA⟩ : ∃ A, toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) A = (N : E3 →L[ℝ] E3) :=
    toEuclideanCLM.surjective _
  have hdet : A.det = (N : E3 →L[ℝ] E3).det := by
    rw [← hA]
    exact (LinearMap.det_toLin (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis A).symm
  obtain ⟨D, K, hD, hD1⟩ := isLocalisable_of_det_pos (hdet ▸ hN) R
  exact ⟨D, K, hD, fun x hx => by rw [hD1 x hx, hA]; rfl⟩

end Skein.Fibred
