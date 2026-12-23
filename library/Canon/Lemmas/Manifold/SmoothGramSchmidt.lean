/-
Smooth Gram–Schmidt orthonormalisation of three vector-valued maps on a manifold.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Smooth Gram–Schmidt orthonormalisation in dimension three

Three smooth maps `a 0`, `a 1`, `a 2` from a manifold to `ℝ³` which are positively oriented at
every point (`0 < a 0 ⬝ᵥ (a 1 ⨯₃ a 2)`) are orthonormalised by smooth maps `q 0`, `q 1`, `q 2`:
`q 0` is `a 0` normalised, `q 1` is the normalised part of `a 1` orthogonal to `q 0`, and `q 2` is
`q 0 ⨯₃ q 1`.  The matrix of the `a i` in the orthonormal basis `q j` is triangular with positive
diagonal, so a unit vector and the unit vector with the same coordinates with respect to the
`a i`, up to a positive factor, are never antipodal when the second is read in the basis `q j`.

## Main results

* `Manifold.exists_contMDiff_orthonormal_triangular`: Gram–Schmidt for three smooth, positively
  oriented vector fields with values in `ℝ³`.
* `dotProduct_coord_self_of_orthonormal`: the coordinates of a vector with respect to three
  orthonormal vectors of `ℝ³` have the same sum of squares as the vector.
* `one_add_dotProduct_coord_ne_zero_of_triangular`: the two unit vectors are never antipodal.
-/

open Matrix
open scoped Manifold ContDiff

section Vectors

/-- A vector of `ℝ³` with positive square is a positive multiple of its normalisation, which has
square one. -/
private theorem normalize_spec {g : Fin 3 → ℝ} (hg : 0 < g ⬝ᵥ g) :
    0 < √(g ⬝ᵥ g) ∧ g = √(g ⬝ᵥ g) • ((√(g ⬝ᵥ g))⁻¹ • g) ∧
      ((√(g ⬝ᵥ g))⁻¹ • g) ⬝ᵥ ((√(g ⬝ᵥ g))⁻¹ • g) = 1 := by
  have hs : 0 < √(g ⬝ᵥ g) := Real.sqrt_pos.2 hg
  refine ⟨hs, ?_, ?_⟩
  · rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    nth_rewrite 3 [← Real.mul_self_sqrt hg.le]
    field_simp

/-- The orthonormal vectors `q₀`, `q₁`, `q₀ ⨯₃ q₁` obtained from three positively oriented vectors
`s₀ • q₀`, `s₁ • q₁ + t • q₀`, `a₂` with `s₀, s₁ > 0`. -/
private theorem orthonormal_triangular_aux {q₀ q₁ a₂ : Fin 3 → ℝ} {s₀ s₁ t : ℝ} (hs₀ : 0 < s₀)
    (hs₁ : 0 < s₁) (h₀₀ : q₀ ⬝ᵥ q₀ = 1) (h₁₁ : q₁ ⬝ᵥ q₁ = 1) (h₀₁ : q₀ ⬝ᵥ q₁ = 0)
    (hdet : 0 < (s₀ • q₀) ⬝ᵥ ((s₁ • q₁ + t • q₀) ⨯₃ a₂)) :
    (∀ i j : Fin 3, ![q₀, q₁, q₀ ⨯₃ q₁] i ⬝ᵥ ![q₀, q₁, q₀ ⨯₃ q₁] j = if i = j then 1 else 0) ∧
    (∀ i j : Fin 3, i < j →
      ![q₀, q₁, q₀ ⨯₃ q₁] j ⬝ᵥ ![s₀ • q₀, s₁ • q₁ + t • q₀, a₂] i = 0) ∧
    ∀ i : Fin 3, 0 < ![q₀, q₁, q₀ ⨯₃ q₁] i ⬝ᵥ ![s₀ • q₀, s₁ • q₁ + t • q₀, a₂] i := by
  have h₁₀ : q₁ ⬝ᵥ q₀ = 0 := by rw [dotProduct_comm, h₀₁]
  have h₂₀ : (q₀ ⨯₃ q₁) ⬝ᵥ q₀ = 0 := by rw [dotProduct_comm, dot_self_cross]
  have h₂₁ : (q₀ ⨯₃ q₁) ⬝ᵥ q₁ = 0 := by rw [dotProduct_comm, dot_cross_self]
  have h₀₂ : q₀ ⬝ᵥ (q₀ ⨯₃ q₁) = 0 := dot_self_cross q₀ q₁
  have h₁₂ : q₁ ⬝ᵥ (q₀ ⨯₃ q₁) = 0 := dot_cross_self q₀ q₁
  have h₂₂ : (q₀ ⨯₃ q₁) ⬝ᵥ (q₀ ⨯₃ q₁) = 1 := by
    rw [cross_dot_cross, h₀₀, h₁₁, h₀₁, h₁₀]
    norm_num
  have hkey : (s₀ • q₀) ⬝ᵥ ((s₁ • q₁ + t • q₀) ⨯₃ a₂) = s₀ * s₁ * ((q₀ ⨯₃ q₁) ⬝ᵥ a₂) := by
    simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have h₂₂' : 0 < (q₀ ⨯₃ q₁) ⬝ᵥ a₂ := by
    rw [hkey] at hdet
    exact (mul_pos_iff_of_pos_left (mul_pos hs₀ hs₁)).1 hdet
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [h₀₀, h₁₁, h₀₁, h₁₀, h₂₀, h₂₁, h₀₂, h₁₂, h₂₂]
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [dotProduct_add, dotProduct_smul]
  · intro i
    fin_cases i <;> simp [dotProduct_add, dotProduct_smul, h₀₀, h₁₁, h₁₀, hs₀, hs₁, h₂₂']

/-- Gram–Schmidt for three positively oriented vectors of `ℝ³`, from the normalisation `q₀` of
the first and the normalisation `q₁` of the part of the second orthogonal to the first. -/
private theorem gramSchmidt_aux {a₀ a₁ a₂ q₀ q₁ : Fin 3 → ℝ} {s₀ s₁ : ℝ} (hs₀ : 0 < s₀)
    (hs₁ : 0 < s₁) (hd₀ : a₀ = s₀ • q₀) (h₀₀ : q₀ ⬝ᵥ q₀ = 1)
    (hd₁ : a₁ - (a₁ ⬝ᵥ q₀) • q₀ = s₁ • q₁) (h₁₁ : q₁ ⬝ᵥ q₁ = 1)
    (h : 0 < a₀ ⬝ᵥ (a₁ ⨯₃ a₂)) :
    (∀ i j : Fin 3, ![q₀, q₁, q₀ ⨯₃ q₁] i ⬝ᵥ ![q₀, q₁, q₀ ⨯₃ q₁] j = if i = j then 1 else 0) ∧
    (∀ i j : Fin 3, i < j → ![q₀, q₁, q₀ ⨯₃ q₁] j ⬝ᵥ ![a₀, a₁, a₂] i = 0) ∧
    ∀ i : Fin 3, 0 < ![q₀, q₁, q₀ ⨯₃ q₁] i ⬝ᵥ ![a₀, a₁, a₂] i := by
  have h₀₁ : q₀ ⬝ᵥ q₁ = 0 := by
    have h1 : s₁ * (q₀ ⬝ᵥ q₁) = 0 := by
      rw [← smul_eq_mul, ← dotProduct_smul, ← hd₁, dotProduct_sub, dotProduct_smul, h₀₀,
        dotProduct_comm q₀ a₁]
      simp
    exact (mul_eq_zero.1 h1).resolve_left hs₁.ne'
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = a₁ ⬝ᵥ q₀ := ⟨_, rfl⟩
  have ha₁ : a₁ = s₁ • q₁ + t • q₀ := by
    rw [← hd₁, ht, sub_add_cancel]
  clear hd₁ ht
  subst hd₀ ha₁
  exact orthonormal_triangular_aux hs₀ hs₁ h₀₀ h₁₁ h₀₁ h

/-- Gram–Schmidt for three positively oriented vectors of `ℝ³`, with the explicit vectors: the
first vector normalised, and the normalised part of the second orthogonal to the first. -/
private theorem gramSchmidt_spec {a₀ a₁ a₂ : Fin 3 → ℝ} (h : 0 < a₀ ⬝ᵥ (a₁ ⨯₃ a₂))
    {q₀ b q₁ : Fin 3 → ℝ} (hq₀ : q₀ = (√(a₀ ⬝ᵥ a₀))⁻¹ • a₀) (hb : b = a₁ - (a₁ ⬝ᵥ q₀) • q₀)
    (hq₁ : q₁ = (√(b ⬝ᵥ b))⁻¹ • b) :
    0 < a₀ ⬝ᵥ a₀ ∧ 0 < b ⬝ᵥ b ∧
    (∀ i j : Fin 3, ![q₀, q₁, q₀ ⨯₃ q₁] i ⬝ᵥ ![q₀, q₁, q₀ ⨯₃ q₁] j = if i = j then 1 else 0) ∧
    (∀ i j : Fin 3, i < j → ![q₀, q₁, q₀ ⨯₃ q₁] j ⬝ᵥ ![a₀, a₁, a₂] i = 0) ∧
    ∀ i : Fin 3, 0 < ![q₀, q₁, q₀ ⨯₃ q₁] i ⬝ᵥ ![a₀, a₁, a₂] i := by
  have hpos : ∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < v ⬝ᵥ v := fun v hv =>
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))
      (Ne.symm (mt dotProduct_self_eq_zero.1 hv))
  have ha₀ : 0 < a₀ ⬝ᵥ a₀ := by
    refine hpos a₀ fun h0 => ?_
    rw [h0, zero_dotProduct] at h
    exact lt_irrefl _ h
  obtain ⟨hs₀, hd₀, h₀₀⟩ := normalize_spec ha₀
  rw [← hq₀] at hd₀ h₀₀
  have hb0 : 0 < b ⬝ᵥ b := by
    refine hpos b fun h0 => ?_
    have h1 : a₁ = ((a₁ ⬝ᵥ q₀) * (√(a₀ ⬝ᵥ a₀))⁻¹) • a₀ := by
      rw [← smul_smul, ← hq₀]
      exact sub_eq_zero.1 (hb.symm.trans h0)
    rw [h1, LinearMap.map_smul₂, dotProduct_smul, dot_self_cross, smul_zero] at h
    exact lt_irrefl _ h
  obtain ⟨hs₁, hd₁, h₁₁⟩ := normalize_spec hb0
  rw [← hq₁] at hd₁ h₁₁
  exact ⟨ha₀, hb0, gramSchmidt_aux hs₀ hs₁ hd₀ h₀₀ (hb.symm.trans hd₁) h₁₁ h⟩

end Vectors

section Coordinates

/-- The coordinates of a vector of `ℝ³` with respect to three orthonormal vectors have the same
sum of squares as the vector. -/
theorem dotProduct_coord_self_of_orthonormal {q : Fin 3 → Fin 3 → ℝ}
    (hq : ∀ i j, q i ⬝ᵥ q j = if i = j then 1 else 0) (n : Fin 3 → ℝ) :
    (fun j => q j ⬝ᵥ n) ⬝ᵥ (fun j => q j ⬝ᵥ n) = n ⬝ᵥ n := by
  have h1 : Matrix.of q * (Matrix.of q)ᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hq i j
  have h2 : (Matrix.of q)ᵀ * Matrix.of q = 1 := mul_eq_one_comm.1 h1
  have h3 : (fun j => q j ⬝ᵥ n) = Matrix.of q *ᵥ n := rfl
  rw [h3, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h2, one_mulVec]

/-- Let `q` be three orthonormal vectors of `ℝ³` and `a` three vectors whose matrix `q j ⬝ᵥ a i`
is triangular with positive diagonal.  If `n'` is a unit vector and the unit vector `n` is a
positive multiple of `∑ i, n' i • a i`, then the vector of the coordinates `q j ⬝ᵥ n` of `n` and
`n'` are not antipodal. -/
theorem one_add_dotProduct_coord_ne_zero_of_triangular {q a : Fin 3 → Fin 3 → ℝ}
    {n n' : Fin 3 → ℝ} {c : ℝ} (hq : ∀ i j, q i ⬝ᵥ q j = if i = j then 1 else 0)
    (hqa : ∀ i j, i < j → q j ⬝ᵥ a i = 0) (hpos : ∀ i, 0 < q i ⬝ᵥ a i)
    (hn' : n' ⬝ᵥ n' = 1) (hc : 0 < c) (hn : n = c • ∑ i, n' i • a i) (hn1 : n ⬝ᵥ n = 1) :
    1 + (fun j => q j ⬝ᵥ n) ⬝ᵥ n' ≠ 0 := by
  intro h0
  have hmm : (fun j => q j ⬝ᵥ n) ⬝ᵥ (fun j => q j ⬝ᵥ n) = 1 := by
    rw [dotProduct_coord_self_of_orthonormal hq, hn1]
  -- the two unit vectors are opposite
  have hsum : ((fun j => q j ⬝ᵥ n) + n') ⬝ᵥ ((fun j => q j ⬝ᵥ n) + n') = 0 := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hmm, hn',
      dotProduct_comm n' (fun j => q j ⬝ᵥ n)]
    linarith
  have hmn : (fun j => q j ⬝ᵥ n) + n' = 0 := dotProduct_self_eq_zero.1 hsum
  have hm : ∀ j, q j ⬝ᵥ n = -n' j := fun j => by
    have h1 : q j ⬝ᵥ n + n' j = 0 := congrFun hmn j
    linarith
  -- the coordinates of `n` through the triangular matrix
  have hmj : ∀ j, q j ⬝ᵥ n =
      c * (n' 0 * (q j ⬝ᵥ a 0) + n' 1 * (q j ⬝ᵥ a 1) + n' 2 * (q j ⬝ᵥ a 2)) := by
    intro j
    rw [hn, dotProduct_smul, Fin.sum_univ_three, dotProduct_add, dotProduct_add,
      dotProduct_smul, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul]
  have h2 : n' 2 = 0 := by
    have e := hmj 2
    rw [hm 2, hqa 0 2 (by decide), hqa 1 2 (by decide)] at e
    have h3 : n' 2 * (1 + c * (q 2 ⬝ᵥ a 2)) = 0 := by linear_combination -e
    exact (mul_eq_zero.1 h3).resolve_right (by nlinarith [mul_pos hc (hpos 2)])
  have h1 : n' 1 = 0 := by
    have e := hmj 1
    rw [hm 1, hqa 0 1 (by decide), h2] at e
    have h3 : n' 1 * (1 + c * (q 1 ⬝ᵥ a 1)) = 0 := by linear_combination -e
    exact (mul_eq_zero.1 h3).resolve_right (by nlinarith [mul_pos hc (hpos 1)])
  have h0' : n' 0 = 0 := by
    have e := hmj 0
    rw [hm 0, h1, h2] at e
    have h3 : n' 0 * (1 + c * (q 0 ⬝ᵥ a 0)) = 0 := by linear_combination -e
    exact (mul_eq_zero.1 h3).resolve_right (by nlinarith [mul_pos hc (hpos 0)])
  rw [dotProduct, Fin.sum_univ_three, h0', h1, h2] at hn'
  norm_num at hn'

end Coordinates

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The dot product of two smooth maps to `ℝ³` is smooth. -/
private theorem contMDiff_dotProduct_aux {u v : M → Fin 3 → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ u) (hv : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ v) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => u x ⬝ᵥ v x := by
  have hu' := contMDiff_pi_space.1 hu
  have hv' := contMDiff_pi_space.1 hv
  simp only [dotProduct, Fin.sum_univ_three]
  exact (((hu' 0).mul (hv' 0)).add ((hu' 1).mul (hv' 1))).add ((hu' 2).mul (hv' 2))

/-- The cross product of two smooth maps to `ℝ³` is smooth. -/
private theorem contMDiff_crossProduct_aux {u v : M → Fin 3 → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ u) (hv : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ v) :
    ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ fun x => u x ⨯₃ v x := by
  have hu' := contMDiff_pi_space.1 hu
  have hv' := contMDiff_pi_space.1 hv
  refine contMDiff_pi_space.2 fun i => ?_
  fin_cases i
  · simpa [cross_apply] using ((hu' 1).mul (hv' 2)).sub ((hu' 2).mul (hv' 1))
  · simpa [cross_apply] using ((hu' 2).mul (hv' 0)).sub ((hu' 0).mul (hv' 2))
  · simpa [cross_apply] using ((hu' 0).mul (hv' 1)).sub ((hu' 1).mul (hv' 0))

/-- The normalisation of a smooth map to `ℝ³` without zeros is smooth. -/
private theorem contMDiff_normalize_aux {g : M → Fin 3 → ℝ}
    (hg : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ g) (h0 : ∀ x, 0 < g x ⬝ᵥ g x) :
    ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ fun x => (√(g x ⬝ᵥ g x))⁻¹ • g x := by
  have hd := contMDiff_dotProduct_aux I hg hg
  have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => (√(g x ⬝ᵥ g x))⁻¹ := fun x =>
    ContDiffAt.comp_contMDiffAt (g := fun t : ℝ => (√t)⁻¹) (f := fun x => g x ⬝ᵥ g x) (x := x)
      ((Real.contDiffAt_sqrt (h0 x).ne').inv (Real.sqrt_ne_zero'.2 (h0 x))) (hd x)
  exact hs.smul hg

/-- Smooth Gram–Schmidt orthonormalisation in dimension three: three smooth maps `a 0`, `a 1`,
`a 2` from a manifold to `ℝ³`, positively oriented at every point, have a smooth positively
oriented orthonormal frame `q 0`, `q 1`, `q 2 = q 0 ⨯₃ q 1` in which their matrix `q j ⬝ᵥ a i`
is triangular with positive diagonal. -/
theorem exists_contMDiff_orthonormal_triangular {a : Fin 3 → M → Fin 3 → ℝ}
    (ha : ∀ i, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (a i))
    (hdet : ∀ x, 0 < a 0 x ⬝ᵥ (a 1 x ⨯₃ a 2 x)) :
    ∃ q : Fin 3 → M → Fin 3 → ℝ, (∀ i, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (q i)) ∧
      (∀ x i j, q i x ⬝ᵥ q j x = if i = j then 1 else 0) ∧
      (∀ x, q 0 x ⨯₃ q 1 x = q 2 x) ∧
      (∀ x i j, i < j → q j x ⬝ᵥ a i x = 0) ∧
      (∀ x i, 0 < q i x ⬝ᵥ a i x) ∧
      ∀ x, q 0 x ⬝ᵥ (q 1 x ⨯₃ q 2 x) = 1 := by
  set q₀ : M → Fin 3 → ℝ := fun x => (√(a 0 x ⬝ᵥ a 0 x))⁻¹ • a 0 x with hq₀
  set b : M → Fin 3 → ℝ := fun x => a 1 x - (a 1 x ⬝ᵥ q₀ x) • q₀ x with hb
  set q₁ : M → Fin 3 → ℝ := fun x => (√(b x ⬝ᵥ b x))⁻¹ • b x with hq₁
  have hspec := fun x =>
    gramSchmidt_spec (hdet x) (q₀ := q₀ x) (b := b x) (q₁ := q₁ x) rfl rfl rfl
  have hq₀s : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q₀ :=
    contMDiff_normalize_aux I (ha 0) fun x => (hspec x).1
  have hbs : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ b :=
    (ha 1).sub ((contMDiff_dotProduct_aux I (ha 1) hq₀s).smul hq₀s)
  have hq₁s : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q₁ :=
    contMDiff_normalize_aux I hbs fun x => (hspec x).2.1
  have hq₂s : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ fun x => q₀ x ⨯₃ q₁ x :=
    contMDiff_crossProduct_aux I hq₀s hq₁s
  have hcol : ∀ x (i : Fin 3), ![a 0 x, a 1 x, a 2 x] i = a i x := by
    intro x i
    fin_cases i <;> rfl
  refine ⟨fun i x => ![q₀ x, q₁ x, q₀ x ⨯₃ q₁ x] i, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hq₀s
    · exact hq₁s
    · exact hq₂s
  · intro x i j
    exact (hspec x).2.2.1 i j
  · intro x
    rfl
  · intro x i j hij
    have h1 := (hspec x).2.2.2.1 i j hij
    rwa [hcol] at h1
  · intro x i
    have h1 := (hspec x).2.2.2.2 i
    rwa [hcol] at h1
  · intro x
    have h22 : (q₀ x ⨯₃ q₁ x) ⬝ᵥ (q₀ x ⨯₃ q₁ x) = 1 := (hspec x).2.2.1 2 2
    show q₀ x ⬝ᵥ (q₁ x ⨯₃ (q₀ x ⨯₃ q₁ x)) = 1
    rw [triple_product_permutation, triple_product_permutation]
    exact h22

end Manifold
