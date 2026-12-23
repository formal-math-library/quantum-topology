import Canon.Lemmas.UnitaryApprox.Frobenius

/-!
# The commutator of two unitary matrices near the identity

Let `a`, `b` be unitary complex matrices with `a - 1` within `η * u` of `u • A₀` and `b - 1`
within `η * v` of `v • B₀` in the Frobenius norm, where `A₀` and `B₀` have Frobenius norm at most
`K`. Then the group commutator `a * b * star a * star b` (for unitary matrices `star` is the
inverse) is the identity plus `u * v` times the Lie bracket `A₀ * B₀ - B₀ * A₀`, up to an error of
Frobenius norm at most `((4 * K + 2 * η) * η + 2 * K ^ 2 * (K + η) * (u + v)) * (u * v)`
(`norm_commutator_sub_le`).

The proof uses the identity `a * b * star a * star b - 1 =
((a - 1) * (b - 1) - (b - 1) * (a - 1)) * (star a * star b)`
(`commutator_sub_one_eq`) and the invariance of the Frobenius norm under unitary factors.
-/

open Matrix

namespace UnitaryApprox

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For unitary matrices `a`, `b` the group commutator minus the identity is the ring commutator
of `a - 1` and `b - 1`, times the unitary matrix `star a * star b`. -/
theorem commutator_sub_one_eq {a b : Matrix n n ℂ} (ha : a ∈ Matrix.unitaryGroup n ℂ)
    (hb : b ∈ Matrix.unitaryGroup n ℂ) :
    a * b * star a * star b - 1 =
      ((a - 1) * (b - 1) - (b - 1) * (a - 1)) * (star a * star b) := by
  have h1 : b * a * (star a * star b) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc a, Matrix.mem_unitaryGroup_iff.1 ha, Matrix.one_mul,
      Matrix.mem_unitaryGroup_iff.1 hb]
  have h2 : (a - 1) * (b - 1) - (b - 1) * (a - 1) = a * b - b * a := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul]
    abel
  rw [h2, Matrix.sub_mul, h1, ← Matrix.mul_assoc]

section Frobenius

open scoped Matrix.Norms.Frobenius

/-- **The commutator estimate.** If the unitary matrices `a`, `b` have `a - 1` within `η * u`
of `u • A₀` and `b - 1` within `η * v` of `v • B₀`, and `A₀`, `B₀` have norm at most `K`, then
`a * b * star a * star b - 1` is within
`((4 * K + 2 * η) * η + 2 * K ^ 2 * (K + η) * (u + v)) * (u * v)` of
`(u * v) • (A₀ * B₀ - B₀ * A₀)`. All norms are Frobenius norms. -/
theorem norm_commutator_sub_le {a b A₀ B₀ : Matrix n n ℂ} (ha : a ∈ Matrix.unitaryGroup n ℂ)
    (hb : b ∈ Matrix.unitaryGroup n ℂ) {u v η K : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hη : 0 ≤ η)
    (hA : ‖A₀‖ ≤ K) (hB : ‖B₀‖ ≤ K)
    (hau : ‖a - 1 - (u : ℂ) • A₀‖ ≤ η * u) (hbv : ‖b - 1 - (v : ℂ) • B₀‖ ≤ η * v) :
    ‖a * b * star a * star b - 1 - ((u * v : ℝ) : ℂ) • (A₀ * B₀ - B₀ * A₀)‖ ≤
      ((4 * K + 2 * η) * η + 2 * K ^ 2 * (K + η) * (u + v)) * (u * v) := by
  have hK : 0 ≤ K := (norm_nonneg A₀).trans hA
  set Ea : Matrix n n ℂ := a - 1 - (u : ℂ) • A₀ with hEa
  set Eb : Matrix n n ℂ := b - 1 - (v : ℂ) • B₀ with hEb
  have hP : a - 1 = (u : ℂ) • A₀ + Ea := by rw [hEa]; abel
  have hQ : b - 1 = (v : ℂ) • B₀ + Eb := by rw [hEb]; abel
  have hsa : star a ∈ Matrix.unitaryGroup n ℂ := Unitary.star_mem ha
  have hsb : star b ∈ Matrix.unitaryGroup n ℂ := Unitary.star_mem hb
  have hW : star a * star b ∈ Matrix.unitaryGroup n ℂ := mul_mem hsa hsb
  have hnu : ‖(u : ℂ) • A₀‖ ≤ u * K := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hu]
    exact mul_le_mul_of_nonneg_left hA hu
  have hnv : ‖(v : ℂ) • B₀‖ ≤ v * K := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hv]
    exact mul_le_mul_of_nonneg_left hB hv
  have hnP : ‖a - 1‖ ≤ (K + η) * u := by
    rw [hP]
    refine (norm_add_le _ _).trans ?_
    linarith
  have hnQ : ‖b - 1‖ ≤ (K + η) * v := by
    rw [hQ]
    refine (norm_add_le _ _).trans ?_
    linarith
  -- the distance of the unitary factor from the identity
  have hW1 : ‖star a * star b - 1‖ ≤ (K + η) * (u + v) := by
    have h1 : star a * star b - 1 = star a * star (b - 1) + star (a - 1) := by
      rw [star_sub, star_sub, star_one, Matrix.mul_sub, Matrix.mul_one]
      abel
    have h2 : ‖star a * star (b - 1)‖ = ‖b - 1‖ := by
      rw [frobenius_norm_unitary_mul hsa, norm_star]
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [h2, norm_star]
    linarith
  -- the ring commutator of `a - 1` and `b - 1`
  have hring : (a - 1) * (b - 1) - (b - 1) * (a - 1) - ((u * v : ℝ) : ℂ) • (A₀ * B₀ - B₀ * A₀) =
      ((u : ℂ) • A₀ * Eb - Eb * (u : ℂ) • A₀) + (Ea * (v : ℂ) • B₀ - (v : ℂ) • B₀ * Ea) +
        (Ea * Eb - Eb * Ea) := by
    rw [hP, hQ]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Complex.ofReal_mul]
    module
  have hbr : ‖(a - 1) * (b - 1) - (b - 1) * (a - 1) - ((u * v : ℝ) : ℂ) • (A₀ * B₀ - B₀ * A₀)‖ ≤
      (4 * K + 2 * η) * η * (u * v) := by
    have h1 : ‖(u : ℂ) • A₀ * Eb - Eb * (u : ℂ) • A₀‖ ≤ 2 * ((u * K) * (η * v)) := by
      refine (norm_sub_le _ _).trans ?_
      have h2 := (Matrix.frobenius_norm_mul ((u : ℂ) • A₀) Eb).trans
        (mul_le_mul hnu hbv (norm_nonneg _) (by positivity))
      have h3 := (Matrix.frobenius_norm_mul Eb ((u : ℂ) • A₀)).trans
        (mul_le_mul hbv hnu (norm_nonneg _) (by positivity))
      linarith
    have h4 : ‖Ea * (v : ℂ) • B₀ - (v : ℂ) • B₀ * Ea‖ ≤ 2 * ((η * u) * (v * K)) := by
      refine (norm_sub_le _ _).trans ?_
      have h2 := (Matrix.frobenius_norm_mul Ea ((v : ℂ) • B₀)).trans
        (mul_le_mul hau hnv (norm_nonneg _) (by positivity))
      have h3 := (Matrix.frobenius_norm_mul ((v : ℂ) • B₀) Ea).trans
        (mul_le_mul hnv hau (norm_nonneg _) (by positivity))
      linarith
    have h5 : ‖Ea * Eb - Eb * Ea‖ ≤ 2 * ((η * u) * (η * v)) := by
      refine (norm_sub_le _ _).trans ?_
      have h2 := (Matrix.frobenius_norm_mul Ea Eb).trans
        (mul_le_mul hau hbv (norm_nonneg _) (by positivity))
      have h3 := (Matrix.frobenius_norm_mul Eb Ea).trans
        (mul_le_mul hbv hau (norm_nonneg _) (by positivity))
      linarith
    rw [hring]
    refine (norm_add_le _ _).trans ?_
    have h6 := norm_add_le ((u : ℂ) • A₀ * Eb - Eb * (u : ℂ) • A₀)
      (Ea * (v : ℂ) • B₀ - (v : ℂ) • B₀ * Ea)
    nlinarith
  -- the Lie bracket term
  have hLie : ‖((u * v : ℝ) : ℂ) • (A₀ * B₀ - B₀ * A₀)‖ ≤ (u * v) * (2 * K ^ 2) := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hu hv)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hu hv)
    refine (norm_sub_le _ _).trans ?_
    have h2 := (Matrix.frobenius_norm_mul A₀ B₀).trans (mul_le_mul hA hB (norm_nonneg _) hK)
    have h3 := (Matrix.frobenius_norm_mul B₀ A₀).trans (mul_le_mul hB hA (norm_nonneg _) hK)
    nlinarith
  have hsplit : a * b * star a * star b - 1 - ((u * v : ℝ) : ℂ) • (A₀ * B₀ - B₀ * A₀) =
      ((a - 1) * (b - 1) - (b - 1) * (a - 1) - ((u * v : ℝ) : ℂ) • (A₀ * B₀ - B₀ * A₀)) *
          (star a * star b) +
        ((u * v : ℝ) : ℂ) • (A₀ * B₀ - B₀ * A₀) * (star a * star b - 1) := by
    rw [commutator_sub_one_eq ha hb]
    generalize (a - 1) * (b - 1) - (b - 1) * (a - 1) = X
    generalize ((u * v : ℝ) : ℂ) • (A₀ * B₀ - B₀ * A₀) = L
    generalize star a * star b = W
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one]
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [frobenius_norm_mul_unitary _ hW]
  have h7 := (Matrix.frobenius_norm_mul (((u * v : ℝ) : ℂ) • (A₀ * B₀ - B₀ * A₀))
    (star a * star b - 1)).trans (mul_le_mul hLie hW1 (norm_nonneg _) (by positivity))
  nlinarith

end Frobenius

end UnitaryApprox
