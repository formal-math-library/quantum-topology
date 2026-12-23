/-
The limit current of solutions and the energy of their velocity.
-/
import Canon.Lemmas.SeibergWitten.LargeField.WindingTime
import Canon.Lemmas.SeibergWitten.MovingPath.LargeSequence
import Canon.Lemmas.SeibergWitten.MovingPath.ZeroFormPositive

/-!
# The limit current and the energy of the velocity

Let `X` be a field of vectors that are not far from multiples of the field `F` of the equations. The
two-form of the zeros of a solution on the planes orthogonal to `X` is bounded from below by the
square of the velocity of the solution. So the limit current of large solutions is bounded from
below by the energy of their velocities.

## Main results

* `SeibergWitten.MovingPath.exists_neg_le_dotProduct_ofForm`: the estimate at a point.
* `SeibergWitten.MovingPath.IsLargeSequence.neg_le_apply`: the estimate for the limit current.
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.MovingPath

section Algebra

variable {v X : Fin 3 → ℝ}

/-- The sum of a square and a multiple of another square. -/
theorem mul_le_add_of_sq_le {b m s k Λ : ℝ} (hb : b ^ 2 ≤ k * s) (hk : 0 ≤ k)
    (hs : 0 ≤ s) (hΛ : 0 < Λ) : b * m ≤ Λ * s + k * m ^ 2 / (4 * Λ) := by
  have h1 : 0 ≤ Λ * s := mul_nonneg hΛ.le hs
  have h2 : 0 ≤ k * m ^ 2 / (4 * Λ) := by positivity
  refine (abs_le_of_sq_le_sq' ?_ (add_nonneg h1 h2)).2
  have h3 : (b * m) ^ 2 ≤ 4 * ((Λ * s) * (k * m ^ 2 / (4 * Λ))) := by
    have h4 : 4 * ((Λ * s) * (k * m ^ 2 / (4 * Λ))) = (k * s) * m ^ 2 := by
      field_simp
    rw [h4, mul_pow]
    exact mul_le_mul_of_nonneg_right hb (sq_nonneg m)
  linarith [sq_nonneg (Λ * s - k * m ^ 2 / (4 * Λ))]

theorem dotProduct_add_nonneg {k ε : ℝ} (hk : 0 ≤ k) (hε : 0 ≤ ε)
    (hX : X ⬝ᵥ X ≤ k * (X ⬝ᵥ v + ε)) : 0 ≤ X ⬝ᵥ v + ε := by
  have h1 : 0 ≤ X ⬝ᵥ X := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rcases hk.eq_or_lt with rfl | hk
  · rw [dotProduct_self_eq_zero.1 (le_antisymm (by simpa using hX) h1)]
    simpa using hε
  · exact nonneg_of_mul_nonneg_right (h1.trans hX) hk

/-- The area form of a complex linear map on a vector that is not far from a multiple of `v`. -/
theorem neg_le_inner_sub_inner (hv : v ⬝ᵥ v = 1) (A : ℍ[ℝ]) {k ε : ℝ} (hk : 0 ≤ k) (hε : 0 ≤ ε)
    (hX : X ⬝ᵥ X ≤ k * (X ⬝ᵥ v + ε)) :
    -(k * (A.re ^ 2 + ⟪A, imQ v⟫ ^ 2) / 2 + 2 * ‖A‖ ^ 2 * ε) ≤
      ⟪imQ X, imQ v * A * star A⟫ - ⟪imQ X, star A * (imQ v * A)⟫ := by
  set α := alphaPart v v A
  set β := betaPart v v A with hβ
  have h1 : α + β = A := alphaPart_add_betaPart v v A
  have h2 : ‖A‖ ^ 2 = ‖α‖ ^ 2 + ‖β‖ ^ 2 := norm_sq_eq hv hv
  have h3 : ‖α‖ ^ 2 = A.re ^ 2 + ⟪A, imQ v⟫ ^ 2 := by
    have h4 : imQ v * A - A * imQ v = (2 : ℝ) • (imQ v * β) := by
      rw [hβ, betaPart, mul_smul_comm, smul_smul, mul_add, ← mul_assoc, ← mul_assoc,
        imQ_mul_self_of_dotProduct_self hv]
      norm_num
      exact sub_eq_add_neg _ _
    have h5 := (norm_sq_eq_add_commutator hv A).2
    rw [h4, norm_smul, norm_mul, norm_imQ hv] at h5
    norm_num at h5
    linarith
  have h4 (q : ℍ[ℝ]) : star q * q = ((‖q‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, sq]
  have h5 : imQ v * A * star A = ‖A‖ ^ 2 • imQ v := by
    rw [mul_assoc, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq,
      Quaternion.mul_coe_eq_smul]
  have h6 : star A * (imQ v * A) = (‖α‖ ^ 2 - ‖β‖ ^ 2) • imQ v +
      (star α * (imQ v * β) + star β * (imQ v * α)) := by
    have e1 : star α * (imQ v * α) = ‖α‖ ^ 2 • imQ v := by
      rw [imQ_mul_alphaPart hv hv, ← mul_assoc, h4, Quaternion.coe_mul_eq_smul]
    have e2 : star β * (imQ v * β) = -(‖β‖ ^ 2 • imQ v) := by
      rw [imQ_mul_betaPart hv hv, mul_neg, ← mul_assoc, h4, Quaternion.coe_mul_eq_smul]
    rw [← h1, star_add, mul_add, add_mul, mul_add, mul_add, e1, e2]
    module
  have h7 : |⟪imQ X, star α * (imQ v * β) + star β * (imQ v * α)⟫| ≤
      2 * (‖imQ X‖ * (‖β‖ * ‖α‖)) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have e1 := norm_add_le (star α * (imQ v * β)) (star β * (imQ v * α))
    simp only [norm_mul, norm_star, norm_imQ hv, one_mul] at e1
    have e2 := mul_le_mul_of_nonneg_left e1 (norm_nonneg (imQ X))
    linarith
  have h8 : ⟪imQ X, imQ v⟫ = X ⬝ᵥ v := inner_imQ X v
  have h9 : (‖imQ X‖ * ‖β‖) ^ 2 ≤ k * ((X ⬝ᵥ v + ε) * ‖β‖ ^ 2) := by
    rw [mul_pow, norm_imQ_sq, ← mul_assoc]
    gcongr
  have h10 := mul_le_add_of_sq_le (m := ‖α‖) (Λ := 1) h9 hk
    (mul_nonneg (dotProduct_add_nonneg hk hε hX) (sq_nonneg _)) one_pos
  have h11 := mul_nonneg hε (sq_nonneg ‖α‖)
  rw [h5, h6, inner_add_right, real_inner_smul_right, real_inner_smul_right, h8, h2, ← h3]
  linarith [(abs_le.1 h7).2]

/-- The area form of a nearly complex linear map on a vector that is not far from a multiple of `v`:
it is bounded by the derivative in the time. -/
theorem neg_le_dotProduct_im (hv : v ⬝ᵥ v = 1) {a : Option (Fin 3) → ℂ} {M K k ε : ℝ}
    (hM : ∀ ξ : ℍ[ℝ], ‖∑ i, ⟪ξ, pathUnit i⟫ • a i‖ ≤ M * ‖ξ‖)
    (hK : ∀ ξ : ℍ[ℝ], ‖∑ i, ⟪imQ v * ξ, pathUnit i⟫ • a i - I * ∑ i, ⟪ξ, pathUnit i⟫ • a i‖ ≤
      K * ‖ξ‖) (hk : 0 ≤ k) (hε : 0 ≤ ε) (hX : X ⬝ᵥ X ≤ k * (X ⬝ᵥ v + ε)) :
    -(k * (‖a none‖ ^ 2 + K ^ 2) / 2 + M ^ 2 * ε + M * K * ‖imQ X‖) ≤
      X ⬝ᵥ fun k => (conj (a (some (k + 1))) * a (some (k + 2))).im := by
  have h1 := two_mul_dotProduct_im_add X 0 a
  obtain ⟨h2, h3⟩ := norm_sum_smul_pathUnit_le hM hK
  have h4 : (∑ i, (a i).re • pathUnit i).re = (a none).re := by
    simp [Fintype.sum_option, Fin.sum_univ_three, pathUnit, imQ_re]
  have h5 : (∑ i, (a i).im • pathUnit i).re = (a none).im := by
    simp [Fintype.sum_option, Fin.sum_univ_three, pathUnit, imQ_re]
  set A := ∑ i, (a i).re • pathUnit i
  set B := ∑ i, (a i).im • pathUnit i
  rw [zero_dotProduct, add_zero, add_zero, sub_zero] at h1
  have h6 := neg_le_inner_sub_inner hv A hk hε hX
  have h7 : |(a none).im + ⟪A, imQ v⟫| ≤ K := by
    have e1 : (a none).im + ⟪A, imQ v⟫ = ⟪B - imQ v * A, 1⟫ := by
      rw [inner_sub_left, inner_imQ_mul, mul_one, sub_neg_eq_add, ← h5]
      simp [Quaternion.inner_def]
    rw [e1]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rwa [norm_one, mul_one]
  have h8 : A.re ^ 2 + ⟪A, imQ v⟫ ^ 2 ≤ 2 * (‖a none‖ ^ 2 + K ^ 2) := by
    rw [h4, ← normSq_eq_norm_sq, normSq_apply]
    have e1 := sq_le_sq' (abs_le.1 h7).1 (abs_le.1 h7).2
    linarith [sq_nonneg (a none).re, sq_nonneg (2 * (a none).im + ⟪A, imQ v⟫)]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans h2
  have h9 (C : ℍ[ℝ]) (hC : ‖C‖ ≤ M * K) : |⟪imQ X, C⟫| ≤ M * K * ‖imQ X‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hC (norm_nonneg _)
  have h10 := h9 ((B - imQ v * A) * star A) (by
    rw [norm_mul, norm_star, mul_comm]
    exact mul_le_mul h2 h3 (norm_nonneg _) hM0)
  have h11 := h9 (star A * (B - imQ v * A)) (by
    rw [norm_mul, norm_star]
    exact mul_le_mul h2 h3 (norm_nonneg _) hM0)
  rw [sub_mul, inner_sub_right] at h10
  rw [mul_sub, inner_sub_right] at h11
  have h12 := mul_le_mul_of_nonneg_left h8 hk
  have h13 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h2 2) hε
  linarith [(abs_le.1 h10).1, (abs_le.1 h11).2]

/-- The curvature of a solution on a vector that is not far from a multiple of `v`: it is bounded by
the derivative `a` of the connection in the time. -/
theorem dotProduct_le_of_curvature (hv : v ⬝ᵥ v = 1) {a b f : Fin 3 → ℝ} {E T Λ k ε : ℝ}
    (hf : ∀ i, |f i - b i / 2| ≤ E)
    (hT : ‖imQ (a + b) * imQ v - imQ v * imQ (a + b)‖ ≤ T) (hp : ⟪imQ (a + b), imQ v⟫ ≤ -Λ)
    (hp' : -Λ - T ≤ ⟪imQ (a + b), imQ v⟫) (hΛ : 0 < Λ) (hk : 0 ≤ k) (hε : 0 ≤ ε)
    (hX : X ⬝ᵥ X ≤ k * (X ⬝ᵥ v + ε)) :
    X ⬝ᵥ f ≤ (Λ * ε + k * (a ⬝ᵥ a) / (4 * Λ)) / 2 + T * ‖imQ X‖ + 3 * E * ‖X‖ := by
  have h1 : X ⬝ᵥ f ≤ X ⬝ᵥ b / 2 + 3 * E * ‖X‖ := by
    have e1 (i : Fin 3) : X i * f i ≤ X i * b i / 2 + E * ‖X‖ := by
      have e2 := mul_le_mul (norm_le_pi_norm X i) (hf i) (abs_nonneg _) (norm_nonneg X)
      rw [Real.norm_eq_abs, ← abs_mul] at e2
      linarith [(abs_le.1 e2).2]
    simp only [dotProduct, Fin.sum_univ_three]
    linarith [e1 0, e1 1, e1 2]
  have h2 := (abs_real_inner_le_norm (imQ X) (imQ (a + b) + Λ • imQ v)).trans
    (mul_le_mul_of_nonneg_left (norm_imQ_add_smul_le hv hT hp hp') (norm_nonneg _))
  have h3 := (abs_real_inner_le_norm (imQ X) (imQ a)).trans
    (mul_le_add_of_sq_le ((norm_imQ_sq X).trans_le hX) hk (dotProduct_add_nonneg hk hε hX) hΛ)
  rw [inner_add_right, real_inner_smul_right, imQ_add, inner_add_right, inner_imQ, inner_imQ,
    inner_imQ] at h2
  rw [inner_imQ, norm_imQ_sq] at h3
  change |X ⬝ᵥ a + X ⬝ᵥ b + Λ * (X ⬝ᵥ v)| ≤ _ at h2
  change |X ⬝ᵥ a| ≤ _ at h3
  linarith [(abs_le.1 h2).2, (abs_le.1 h3).1]

end Algebra

section Point

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hn in
/-- The derivative in the time of the part along the vacuum. -/
theorem exists_mul_norm_vacuumDeriv_sq_le (D κ : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ l v r z t y q, 1 ≤ r → IsFieldAt e D l v t y → IsBoundedAt he u l v κ r z t y →
    ‖q‖ = 1 →
    imQ (v t y) * q = q * imQ (direction he u y) →
      l t y * ‖vacuumDeriv he u l v z q none t y‖ ^ 2 ≤
        8 * ‖deriv (fun s => (z s).2 y) t‖ ^ 2 + C := by
  set N := ‖imQCLM‖
  have hN : 0 ≤ N := imQCLM.opNorm_nonneg
  refine ⟨2 * ((N * |D| + D ^ 2 / 2) * (|D| + |κ| + 1)) ^ 2, by positivity,
    fun l v r z t y q hr hv hz hq1 hq => ?_⟩
  obtain ⟨hD, hl, hlD⟩ := hv.length_bounds
  have hκ := hz.nonneg
  have hv1 := hv.eventually_dotProduct_self.self_of_nhds
  have hsl : 0 < √(l t y) := Real.sqrt_pos.2 hl
  rw [abs_of_nonneg hκ, abs_of_nonneg (by linarith : 0 ≤ D)]
  set φ' := deriv (fun s => (z s).2 y) t
  have h1 : ‖(z t).2 y‖ ≤ D + κ + 1 := by
    have e1 := hz.defect_nonneg
    have e2 : κ / r ≤ κ := div_le_self hκ hr
    rw [defect] at e1
    linarith [sq_nonneg (‖(z t).2 y‖ - 1)]
  have h2 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → Y → V}
      (hf : derivSize e 3 f t y ≤ D) : ‖deriv (fun s => f s y) t‖ ≤ D :=
    ((norm_le_derivSize (e := e) 2 (pathDeriv e none f) t y).trans
      (derivSize_pathDeriv_le 2 f none t y)).trans hf
  have h3 : covariantPath he u (fun t => (z t).1) none (alphaField he u v z) t y =
      alphaPart (v t y) (direction he u y) φ' -
        (1 / 2 : ℝ) • (imQ (deriv (fun s => v s y) t) * (z t).2 y * imQ (direction he u y)) := by
    have e1 := (IsSmoothFunctionFamily.differentiableAt (u := fun t => (z t).2) hz.smooth.2
      y t).hasDerivAt
    have e2 := imQCLM.hasFDerivAt.comp_hasDerivAt t
      (hv.smooth_direction.differentiableAt y t).hasDerivAt
    rw [covariantPath_none, alphaPart, ← smul_sub]
    refine (HasDerivAt.deriv ((e1.sub ((e2.mul e1).mul_const (imQ (direction he u y)))).const_smul
      (1 / 2 : ℝ))).trans ?_
    rw [add_mul, add_comm, ← sub_sub]
    rfl
  have h4 : ‖covariantPath he u (fun t => (z t).1) none (alphaField he u v z) t y‖ ≤
      ‖φ'‖ + N * D * (D + κ + 1) / 2 := by
    have e1 := mul_le_mul ((imQCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (h2 hv.derivSize_direction_le) hN)) h1 (norm_nonneg _) (by positivity)
    rw [h3]
    refine (norm_sub_le _ _).trans (add_le_add (norm_alphaPart_le hv1 (hn y) φ') ?_)
    rw [norm_smul, norm_mul, norm_mul, norm_imQ (hn y), mul_one, Real.norm_of_nonneg (by norm_num)]
    rw [imQCLM_apply] at e1
    linarith
  have h5 : √(l t y) * ‖vacuumDeriv he u l v z q none t y‖ ≤
      2 * ‖φ'‖ + (N * D + D ^ 2 / 2) * (D + κ + 1) := by
    have e1 : √(l t y) * ‖spinorInner (direction he u y) ((z t).2 y) q / √(l t y)‖ ≤ D + κ + 1 := by
      have e2 := norm_fieldCoordinate (l := l) (v := v) (z := z) (Φ := fun _ => (t, y))
        (q := fun _ => q) (p := 0) hn hv1 hq1 hq
      rw [fieldCoordinate] at e2
      rw [e2, mul_div_cancel₀ _ hsl.ne']
      exact (norm_alphaPart_le hv1 (hn y) _).trans h1
    have e2 : √(l t y) * ‖spinorInner (direction he u y) (covariantPath he u (fun t => (z t).1) none
        (alphaField he u v z) t y) q / √(l t y)‖ ≤ 2 * (‖φ'‖ + N * D * (D + κ + 1) / 2) := by
      rw [norm_div, norm_real, Real.norm_of_nonneg hsl.le, mul_div_cancel₀ _ hsl.ne']
      exact (norm_spinorInner_le (hn y) _ hq1).trans (by linarith)
    have e3 : ‖((pathDeriv e none l t y / (2 * l t y) : ℝ) : ℂ)‖ ≤ D ^ 2 / 2 := by
      rw [norm_real, norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * l t y),
        div_le_iff₀ (by positivity)]
      have e4 := mul_le_mul_of_nonneg_left hv.one_le (by linarith : 0 ≤ D)
      have e5 : ‖pathDeriv e none l t y‖ ≤ D := h2 hv.derivSize_length_le
      linarith
    have e4 := mul_le_mul e3 e1 (by positivity) (by positivity)
    have e5 := mul_le_mul_of_nonneg_left (norm_sub_le (spinorInner (direction he u y)
      (covariantPath he u (fun t => (z t).1) none (alphaField he u v z) t y) q / √(l t y))
        ((pathDeriv e none l t y / (2 * l t y) : ℝ) *
          (spinorInner (direction he u y) ((z t).2 y) q / √(l t y)))) hsl.le
    rw [norm_mul ((_ : ℝ) : ℂ)] at e5
    rw [vacuumDeriv]
    linarith
  have h6 := pow_le_pow_left₀ (by positivity) h5 2
  rw [mul_pow, Real.sq_sqrt hl.le] at h6
  linarith [sq_nonneg (2 * ‖φ'‖ - (N * D + D ^ 2 / 2) * (D + κ + 1))]

include hdir hn in
/-- **The two-form of the zeros and the velocity.** -/
theorem exists_neg_le_dotProduct_ofForm [CompactSpace Y] [T2Space Y] (D κ : ℝ) : ∃ C, 1 ≤ C ∧
    ∀ l v r z τ t y, C ≤ r → IsFieldAt e D l v t y → IsBoundedAt he u l v κ r z t y →
      IsZeroForm he u (fun t y => l t y • v t y) z τ → ∀ (X : Fin 3 → ℝ) (K ε : ℝ), 0 ≤ K → 0 ≤ ε →
        X ⬝ᵥ X ≤ K * (X ⬝ᵥ (l t y • v t y) + ε) →
          -(K * (24 * ((∑ k, deriv (fun s => (z s).1 y k) t ^ 2) / r +
              ‖deriv (fun s => (z s).2 y) t‖ ^ 2)) +
            C * (K + ‖X‖ * √r + ε * r) * |defect l z t y|) ≤ X ⬝ᵥ (PathForm.ofForm e τ).2 t y := by
  by_cases hDκ : 1 ≤ D ∧ 0 ≤ κ
  swap
  · exact ⟨1, le_rfl, fun l v r z τ t y _ hv hz =>
      absurd ⟨hv.length_bounds.1, hz.nonneg⟩ hDκ⟩
  obtain ⟨hD, hκ⟩ := hDκ
  obtain ⟨Q, hQ0, hQ⟩ := exists_ofForm_eq (he := he) hdir hn
  obtain ⟨S, hS1, hS⟩ := exists_point_bounds (he := he) hn D κ
  obtain ⟨B, hB0, hB⟩ := exists_norm_sum_smul_vacuumDeriv_le (he := he) hdir hn D κ
  obtain ⟨C₁, hC₁, h₁⟩ := exists_mul_norm_vacuumDeriv_sq_le (he := he) hn D κ
  set N := ‖imQCLM‖
  have hN0 : 0 ≤ N := imQCLM.opNorm_nonneg
  set E := Q * (1 + D ^ 2)
  have hE0 : 0 ≤ E := by positivity
  have hS0 : 0 ≤ S := by linarith
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = 3 * C₁ + 3 * D * B ^ 2 + 6 * B ^ 2 * D + 1 + 6 * B ^ 2 * N + S * N +
    3 * E := ⟨_, rfl⟩
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  refine ⟨S + 8 * D * κ * (D + κ) + 8 * D * C₂,
    le_add_of_le_of_nonneg (le_add_of_le_of_nonneg hS1 (by positivity)) (by positivity), ?_⟩
  intro l v r z τ t y hr hv hz hτ X K ε hK hε hX
  obtain ⟨-, hl, hlD⟩ := hv.length_bounds
  have hv1 := hv.eventually_dotProduct_self.self_of_nhds
  have hrS : S ≤ r := by
    have : 0 ≤ 8 * D * κ * (D + κ) + 8 * D * C₂ := by positivity
    linarith
  have hr1 : 1 ≤ r := hS1.trans hrS
  have hr0 : 0 < r := by linarith
  have hs1 : 1 ≤ √r := Real.one_le_sqrt.2 hr1
  have hsl : 0 < √(l t y) := Real.sqrt_pos.2 hl
  obtain ⟨q, c, a, R, hq1, hq, hc, ha, hR, hk⟩ := hQ l v z τ t y hv.smooth_length
    hv.smooth_direction hz.smooth hv.eventually_dotProduct_self hl hτ
  obtain ⟨k1, -, -, k4, k5, k6, -⟩ := hS r hrS l v z t y hv hz _ _ rfl rfl
  have ha' : a = fun i => vacuumDeriv he u l v z q i t y := by
    funext i
    rw [ha, hc, vacuumDeriv]
  have hc1 : ‖c‖ ^ 2 = ‖alphaField he u v z t y‖ ^ 2 / l t y := by
    have e1 := norm_fieldCoordinate (l := l) (v := v) (z := z) (Φ := fun _ => (t, y))
      (q := fun _ => q) (p := 0) hn hv1 hq1 hq
    rw [fieldCoordinate] at e1
    rw [hc, e1, div_pow, Real.sq_sqrt hl.le]
  have hrest : 0 ≤ K * (24 * ((∑ k, deriv (fun s => (z s).1 y k) t ^ 2) / r +
      ‖deriv (fun s => (z s).2 y) t‖ ^ 2)) := by positivity
  have hrest' : 0 ≤ (S + 8 * D * κ * (D + κ) + 8 * D * C₂) * (K + ‖X‖ * √r + ε * r) *
      |defect l z t y| := by positivity
  rcases le_or_gt (3 / 4) (‖c‖ ^ 2) with hc2 | hc2
  · -- near the vacuum
    have e1 : (PathForm.ofForm e τ).2 t y = 0 := funext fun k => by
      have e2 := (hk k).2
      rw [Real.deriv_smoothTransition_of_one_le (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith), mul_zero, zero_mul, sub_self, zero_mul,
        sub_zero] at e2
      exact (mul_eq_zero.1 e2).resolve_left (by positivity)
    rw [e1, dotProduct_zero]
    linarith
  have hLs : l t y * (1 - ‖alphaField he u v z t y‖ ^ 2 / l t y) =
      l t y * (1 - ‖c‖ ^ 2) := by rw [hc1]
  rw [hLs] at k5 k6
  set L := l t y
  set s := 1 - ‖c‖ ^ 2
  have hs4 : 1 / 4 < s := by linarith
  have hLi : 1 / L ≤ D := by
    rw [div_le_iff₀ hl]
    exact hv.one_le
  have hX' : X ⬝ᵥ X ≤ K * L * (X ⬝ᵥ v t y + ε / L) := by
    refine hX.trans_eq ?_
    rw [dotProduct_smul, smul_eq_mul]
    field_simp
  have hKL : 0 ≤ K * L := by positivity
  have hεL : 0 ≤ ε / L := by positivity
  -- the area form of the derivative
  have h2 := neg_le_dotProduct_im (a := a) (M := B * √r) (K := B) hv1
    (fun ξ => by rw [ha']; exact (hB l v r z t y q hr1 hv hz k1 hq1 hq ξ).1)
    (fun ξ => by rw [ha']; exact (hB l v r z t y q hr1 hv hz k1 hq1 hq ξ).2) hKL hεL hX'
  -- the curvature
  have hE1 : Q * (1 + derivSize e 1 v t y ^ 2) ≤ E := by
    refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ 1) hQ0
    exact pow_le_pow_left₀ (derivSize_nonneg _ _ _ _)
      ((derivSize_mono (by simp) v t y).trans hv.derivSize_direction_le) 2
  have h3 := dotProduct_le_of_curvature (f := fun k => R (some (k + 1)) (some (k + 2)))
    (a := fun k => deriv (fun s => (z s).1 y k) t)
    (b := fun k => MonopoleFloer.starCurvature he u (z t).1 y k) (E := E) (T := S * √r)
    (Λ := r * (L * s)) hv1 (fun k => (hR (some (k + 1)) (some (k + 2))).trans hE1) k4 k5
    (le_trans (by have := mul_le_mul_of_nonneg_left hs1 hS0; linarith) k6) (by positivity) hKL hεL
    hX'
  -- the sum of the two parts
  have h6 : 2 * Real.pi * (X ⬝ᵥ (PathForm.ofForm e τ).2 t y) =
      16 * deriv Real.smoothTransition (8 * ‖c‖ ^ 2 - 5) *
          (X ⬝ᵥ fun k => (conj (a (some (k + 1))) * a (some (k + 2))).im) -
        (1 - Real.smoothTransition (8 * ‖c‖ ^ 2 - 5)) *
          (X ⬝ᵥ fun k => R (some (k + 1)) (some (k + 2))) := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    linear_combination X k * (hk k).2
  have ha0 : 0 ≤ (fun k => deriv (fun s => (z s).1 y k) t) ⬝ᵥ
      fun k => deriv (fun s => (z s).1 y k) t := Finset.sum_nonneg fun k _ => mul_self_nonneg _
  have h7 := neg_le_of_two_pi_mul_eq h6 (by positivity) (by positivity) h2 h3
  refine le_trans (neg_le_neg ?_) h7
  have e0 : ((fun k => deriv (fun s => (z s).1 y k) t) ⬝ᵥ fun k => deriv (fun s => (z s).1 y k) t) =
      ∑ k, deriv (fun s => (z s).1 y k) t ^ 2 := Finset.sum_congr rfl fun k _ => (sq _).symm
  rw [e0] at ha0 ⊢
  have e1 := h₁ l v r z t y q hr1 hv hz hq1 hq
  rw [← congrFun ha' none] at e1
  set V := ∑ k, deriv (fun s => (z s).1 y k) t ^ 2
  set G := ‖deriv (fun s => (z s).2 y) t‖
  have e2 : (B * √r) ^ 2 * (ε / L) ≤ B ^ 2 * D * (ε * r) := by
    have := mul_le_mul_of_nonneg_left hLi (by positivity : 0 ≤ B ^ 2 * r * ε)
    rw [mul_pow, Real.sq_sqrt hr0.le]
    calc _ = B ^ 2 * r * ε * (1 / L) := by ring
      _ ≤ _ := this.trans_eq (by ring)
  have e3 : ‖imQ X‖ ≤ N * ‖X‖ := imQCLM.le_opNorm X
  have e4 : r * (L * s) * (ε / L) ≤ ε * r := by
    have h8 : s ≤ 1 := sub_le_self _ (sq_nonneg _)
    have := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ ε * r)
    calc _ = ε * r * s := by field_simp
      _ ≤ _ := this.trans_eq (mul_one _)
  have e5 : K * L * V / (4 * (r * (L * s))) ≤ K * (V / r) := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hr0]
    have := mul_le_mul_of_nonneg_left hs4.le (by positivity : 0 ≤ K * L * V * r * 4)
    linarith
  have e6 : 1 ≤ 8 * D * |defect l z t y| := by
    have h8 : ‖(z t).2 y‖ ^ 2 = ‖alphaField he u v z t y‖ ^ 2 + ‖betaField he u v z t y‖ ^ 2 :=
      norm_sq_eq hv1 (hn y)
    have h9 : ‖alphaField he u v z t y‖ ^ 2 = L * ‖c‖ ^ 2 := by
      rw [hc1]
      field_simp
    have h10 := hz.norm_sq_betaField_le
    have h11 : defect l z t y = L * s - ‖betaField he u v z t y‖ ^ 2 := by
      rw [defect, h8, h9]
      ring
    have h12 : κ * (defect l z t y + κ / r) ≤ κ * (D + κ) := by
      gcongr
      · exact (sub_le_self _ (sq_nonneg _)).trans hlD
      · exact div_le_self hκ hr1
    have h13 : 8 * D * ‖betaField he u v z t y‖ ^ 2 ≤ 1 := by
      refine le_of_mul_le_mul_left ?_ hr0
      have h14 := mul_le_mul_of_nonneg_left (h10.trans h12) (by linarith : 0 ≤ 8 * D)
      have h15 : 0 ≤ 8 * D * C₂ := by positivity
      linarith
    have h14 := mul_le_mul_of_nonneg_left hs4.le (by positivity : 0 ≤ D * L)
    have h15 := mul_le_mul_of_nonneg_left (le_abs_self (defect l z t y)) (by linarith : 0 ≤ 8 * D)
    refine le_trans ?_ h15
    rw [h11]
    linarith [hv.one_le]
  set F := |defect l z t y|
  set Z := K + ‖X‖ * √r + ε * r with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have e7 : C₂ * Z ≤ (S + 8 * D * κ * (D + κ) + 8 * D * C₂) * Z * F := by
    have h8 := mul_le_mul_of_nonneg_left e6 (by positivity : 0 ≤ C₂ * Z)
    have h9 : 0 ≤ (S + 8 * D * κ * (D + κ)) * Z * F := by positivity
    linarith
  refine le_trans ?_ (add_le_add_right e7 _)
  have e8 : (3 * C₁ + 3 * D * B ^ 2) * K + (6 * B ^ 2 * N + S * N + 3 * E) * (‖X‖ * √r) +
      (6 * B ^ 2 * D + 1) * (ε * r) ≤ C₂ * Z := by
    have h8 : 0 ≤ 3 * C₁ + 3 * D * B ^ 2 := by positivity
    have h9 : 0 ≤ 6 * B ^ 2 * N + S * N + 3 * E := by positivity
    have h10 : 0 ≤ 6 * B ^ 2 * D + 1 := by positivity
    rw [hZ, mul_add, mul_add]
    gcongr <;> linarith
  have e9 := mul_le_mul_of_nonneg_left e1 (by positivity : 0 ≤ 3 * K)
  have e10 := mul_le_mul_of_nonneg_left hlD (by positivity : 0 ≤ 3 * K * B ^ 2)
  have e11 := mul_le_mul_of_nonneg_left e3 (by positivity : 0 ≤ (6 * B ^ 2 + S) * √r)
  have e12 := mul_le_mul_of_nonneg_left hs1 (by positivity : 0 ≤ 3 * E * ‖X‖)
  have e13 : 0 ≤ K * (V / r) := by positivity
  have e14 : 0 ≤ ε * r := by positivity
  linarith

end Point

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {F : ℕ → ℝ → Y → Fin 3 → ℝ} {F₀ : ℝ → Y → Fin 3 → ℝ} {r : ℕ → ℝ}
  {z : ℕ → ℝ → MonopoleFloer.Field Y} (h : IsLargeSequence he u F F₀ r z)
  {τ : ℕ → ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}
  (hτ : ∀ n, IsZeroForm he u (fun t => r n • F n t) (z n) (τ n)) {L : Filter ℕ} [L.NeBot]
  (hL : L ≤ atTop) {T : PathForm Y →ₗ[ℝ] ℝ} (hT : TendsToCurrent e F₀ L τ T)
  {X : ℝ → Y → Fin 3 → ℝ}

include hdir hn h hτ hL hT

/-- **The limit current and the energy of the velocity.** -/
theorem IsLargeSequence.neg_le_apply {E K : ℝ} (hK : 0 ≤ K) (hE : ∀ R, ∀ᶠ n in L,
      ∫ p in Icc (-R) R ×ˢ univ, (∑ k, deriv (fun s => (z n s).1 p.2 k) p.1 ^ 2 +
        ‖deriv (fun s => (z n s).2 p.2) p.1‖ ^ 2) ∂(volume.prod (frameVolume e)) ≤ E * r n)
    (hX : PathForm.IsTest (X, 0)) (hF : ∀ t y, X t y ≠ 0 → F₀ t y ⬝ᵥ F₀ t y ∈ Icc (1 / 4) 4)
    (hXF : ∀ t y, X t y ⬝ᵥ X t y ≤ K * (X t y ⬝ᵥ F₀ t y)) : -(K * (100 * E)) ≤ T (X, 0) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hXc : Continuous fun p : ℝ × Y => X p.1 p.2 := hX.smooth_fst.continuous
  obtain ⟨R, hR⟩ := hX.exists_eq_zero
  set A : Set (ℝ × Y) := closure {p | X p.1 p.2 ≠ 0}
  have hAR : A ⊆ Icc (-R) R ×ˢ univ := by
    refine closure_minimal (fun p hp => ⟨abs_le.1 ?_, trivial⟩) (isClosed_Icc.prod isClosed_univ)
    by_contra! h1
    exact hp (congrFun (hR p.1 h1.le).1 p.2)
  have hA : IsCompact A :=
    (isCompact_Icc.prod isCompact_univ).of_isClosed_subset isClosed_closure hAR
  have hF0c : Continuous fun p : ℝ × Y => F₀ p.1 p.2 := h.smooth_limit.continuous
  have hA0 (p) (hp : p ∈ A) : 1 / 4 ≤ F₀ p.1 p.2 ⬝ᵥ F₀ p.1 p.2 :=
    closure_minimal (fun p hp => (hF p.1 p.2 hp).1)
      (isClosed_le continuous_const (hF0c.dotProduct hF0c)) hp
  obtain ⟨M, hM⟩ := hA.exists_bound_of_continuousOn hXc.continuousOn
  obtain ⟨D, κ, hκ, h1⟩ := h.exists_isBoundedAt hdir hn hA fun p hp h0 => by
    have h2 := hA0 p hp
    rw [h0, zero_dotProduct] at h2
    norm_num at h2
  obtain ⟨C, hC, h2⟩ := exists_neg_le_dotProduct_ofForm (he := he) hdir hn D κ
  have hE0 : 0 ≤ E := by
    obtain ⟨n, h3, h4⟩ := ((hE 0).and (hL (h.tendsto_strength.eventually_gt_atTop 0))).exists
    refine nonneg_of_mul_nonneg_left (le_trans (integral_nonneg fun p => ?_) h3) h4
    positivity
  have h3 := hT (X, 0) hX ⟨1 / 4, by norm_num, fun t y h0 => ⟨by
    by_contra h3
    exact absurd (hF t y h3).1 h0.not_ge, rfl⟩⟩
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  rw [← sub_le_iff_le_add]
  refine ge_of_tendsto h3 ?_
  have hM0 := abs_nonneg M
  -- the errors
  obtain ⟨ε, hε, hε1⟩ : ∃ ε > 0, C * κ * ε ≤ δ / 3 :=
    ⟨δ / (3 * (C * κ)), by positivity, le_of_eq (by field_simp)⟩
  have h4 : ∀ᶠ n in atTop, C * κ * (K / r n + |M| / √(r n)) ≤ δ / 3 := by
    have h5 : Tendsto (fun n => K / r n + |M| / √(r n)) atTop (𝓝 (0 + 0)) :=
      (tendsto_const_nhds.div_atTop h.tendsto_strength).add (tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp h.tendsto_strength))
    exact (h5.const_mul (C * κ)).eventually_le_const (by simpa using hδ)
  filter_upwards [hL h1, hL h4, hL (h.eventually_norm_sub_le hA (ε := ε / (3 * (|M| + 1)))
    (by positivity)), hL (h.tendsto_strength.eventually_ge_atTop C), hE R] with n h5 h6 h7 h8 h9
  obtain ⟨l, v, hlv, h10, h11⟩ := h5
  have hr0 : 0 < r n := by linarith
  have hFn : (fun t y => l t y • v t y) = F n := funext fun t => funext fun y => (hlv t y).2
  have h12 (p) (hp : p ∈ A) := h2 l v (r n) _ (τ n) p.1 p.2 h8 (h10 p hp).2.1 (h10 p hp).2.2
    (by rw [hFn]; exact (hτ n).scaledPath hr0) (X p.1 p.2) K ε hK hε.le (by
      rw [(hlv p.1 p.2).2]
      refine (hXF p.1 p.2).trans (mul_le_mul_of_nonneg_left ?_ hK)
      have h12 (k : Fin 3) : X p.1 p.2 k * F₀ p.1 p.2 k ≤ X p.1 p.2 k * F n p.1 p.2 k + ε / 3 := by
        have h13 := mul_le_mul ((norm_le_pi_norm _ k).trans ((hM p hp).trans (le_abs_self M)))
          ((norm_le_pi_norm _ k).trans (h7 p hp)) (norm_nonneg _) hM0
        rw [← norm_mul, Real.norm_eq_abs, Pi.sub_apply, mul_sub] at h13
        have h14 : |M| * (ε / (3 * (|M| + 1))) ≤ ε / 3 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith [(abs_le.1 (h13.trans h14)).1]
      simp only [dotProduct, Fin.sum_univ_three]
      linarith [h12 0, h12 1, h12 2])
  set S : ℝ × Y → ℝ := fun p => ∑ k, deriv (fun s => (z n s).1 p.2 k) p.1 ^ 2 +
    ‖deriv (fun s => (z n s).2 p.2) p.1‖ ^ 2
  set d : ℝ × Y → ℝ := fun p => r n * |defect l (scaledPath (r n) (z n)) p.1 p.2|
  set g : ℝ × Y → ℝ := fun p => (PathForm.wedge (X, 0) (.ofForm e (τ n))) p.1 p.2
  have hg (p : ℝ × Y) : g p = X p.1 p.2 ⬝ᵥ (PathForm.ofForm e (τ n)).2 p.1 p.2 := by
    simp [g, PathForm.wedge]
  have hz := (h.isFlowOn n).1
  have hS : Continuous S := by
    have e1 : IsSmoothFunctionFamily fun t => (z n t).1 := hz.1
    have e2 : IsSmoothFunctionFamily fun t => (z n t).2 := hz.2
    exact (continuous_finsetSum _ fun k _ =>
      (isSmoothFunctionFamily_apply e1 k).deriv.continuous.pow 2).add
        (e2.deriv.continuous.norm.pow 2)
  have hd : IntegrableOn d A (volume.prod (frameVolume e)) := by
    rcases A.eq_empty_or_nonempty with h0 | ⟨p, hp⟩
    · rw [h0]
      exact integrableOn_empty
    · exact ((isSmoothFunctionFamily_defect (h10 p hp).2.1.smooth_length
        (h10 p hp).2.2.smooth).continuous.abs.const_mul (r n)).continuousOn.integrableOn_compact hA
  set c := C * (K + |M| * √(r n) + ε * r n) / r n
  have hc : 0 ≤ c := by positivity
  have h13 (p) (hp : p ∈ A) : -(24 * K / r n * S p + c * d p) ≤ g p := by
    rw [hg]
    refine le_trans (neg_le_neg ?_) (h12 p hp)
    have e1 : deriv (fun s => (scaledPath (r n) (z n) s).2 p.2) p.1 =
        (√(r n))⁻¹ • deriv (fun s => (z n s).2 p.2) p.1 :=
      deriv_const_smul_field (√(r n))⁻¹ fun s => (z n s).2 p.2
    rw [e1, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt hr0.le]
    refine add_le_add (le_of_eq ?_) ?_
    · simp only [S]
      field_simp
    · have e2 : c * d p = C * (K + |M| * √(r n) + ε * r n) *
          |defect l (scaledPath (r n) (z n)) p.1 p.2| := by
        simp only [c, d]
        field_simp
      rw [e2]
      gcongr
      exact (hM p hp).trans (le_abs_self M)
  have h14 : ∫ p in A, S p ∂(volume.prod (frameVolume e)) ≤ E * r n :=
    (setIntegral_mono_set (hS.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ))
      (.of_forall fun p => by positivity) hAR.eventuallyLE).trans h9
  have h15 : ∫ p in A, (24 * K / r n * S p + c * d p) ∂(volume.prod (frameVolume e)) ≤
      K * (100 * E) + δ := by
    rw [integral_add ((hS.continuousOn.integrableOn_compact hA).const_mul _) (hd.const_mul _),
      integral_const_mul, integral_const_mul]
    have e1 := mul_le_mul_of_nonneg_left h14 (by positivity : 0 ≤ 24 * K / r n)
    have e2 := mul_le_mul_of_nonneg_left h11 hc
    have e3 : 24 * K / r n * (E * r n) = 24 * (K * E) := by field_simp
    have e4 : c * κ = C * κ * (K / r n + |M| / √(r n)) + C * κ * ε := by
      have e5 : √(r n) / r n = 1 / √(r n) := by rw [Real.sqrt_div_self, one_div]
      simp only [c]
      calc _ = C * κ * (K / r n + |M| * (√(r n) / r n) + ε * (r n / r n)) := by ring
        _ = _ := by
          rw [e5, div_self hr0.ne']
          ring
    have e5 : 0 ≤ K * E := by positivity
    linarith
  have h16 : ∫ p, g p ∂(volume.prod (frameVolume e)) =
      ∫ p in A, g p ∂(volume.prod (frameVolume e)) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
      rw [hg, show X p.1 p.2 = 0 from by_contra fun h0 => hp (subset_closure h0),
        zero_dotProduct]).symm
  change _ ≤ ∫ p, g p ∂(volume.prod (frameVolume e))
  rw [h16, ← neg_add']
  by_cases hgi : IntegrableOn g A (volume.prod (frameVolume e))
  · refine (neg_le_neg h15).trans ?_
    rw [← integral_neg]
    exact setIntegral_mono_on (((hS.continuousOn.integrableOn_compact hA).const_mul _).add
      (hd.const_mul _)).neg hgi hA.measurableSet h13
  · rw [integral_undef hgi]
    have : 0 ≤ K * (100 * E) := by positivity
    linarith

end SeibergWitten.MovingPath
