/-
The part `α` of a solution with a large perturbation is almost holomorphic.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Parts

/-!
# The derivative of the part `α`

The Dirac equation says that the part `α` of the spinor of a solution is holomorphic in the
directions across `v`, and in the direction of `v` and the time, up to the derivative of `β`.  So
the real and the imaginary part of its logarithmic derivative have almost the same length.

## Main definition

* `SeibergWitten.LargeField.pathUnit`: the quaternions of the time and the fields of the frame.

## Main results

* `SeibergWitten.LargeField.norm_sq_mul_sum_norm_sq_le`: the algebra at a point.
* `SeibergWitten.LargeField.exists_two_mul_gradientNorm_sq_le`: the derivative of `|α|²` controls
  the derivative of `α`.
* `SeibergWitten.LargeField.exists_norm_sum_inner_smul_covariantPath_le`: the derivatives of `α` are
  nearly complex linear.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Quaternion Manifold FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

/-- The part of a quaternion that does not commute with an imaginary unit. -/
theorem norm_sq_eq_add_commutator {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (Z : ℍ[ℝ]) :
    ‖Z - (Z.re : ℍ[ℝ]) - ⟪Z, imQ v⟫ • imQ v‖ ^ 2 = ‖imQ v * Z - Z * imQ v‖ ^ 2 / 4 ∧
      ‖Z‖ ^ 2 = Z.re ^ 2 + ⟪Z, imQ v⟫ ^ 2 + ‖imQ v * Z - Z * imQ v‖ ^ 2 / 4 := by
  have h (q : ℍ[ℝ]) : ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
    rw [sq ‖q‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  have hv' : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three] using hv
  have hi : ⟪Z, imQ v⟫ = Z.imI * v 0 + Z.imJ * v 1 + Z.imK * v 2 := by
    simp [Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  rw [hi]
  constructor
  · simp only [h]
    simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    linear_combination -(Z.imI ^ 2 + Z.imJ ^ 2 + Z.imK ^ 2 -
      (Z.imI * v 0 + Z.imJ * v 1 + Z.imK * v 2) ^ 2) * hv'
  · simp only [h]
    simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    linear_combination -(Z.imI ^ 2 + Z.imJ ^ 2 + Z.imK ^ 2) * hv'

theorem star_imQ (v : Fin 3 → ℝ) : star (imQ v) = -imQ v := by
  ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- The length of a quaternion with given components. -/
theorem norm_sq_neg_coe_add_sum (s : Option (Fin 3) → ℝ) :
    ‖-(s none : ℍ[ℝ]) + ∑ k : Fin 3, s (some k) • imQ (Pi.single k 1)‖ ^ 2 = ∑ i, s i ^ 2 := by
  rw [sq ‖_‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Fintype.sum_option]
  simp [Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

/-- **The algebra at a point.**  If the derivatives `X` of `α` are in the line `v X = X n` up to
`q α` and solve the Dirac equation up to `ρ`, then their real parts control them. -/
theorem norm_sq_mul_sum_norm_sq_le {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) {α : ℍ[ℝ]}
    (hα : imQ v * α = α * imQ n) {X q : Option (Fin 3) → ℍ[ℝ]}
    (hX : ∀ i, imQ v * X i = X i * imQ n - q i * α) {ρ : ℝ}
    (hρ : ‖-X none + ∑ k : Fin 3, imQ (Pi.single k 1) * X (some k)‖ ≤ ρ) :
    ‖α‖ ^ 2 * ∑ i, ‖X i‖ ^ 2 ≤ 2 * ∑ i, ⟪X i, α⟫ ^ 2 +
      2 * √(∑ i, ⟪X i, α⟫ ^ 2) * (‖α‖ * ρ + ‖α‖ ^ 2 * (∑ i, ‖q i‖) / 2) +
        (‖α‖ * ρ + ‖α‖ ^ 2 * (∑ i, ‖q i‖) / 2) ^ 2 + ‖α‖ ^ 4 * (∑ i, ‖q i‖ ^ 2) / 4 := by
  set Z : Option (Fin 3) → ℍ[ℝ] := fun i => X i * star α
  set S : Option (Fin 3) → ℝ := fun i => ⟪X i, α⟫
  set T : Option (Fin 3) → ℝ := fun i => ⟪Z i, imQ v⟫
  set Q : Option (Fin 3) → ℍ[ℝ] := fun i => Z i - (S i : ℍ[ℝ]) - T i • imQ v
  have hS (i : Option (Fin 3)) : (Z i).re = S i := (Quaternion.inner_def _ _).symm
  have hc (i : Option (Fin 3)) : ‖imQ v * Z i - Z i * imQ v‖ = ‖α‖ ^ 2 * ‖q i‖ := by
    have h1 : star α * imQ v = imQ n * star α := by
      have h2 := congrArg star hα
      rw [star_mul, star_mul, star_imQ, star_imQ, mul_neg, neg_mul] at h2
      exact neg_inj.1 h2
    have h2 : imQ v * Z i - Z i * imQ v = -(q i * (α * star α)) := by
      simp only [Z]
      rw [mul_assoc, h1, ← mul_assoc, hX, ← mul_assoc]
      noncomm_ring
    rw [h2, norm_neg, norm_mul, norm_mul, norm_star]
    ring
  have hQ (i : Option (Fin 3)) : ‖Q i‖ = ‖α‖ ^ 2 * ‖q i‖ / 2 := by
    have h1 := (norm_sq_eq_add_commutator hv (Z i)).1
    rw [hS, hc] at h1
    have h2 : ‖Q i‖ ^ 2 = (‖α‖ ^ 2 * ‖q i‖ / 2) ^ 2 := by
      rw [div_pow]
      norm_num
      exact h1
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2
  have hZ (i : Option (Fin 3)) :
      ‖α‖ ^ 2 * ‖X i‖ ^ 2 = S i ^ 2 + T i ^ 2 + (‖α‖ ^ 2 * ‖q i‖) ^ 2 / 4 := by
    have h1 := (norm_sq_eq_add_commutator hv (Z i)).2
    rw [hS, hc] at h1
    rw [← h1, norm_mul, norm_star]
    ring
  set U := -(S none : ℍ[ℝ]) + ∑ k : Fin 3, S (some k) • imQ (Pi.single k 1)
  set V := -(T none : ℍ[ℝ]) + ∑ k : Fin 3, T (some k) • imQ (Pi.single k 1)
  have hU : ‖U‖ ^ 2 = ∑ i, S i ^ 2 := norm_sq_neg_coe_add_sum S
  have hV : ‖V‖ ^ 2 = ∑ i, T i ^ 2 := norm_sq_neg_coe_add_sum T
  have heq : V * imQ v = (-X none + ∑ k : Fin 3, imQ (Pi.single k 1) * X (some k)) * star α - U -
      (-Q none + ∑ k : Fin 3, imQ (Pi.single k 1) * Q (some k)) := by
    have h1 (i : Option (Fin 3)) : X i * star α = (S i : ℍ[ℝ]) + T i • imQ v + Q i := by
      simp only [Q, Z]
      abel
    simp only [U, V, add_mul, neg_mul, Finset.sum_mul, mul_assoc, h1, mul_add, mul_smul_comm,
      smul_mul_assoc, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul,
      Finset.sum_add_distrib]
    abel
  have hle : ‖V‖ ≤ ‖U‖ + (‖α‖ * ρ + ‖α‖ ^ 2 * (∑ i, ‖q i‖) / 2) := by
    have h1 : ‖V‖ = ‖V * imQ v‖ := by rw [norm_mul, norm_imQ hv, mul_one]
    have h2 : ‖-Q none + ∑ k : Fin 3, imQ (Pi.single k 1) * Q (some k)‖ ≤ ∑ i, ‖Q i‖ := by
      rw [Fintype.sum_option]
      refine (norm_add_le _ _).trans (add_le_add (norm_neg _).le ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun k _ => ?_)))
      rw [norm_mul, norm_imQ (by simp), one_mul]
    have h3 : ∑ i, ‖Q i‖ = ‖α‖ ^ 2 * (∑ i, ‖q i‖) / 2 := by
      simp only [hQ, Finset.mul_sum, Finset.sum_div]
    have h4 : ‖(-X none + ∑ k : Fin 3, imQ (Pi.single k 1) * X (some k)) * star α‖ ≤ ‖α‖ * ρ := by
      rw [norm_mul, norm_star, mul_comm]
      exact mul_le_mul_of_nonneg_left hρ (norm_nonneg _)
    rw [h1, heq]
    have h5 := norm_sub_le ((-X none + ∑ k : Fin 3, imQ (Pi.single k 1) * X (some k)) * star α - U)
      (-Q none + ∑ k : Fin 3, imQ (Pi.single k 1) * Q (some k))
    have h6 := norm_sub_le ((-X none + ∑ k : Fin 3, imQ (Pi.single k 1) * X (some k)) * star α) U
    linarith
  have h1 := pow_le_pow_left₀ (norm_nonneg _) hle 2
  have h2 : √(∑ i, S i ^ 2) = ‖U‖ := by rw [← hU, Real.sqrt_sq (norm_nonneg _)]
  have h3 : ‖α‖ ^ 2 * ∑ i, ‖X i‖ ^ 2 =
      ∑ i, S i ^ 2 + ∑ i, T i ^ 2 + ‖α‖ ^ 4 * (∑ i, ‖q i‖ ^ 2) / 4 := by
    simp only [Finset.mul_sum, hZ, Finset.sum_add_distrib, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h3, h2, ← hU, ← hV]
  linarith

/-- The units `1`, `i`, `j`, `k`, by directions of `ℝ × Y`. -/
def pathUnit : Option (Fin 3) → ℍ[ℝ]
  | none => 1
  | some k => imQ (Pi.single k 1)

theorem norm_pathUnit (i : Option (Fin 3)) : ‖pathUnit i‖ = 1 := by
  cases i with
  | none => exact norm_one
  | some k => exact norm_imQ (by simp)

/-- **Derivatives along complex lines.**  If the derivatives `X` of `α` are in the line `v X = X n`
up to `q α` and solve the Dirac equation up to `ρ`, then they are nearly complex linear. -/
theorem norm_sum_inner_smul_add_le {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) {α : ℍ[ℝ]}
    {X q : Option (Fin 3) → ℍ[ℝ]} (hX : ∀ i, imQ v * X i = X i * imQ n - q i * α) {ρ : ℝ}
    (hρ : ‖-X none + ∑ k : Fin 3, imQ (Pi.single k 1) * X (some k)‖ ≤ ρ) (ξ : ℍ[ℝ]) :
    2 * ‖∑ i, ⟪imQ v * ξ, pathUnit i⟫ • X i + (∑ i, ⟪ξ, pathUnit i⟫ • X i) * imQ n‖ ≤
      ‖ξ‖ * (2 * ρ + (∑ i, ‖q i‖) * ‖α‖) := by
  set S := -X none + ∑ k : Fin 3, imQ (Pi.single k 1) * X (some k)
  have hS : S = -∑ i, star (pathUnit i) * X i := by
    simp [S, Fintype.sum_option, pathUnit, star_imQ, add_comm]
  have h1 (ξ : ℍ[ℝ]) : (2 : ℝ) • ∑ i, ⟪ξ, pathUnit i⟫ • X i =
      ∑ i, pathUnit i * star ξ * X i - ξ * S := by
    have h2 (i : Option (Fin 3)) : (2 : ℝ) • ⟪ξ, pathUnit i⟫ • X i =
        pathUnit i * star ξ * X i + ξ * (star (pathUnit i) * X i) := by
      have h3 : ((2 * ⟪ξ, pathUnit i⟫ : ℝ) : ℍ[ℝ]) =
          ξ * star (pathUnit i) + pathUnit i * star ξ := by
        rw [Quaternion.inner_def, ← Quaternion.self_add_star', star_mul, star_star]
      rw [smul_smul, ← Quaternion.coe_mul_eq_smul, h3]
      noncomm_ring
    rw [hS, mul_neg, sub_neg_eq_add, Finset.smul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => h2 i
  have h2 : (2 : ℝ) • (∑ i, ⟪imQ v * ξ, pathUnit i⟫ • X i + (∑ i, ⟪ξ, pathUnit i⟫ • X i) * imQ n) =
      ∑ i, pathUnit i * star ξ * (q i * α) - imQ v * ξ * S - ξ * S * imQ n := by
    rw [smul_add, ← smul_mul_assoc, h1, h1, star_mul, star_imQ]
    have h3 (i : Option (Fin 3)) : pathUnit i * (star ξ * -imQ v) * X i =
        -(pathUnit i * star ξ * X i * imQ n) + pathUnit i * star ξ * (q i * α) := by
      rw [mul_neg, mul_neg, neg_mul, mul_assoc, mul_assoc (star ξ), hX]
      noncomm_ring
    simp only [h3, Finset.sum_add_distrib, Finset.sum_neg_distrib, sub_mul, Finset.sum_mul]
    abel
  have h3 := congrArg norm h2
  rw [norm_smul, Real.norm_two] at h3
  have h4 : ‖∑ i, pathUnit i * star ξ * (q i * α)‖ ≤ ‖ξ‖ * ((∑ i, ‖q i‖) * ‖α‖) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [norm_mul, norm_mul, norm_mul, norm_pathUnit, norm_star, one_mul]
  have h5 := norm_sub_le (∑ i, pathUnit i * star ξ * (q i * α) - imQ v * ξ * S) (ξ * S * imQ n)
  have h6 := norm_sub_le (∑ i, pathUnit i * star ξ * (q i * α)) (imQ v * ξ * S)
  rw [norm_mul, norm_mul, norm_imQ hn, mul_one] at h5
  rw [norm_mul _ S, norm_mul, norm_imQ hv, one_mul] at h6
  rw [h3]
  linarith [mul_le_mul_of_nonneg_left hρ (norm_nonneg ξ)]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)

include hdir hn hv in
/-- The derivatives of `α` are in the same part of the spinors, up to terms of order zero. -/
theorem imQ_mul_covariantPath_alphaPath {z : ℝ → MonopoleFloer.Field Y}
    (hz : MonopoleFloer.IsSmoothFamily z) (i : Option (Fin 3)) (t : ℝ) {y : Y}
    (hy : ∀ᶠ x in 𝓝 y, v x ⬝ᵥ v x = 1) :
    imQ (v y) * covariantPath he u (fun t => (z t).1) i (alphaPath he u v z) t y =
      covariantPath he u (fun t => (z t).1) i (alphaPath he u v z) t y * imQ (direction he u y) -
        unitDeriv he i (fun y => imQ (v y)) y * alphaPath he u v z t y := by
  have hα := isSmoothFunctionFamily_alphaPath (he := he) (u := u) hdir hv hz
  have h1 : ∀ᶠ p in 𝓝 (t, y), imQ (v p.2) * alphaPath he u v z p.1 p.2 =
      alphaPath he u v z p.1 p.2 * imQ (direction he u p.2) :=
    (hy.prod_inr_nhds t).mono fun p hp => imQ_mul_alphaPart hp (hn p.2)
  have h2 := congrFun (congrFun (covariantPath_mul_left (he := he) (u := u) (a := fun t => (z t).1)
    (q := fun y => imQ (v y)) i (imQCLM.contMDiff.comp hv) hα) t) y
  have h3 := congrFun (congrFun (covariantPath_mul_direction (a := fun t => (z t).1) hdir hn i hα)
    t) y
  have h4 := h1.self_of_nhds
  rw [covariantPath, pathDeriv_congr (f := fun t y => imQ (v y) * alphaPath he u v z t y)
    (g := fun t y => alphaPath he u v z t y * imQ (direction he u y)) h1, h4] at h2
  exact eq_sub_of_add_eq' (h2.symm.trans h3)

include hdir hv in
/-- The Dirac equation for `α`, up to the derivative of `β`. -/
theorem norm_dirac_alphaPath_le {r : ℝ} {z : ℝ → MonopoleFloer.Field Y} {t : ℝ} {y : Y}
    (hz : IsPathAt he u v b r z t y) :
    ‖-covariantPath he u (fun t => (z t).1) none (alphaPath he u v z) t y +
      ∑ k : Fin 3, imQ (Pi.single k 1) *
        covariantPath he u (fun t => (z t).1) (some k) (alphaPath he u v z) t y‖ ≤
      4 * gradientNorm he u (fun t => (z t).1) (betaPath he u v z) t y := by
  set a := fun t => (z t).1
  set α := alphaPath he u v z
  set β := betaPath he u v z
  set B := gradientNorm he u a β t y
  have hα : IsSmoothFunctionFamily α := isSmoothFunctionFamily_alphaPath hdir hv hz.smooth
  have hβ : IsSmoothFunctionFamily β := isSmoothFunctionFamily_betaPath hdir hv hz.smooth
  have h4 (i : Option (Fin 3)) : covariantPath he u a i (fun t => (z t).2) t y =
      covariantPath he u a i α t y + covariantPath he u a i β t y := by
    have h5 : (fun t => (z t).2) = fun t y => α t y + β t y :=
      funext fun t => funext fun y => (alphaPath_add_betaPath t y).symm
    rw [h5, covariantPath_add i hα hβ]
  have h5 := covariantPath_none_spinor hz
  simp only [h4, mul_add, Finset.sum_add_distrib, a] at h5
  have h6 : -covariantPath he u a none α t y +
      ∑ k : Fin 3, imQ (Pi.single k 1) * covariantPath he u a (some k) α t y =
      covariantPath he u a none β t y -
        ∑ k : Fin 3, imQ (Pi.single k 1) * covariantPath he u a (some k) β t y := by
    rw [← sub_eq_zero] at h5 ⊢
    rw [← neg_eq_zero, ← h5]
    simp only [a]
    abel
  have h7 : ‖∑ k : Fin 3, imQ (Pi.single k 1) * covariantPath he u a (some k) β t y‖ ≤ 3 * B := by
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ B fun k _ => ?_).trans_eq (by simp))
    rw [norm_mul, norm_imQ (by simp), one_mul]
    exact norm_covariantPath_le (some k) t y
  rw [h6]
  linarith [norm_sub_le (covariantPath he u a none β t y)
    (∑ k : Fin 3, imQ (Pi.single k 1) * covariantPath he u a (some k) β t y),
    norm_covariantPath_le (he := he) (u := u) (a := a) (f := β) none t y]

variable [CompactSpace Y]

include hdir hn hv in
/-- **The derivative of `|α|²` controls the derivative of `α`**, up to the derivative of `β`, where
`v` is a unit field. -/
theorem exists_two_mul_gradientNorm_sq_le_of_eventually : ∃ C, 0 ≤ C ∧ ∀ r z t y,
    IsPathAt he u v b r z t y → (∀ᶠ x in 𝓝 y, v x ⬝ᵥ v x = 1) → 2 * ‖alphaPath he u v z t y‖ ^ 2 *
        gradientNorm he u (fun t => (z t).1) (alphaPath he u v z) t y ^ 2 ≤
      ∑ i, pathDeriv e i (fun t y => ‖alphaPath he u v z t y‖ ^ 2) t y ^ 2 +
        C * ‖alphaPath he u v z t y‖ ^ 2 *
          (gradientNorm he u (fun t => (z t).1) (alphaPath he u v z) t y *
            (gradientNorm he u (fun t => (z t).1) (betaPath he u v z) t y +
              ‖alphaPath he u v z t y‖) +
            (gradientNorm he u (fun t => (z t).1) (betaPath he u v z) t y +
              ‖alphaPath he u v z t y‖) ^ 2) := by
  have hV : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (v y) := imQCLM.contMDiff.comp hv
  obtain ⟨Q, hQ0, hQ⟩ := exists_norm_le_of_continuous
    fun i => (contMDiff_unitDeriv (he := he) i hV).continuous
  refine ⟨4 * (4 + 2 * Q) + 2 * (4 + 2 * Q) ^ 2 + 2 * Q ^ 2, by positivity,
    fun r z t y hz hy => ?_⟩
  set a := fun t => (z t).1
  set α := alphaPath he u v z
  set β := betaPath he u v z
  set A := gradientNorm he u a α t y
  set B := gradientNorm he u a β t y
  have hα : IsSmoothFunctionFamily α := isSmoothFunctionFamily_alphaPath hdir hv hz.smooth
  have h1 : imQ (v y) * α t y = α t y * imQ (direction he u y) :=
    imQ_mul_alphaPart hy.self_of_nhds (hn y)
  have h4 := norm_sq_mul_sum_norm_sq_le hy.self_of_nhds h1
    (fun i => imQ_mul_covariantPath_alphaPath (he := he) (u := u) hdir hn hv hz.smooth i t hy)
    (norm_dirac_alphaPath_le hdir hv hz)
  have h5 (i : Option (Fin 3)) : pathDeriv e i (fun t y => ‖α t y‖ ^ 2) t y =
      2 * ⟪covariantPath he u a i α t y, α t y⟫ := by
    simp only [← real_inner_self_eq_norm_sq]
    rw [pathDeriv_inner (a := a) hdir hn i hα hα]
    exact (congrArg₂ (· + ·) rfl (real_inner_comm _ _)).trans (two_mul _).symm
  set m := ‖α t y‖
  set S := √(∑ i, ⟪covariantPath he u a i α t y, α t y⟫ ^ 2)
  have hA : 0 ≤ A := gradientNorm_nonneg _ _
  have hB : 0 ≤ B := gradientNorm_nonneg _ _
  have hm : 0 ≤ m := norm_nonneg _
  have hS : S ≤ m * A := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, gradientNorm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow, ← sq_abs, mul_comm m]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have h6 : ∑ i, ‖unitDeriv he i (fun y => imQ (v y)) y‖ ≤ 4 * Q :=
    (Finset.sum_le_card_nsmul _ _ Q fun i _ => hQ i y).trans_eq (by simp)
  have h7 : ∑ i, ‖unitDeriv he i (fun y => imQ (v y)) y‖ ^ 2 ≤ 4 * Q ^ 2 :=
    (Finset.sum_le_card_nsmul _ _ (Q ^ 2) fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hQ i y) 2).trans_eq (by simp)
  simp only [h5, mul_pow]
  rw [← Finset.mul_sum]
  rw [← gradientNorm_sq] at h4
  set q := ∑ i, ‖unitDeriv he i (fun y => imQ (v y)) y‖
  set σ := m * (4 * B) + m ^ 2 * q / 2
  have hσ : σ ≤ m * ((4 + 2 * Q) * (B + m)) := by
    have h8 : m ^ 2 * q ≤ m ^ 2 * (4 * Q) := by gcongr
    have h9 : 0 ≤ m * B * Q := by positivity
    have h10 : 0 ≤ m ^ 2 := by positivity
    simp only [σ]
    linarith
  have hq : 0 ≤ q := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hσ0 : 0 ≤ σ := by positivity
  have h8 : S * σ ≤ m * A * (m * ((4 + 2 * Q) * (B + m))) := by gcongr
  have h9 : σ ^ 2 ≤ (m * ((4 + 2 * Q) * (B + m))) ^ 2 := by gcongr
  have h10 : m ^ 4 * (∑ i, ‖unitDeriv he i (fun y => imQ (v y)) y‖ ^ 2) ≤
      m ^ 2 * (B + m) ^ 2 * (4 * Q ^ 2) := by
    have : m ^ 4 ≤ m ^ 2 * (B + m) ^ 2 := by
      rw [show m ^ 4 = m ^ 2 * m ^ 2 by ring]
      gcongr
      linarith
    gcongr
  have h11 : 0 ≤ m ^ 2 * (A * (B + m)) * ((4 + 2 * Q) ^ 2 + Q ^ 2) := by positivity
  have h12 : 0 ≤ m ^ 2 * (B + m) ^ 2 * (4 + 2 * Q) := by positivity
  linarith

include hdir hn hv hv1 in
/-- The derivative of `|α|²` controls the derivative of `α`, up to the derivative of `β`. -/
theorem exists_two_mul_gradientNorm_sq_le : ∃ C, 0 ≤ C ∧ ∀ r z t y, IsPathAt he u v b r z t y →
    2 * ‖alphaPath he u v z t y‖ ^ 2 *
        gradientNorm he u (fun t => (z t).1) (alphaPath he u v z) t y ^ 2 ≤
      ∑ i, pathDeriv e i (fun t y => ‖alphaPath he u v z t y‖ ^ 2) t y ^ 2 +
        C * ‖alphaPath he u v z t y‖ ^ 2 *
          (gradientNorm he u (fun t => (z t).1) (alphaPath he u v z) t y *
            (gradientNorm he u (fun t => (z t).1) (betaPath he u v z) t y +
              ‖alphaPath he u v z t y‖) +
            (gradientNorm he u (fun t => (z t).1) (betaPath he u v z) t y +
              ‖alphaPath he u v z t y‖) ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_two_mul_gradientNorm_sq_le_of_eventually (b := b) hdir hn hv
  exact ⟨C, hC, fun r z t y hz => h r z t y hz (.of_forall hv1)⟩

include hdir hn hv in
/-- **The derivatives of `α` are nearly complex linear** for left multiplication by `v`, up to the
derivative of `β`, where `v` is a unit field. -/
theorem exists_norm_sum_inner_smul_covariantPath_le : ∃ C, 0 ≤ C ∧ ∀ r z t y,
    IsPathAt he u v b r z t y → (∀ᶠ x in 𝓝 y, v x ⬝ᵥ v x = 1) → ∀ ξ : ℍ[ℝ],
      ‖∑ i, ⟪imQ (v y) * ξ, pathUnit i⟫ •
          covariantPath he u (fun t => (z t).1) i (alphaPath he u v z) t y +
        (∑ i, ⟪ξ, pathUnit i⟫ • covariantPath he u (fun t => (z t).1) i (alphaPath he u v z) t y) *
          imQ (direction he u y)‖ ≤
      C * ‖ξ‖ * (gradientNorm he u (fun t => (z t).1) (betaPath he u v z) t y +
        ‖alphaPath he u v z t y‖) := by
  have hV : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (v y) := imQCLM.contMDiff.comp hv
  obtain ⟨Q, hQ0, hQ⟩ := exists_norm_le_of_continuous
    fun i => (contMDiff_unitDeriv (he := he) i hV).continuous
  refine ⟨4 + 2 * Q, by positivity, fun r z t y hz hy ξ => ?_⟩
  have h1 := norm_sum_inner_smul_add_le hy.self_of_nhds (hn y)
    (fun i => imQ_mul_covariantPath_alphaPath (he := he) (u := u) hdir hn hv hz.smooth i t hy)
    (norm_dirac_alphaPath_le hdir hv hz) ξ
  have h2 : ∑ i, ‖unitDeriv he i (fun y => imQ (v y)) y‖ ≤ 4 * Q :=
    (Finset.sum_le_card_nsmul _ _ Q fun i _ => hQ i y).trans_eq (by simp)
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2
    (norm_nonneg (alphaPath he u v z t y))) (norm_nonneg ξ)
  have h4 : 0 ≤ ‖ξ‖ * (Q * gradientNorm he u (fun t => (z t).1) (betaPath he u v z) t y) :=
    mul_nonneg (norm_nonneg ξ) (mul_nonneg hQ0 (gradientNorm_nonneg _ _))
  have h5 := mul_nonneg (norm_nonneg ξ) (norm_nonneg (alphaPath he u v z t y))
  linarith

include hdir hn hv hv1 in
/-- **The derivative of `α` along `v`** is that in the direction of the time, up to the derivative
of `β`. -/
theorem exists_norm_sum_smul_covariantPath_le : ∃ C, 0 ≤ C ∧ ∀ r z t y, IsPathAt he u v b r z t y →
    ‖∑ k, v y k • covariantPath he u (fun t => (z t).1) (some k) (alphaPath he u v z) t y +
      covariantPath he u (fun t => (z t).1) none (alphaPath he u v z) t y *
        imQ (direction he u y)‖ ≤
      C * (gradientNorm he u (fun t => (z t).1) (betaPath he u v z) t y +
        ‖alphaPath he u v z t y‖) := by
  obtain ⟨C, hC, h⟩ :=
    exists_norm_sum_inner_smul_covariantPath_le (he := he) (b := b) hdir hn hv
  refine ⟨C, hC, fun r z t y hz => ?_⟩
  have h1 (k : Fin 3) : ⟪imQ (v y), imQ (Pi.single k 1)⟫ = v y k := by
    fin_cases k <;> simp [Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have h2 (k : Fin 3) : ⟪(1 : ℍ[ℝ]), imQ (Pi.single k 1)⟫ = 0 := by
    simp [Quaternion.inner_def, imQ_re]
  have h3 : ⟪imQ (v y), (1 : ℍ[ℝ])⟫ = 0 := by simp [Quaternion.inner_def, imQ_re]
  simpa [Fintype.sum_option, pathUnit, h1, h2, h3] using h r z t y hz (.of_forall hv1) 1

end SeibergWitten.LargeField
