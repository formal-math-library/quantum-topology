/-
The two-form of the zeros of a solution is nearly positive on complex planes.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Zeros
import Canon.Lemmas.SeibergWitten.MovingPath.LineDerivative
import Canon.Lemmas.SeibergWitten.MovingPath.ZeroFormAt

/-!
# The two-form of the zeros is nearly positive

For a solution of the expected size the product of the two-form of the zeros with a two-form that is
positive on complex planes is at least minus a multiple of the root of the strength `r`.

## Main result

* `SeibergWitten.MovingPath.exists_neg_le_wedge`
-/

open Complex EmbeddedContact Filter Manifold FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.MovingPath

section Algebra

variable {v η ζ : Fin 3 → ℝ} {P Q : ℍ[ℝ]} {x ε : ℝ}

/-- The product of a positive two-form with a two-form whose self-dual part is nearly `x v` and
whose anti-self-dual part is not larger than `x`. -/
theorem IsPositiveAt.neg_le (h : IsPositiveAt v η ζ) (hv : v ⬝ᵥ v = 1) (hP : ‖P - x • imQ v‖ ≤ ε)
    (hQ : ‖Q‖ ≤ x + ε) :
    -(2 * ε * (‖imQ η‖ + ‖imQ ζ‖)) ≤ ⟪imQ (η + ζ), P⟫ - ⟪imQ (η - ζ), Q⟫ := by
  have h1 : ‖imQ (η - ζ)‖ ≤ ⟪imQ (η + ζ), imQ v⟫ := by
    rw [IsPositiveAt, hv, Real.sqrt_one, mul_one] at h
    rwa [norm_imQ_eq, inner_imQ]
  have h2 : ⟪imQ (η + ζ), imQ v⟫ ≤ ‖imQ (η + ζ)‖ :=
    (real_inner_le_norm _ _).trans_eq (by rw [norm_imQ hv, mul_one])
  have h3 : ‖imQ (η + ζ)‖ ≤ ‖imQ η‖ + ‖imQ ζ‖ := by
    rw [imQ_add]
    exact norm_add_le _ _
  have h4 : ⟪imQ (η + ζ), P⟫ = x * ⟪imQ (η + ζ), imQ v⟫ + ⟪imQ (η + ζ), P - x • imQ v⟫ := by
    rw [inner_sub_right, real_inner_smul_right]
    ring
  have h5 := neg_le_of_abs_le ((abs_real_inner_le_norm (imQ (η + ζ)) (P - x • imQ v)).trans
    (mul_le_mul_of_nonneg_left hP (norm_nonneg _)))
  have h6 := (real_inner_le_norm (imQ (η - ζ)) Q).trans
    (mul_le_mul_of_nonneg_left hQ (norm_nonneg _))
  have h7 : 0 ≤ (x + ε) * (⟪imQ (η + ζ), imQ v⟫ - ‖imQ (η - ζ)‖) :=
    mul_nonneg ((norm_nonneg _).trans hQ) (sub_nonneg.2 h1)
  have h8 : 0 ≤ ε := (norm_nonneg _).trans hP
  have h9 := mul_le_mul_of_nonneg_left h2 h8
  have h10 := mul_le_mul_of_nonneg_left h3 h8
  rw [h4]
  linarith

/-- The product of two two-forms in terms of their self-dual and anti-self-dual parts. -/
theorem two_mul_dotProduct_add (η ζ f g : Fin 3 → ℝ) : 2 * (η ⬝ᵥ g + ζ ⬝ᵥ f) =
    ⟪imQ (η + ζ), imQ (f + g)⟫ - ⟪imQ (η - ζ), imQ (f - g)⟫ := by
  simp only [inner_imQ, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.sub_apply]
  ring

/-- The product of a two-form with the area form of a map to the complex numbers. -/
theorem two_mul_dotProduct_im_add (η ζ : Fin 3 → ℝ) (a : Option (Fin 3) → ℂ) :
    2 * ((η ⬝ᵥ fun k => (conj (a (some (k + 1))) * a (some (k + 2))).im) +
        ζ ⬝ᵥ fun k => (conj (a none) * a (some k)).im) =
      ⟪imQ (η + ζ), (∑ i, (a i).im • pathUnit i) * star (∑ i, (a i).re • pathUnit i)⟫ -
        ⟪imQ (η - ζ), star (∑ i, (a i).re • pathUnit i) * ∑ i, (a i).im • pathUnit i⟫ := by
  simp [Fintype.sum_option, Fin.sum_univ_three, dotProduct, pathUnit, Quaternion.inner_def, imQ_re,
    imQ_imI, imQ_imJ, imQ_imK]
  ring

/-- The real and the imaginary part of a nearly complex linear map, as quaternions. -/
theorem norm_sum_smul_pathUnit_le {a : Option (Fin 3) → ℂ} {M K : ℝ}
    (hM : ∀ ξ : ℍ[ℝ], ‖∑ i, ⟪ξ, pathUnit i⟫ • a i‖ ≤ M * ‖ξ‖)
    (hK : ∀ ξ : ℍ[ℝ], ‖∑ i, ⟪imQ v * ξ, pathUnit i⟫ • a i - I * ∑ i, ⟪ξ, pathUnit i⟫ • a i‖ ≤
      K * ‖ξ‖) : ‖∑ i, (a i).re • pathUnit i‖ ≤ M ∧
        ‖∑ i, (a i).im • pathUnit i - imQ v * ∑ i, (a i).re • pathUnit i‖ ≤ K := by
  set A := ∑ i, (a i).re • pathUnit i with hA
  set B := ∑ i, (a i).im • pathUnit i with hB
  have h2 (ξ : ℍ[ℝ]) : (∑ i, ⟪ξ, pathUnit i⟫ • a i).re = ⟪A, ξ⟫ ∧
      (∑ i, ⟪ξ, pathUnit i⟫ • a i).im = ⟪B, ξ⟫ := by
    simp only [re_sum, im_sum, smul_re, smul_im, hA, hB, sum_inner, real_inner_smul_left,
      smul_eq_mul]
    exact ⟨Finset.sum_congr rfl fun i _ => by rw [real_inner_comm, mul_comm],
      Finset.sum_congr rfl fun i _ => by rw [real_inner_comm, mul_comm]⟩
  have h0 {w : ℍ[ℝ]} {c : ℝ} (hw : ∀ ξ, ⟪w, ξ⟫ ≤ c * ‖ξ‖) : ‖w‖ ≤ c := by
    rcases (norm_nonneg w).eq_or_lt with h | h
    · have h3 := hw 1
      rw [norm_eq_zero.1 h.symm] at h3 ⊢
      simpa using h3
    · refine le_of_mul_le_mul_right ?_ h
      rw [← real_inner_self_eq_norm_mul_norm]
      exact hw w
  refine ⟨h0 fun ξ => ?_, h0 fun ξ => ?_⟩
  · rw [← (h2 ξ).1]
    exact (re_le_norm _).trans (hM ξ)
  · refine le_trans (le_of_eq ?_) ((re_le_norm _).trans (hK ξ))
    rw [sub_re, (h2 _).1, I_mul_re, (h2 ξ).2, inner_sub_left, inner_imQ_mul]
    ring

/-- The area form of a nearly complex linear map is nearly positive. -/
theorem IsPositiveAt.neg_le_im (h : IsPositiveAt v η ζ) (hv : v ⬝ᵥ v = 1)
    {a : Option (Fin 3) → ℂ} {M K : ℝ} (hM : ∀ ξ : ℍ[ℝ], ‖∑ i, ⟪ξ, pathUnit i⟫ • a i‖ ≤ M * ‖ξ‖)
    (hK : ∀ ξ : ℍ[ℝ], ‖∑ i, ⟪imQ v * ξ, pathUnit i⟫ • a i - I * ∑ i, ⟪ξ, pathUnit i⟫ • a i‖ ≤
      K * ‖ξ‖) : -(M * K * (‖imQ η‖ + ‖imQ ζ‖)) ≤
      (η ⬝ᵥ fun k => (conj (a (some (k + 1))) * a (some (k + 2))).im) +
        ζ ⬝ᵥ fun k => (conj (a none) * a (some k)).im := by
  have h1 := two_mul_dotProduct_im_add η ζ a
  obtain ⟨h3, h4⟩ := norm_sum_smul_pathUnit_le hM hK
  set A := ∑ i, (a i).re • pathUnit i
  set B := ∑ i, (a i).im • pathUnit i
  have h5 : B * star A - ‖A‖ ^ 2 • imQ v = (B - imQ v * A) * star A := by
    rw [sub_mul, mul_assoc, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq,
      Quaternion.mul_coe_eq_smul]
  have h6 : ‖B‖ ≤ ‖A‖ + K := by
    have h7 := norm_le_norm_sub_add B (imQ v * A)
    rw [norm_mul, norm_imQ hv, one_mul] at h7
    linarith
  have hK0 : 0 ≤ K := (norm_nonneg _).trans h4
  have h7 := mul_le_mul_of_nonneg_right h3 hK0
  have h8 := h.neg_le (P := B * star A) (Q := star A * B) (x := ‖A‖ ^ 2) (ε := M * K) hv ?_ ?_
  · linarith
  · rw [h5, norm_mul, norm_star]
    have := mul_le_mul h4 h3 (norm_nonneg _) hK0
    linarith
  · rw [norm_mul, norm_star]
    have := mul_le_mul_of_nonneg_left h6 (norm_nonneg A)
    linarith

/-- A vector that nearly commutes with `v` is nearly a multiple of `v`. -/
theorem norm_imQ_add_smul_le (hv : v ⬝ᵥ v = 1) {p : Fin 3 → ℝ} {T X : ℝ}
    (hT : ‖imQ p * imQ v - imQ v * imQ p‖ ≤ T) (hp : ⟪imQ p, imQ v⟫ ≤ -X)
    (hp' : -X - T ≤ ⟪imQ p, imQ v⟫) : ‖imQ p + X • imQ v‖ ≤ 2 * T := by
  have hT0 : 0 ≤ T := (norm_nonneg _).trans hT
  have e2 := (norm_sq_eq_add_commutator hv (imQ p + X • imQ v)).2
  have e3 : imQ v * (imQ p + X • imQ v) - (imQ p + X • imQ v) * imQ v =
      -(imQ p * imQ v - imQ v * imQ p) := by
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    abel
  have e4 : (imQ p + X • imQ v).re = 0 := by simp [imQ_re]
  rw [e3, e4, norm_neg, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_imQ hv, one_pow, mul_one] at e2
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  have e5 := pow_le_pow_left₀ (norm_nonneg _) hT 2
  have e6 : (⟪imQ p, imQ v⟫ + X) ^ 2 ≤ T ^ 2 := sq_le_sq' (by linarith) (by linarith)
  linarith [sq_nonneg T]

/-- The curvature of a solution is nearly negative: its self-dual part is nearly `-X v`, and its
anti-self-dual part is not larger than `X`. -/
theorem IsPositiveAt.dotProduct_add_le (h : IsPositiveAt v η ζ) (hv : v ⬝ᵥ v = 1)
    {f g p d : Fin 3 → ℝ} {E T X : ℝ} (hf : ∀ k, |f k - (p k + d k) / 4| ≤ E)
    (hg : ∀ k, |g k - (p k - d k) / 4| ≤ E) (hT : ‖imQ p * imQ v - imQ v * imQ p‖ ≤ T)
    (hp : ⟪imQ p, imQ v⟫ ≤ -X) (hp' : -X - T ≤ ⟪imQ p, imQ v⟫) (hd : ‖imQ d‖ ≤ X + T) :
    η ⬝ᵥ g + ζ ⬝ᵥ f ≤ (‖imQCLM‖ * (2 * E) + T) * (‖imQ η‖ + ‖imQ ζ‖) := by
  have hE : 0 ≤ E := (abs_nonneg _).trans (hf 0)
  have hT0 : 0 ≤ T := (norm_nonneg _).trans hT
  have h1 {f g : Fin 3 → ℝ} (h : ∀ k, |f k - g k / 2| ≤ E + E) :
      ‖imQ f - (2⁻¹ : ℝ) • imQ g‖ ≤ ‖imQCLM‖ * (2 * E) := by
    have e1 : imQ f - (2⁻¹ : ℝ) • imQ g = imQCLM (f - (2⁻¹ : ℝ) • g) := by
      rw [map_sub, map_smul, imQCLM_apply, imQCLM_apply]
    rw [e1]
    refine (imQCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_) imQCLM.opNorm_nonneg)
    refine le_of_eq_of_le (congrArg abs ?_) ((h k).trans_eq (two_mul E).symm)
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have h2 := h1 (f := f + g) (g := p) fun k => by
    refine le_of_eq_of_le (congrArg abs ?_) ((abs_add_le _ _).trans (add_le_add (hf k) (hg k)))
    rw [Pi.add_apply]
    ring
  have h3 := h1 (f := f - g) (g := d) fun k => by
    refine le_of_eq_of_le (congrArg abs ?_) ((abs_sub _ _).trans (add_le_add (hf k) (hg k)))
    rw [Pi.sub_apply]
    ring
  have h4 := norm_imQ_add_smul_le hv hT hp hp'
  have h5 : ‖-imQ (f + g) - (X / 2) • imQ v‖ ≤ ‖imQCLM‖ * (2 * E) + T := by
    have e2 : -imQ (f + g) - (X / 2) • imQ v =
        -(imQ (f + g) - (2⁻¹ : ℝ) • imQ p) - (2⁻¹ : ℝ) • (imQ p + X • imQ v) := by
      module
    rw [e2]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have h6 : ‖-imQ (f - g)‖ ≤ X / 2 + (‖imQCLM‖ * (2 * E) + T) := by
    have e4 := norm_le_norm_sub_add (imQ (f - g)) ((2⁻¹ : ℝ) • imQ d)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at e4
    rw [norm_neg]
    linarith
  have h7 := h.neg_le hv h5 h6
  have h8 := two_mul_dotProduct_add η ζ f g
  rw [inner_neg_right, inner_neg_right] at h7
  linarith

end Algebra

/-- Bounds for the two-form in terms of the area form and the curvature. -/
theorem neg_le_of_two_pi_mul_eq {W G V t a b : ℝ}
    (h : 2 * Real.pi * W = 16 * deriv Real.smoothTransition t * G -
      (1 - Real.smoothTransition t) * V) (ha : 0 ≤ a) (hb : 0 ≤ b) (hG : -a ≤ G) (hV : V ≤ b) :
    -(6 * a + b) ≤ W := by
  have h1 := Real.deriv_smoothTransition_nonneg t
  have h2 := mul_le_mul_of_nonneg_right (Real.deriv_smoothTransition_le_two t) ha
  have h3 := mul_le_mul_of_nonneg_left hG h1
  have h4 := mul_le_mul_of_nonneg_left hV (sub_nonneg.2 (Real.smoothTransition.le_one t))
  have h5 := mul_nonneg (Real.smoothTransition.nonneg t) hb
  by_contra! h6
  have h7 := mul_lt_mul_of_pos_left h6 Real.two_pi_pos
  nlinarith [Real.pi_gt_three]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn

/-- **The two-form of the zeros is nearly positive.** -/
theorem exists_neg_le_wedge [CompactSpace Y] [T2Space Y] (D κ : ℝ) : ∃ C, 1 ≤ C ∧
    ∀ l v r z τ t y, C ≤ r → IsFieldAt e D l v t y → IsBoundedAt he u l v κ r z t y →
      IsZeroForm he u (fun t y => l t y • v t y) z τ → ∀ θ : PathForm Y,
        IsPositiveAt (v t y) (θ.1 t y) (θ.2 t y) →
          -(C * √r * (‖θ.1 t y‖ + ‖θ.2 t y‖)) ≤ θ.wedge (.ofForm e τ) t y := by
  obtain ⟨Q, hQ0, hQ⟩ := exists_ofForm_eq (he := he) hdir hn
  obtain ⟨S, hS1, hS⟩ := exists_point_bounds (he := he) hn D κ
  obtain ⟨B, hB0, hB⟩ := exists_norm_sum_smul_vacuumDeriv_le (he := he) hdir hn D κ
  set N := ‖imQCLM‖
  have hN0 : 0 ≤ N := imQCLM.opNorm_nonneg
  set E := Q * (1 + D ^ 2)
  have hE0 : 0 ≤ E := by positivity
  have hS0 : 0 ≤ S := by linarith
  refine ⟨S + N * (6 * B ^ 2 + N * (2 * E) + S), le_add_of_le_of_nonneg hS1 (by positivity), ?_⟩
  intro l v r z τ t y hr hv hz hτ θ hθ
  obtain ⟨hD, hl, hlD⟩ := hv.length_bounds
  have hv1 := hv.eventually_dotProduct_self.self_of_nhds
  have hrS : S ≤ r := le_trans (le_add_of_nonneg_right (by positivity)) hr
  have hr1 : 1 ≤ r := hS1.trans hrS
  have hs1 : 1 ≤ √r := Real.one_le_sqrt.2 hr1
  obtain ⟨q, c, a, R, hq1, hq, hc, ha, hR, hk⟩ := hQ l v z τ t y hv.smooth_length
    hv.smooth_direction hz.smooth hv.eventually_dotProduct_self hl hτ
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := hS r hrS l v z t y hv hz _ _ rfl rfl
  have ha' : a = fun i => vacuumDeriv he u l v z q i t y := by
    funext i
    rw [ha, hc, vacuumDeriv]
  -- the area form of the derivative
  have h1 := hθ.neg_le_im (a := a) (M := B * √r) (K := B) hv1
    (fun ξ => by rw [ha']; exact (hB l v r z t y q hr1 hv hz k1 hq1 hq ξ).1)
    (fun ξ => by rw [ha']; exact (hB l v r z t y q hr1 hv hz k1 hq1 hq ξ).2)
  -- the curvature
  have hE1 : Q * (1 + derivSize e 1 v t y ^ 2) ≤ E := by
    refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ 1) hQ0
    exact pow_le_pow_left₀ (derivSize_nonneg _ _ _ _)
      ((derivSize_mono (by simp) v t y).trans hv.derivSize_direction_le) 2
  have h2 := hθ.dotProduct_add_le (f := fun k => R none (some k))
    (g := fun k => R (some (k + 1)) (some (k + 2)))
    (p := fun k => deriv (fun s => (z s).1 y k) t + MonopoleFloer.starCurvature he u (z t).1 y k)
    (d := antiSelfDual he u (fun t => (z t).1) t y) (E := E) (T := S * √r) hv1
    (fun k => (le_of_eq (congrArg abs ?_)).trans ((hR none (some k)).trans hE1))
    (fun k => (le_of_eq (congrArg abs ?_)).trans ((hR (some (k + 1)) (some (k + 2))).trans hE1))
    k4 k5 (le_trans ?_ k6) (k7.trans (add_le_add_right k8 _))
  rotate_left
  · simp only [pathCurvature, antiSelfDual]
    ring
  · change _ = R (some (k + 1)) (some (k + 2)) - MonopoleFloer.starCurvature he u (z t).1 y k / 2
    simp only [antiSelfDual]
    ring
  · have : S * 1 ≤ S * √r := by gcongr
    linarith
  -- the sum of the two parts
  have h6 : 2 * Real.pi * θ.wedge (.ofForm e τ) t y =
      16 * deriv Real.smoothTransition (8 * ‖c‖ ^ 2 - 5) *
          ((θ.1 t y ⬝ᵥ fun k => (conj (a (some (k + 1))) * a (some (k + 2))).im) +
            θ.2 t y ⬝ᵥ fun k => (conj (a none) * a (some k)).im) -
        (1 - Real.smoothTransition (8 * ‖c‖ ^ 2 - 5)) *
          ((θ.1 t y ⬝ᵥ fun k => R (some (k + 1)) (some (k + 2))) +
            θ.2 t y ⬝ᵥ fun k => R none (some k)) := by
    simp only [PathForm.wedge, dotProduct, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    linear_combination θ.1 t y k * (hk k).2 + θ.2 t y k * (hk k).1
  have h7 := neg_le_of_two_pi_mul_eq h6 (by positivity) (by positivity) h1 h2
  refine le_trans (neg_le_neg ?_) h7
  have h8 : ‖imQ (θ.1 t y)‖ + ‖imQ (θ.2 t y)‖ ≤ N * (‖θ.1 t y‖ + ‖θ.2 t y‖) := by
    rw [mul_add]
    exact add_le_add (imQCLM.le_opNorm _) (imQCLM.le_opNorm _)
  have h9 : 6 * B ^ 2 * √r + (N * (2 * E) + S * √r) ≤ (6 * B ^ 2 + N * (2 * E) + S) * √r := by
    have : N * (2 * E) * 1 ≤ N * (2 * E) * √r := by gcongr
    linarith
  have h10 := mul_le_mul h9 h8 (by positivity) (by positivity)
  have h11 : 0 ≤ S * √r * (‖θ.1 t y‖ + ‖θ.2 t y‖) := by positivity
  linarith

end SeibergWitten.MovingPath
