/-
The curvature of a solution on complex lines in coordinates.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Basic
import Canon.Lemmas.SeibergWitten.LargeField.Bounds
import Canon.Lemmas.SeibergWitten.LargeField.LineCurvature
import Canon.Lemmas.SeibergWitten.LargeField.SpinorSeries
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The curvature of a solution on complex lines

Let `(a, φ)` be a solution with the perturbation `r v - b`, and `φ = α + β`. The self-dual part of
its curvature is `-r (1 - |α|²) v` up to terms of order `√r`. If the anti-self-dual part is not
larger than `r (1 - |α|²)` up to such terms, then the curvature is nearly negative on complex lines,
and its sum over two of them is at least a fixed part of `-r (1 - |α|²)`.

## Main results

* `SeibergWitten.LargeField.exists_norm_sum_add_le`: the anti-self-dual part on two complex lines.
* `SeibergWitten.LargeField.exists_selfDual_le`: the self-dual part.
* `SeibergWitten.LargeField.exists_connectionCurvature_le`: the curvature in coordinates.
-/

open scoped Manifold ContDiff Topology Matrix Quaternion RealInnerProductSpace
open Set Manifold FurtherProofs.MonopoleKnot EmbeddedContact

noncomputable section

namespace SeibergWitten.LargeField

open VortexSurface (leftMul leftMul_apply)

section Algebra

variable {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)

include hv in
theorem imQ_mul_imQ_mul (ξ : ℍ[ℝ]) : imQ v * (imQ v * ξ) = -ξ := by
  rw [← mul_assoc, imQ_mul_self_of_dotProduct_self hv, neg_one_mul]

/-- The self-dual part on a complex line is its component along `v`. -/
theorem inner_mul_mul_star (P : ℍ[ℝ]) (v : Fin 3 → ℝ) (ξ : ℍ[ℝ]) :
    ⟪P, imQ v * ξ * star ξ⟫ = ‖ξ‖ ^ 2 * ⟪P, imQ v⟫ := by
  rw [mul_assoc, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq,
    Quaternion.mul_coe_eq_smul, real_inner_smul_right]

include hv in
/-- The anti-self-dual part is invariant under `v`. -/
theorem star_imQ_mul_mul (ξ η : ℍ[ℝ]) : star (imQ v * ξ) * (imQ v * η) = star ξ * η := by
  rw [star_mul, star_imQ, mul_assoc, neg_mul, imQ_mul_imQ_mul hv, neg_neg]

include hv in
/-- The self-dual part is invariant under `v` up to the part that does not commute with `v`. -/
theorem abs_inner_mul_star_sub_le (P ξ η : ℍ[ℝ]) :
    |⟪P, imQ v * η * star (imQ v * ξ)⟫ - ⟪P, η * star ξ⟫| ≤
      ‖P * imQ v - imQ v * P‖ * (‖ξ‖ * ‖η‖) := by
  have h1 : ⟪P, imQ v * η * star (imQ v * ξ)⟫ - ⟪P, η * star ξ⟫ =
      ⟪P * imQ v - imQ v * P, imQ v * (η * star ξ)⟫ := by
    have h2 : imQ v * η * star (imQ v * ξ) = -(imQ v * (η * star ξ) * imQ v) := by
      rw [star_mul, star_imQ]
      noncomm_ring
    rw [h2, inner_neg_right, inner_sub_left, inner_imQ_mul, inner_mul_imQ, imQ_mul_imQ_mul hv,
      inner_neg_right]
    ring
  rw [h1]
  refine (abs_real_inner_le_norm _ _).trans_eq ?_
  rw [norm_mul, norm_mul, norm_imQ hv, norm_star]
  ring

include hv hn in
/-- The part of the vector of a spinor that does not commute with `v`. -/
theorem norm_commutator_spinorVector_le (φ : ℍ[ℝ]) :
    ‖imQ (spinorVector n φ) * imQ v - imQ v * imQ (spinorVector n φ)‖ ≤
      4 * (‖alphaPart v n φ‖ * ‖betaPart v n φ‖) := by
  set α := alphaPart v n φ
  set β := betaPart v n φ
  have hα : imQ v * α = α * imQ n := imQ_mul_alphaPart hv hn
  have hβ : imQ v * β = -(β * imQ n) := imQ_mul_betaPart hv hn
  have hφ : φ = α + β := (alphaPart_add_betaPart v n φ).symm
  have hα' : star α * imQ v = imQ n * star α := by
    have h := congrArg star hα
    rwa [star_mul, star_mul, star_imQ, star_imQ, mul_neg, neg_mul, neg_inj] at h
  have hβ' : star β * imQ v = -(imQ n * star β) := by
    have h := congrArg star hβ
    rwa [star_neg, star_mul, star_mul, star_imQ, star_imQ, mul_neg, neg_mul, neg_inj] at h
  have hn' : imQ n * imQ n = -1 := imQ_mul_self_of_dotProduct_self hn
  have h1 : imQ (spinorVector n φ) * imQ v - imQ v * imQ (spinorVector n φ) =
      (2 : ℝ) • (α * star β) - (2 : ℝ) • (β * star α) := by
    have h2 : star φ * imQ v = imQ n * (star α - star β) := by
      rw [hφ, star_add, add_mul, hα', hβ']
      noncomm_ring
    have h3 : imQ v * φ = (α - β) * imQ n := by
      rw [hφ, mul_add, hα, hβ]
      noncomm_ring
    rw [imQ_spinorVector, mul_assoc (φ * imQ n), h2, ← mul_assoc, mul_assoc φ, hn', ← mul_assoc,
      ← mul_assoc, h3, mul_assoc (α - β), hn', hφ, star_add, two_smul, two_smul]
    noncomm_ring
  rw [h1]
  refine (norm_sub_le _ _).trans_eq ?_
  simp only [norm_smul, norm_mul, norm_star, Real.norm_ofNat]
  ring

/-- The anti-self-dual part on the sum of two complex lines. -/
theorem sq_add_sq_sub (hv : v ⬝ᵥ v = 1) (ξ η : ℍ[ℝ]) : (‖ξ‖ ^ 2 + ‖η‖ ^ 2) ^ 2 -
    ‖star ξ * (imQ v * ξ) + star η * (imQ v * η)‖ ^ 2 =
      ‖imQ v * (ξ * star η) - ξ * star η * imQ v‖ ^ 2 := by
  have h1 : ⟪star ξ * (imQ v * ξ), star η * (imQ v * η)⟫ =
      ⟪imQ v * (ξ * star η), ξ * star η * imQ v⟫ := by
    have h2 (a b : ℍ[ℝ]) : (a * b).re = (b * a).re := by
      rw [Quaternion.re_mul, Quaternion.re_mul]
      ring
    rw [Quaternion.inner_def, Quaternion.inner_def, mul_assoc, h2]
    simp only [star_mul, star_star, mul_assoc]
  rw [norm_add_sq_real, norm_sub_sq_real, h1]
  simp only [norm_mul, norm_star, norm_imQ hv]
  ring

end Algebra

section Form

variable {v : Fin 3 → ℝ} {P D : ℍ[ℝ]} {F : ℂ × ℂ →L[ℝ] ℍ[ℝ]} {T : ℂ × ℂ →L[ℝ] ℂ × ℂ}
  {w : ℂ × ℂ → ℂ × ℂ → ℝ} {E c S k X : ℝ}

/-- A two-form is bounded by its self-dual and its anti-self-dual part. -/
theorem abs_form_le (hw : ∀ x y, |w x y - (⟪P, F y * star (F x)⟫ + ⟪D, star (F x) * F y⟫) / 4| ≤
      E * ‖x‖ * ‖y‖) (hF : ∀ x, ‖F x‖ ≤ c * ‖x‖) (x y : ℂ × ℂ) :
    |w x y| ≤ (E + (‖P‖ + ‖D‖) * c ^ 2 / 4) * ‖x‖ * ‖y‖ := by
  have h1 : ‖F x‖ * ‖F y‖ ≤ c * ‖x‖ * (c * ‖y‖) :=
    mul_le_mul (hF x) (hF y) (norm_nonneg _) ((norm_nonneg _).trans (hF x))
  have h2 := abs_le.1 (hw x y)
  have h3 := abs_le.1 (abs_real_inner_le_norm P (F y * star (F x)))
  have h4 := abs_le.1 (abs_real_inner_le_norm D (star (F x) * F y))
  rw [norm_mul, norm_star, mul_comm ‖F y‖] at h3
  rw [norm_mul, norm_star] at h4
  have h5 := mul_le_mul_of_nonneg_left h1 (norm_nonneg P)
  have h6 := mul_le_mul_of_nonneg_left h1 (norm_nonneg D)
  rw [abs_le]
  constructor <;> linarith

/-- On a complex line only the component of the self-dual part along `v` counts. -/
theorem form_le (hv : v ⬝ᵥ v = 1)
    (hw : ∀ x y, |w x y - (⟪P, F y * star (F x)⟫ + ⟪D, star (F x) * F y⟫) / 4| ≤
      E * ‖x‖ * ‖y‖) (hF : ∀ x, ‖F x‖ ≤ c * ‖x‖) (hE : 0 ≤ E) (hFT : ∀ x, F (T x) = imQ v * F x)
    (hT : ∀ x, ‖T x‖ ≤ 2 * ‖x‖) (hk : 0 ≤ k) (hPD : ⟪P, imQ v⟫ + ‖D‖ ≤ k) (x : ℂ × ℂ) :
    w x (T x) ≤ (k * c ^ 2 / 4 + 2 * E) * ‖x‖ ^ 2 := by
  have h1 := (abs_le.1 (hw x (T x))).2
  have h2 := real_inner_le_norm D (star (F x) * (imQ v * F x))
  rw [hFT, inner_mul_mul_star] at h1
  rw [norm_mul, norm_mul, norm_star, norm_imQ hv, one_mul, ← sq] at h2
  have h3 := mul_le_mul_of_nonneg_left (hT x) (by positivity : 0 ≤ E * ‖x‖)
  have h4 := mul_le_mul_of_nonneg_right hPD (sq_nonneg ‖F x‖)
  have h5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hF x) 2) hk
  linarith

/-- The form is nearly invariant if the self-dual part nearly commutes with `v`. -/
theorem abs_form_sub_le (hv : v ⬝ᵥ v = 1)
    (hw : ∀ x y, |w x y - (⟪P, F y * star (F x)⟫ + ⟪D, star (F x) * F y⟫) / 4| ≤
      E * ‖x‖ * ‖y‖) (hF : ∀ x, ‖F x‖ ≤ c * ‖x‖) (hE : 0 ≤ E) (hFT : ∀ x, F (T x) = imQ v * F x)
    (hT : ∀ x, ‖T x‖ ≤ 2 * ‖x‖) (hP : ‖P * imQ v - imQ v * P‖ ≤ k) (x y : ℂ × ℂ) :
    |w (T x) (T y) - w x y| ≤ (k * c ^ 2 / 4 + 5 * E) * ‖x‖ * ‖y‖ := by
  have h1 := abs_le.1 (hw x y)
  have h2 := abs_le.1 (hw (T x) (T y))
  have h3 := abs_inner_mul_star_sub_le hv P (F x) (F y)
  rw [hFT, hFT, star_imQ_mul_mul hv] at h2
  have h4 : ‖P * imQ v - imQ v * P‖ * (‖F x‖ * ‖F y‖) ≤ k * (c * ‖x‖ * (c * ‖y‖)) :=
    mul_le_mul hP (mul_le_mul (hF x) (hF y) (norm_nonneg _) ((norm_nonneg _).trans (hF x)))
      (by positivity) ((norm_nonneg _).trans hP)
  have h5 : E * ‖T x‖ * ‖T y‖ ≤ E * (2 * ‖x‖) * (2 * ‖y‖) := by
    gcongr
    exacts [hT x, hT y]
  have h6 := abs_le.1 (h3.trans h4)
  rw [abs_le]
  constructor <;> linarith

/-- The sum of the form over two complex lines. -/
theorem le_neg_form (hw : ∀ x y, |w x y - (⟪P, F y * star (F x)⟫ + ⟪D, star (F x) * F y⟫) / 4| ≤
      E * ‖x‖ * ‖y‖) (hF : ∀ x, ‖F x‖ ≤ c * ‖x‖) (hE : 0 ≤ E) (hFT : ∀ x, F (T x) = imQ v * F x)
    (hT : ∀ x, ‖T x‖ ≤ 2 * ‖x‖) {δ : ℝ}
    (hδ : ‖star (F (1, 0)) * F (T (1, 0)) + star (F (0, 1)) * F (T (0, 1))‖ + δ ≤
      ‖F (1, 0)‖ ^ 2 + ‖F (0, 1)‖ ^ 2) (hδ0 : 0 ≤ δ) (hk : 0 ≤ k) (hS : 0 ≤ S)
    (hP : ⟪P, imQ v⟫ ≤ S - X) (hX : -S ≤ X) (hD : ‖D‖ ≤ X + k) :
    δ / 4 * X ≤ c ^ 2 * (2 * S + k) / 2 + 4 * E - w (1, 0) (T (1, 0)) - w (0, 1) (T (0, 1)) := by
  have e0 : ‖((1, 0) : ℂ × ℂ)‖ = 1 ∧ ‖((0, 1) : ℂ × ℂ)‖ = 1 := by simp [Prod.norm_def]
  have h1 := (abs_le.1 (hw (1, 0) (T (1, 0)))).2
  have h2 := (abs_le.1 (hw (0, 1) (T (0, 1)))).2
  have h3 := mul_le_mul_of_nonneg_left (hT (1, 0)) hE
  have h4 := mul_le_mul_of_nonneg_left (hT (0, 1)) hE
  have h5 := pow_le_pow_left₀ (norm_nonneg _) (hF (1, 0)) 2
  have h6 := pow_le_pow_left₀ (norm_nonneg _) (hF (0, 1)) 2
  have h7 := real_inner_le_norm D (star (F (1, 0)) * F (T (1, 0)) + star (F (0, 1)) * F (T (0, 1)))
  rw [inner_add_right] at h7
  rw [hFT (1, 0), inner_mul_mul_star, ← hFT] at h1
  rw [hFT (0, 1), inner_mul_mul_star, ← hFT] at h2
  rw [e0.1] at h1 h3 h5
  rw [e0.2] at h2 h4 h6
  set N := ‖F (1, 0)‖ ^ 2 + ‖F (0, 1)‖ ^ 2
  set M := ‖star (F (1, 0)) * F (T (1, 0)) + star (F (0, 1)) * F (T (0, 1))‖
  have hM : 0 ≤ M := norm_nonneg _
  have hN : N ≤ 2 * c ^ 2 := by linarith
  have hN0 : 0 ≤ N := by positivity
  have h8 := mul_le_mul_of_nonneg_left hP hN0
  have h9 := mul_le_mul_of_nonneg_right hD hM
  have h10 : (N - M - δ) * -S ≤ (N - M - δ) * X := by
    gcongr
    exact sub_nonneg.2 (le_sub_iff_add_le'.2 hδ)
  have h11 : k * M ≤ k * N := by gcongr; linarith
  have h12 : (N - M - δ) * S ≤ N * S := by gcongr; linarith
  have h13 : (2 * S + k) * N ≤ (2 * S + k) * (2 * c ^ 2) := by gcongr
  linarith

end Form

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ} {Φ : ℂ × ℂ → ℝ × Y} {p : ℂ × ℂ}
  {U V : Set (ℂ × ℂ)} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}

/-- **Two complex lines** span the tangent space: on them the anti-self-dual part is smaller than
the self-dual part. -/
theorem norm_sum_lt (hv : v (Φ p).2 ⬝ᵥ v (Φ p).2 = 1) (hΦ : IsBox (leftMul he v) V Φ J)
    (hp : p ∈ V) (hJ : ∀ x, ‖J p x - Complex.I • x‖ ≤ ‖x‖ / 8) :
    ‖star (boxQuaternion he Φ p (1, 0)) * boxQuaternion he Φ p (J p (1, 0)) +
      star (boxQuaternion he Φ p (0, 1)) * boxQuaternion he Φ p (J p (0, 1))‖ <
      ‖boxQuaternion he Φ p (1, 0)‖ ^ 2 + ‖boxQuaternion he Φ p (0, 1)‖ ^ 2 := by
  set F := boxQuaternion he Φ p
  set m := imQ (v (Φ p).2)
  have hF : Function.Injective F := boxQuaternion_injective (hΦ.injective_boxDeriv p hp)
  have h1 := sq_add_sq_sub hv (F (1, 0)) (F (0, 1))
  rw [boxQuaternion_apply hΦ hp, boxQuaternion_apply hΦ hp]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) (sub_pos.1 ?_)
  rw [h1]
  refine sq_pos_of_ne_zero (norm_ne_zero_iff.2 fun h2 => ?_)
  have h3 := (norm_sq_eq_add_commutator hv (F (1, 0) * star (F (0, 1)))).1
  set a := (F (1, 0) * star (F (0, 1))).re
  set b := ⟪F (1, 0) * star (F (0, 1)), m⟫
  rw [h2, norm_zero] at h3
  have h4 : F (1, 0) * star (F (0, 1)) = (a : ℍ[ℝ]) + b • m := by
    have h5 : F (1, 0) * star (F (0, 1)) - (a : ℍ[ℝ]) - b • m = 0 := by simpa using h3
    rw [sub_sub] at h5
    exact sub_eq_zero.1 h5
  have h5 : F (‖F (0, 1)‖ ^ 2 • (1, 0)) = F (a • (0, 1) + b • J p (0, 1)) := by
    have h6 := congrArg (· * F (0, 1)) h4
    simp only [mul_assoc, Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self,
      Quaternion.mul_coe_eq_smul, add_mul, Quaternion.coe_mul_eq_smul, smul_mul_assoc] at h6
    rw [map_smul, map_add, map_smul, map_smul, boxQuaternion_apply hΦ hp, sq, h6]
  have h6 := hF h5
  have h7 := congrArg Prod.snd h6
  have h8 := (Complex.abs_im_le_norm _).trans ((norm_snd_le _).trans (hJ (0, 1)))
  have h9 := congrArg Complex.im h7
  have h10 := congrArg Complex.re h7
  simp at h8 h9 h10
  have hb : b = 0 := h9.resolve_right fun h => by
    rw [h] at h8
    norm_num at h8
  have ha : a = 0 := by simpa [hb] using h10.symm
  rw [ha, hb, zero_smul, zero_smul, add_zero] at h6
  have h11 := congrArg Prod.fst h6
  simp at h11
  exact one_ne_zero (congrArg Prod.snd (hF (h11.trans (map_zero F).symm)))

theorem exists_norm_sum_add_le (hv : ∀ p ∈ V, v (Φ p).2 ⬝ᵥ v (Φ p).2 = 1)
    (hUc : IsCompact (closure U)) (hUV : closure U ⊆ V) (hV : IsOpen V)
    (hΦ : IsBox (leftMul he v) V Φ J) {C : ℝ} (hJ : IsNearlyStandard J C U) :
    ∃ δ, 0 < δ ∧ ∀ p ∈ closure U,
      ‖star (boxQuaternion he Φ p (1, 0)) * boxQuaternion he Φ p (J p (1, 0)) +
        star (boxQuaternion he Φ p (0, 1)) * boxQuaternion he Φ p (J p (0, 1))‖ + δ ≤
        ‖boxQuaternion he Φ p (1, 0)‖ ^ 2 + ‖boxQuaternion he Φ p (0, 1)‖ ^ 2 := by
  have hF := (continuousOn_boxQuaternion (he := he) hV hΦ.contMDiffOn).mono hUV
  have hJc := hΦ.contDiffOn.continuousOn.mono hUV
  have hF1 (x : ℂ × ℂ) : ContinuousOn (fun p => boxQuaternion he Φ p x) (closure U) :=
    hF.clm_apply continuousOn_const
  have hF2 (x : ℂ × ℂ) : ContinuousOn (fun p => boxQuaternion he Φ p (J p x)) (closure U) :=
    hF.clm_apply (hJc.clm_apply continuousOn_const)
  have h1 (p : ℂ × ℂ) (hp : p ∈ closure U) (x : ℂ × ℂ) : ‖J p x - Complex.I • x‖ ≤ ‖x‖ / 8 :=
    ContinuousWithinAt.closure_le hp (f := fun p => ‖J p x - Complex.I • x‖)
      (g := fun _ => ‖x‖ / 8) ((((hJc.clm_apply continuousOn_const).sub
        continuousOn_const).norm p hp).mono subset_closure) continuousWithinAt_const
      fun q hq => hJ.norm_sub_smul_le q hq x
  obtain ⟨δ, hδ, h⟩ := hUc.exists_forall_le' (f := fun p =>
    ‖boxQuaternion he Φ p (1, 0)‖ ^ 2 + ‖boxQuaternion he Φ p (0, 1)‖ ^ 2 -
      ‖star (boxQuaternion he Φ p (1, 0)) * boxQuaternion he Φ p (J p (1, 0)) +
        star (boxQuaternion he Φ p (0, 1)) * boxQuaternion he Φ p (J p (0, 1))‖)
    ((((hF1 _).norm.pow 2).add ((hF1 _).norm.pow 2)).sub
      (((hF1 _).star.mul (hF2 _)).add ((hF1 _).star.mul (hF2 _))).norm) (a := 0)
    fun p hp => sub_pos.2 (norm_sum_lt (hv p (hUV hp)) hΦ (hUV hp) (h1 p hp))
  exact ⟨δ, hδ, fun p hp => le_sub_iff_add_le'.1 (h p hp)⟩

section Path

variable [CompactSpace Y] (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

include hn hb in
/-- **The self-dual part of the curvature** of a solution is nearly a multiple of `v`. -/
theorem exists_selfDual_le {κ : ℝ} (hκ : 0 ≤ κ) : ∃ C, 1 ≤ C ∧ ∀ r, C ≤ r → ∀ z t y,
    IsPathAt he u v b r z t y → v y ⬝ᵥ v y = 1 → ‖(z t).2 y‖ ^ 2 ≤ 1 + κ / r →
    r * ‖betaPath he u v z t y‖ ^ 2 ≤ κ → ∃ P : ℍ[ℝ],
      (P = imQ fun k => deriv (fun s => (z s).1 y k) t +
        MonopoleFloer.starCurvature he u (z t).1 y k) ∧
      ‖P‖ ≤ C * r ∧ ‖P * imQ (v y) - imQ (v y) * P‖ ≤ C * √r ∧
      ⟪P, imQ (v y)⟫ ≤ C - r * (1 - ‖alphaPath he u v z t y‖ ^ 2) ∧
      -C ≤ r * (1 - ‖alphaPath he u v z t y‖ ^ 2) := by
  obtain ⟨β, hβ⟩ := isCompact_univ.exists_bound_of_continuousOn
    (imQCLM.continuous.comp hb.continuous).continuousOn
  have hc : 0 ≤ (1 + κ) * (1 + κ) := by positivity
  have hβ0 := abs_nonneg β
  refine ⟨4 * ((1 + κ) * (1 + κ)) + 2 * |β| + (2 + κ + |β|), by linarith,
    fun r hr z t y hz hv h4 h5 => ⟨_, rfl, ?_⟩⟩
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hb1 : ‖imQ (b y)‖ ≤ |β| := (hβ y (mem_univ y)).trans (le_abs_self β)
  have h3 : κ / r ≤ κ := div_le_self hκ hr1
  have h6 : ‖(z t).2 y‖ ^ 2 = ‖alphaPath he u v z t y‖ ^ 2 + ‖betaPath he u v z t y‖ ^ 2 :=
    norm_sq_eq hv (hn y)
  set A := ‖alphaPath he u v z t y‖
  set b' := ‖betaPath he u v z t y‖
  set φ := (z t).2 y
  have hP : (imQ fun k => deriv (fun s => (z s).1 y k) t +
      MonopoleFloer.starCurvature he u (z t).1 y k) =
        r • (imQ (spinorVector (direction he u y) φ) - imQ (v y)) + imQ (b y) := by
    simp only [← imQCLM_apply]
    rw [← map_sub, ← map_smul, ← map_add]
    congr 1
    funext k
    rw [hz.deriv_form.self_of_nhds k]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, φ]
    ring
  have hrs : √r * √r = r := Real.mul_self_sqrt hr0.le
  have hm := norm_imQ hv
  have hA : A ≤ 1 + κ := by nlinarith [norm_nonneg (alphaPath he u v z t y), sq_nonneg b']
  have hb' : √r * b' ≤ 1 + κ := by
    have : (√r * b') ^ 2 ≤ κ := by rwa [mul_pow, Real.sq_sqrt hr0.le]
    nlinarith [sq_nonneg (√r * b' - 1)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hP]
    have e1 : ‖imQ (spinorVector (direction he u y) φ)‖ = ‖φ‖ ^ 2 := by
      rw [imQ_spinorVector, norm_mul, norm_mul, norm_star, norm_imQ (hn y)]
      ring
    have e2 := norm_sub_le (imQ (spinorVector (direction he u y) φ)) (imQ (v y))
    have e3 := norm_add_le (r • (imQ (spinorVector (direction he u y) φ) - imQ (v y))) (imQ (b y))
    rw [norm_smul, Real.norm_of_nonneg hr0.le] at e3
    rw [e1, hm] at e2
    have e4 := mul_le_mul_of_nonneg_left (e2.trans (by linarith : ‖φ‖ ^ 2 + 1 ≤ 2 + κ)) hr0.le
    nlinarith
  · have e1 : (imQ fun k => deriv (fun s => (z s).1 y k) t +
        MonopoleFloer.starCurvature he u (z t).1 y k) * imQ (v y) - imQ (v y) *
          (imQ fun k => deriv (fun s => (z s).1 y k) t +
            MonopoleFloer.starCurvature he u (z t).1 y k) =
        r • (imQ (spinorVector (direction he u y) φ) * imQ (v y) -
          imQ (v y) * imQ (spinorVector (direction he u y) φ)) +
          (imQ (b y) * imQ (v y) - imQ (v y) * imQ (b y)) := by
      rw [hP, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub]
      module
    have e2 := norm_commutator_spinorVector_le hv (hn y) φ
    have e3 : ‖imQ (b y) * imQ (v y) - imQ (v y) * imQ (b y)‖ ≤ 2 * |β| := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, hm]
      linarith
    have e4 : r * (A * b') ≤ √r * ((1 + κ) * (1 + κ)) := by
      rw [show r * (A * b') = √r * (A * (√r * b')) by linear_combination -(A * b') * hrs]
      gcongr
    have hs1 : 1 ≤ √r := Real.one_le_sqrt.2 hr1
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hr0.le]
    have e5 := mul_le_mul_of_nonneg_left e2 hr0.le
    have e6 : 0 ≤ 2 + κ + |β| := by positivity
    change r * _ ≤ r * (4 * (A * b')) at e5
    nlinarith
  · have e1 := sum_spinorVector_mul (direction he u y) (v y) φ
    have e2 : ⟪imQ (spinorVector (direction he u y) φ), imQ (v y)⟫ = A ^ 2 - b' ^ 2 := by
      rw [inner_imQ, e1]
      rfl
    have e3 := (real_inner_le_norm (imQ (b y)) (imQ (v y))).trans_eq (by rw [hm, mul_one])
    rw [hP, inner_add_left, real_inner_smul_left, inner_sub_left, e2, real_inner_self_eq_norm_sq,
      hm]
    have e4 : 0 ≤ r * b' ^ 2 := by positivity
    linarith
  · have e1 : r * (A ^ 2 - 1) ≤ κ := by
      have e2 : A ^ 2 - 1 ≤ κ / r := by linarith [sq_nonneg b']
      calc r * (A ^ 2 - 1) ≤ r * (κ / r) := by gcongr
        _ = κ := by field_simp
    linarith

include hdir hn hb in
/-- **The curvature of a solution in coordinates**: it is nearly negative on complex lines, and at
least a fixed part of `r (1 - |α|²)` on one of two lines. -/
theorem exists_connectionCurvature_le [T2Space Y] (hUc : IsCompact (closure U))
    (hUV : closure U ⊆ V) (hV : IsOpen V) (hΦ : IsBox (leftMul he v) V Φ J)
    (hv : ∀ p ∈ V, v (Φ p).2 ⬝ᵥ v (Φ p).2 = 1) {C : ℝ} (hJ : IsNearlyStandard J C U)
    {q : ℂ × ℂ → ℍ[ℝ]} (hq : ContDiffOn ℝ ∞ q V) (hq1 : ∀ p ∈ V, ‖q p‖ = 1) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ K, ∀ r, K ≤ r → ∀ z A, A = lineConnection he u (fun t => (z t).1) Φ q → ∀ p ∈ U,
      IsPathAt he u v b r z (Φ p).1 (Φ p).2 → ‖(z (Φ p).1).2 (Φ p).2‖ ^ 2 ≤ 1 + κ / r →
      r * ‖betaPath he u v z (Φ p).1 (Φ p).2‖ ^ 2 ≤ κ →
      ‖imQ (antiSelfDual he u (fun t => (z t).1) (Φ p).1 (Φ p).2)‖ ≤
        r * (1 - ‖alphaPath he u v z (Φ p).1 (Φ p).2‖ ^ 2) + κ * √r →
      (∀ x y, |connectionCurvature A p x y| ≤ K * r * ‖x‖ * ‖y‖) ∧
      (∀ x, connectionCurvature A p x (J p x) ≤ K * √r * ‖x‖ ^ 2) ∧
      (∀ x y, |connectionCurvature A p (J p x) (J p y) - connectionCurvature A p x y| ≤
        K * √r * ‖x‖ * ‖y‖) ∧
      0 ≤ K * √r - connectionCurvature A p (1, 0) (J p (1, 0)) -
        connectionCurvature A p (0, 1) (J p (0, 1)) ∧
      r * (1 - ‖alphaPath he u v z (Φ p).1 (Φ p).2‖ ^ 2) ≤ K * (K * √r -
        connectionCurvature A p (1, 0) (J p (1, 0)) -
          connectionCurvature A p (0, 1) (J p (0, 1))) := by
  obtain ⟨S, hS, h1⟩ := exists_selfDual_le (he := he) (v := v) hn hb hκ
  obtain ⟨E, hE, h2⟩ :=
    exists_abs_connectionCurvature_sub_le hdir hn hUc hUV hV hΦ.contMDiffOn hq hq1
  obtain ⟨δ, hδ, h3⟩ := exists_norm_sum_add_le hv hUc hUV hV hΦ hJ
  obtain ⟨c, hc⟩ := hUc.exists_bound_of_continuousOn (f := boxQuaternion he Φ)
    ((continuousOn_boxQuaternion hV hΦ.contMDiffOn).mono hUV)
  have hδS : 0 ≤ δ * S := by positivity
  have hδ4 : 0 < 4 / δ := by positivity
  have hc2 : 0 ≤ c ^ 2 * (2 * S + κ + 1) := by positivity
  set K := c ^ 2 * (2 * S + κ + 1) + 5 * E + δ * S + 4 / δ + S
  refine ⟨K, fun r hr z A hA p hp hz hφ hβ hD => ?_⟩
  have hp' := subset_closure hp
  have hvp := hv p (hUV hp')
  have hr1 : 1 ≤ r := by linarith
  have hs1 : 1 ≤ √r := Real.one_le_sqrt.2 hr1
  have hsr : √r ≤ r := by nlinarith [Real.mul_self_sqrt (by linarith : 0 ≤ r)]
  obtain ⟨P, hP, p1, p2, p3, p4⟩ := h1 r (by linarith) z _ _ hz hvp hφ hβ
  have h4 := h2 (fun t => (z t).1) hz.smooth.1 p hp'
  rw [← hA, ← hP] at h4
  have hFT := boxQuaternion_apply hΦ (hUV hp')
  have hF := (boxQuaternion he Φ p).le_of_opNorm_le (hc p hp')
  have hT (x : ℂ × ℂ) : ‖J p x‖ ≤ 2 * ‖x‖ := by
    have e1 := hJ.norm_sub_smul_le p hp x
    have e2 := norm_le_norm_sub_add (J p x) (Complex.I • x)
    rw [norm_smul, Complex.norm_I, one_mul] at e2
    linarith [norm_nonneg x]
  have hX : r * (1 - ‖alphaPath he u v z (Φ p).1 (Φ p).2‖ ^ 2) ≤ r :=
    mul_le_of_le_one_right (by linarith)
      (sub_le_self _ (sq_nonneg ‖alphaPath he u v z (Φ p).1 (Φ p).2‖))
  refine ⟨fun x y => (abs_form_le h4 hF x y).trans ?_, fun x => (form_le hvp h4 hF hE hFT hT
    (k := S + κ * √r) (by positivity) (by linarith) x).trans ?_,
    fun x y => (abs_form_sub_le hvp h4 hF hE hFT hT p2 x y).trans ?_, ?_⟩
  · gcongr
    have e1 := hD.trans (add_le_add_left hX (κ * √r))
    have e2 : E ≤ E * r := le_mul_of_one_le_right hE hr1
    have e3 : (‖P‖ + ‖imQ (antiSelfDual he u (fun t => (z t).1) (Φ p).1 (Φ p).2)‖) * c ^ 2 ≤
        (S * r + (r + κ * r)) * c ^ 2 := by
      gcongr
      exact e1.trans (by gcongr)
    have e4 : 0 ≤ (7 * S + 3 * κ + 3) * (c ^ 2 * r) := by positivity
    have e5 : 0 ≤ (4 * E + δ * S + 4 / δ + S) * r := by positivity
    simp only [K]
    linarith
  · gcongr
    have e1 : (2 * E + S * c ^ 2 / 4) * 1 ≤ (2 * E + S * c ^ 2 / 4) * √r := by gcongr
    have e2 : 0 ≤ (7 * S + 3 * κ + 4) * c ^ 2 / 4 * √r := by positivity
    have e3 : 0 ≤ (3 * E + δ * S + 4 / δ + S) * √r := by positivity
    simp only [K]
    linarith
  · gcongr
    have e1 : 5 * E * 1 ≤ 5 * E * √r := by gcongr
    have e2 : 0 ≤ (7 * S / 4 + κ + 1) * c ^ 2 * √r := by positivity
    have e3 : 0 ≤ (δ * S + 4 / δ + S) * √r := by positivity
    simp only [K]
    linarith
  · have h5 := le_neg_form h4 hF hE hFT hT (h3 p hp') hδ.le (k := κ * √r) (by positivity)
      (by positivity) p3 p4 hD
    set R := connectionCurvature A p (1, 0) (J p (1, 0))
    set R' := connectionCurvature A p (0, 1) (J p (0, 1))
    set X := r * (1 - ‖alphaPath he u v z (Φ p).1 (Φ p).2‖ ^ 2)
    have e1 : δ / 4 * X + δ * S ≤ K * √r - R - R' := by
      have e2 : (4 * E + δ * S + c ^ 2 * S) * 1 ≤ (4 * E + δ * S + c ^ 2 * S) * √r := by gcongr
      have e3 : 0 ≤ (c ^ 2 * (S + κ / 2 + 1) + E + 4 / δ + S) * √r := by positivity
      simp only [K]
      linarith
    have e2 : 0 ≤ δ / 4 * (X + S) := by
      have : 0 ≤ X + S := neg_le_iff_add_nonneg.1 p4
      positivity
    have e3 : 4 / δ * (δ / 4 * X + δ * S) = X + 4 * S := by field_simp
    have e4 : 4 / δ * (δ / 4 * X + δ * S) ≤ K * (δ / 4 * X + δ * S) := by
      gcongr
      · linarith
      · linarith
    have e5 := mul_le_mul_of_nonneg_left e1 (by linarith : 0 ≤ K)
    constructor <;> linarith

end Path

end SeibergWitten.LargeField
