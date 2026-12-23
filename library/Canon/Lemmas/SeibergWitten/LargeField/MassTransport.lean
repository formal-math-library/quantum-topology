/-
The mass of a solution with a large perturbation against derivatives of cut-offs.
-/
import Canon.Lemmas.FloerAnalysis.SpinPairing.GaugeClutch
import Canon.Lemmas.Manifold.FrameHodge.Primitive
import Canon.Lemmas.Manifold.FrameStokes
import Canon.Lemmas.SeibergWitten.LargeField.MeanEnergy
import Canon.Lemmas.SeibergWitten.LargeField.TimeDerivative
import Canon.Lemmas.SeibergWitten.LargeField.VacuumSeries
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.LargeField.SmoothNorm

/-!
# The mass along the field and along the time

Let `(a, φ)` be a solution with the perturbation `r v - b` over an open set `U` of a closed
three-manifold, for times between `-S` and `S`. The density of its mass is `r |1 - |α|²|`. Up to the
derivative of the connection in the time and the part `β` of the spinor it is minus the component of
the curvature along `v`. The curvature is closed. So the derivative of a cut-off `η²` along `v` or
along the time has an integral against the mass that is bounded by the root of the mass with the
weight `η²`, with the same constant for all cut-offs of a given size.

## Main definition

* `SeibergWitten.LargeField.IsTamePathOn`: solutions over an open set with a small part `β`.

## Main results

* `SeibergWitten.LargeField.exists_abs_integral_dotProduct_add_le`: the curvature is the mass.
* `SeibergWitten.LargeField.exists_abs_integral_frameDeriv_le`: derivatives along the field.
* `SeibergWitten.LargeField.exists_abs_integral_deriv_le`: derivatives in the time.
-/

open scoped Manifold ContDiff RealInnerProductSpace Matrix Topology
open Set Quaternion Manifold MeasureTheory FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

/-- **The curvature in a direction** `l` of a solution at a point: up to the derivative `A` of the
connection in the time and the part `β` it is the density of the mass. -/
theorem abs_dotProduct_add_le {v n l A F b : Fin 3 → ℝ} {φ : ℍ[ℝ]} {r κ L B : ℝ}
    (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) (hr : 0 < r) (hκ : 0 < κ) (hκr : κ ≤ r)
    (hL : ‖imQ l‖ ≤ L) (hb : ‖imQ b‖ ≤ B) (hφ : ‖φ‖ ≤ 2)
    (hβ : r * ‖betaPart v n φ‖ ^ 2 ≤ κ * (1 - ‖alphaPart v n φ‖ ^ 2 + κ / r))
    (h : ∀ k, A k = -F k + r * (spinorVector n φ k - v k) + b k) :
    |l ⬝ᵥ F + (l ⬝ᵥ v) * (r * |1 - ‖alphaPart v n φ‖ ^ 2|)| ≤
      L * (‖imQ A‖ + 12 * (r * ‖betaPart v n φ‖) + (B + 2 * κ)) := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans hL
  have h0 (w : Fin 3 → ℝ) : |l ⬝ᵥ w| ≤ L * ‖imQ w‖ := by
    have h1 := abs_real_inner_le_norm (imQ l) (imQ w)
    rw [inner_imQ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  have h1 := h0 A
  have h2 := h0 v
  have h2' := (h0 b).trans (mul_le_mul_of_nonneg_left hb hL0)
  rw [norm_imQ hv, mul_one] at h2
  have hφ2 := norm_sq_eq (φ := φ) hv hn
  set α := ‖alphaPart v n φ‖
  set β := ‖betaPart v n φ‖
  have h3 : |l ⬝ᵥ spinorVector n φ - (α ^ 2 - β ^ 2) * (l ⬝ᵥ v)| ≤ 6 * L * (α * β) := by
    have h4 : l ⬝ᵥ spinorVector n φ - (α ^ 2 - β ^ 2) * (l ⬝ᵥ v) =
        ∑ k, l k * (spinorVector n φ k - (α ^ 2 - β ^ 2) * v k) := by
      simp only [dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm (l _)]
    rw [h4]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
      (L * (2 * (α * β))) fun k _ => ?_).trans_eq ?_)
    · rw [abs_mul]
      exact mul_le_mul ((abs_apply_le_norm_imQ l k).trans hL) (abs_spinorVector_sub_le hv hn φ k)
        (abs_nonneg _) hL0
    · simp
      ring
  have h4 : l ⬝ᵥ A = -(l ⬝ᵥ F) + r * (l ⬝ᵥ spinorVector n φ - l ⬝ᵥ v) + l ⬝ᵥ b := by
    simp only [dotProduct, h]
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
      mul_neg, Finset.sum_neg_distrib, mul_left_comm r]
  have hβ0 : 0 ≤ β := norm_nonneg _
  have hα : α ≤ 2 := by
    have h5 := pow_le_pow_left₀ (norm_nonneg φ) hφ 2
    exact abs_le_of_sq_le_sq' (by linarith [sq_nonneg β]) zero_le_two |>.2
  have h5 : r * (κ / r) = κ := mul_div_cancel₀ _ hr.ne'
  have h6 : 0 ≤ 1 - α ^ 2 + κ / r :=
    (mul_nonneg_iff_of_pos_left hκ).1 ((by positivity : 0 ≤ r * β ^ 2).trans hβ)
  have h7 : |r * |1 - α ^ 2| - r * (1 - α ^ 2) - r * β ^ 2| ≤ 2 * κ := by
    have h8 : κ / r ≤ 1 := (div_le_one hr).2 hκr
    have h9 := mul_le_mul_of_nonneg_left (by linarith [sq_nonneg α] : 1 - α ^ 2 + κ / r ≤ 2) hκ.le
    have h10 := mul_nonneg hr.le h6
    have h11 : 0 ≤ r * β ^ 2 := by positivity
    have h12 := mul_le_mul_of_nonneg_left (le_abs_self (1 - α ^ 2)) hr.le
    have h13 : r * |1 - α ^ 2| ≤ r * (1 - α ^ 2) + 2 * κ := by
      rcases abs_cases (1 - α ^ 2) with h | h <;> rw [h.1] <;> linarith
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h8 : l ⬝ᵥ F + (l ⬝ᵥ v) * (r * |1 - α ^ 2|) = -(l ⬝ᵥ A) + l ⬝ᵥ b +
      r * (l ⬝ᵥ spinorVector n φ - (α ^ 2 - β ^ 2) * (l ⬝ᵥ v)) +
        (l ⬝ᵥ v) * (r * |1 - α ^ 2| - r * (1 - α ^ 2) - r * β ^ 2) := by
    rw [h4]
    ring
  have h9 : |r * (l ⬝ᵥ spinorVector n φ - (α ^ 2 - β ^ 2) * (l ⬝ᵥ v))| ≤
      L * (12 * (r * β)) := by
    rw [abs_mul, abs_of_pos hr]
    have h10 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hα hβ0)
      (by positivity : 0 ≤ 6 * L)
    refine (mul_le_mul_of_nonneg_left (h3.trans h10) hr.le).trans_eq ?_
    ring
  have h10 : |(l ⬝ᵥ v) * (r * |1 - α ^ 2| - r * (1 - α ^ 2) - r * β ^ 2)| ≤ L * (2 * κ) := by
    rw [abs_mul]
    exact mul_le_mul h2 h7 (abs_nonneg _) hL0
  rw [h8]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_neg _).trans_le h1) h2')) h9)) h10).trans_eq ?_)
  ring

/-- The length of a spinor with a small part `β`. -/
theorem norm_sq_le_of_norm_sq_betaPart_le {v n : Fin 3 → ℝ} {φ : ℍ[ℝ]} {r κ : ℝ} (hv : v ⬝ᵥ v = 1)
    (hn : n ⬝ᵥ n = 1) (hr : 0 < r) (hκ : 0 < κ) (hκr : κ ≤ r)
    (hβ : r * ‖betaPart v n φ‖ ^ 2 ≤ κ * (1 - ‖alphaPart v n φ‖ ^ 2 + κ / r)) :
    ‖φ‖ ^ 2 ≤ 1 + κ / r := by
  have h1 : 0 ≤ 1 - ‖alphaPart v n φ‖ ^ 2 + κ / r := (mul_nonneg_iff_of_pos_left hκ).1
    ((by positivity : 0 ≤ r * ‖betaPart v n φ‖ ^ 2).trans hβ)
  have h2 := le_of_mul_le_mul_left (hβ.trans (mul_le_mul_of_nonneg_right hκr h1)) hr
  linarith [norm_sq_eq (φ := φ) hv hn]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ} [MeasurableSpace Y] [BorelSpace Y]
  {S : ℝ} {U : Set Y}

/-- **The exterior derivative of one-forms** against a one-form with a weight. -/
theorem exists_abs_slabIntegral_frameCurl_le [CompactSpace Y] [T2Space Y] {l : Y → Fin 3 → ℝ}
    (hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l) (K : ℝ) : ∃ K', 0 ≤ K' ∧ ∀ ζ : ℝ → Y → ℝ,
      IsSmoothFunctionFamily ζ → (∀ t y, 0 ≤ ζ t y) → (∀ t y, ζ t y ≤ K) →
      (∀ i t y, |frameDeriv e i (ζ t) y| ≤ K) → (∀ t, ∀ y ∉ U, ζ t y = 0) →
      ∀ (A : ℝ → Y → Fin 3 → ℝ) (P Q : C(ℝ × Y, ℝ)), IsSmoothFunctionFamily A →
      (∀ t y, P (t, y) = ζ t y * ‖imQ (A t y)‖) →
      (∀ t y, Q (t, y) = ζ t y ^ 2 * ∑ k, l y k * frameCurl he (fun i y => A t y i) k y) →
      ∀ a b, a ≤ b → |slabIntegral he U a b Q| ≤ K' * slabIntegral he U a b P := by
  have hli (i : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => l y i := contMDiff_pi_space.1 hl i
  obtain ⟨K₁, hK₁, h₁⟩ := exists_norm_le_of_continuous fun k =>
    (contMDiff_pi_space.1 (FrameHodge.contMDiff_frameCurl_pi he hl) k).continuous
  obtain ⟨K₃, hK₃, h₃⟩ := exists_norm_le_of_continuous fun i => (hli i).continuous
  refine ⟨3 * (|K| * K₁ + 4 * (|K| * K₃)), by positivity,
    fun ζ hζs hζ0 hζK hζ' hζU A P Q hAs hP hQ a b hab => ?_⟩
  have h4 (t : ℝ) (y : Y) (k : Fin 3) : |frameCurl he (fun i y => ζ t y ^ 2 * l y i) k y| ≤
      (|K| * K₁ + 4 * (|K| * K₃)) * ζ t y := by
    have hζ := hζs.contMDiff t
    have h5 := HeegaardFloer.frameCurl_mul he (ρ := fun y => ζ t y ^ 2) (μ := fun i y => l y i)
      (x := y) ((hζ.pow 2).mdifferentiableAt (by simp))
        (fun i => (hli i).mdifferentiableAt (by simp)) k
    have h6 (i j : Fin 3) : |frameDeriv e i (fun y => ζ t y ^ 2) y * l y j| ≤
        2 * (|K| * K₃) * ζ t y := by
      have h7 : frameDeriv e i (fun y => ζ t y ^ 2) y = 2 * ζ t y * frameDeriv e i (ζ t) y := by
        simp only [sq]
        rw [frameDeriv_fun_mul e i (hζ.mdifferentiableAt (by simp))
          (hζ.mdifferentiableAt (by simp))]
        ring
      have h8 := mul_le_mul ((hζ' i t y).trans (le_abs_self K)) (h₃ j y) (norm_nonneg _)
        (abs_nonneg K)
      have h9 := mul_le_mul_of_nonneg_left h8 (mul_nonneg zero_le_two (hζ0 t y))
      rw [h7, abs_mul, abs_mul, abs_of_nonneg (mul_nonneg zero_le_two (hζ0 t y)), mul_assoc]
      exact h9.trans_eq (by ring)
    have h7 : |ζ t y ^ 2 * frameCurl he (fun i y => l y i) k y| ≤ |K| * K₁ * ζ t y := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), sq, mul_assoc, mul_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul ((hζK t y).trans (le_abs_self K)) (h₁ k y)
        (abs_nonneg _) (abs_nonneg K)) (hζ0 t y)
    rw [h5]
    refine (abs_add_le _ _).trans ((add_le_add h7 ((abs_sub _ _).trans
      (add_le_add (h6 _ _) (h6 _ _)))).trans_eq ?_)
    ring
  have h5 (t : ℝ) (F : Y → ℝ) (hF : ∀ y, ζ t y = 0 → F y = 0) :
      ∫ y in U, F y ∂frameVolume e = ∫ y, F y ∂frameVolume e :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => hF y (hζU t y hy)
  rw [← smul_eq_mul, ← map_smul]
  change ‖∫ t in a..b, ∫ y in U, Q (t, y) ∂frameVolume e‖ ≤
    ∫ t in a..b, ∫ y in U, (_ • P) (t, y) ∂frameVolume e
  refine intervalIntegral.norm_integral_le_of_norm_le hab (.of_forall fun t _ => ?_)
    ((continuous_setIntegral_frameVolume he U _).intervalIntegrable _ _)
  have hζ := hζs.contMDiff t
  have hA := hAs.contMDiff t
  have h6 : Continuous fun y => ((3 * (|K| * K₁ + 4 * (|K| * K₃))) • P) (t, y) := by fun_prop
  have hζl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y i => ζ t y ^ 2 * l y i :=
    contMDiff_pi_space.2 fun i => (hζ.pow 2).mul (hli i)
  rw [h5 t _ fun y hy => by simp [hQ, hy], h5 t _ fun y hy => by simp [hP, hy]]
  have h7 : ∫ y, Q (t, y) ∂frameVolume e =
      ∫ y, ∑ k, A t y k * frameCurl he (fun i y => ζ t y ^ 2 * l y i) k y ∂frameVolume e := by
    rw [FrameHodge.integral_sum_mul_frameCurl_comm he hA hζl]
    simp only [hQ, Finset.mul_sum, mul_assoc]
  rw [h7]
  refine norm_integral_le_of_norm_le (MonopoleFloer.integrable_frameVolume he h6)
    (.of_forall fun y => (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
      (‖imQ (A t y)‖ * ((|K| * K₁ + 4 * (|K| * K₃)) * ζ t y)) fun k _ => ?_).trans_eq ?_))
  · rw [norm_mul]
    exact mul_le_mul (abs_apply_le_norm_imQ _ k) (h4 t y k) (norm_nonneg _) (norm_nonneg _)
  · simp [hP]
    ring

variable (he u v b) in
/-- A solution over an open set whose part `β` has the expected size there, up to `κ`. -/
structure IsTamePathOn (κ r D S : ℝ) (U : Set Y) (z : ℝ → MonopoleFloer.Field Y) : Prop
    extends IsPathOn he u v b r D S U z where
  norm_sq_betaPath_le (t : ℝ) (ht : |t| < S) (y : Y) (hy : y ∈ U) :
    r * ‖betaPath he u v z t y‖ ^ 2 ≤ κ * (1 - ‖alphaPath he u v z t y‖ ^ 2 + κ / r)

variable [CompactSpace Y] [T2Space Y]
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hvU : ∀ y ∈ U, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (hS : 0 < S) (hU : IsOpen U)
  (hv0 : ∀ y ∈ U, FrameHodge.codifferential he (fun k x => v x k) y = 0)
  (hb0 : ∀ y ∈ U, FrameHodge.codifferential he (fun k x => b x k) y = 0)

include hdir hn hv hvU hb hS hU hv0 hb0 in
/-- **The curvature against a one-form** is the mass, up to its root. -/
theorem exists_abs_integral_dotProduct_add_le {κ : ℝ} (hκ : 0 < κ) (K D L : ℝ) : ∃ C, 0 < C ∧
    ∀ η, IsCutOff he K S U η → ∀ r, C ≤ r → ∀ z, IsTamePathOn he u v b κ r D S U z →
      ∀ l : ℝ → Y → Fin 3 → ℝ, IsSmoothFunctionFamily l → (∀ t y, ‖imQ (l t y)‖ ≤ L * η t y) →
      |∫ t in (-S)..S, ∫ y in U, (l t y ⬝ᵥ MonopoleFloer.starCurvature he u (z t).1 y +
        (l t y ⬝ᵥ v y) * (r * |1 - ‖alphaPath he u v z t y‖ ^ 2|)) ∂frameVolume e| ≤
      C * √(1 + ∫ t in (-S)..S, ∫ y in U,
        η t y ^ 2 * (r * |1 - ‖alphaPath he u v z t y‖ ^ 2|) ∂frameVolume e) := by
  have hSS : -S ≤ S := by linarith
  obtain ⟨C₁, hC₁, h₁⟩ := exists_integral_mul_norm_deriv_le (he := he) hdir hn hv hvU hb hS hU hv0
    hb0 K D κ
  obtain ⟨B, hB, h₂⟩ := exists_norm_le_of_continuous
    fun _ : Fin 1 => (imQCLM.contMDiff.comp hb).continuous
  set V := (S - -S) * (frameVolume e).real U
  have hV : 0 ≤ V := mul_nonneg (by linarith) measureReal_nonneg
  refine ⟨C₁ + κ + |L| * C₁ + κ + κ ^ 2 * K ^ 2 * V + 36 * L ^ 2 * V +
    |L| * |K| * (B + 2 * κ) * V, by positivity, fun η hη r hr z hz l hl hlη => ?_⟩
  have hκr : κ ≤ r := by
    have : 0 ≤ C₁ + |L| * C₁ + κ + κ ^ 2 * K ^ 2 * V + 36 * L ^ 2 * V +
      |L| * |K| * (B + 2 * κ) * V := by positivity
    linarith
  have hCr : C₁ ≤ r := by
    have : 0 ≤ κ + |L| * C₁ + κ + κ ^ 2 * K ^ 2 * V + 36 * L ^ 2 * V +
      |L| * |K| * (B + 2 * κ) * V := by positivity
    linarith
  have hr0 : 0 < r := hκ.trans_le hκr
  rcases U.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simp only [Measure.restrict_empty, integral_zero_measure, intervalIntegral.integral_zero,
      abs_zero]
    positivity
  have hs := (hz.isPathAt 0 (by simpa using hS) y₀ hy₀).smooth
  have hα := isSmoothFunctionFamily_alphaPath (he := he) (u := u) hdir hv hs
  have hA : IsSmoothFunctionFamily fun t y => imQ (connectionDeriv z t y) :=
    (isSmoothFunctionFamily_connectionDeriv hs).clm_comp imQCLM
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hs.1
  have hF (k : Fin 3) : IsSmoothFunctionFamily
      fun t y => MonopoleFloer.starCurvature he u (z t).1 y k :=
    isSmoothFunctionFamily_starCurvature hdir ha k
  have hη' := hη.smooth.continuous
  have hl' (k : Fin 3) : Continuous fun p : ℝ × Y => l p.1 p.2 k :=
    (continuous_apply k).comp hl.continuous
  have hv' (k : Fin 3) : Continuous fun p : ℝ × Y => v p.2 k :=
    (continuous_apply k).comp (hv.continuous.comp continuous_snd)
  have hG : Continuous fun p : ℝ × Y => r * |1 - ‖alphaPath he u v z p.1 p.2‖ ^ 2| :=
    continuous_const.mul (continuous_const.sub (hα.continuous.norm.pow 2)).abs
  let E : C(ℝ × Y, ℝ) := ⟨fun p => η p.1 p.2 ^ 2, hη'.pow 2⟩
  let P : C(ℝ × Y, ℝ) := ⟨fun p => η p.1 p.2 * ‖imQ (connectionDeriv z p.1 p.2)‖,
    hη'.mul hA.continuous.norm⟩
  let M : C(ℝ × Y, ℝ) := ⟨fun p => η p.1 p.2 ^ 2 * (r * |1 - ‖alphaPath he u v z p.1 p.2‖ ^ 2|),
    (hη'.pow 2).mul hG⟩
  let R : C(ℝ × Y, ℝ) := ⟨fun p => l p.1 p.2 ⬝ᵥ MonopoleFloer.starCurvature he u (z p.1).1 p.2 +
    (l p.1 p.2 ⬝ᵥ v p.2) * (r * |1 - ‖alphaPath he u v z p.1 p.2‖ ^ 2|),
      (continuous_finsetSum _ fun k _ => (hl' k).mul (hF k).continuous).add
        ((continuous_finsetSum _ fun k _ => (hl' k).mul (hv' k)).mul hG)⟩
  set m := slabIntegral he U (-S) S M
  have hm : 0 ≤ m := slabIntegral_nonneg hU.measurableSet hSS fun t _ y _ => by
    change 0 ≤ η t y ^ 2 * (r * |1 - ‖alphaPath he u v z t y‖ ^ 2|)
    positivity
  have hx1 : 1 ≤ √(1 + m) := Real.one_le_sqrt.2 (le_add_of_nonneg_right hm)
  have hx2 : √(1 + m) * √(1 + m) = 1 + m := Real.mul_self_sqrt (by linarith)
  have iP : slabIntegral he U (-S) S P ≤ C₁ * √(1 + m) := h₁ η hη r hCr z hz.toIsPathOn
    fun t ht y hy => norm_sq_le_of_norm_sq_betaPart_le (hvU y hy) (hn y) hr0 hκ hκr
      (hz.norm_sq_betaPath_le t ht y hy)
  change |slabIntegral he U (-S) S R| ≤ _ * √(1 + m)
  set x := √(1 + m)
  have hx0 : 0 < x := one_pos.trans_le hx1
  have iR : |slabIntegral he U (-S) S R| ≤ slabIntegral he U (-S) S (|L| • P +
      x⁻¹ • (κ • M + κ ^ 2 • E) + (36 * L ^ 2 * x + |L| * |K| * (B + 2 * κ)) • 1) :=
    abs_slabIntegral_le hU.measurableSet hSS fun t ht y hy => by
      have h3 := abs_dotProduct_add_le (A := connectionDeriv z t y) (hvU y hy) (hn y) hr0 hκ hκr
        ((hlη t y).trans (mul_le_mul_of_nonneg_right (le_abs_self L) (hη.nonneg t y))) (h₂ 0 y)
        (hz.norm_le t (abs_lt.2 ht) y hy) (hz.norm_sq_betaPath_le t (abs_lt.2 ht) y hy)
        (hz.isPathAt t (abs_lt.2 ht) y hy).deriv_form.self_of_nhds
      have h4 := hz.norm_sq_betaPath_le t (abs_lt.2 ht) y hy
      change |l t y ⬝ᵥ _ + _ * (r * |1 - ‖alphaPath he u v z t y‖ ^ 2|)| ≤
        |L| * η t y * (_ + 12 * (r * ‖betaPath he u v z t y‖) + _) at h3
      change |l t y ⬝ᵥ _ + _ * (r * |1 - ‖alphaPath he u v z t y‖ ^ 2|)| ≤
        |L| * (η t y * ‖imQ (connectionDeriv z t y)‖) +
          x⁻¹ * (κ * (η t y ^ 2 * (r * |1 - ‖alphaPath he u v z t y‖ ^ 2|)) + κ ^ 2 * η t y ^ 2) +
            (36 * L ^ 2 * x + |L| * |K| * (B + 2 * κ)) * 1
      refine h3.trans ?_
      generalize ‖betaPath he u v z t y‖ = β at h4
      have h5 : (r * β) ^ 2 ≤ κ * (r * |1 - ‖alphaPath he u v z t y‖ ^ 2| + κ) := by
        have h6 := mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left
          (add_le_add_left (le_abs_self _) (κ / r)) hκ.le)) hr0.le
        have h7 (a : ℝ) : r * (κ * (a + κ / r)) = κ * (r * a + κ) := by field_simp
        rw [h7] at h6
        linarith
      have h6 : 12 * |L| * (η t y * (r * β)) ≤
          x⁻¹ * (η t y * (r * β)) ^ 2 + 36 * L ^ 2 * x := by
        have h7 := mul_nonneg (inv_nonneg.2 hx0.le) (sq_nonneg (η t y * (r * β) - 6 * |L| * x))
        have h8 : x⁻¹ * (η t y * (r * β) - 6 * |L| * x) ^ 2 = x⁻¹ * (η t y * (r * β)) ^ 2 -
            x⁻¹ * x * (12 * |L| * (η t y * (r * β))) + 36 * (|L| ^ 2) * (x⁻¹ * x) * x := by ring
        rw [h8, inv_mul_cancel₀ hx0.ne', sq_abs] at h7
        linarith
      have h7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (sq_nonneg (η t y)))
        (inv_nonneg.2 hx0.le)
      have h8 : |L| * η t y * (B + 2 * κ) ≤ |L| * |K| * (B + 2 * κ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((hη.le t y).trans (le_abs_self K))
          (abs_nonneg L)) (by positivity)
      linarith
  have iE : slabIntegral he U (-S) S E ≤ slabIntegral he U (-S) S ((K ^ 2) • 1) :=
    slabIntegral_mono hU.measurableSet hSS fun t ht y _ =>
      (pow_le_pow_left₀ (hη.nonneg t y) (hη.le t y) 2).trans_eq (mul_one (K ^ 2)).symm
  simp only [map_add, map_smul, slabIntegral_one, smul_eq_mul] at iR iE
  refine iR.trans ?_
  have e1 : x⁻¹ * (1 + m) = x := by rw [← hx2, inv_mul_cancel_left₀ hx0.ne']
  have e2 : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx1
  have j1 := mul_le_mul_of_nonneg_left iP (abs_nonneg L)
  have j2 : x⁻¹ * (κ ^ 2 * slabIntegral he U (-S) S E) ≤ κ ^ 2 * (K ^ 2 * V) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left iE (by positivity))
      (inv_nonneg.2 hx0.le)).trans (mul_le_of_le_one_left (by positivity) e2)
  have j3 := mul_le_mul_of_nonneg_left hx1
    (by positivity : 0 ≤ κ ^ 2 * (K ^ 2 * V) + |L| * |K| * (B + 2 * κ) * V)
  have j4 : κ * (x⁻¹ * (1 + m)) = κ * x := by rw [e1]
  have j5 : 0 ≤ (C₁ + κ) * x := by positivity
  have j6 : 0 ≤ κ * x⁻¹ := by positivity
  change _ + _ + _ * V ≤ _
  linarith

include hdir hn hv hvU hb hS hU hv0 hb0 in
/-- **The mass along the field**: the derivative of a cut-off along the field has a small integral
against the mass. -/
theorem exists_abs_integral_frameDeriv_le {κ : ℝ} (hκ : 0 < κ) (K D : ℝ) : ∃ C, 0 < C ∧
    ∀ η, IsCutOff he K S U η → ∀ r, C ≤ r → ∀ z, IsTamePathOn he u v b κ r D S U z →
      |∫ t in (-S)..S, ∫ y in U, ((fun k => frameDeriv e k (fun y => η t y ^ 2) y) ⬝ᵥ v y) *
        (r * |1 - ‖alphaPath he u v z t y‖ ^ 2|) ∂frameVolume e| ≤
      C * √(1 + ∫ t in (-S)..S, ∫ y in U,
        η t y ^ 2 * (r * |1 - ‖alphaPath he u v z t y‖ ^ 2|) ∂frameVolume e) := by
  obtain ⟨C, hC, h⟩ := exists_abs_integral_dotProduct_add_le (he := he) hdir hn hv hvU hb hS hU hv0
    hb0 hκ K D (4 * K)
  refine ⟨C, hC, fun η hη r hr z hz => ?_⟩
  rcases U.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simp only [Measure.restrict_empty, integral_zero_measure, intervalIntegral.integral_zero,
      abs_zero]
    positivity
  have hs := (hz.isPathAt 0 (by simpa using hS) y₀ hy₀).smooth
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hs.1
  have hη2 : IsSmoothFunctionFamily fun t y => η t y ^ 2 := hη.smooth.pow 2
  set l : ℝ → Y → Fin 3 → ℝ := fun t y k => frameDeriv e k (fun y => η t y ^ 2) y
  have hl : IsSmoothFunctionFamily l :=
    contMDiff_pi_space.2 fun k => hη2.pathDeriv he (some k)
  have h1 (t : ℝ) (y : Y) (k : Fin 3) : l t y k = 2 * η t y * pathDeriv e (some k) η t y :=
    hη.pathDeriv_sq (some k) t y
  have hK : 0 ≤ K := (hη.nonneg 0 y₀).trans (hη.le 0 y₀)
  have h2 := h η hη r hr z hz l hl fun t y => by
    have h3 (k : Fin 3) : l t y k * l t y k ≤ 4 * η t y ^ 2 * K ^ 2 := by
      have h5 := abs_le.1 (hη.abs_pathDeriv_le (some k) t y)
      have h4 := mul_le_mul_of_nonneg_left (sq_le_sq' h5.1 h5.2)
        (by positivity : 0 ≤ 4 * η t y ^ 2)
      rw [h1]
      linarith
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (by positivity) (hη.nonneg t y))
      two_ne_zero).1 ?_
    rw [norm_imQ_sq]
    have h4 : 0 ≤ η t y ^ 2 * K ^ 2 := by positivity
    exact (Finset.sum_le_card_nsmul _ _ _ fun k _ => h3 k).trans (by simp; linarith)
  have hF (k : Fin 3) : IsSmoothFunctionFamily
      fun t y => MonopoleFloer.starCurvature he u (z t).1 y k :=
    isSmoothFunctionFamily_starCurvature hdir ha k
  have hG : Continuous fun p : ℝ × Y => r * |1 - ‖alphaPath he u v z p.1 p.2‖ ^ 2| :=
    continuous_const.mul (continuous_const.sub
      ((isSmoothFunctionFamily_alphaPath (he := he) (u := u) hdir hv hs).continuous.norm.pow 2)).abs
  have hl' (k : Fin 3) : Continuous fun p : ℝ × Y => l p.1 p.2 k :=
    (continuous_apply k).comp hl.continuous
  let R₁ : C(ℝ × Y, ℝ) := ⟨fun p => l p.1 p.2 ⬝ᵥ MonopoleFloer.starCurvature he u (z p.1).1 p.2,
    continuous_finsetSum _ fun k _ => (hl' k).mul (hF k).continuous⟩
  let R₂ : C(ℝ × Y, ℝ) := ⟨fun p => (l p.1 p.2 ⬝ᵥ v p.2) *
    (r * |1 - ‖alphaPath he u v z p.1 p.2‖ ^ 2|), (continuous_finsetSum _ fun k _ =>
      (hl' k).mul ((continuous_apply k).comp (hv.continuous.comp continuous_snd))).mul hG⟩
  have h3 : slabIntegral he U (-S) S R₁ = 0 := by
    refine (intervalIntegral.integral_congr fun t _ => ?_).trans intervalIntegral.integral_zero
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).trans
      (integral_sum_frameDeriv_mul_eq_zero he (hη2.contMDiff t) (fun k => (hF k).contMDiff t)
        fun y => neg_eq_zero.1 (codifferential_starCurvature hdir hn
          (.of_forall fun y => (ha.contMDiff t) y))).2
    have h4 : η t y = 0 := image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => η p.1 p.2)
      (x := (t, y)) fun h => hy (hη.tsupport_subset h).2
    simp [R₁, dotProduct, h1, h4]
  have h4 : slabIntegral he U (-S) S (R₁ + R₂) = slabIntegral he U (-S) S R₂ := by
    rw [map_add, h3, zero_add]
  exact (congrArg abs h4.symm).trans_le h2

include hdir hn hv hvU hb hS hU hv0 hb0 in
/-- **The mass along the time**: the derivative of a cut-off in the time has a small integral
against the mass. -/
theorem exists_abs_integral_deriv_le {κ : ℝ} (hκ : 0 < κ) (K D : ℝ) : ∃ C, 0 < C ∧
    ∀ η, IsCutOff he K S U η → ∀ r, C ≤ r → ∀ z, IsTamePathOn he u v b κ r D S U z →
      |∫ t in (-S)..S, ∫ y in U, deriv (fun s => η s y ^ 2) t *
        (r * |1 - ‖alphaPath he u v z t y‖ ^ 2|) ∂frameVolume e| ≤
      C * √(1 + ∫ t in (-S)..S, ∫ y in U,
        η t y ^ 2 * (r * |1 - ‖alphaPath he u v z t y‖ ^ 2|) ∂frameVolume e) := by
  have hSS : -S ≤ S := by linarith
  obtain ⟨C₁, hC₁, h₁⟩ := exists_integral_mul_norm_deriv_le (he := he) hdir hn hv hvU hb hS hU hv0
    hb0 K D κ
  obtain ⟨C₂, hC₂, h₂⟩ := exists_abs_integral_dotProduct_add_le (he := he) hdir hn hv hvU hb hS hU
    hv0 hb0 hκ K D (2 * K)
  obtain ⟨K', hK', h₃⟩ := exists_abs_slabIntegral_frameCurl_le (he := he) (U := U) hv K
  refine ⟨C₁ + κ + C₂ + K' * C₁, by positivity, fun η hη r hr z hz => ?_⟩
  have hr1 : C₁ + κ + C₂ ≤ r := by linarith [mul_nonneg hK' hC₁.le]
  rcases U.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simp only [Measure.restrict_empty, integral_zero_measure, intervalIntegral.integral_zero,
      abs_zero]
    positivity
  have hr0 : 0 < r := by linarith
  have hs := (hz.isPathAt 0 (by simpa using hS) y₀ hy₀).smooth
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hs.1
  have hα := isSmoothFunctionFamily_alphaPath (he := he) (u := u) hdir hv hs
  have hA := isSmoothFunctionFamily_connectionDeriv hs
  have hA' : Continuous fun p : ℝ × Y => imQ (connectionDeriv z p.1 p.2) :=
    imQCLM.continuous.comp hA.continuous
  have hcA := isSmoothFunctionFamily_frameCurl (he := he) hA
  have hη2 : IsSmoothFunctionFamily fun t y => η t y ^ 2 := hη.smooth.pow 2
  have hK : 0 ≤ K := (hη.nonneg 0 y₀).trans (hη.le 0 y₀)
  have hη0 (t : ℝ) (y : Y) (h : (t, y) ∉ Ioo (-S) S ×ˢ U) : η t y = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => η p.1 p.2) (x := (t, y)) fun h' =>
      h (hη.tsupport_subset h')
  have h4 (t : ℝ) (y : Y) : deriv (fun s => η s y ^ 2) t = 2 * η t y * pathDeriv e none η t y :=
    hη.pathDeriv_sq none t y
  set l : ℝ → Y → Fin 3 → ℝ := fun t y k => deriv (fun s => η s y ^ 2) t * v y k
  have hl : IsSmoothFunctionFamily l := contMDiff_pi_space.2 fun k =>
    (hη2.pathDeriv he none).mul ((contMDiff_pi_space.1 hv k).comp contMDiff_snd)
  have h5 := h₂ η hη r (by linarith) z hz l hl fun t y => by
    have h6 : ‖imQ (l t y)‖ = |deriv (fun s => η s y ^ 2) t| * ‖imQ (v y)‖ :=
      (congrArg norm (map_smul imQCLM (deriv (fun s => η s y ^ 2) t) (v y))).trans (norm_smul _ _)
    rw [h6, h4, abs_mul, abs_of_nonneg (mul_nonneg zero_le_two (hη.nonneg t y))]
    by_cases hy : y ∈ U
    · have h7 := mul_le_mul_of_nonneg_left (hη.abs_pathDeriv_le none t y)
        (mul_nonneg zero_le_two (hη.nonneg t y))
      rw [norm_imQ (hvU y hy)]
      linarith
    · simp [hη0 t y fun h => hy h.2]
  have hF (k : Fin 3) : IsSmoothFunctionFamily
      fun t y => MonopoleFloer.starCurvature he u (z t).1 y k :=
    isSmoothFunctionFamily_starCurvature hdir ha k
  have hG : Continuous fun p : ℝ × Y => r * |1 - ‖alphaPath he u v z p.1 p.2‖ ^ 2| :=
    continuous_const.mul (continuous_const.sub (hα.continuous.norm.pow 2)).abs
  have hl' (k : Fin 3) : Continuous fun p : ℝ × Y => l p.1 p.2 k :=
    (continuous_apply k).comp hl.continuous
  have hv' (k : Fin 3) : Continuous fun p : ℝ × Y => v p.2 k :=
    (continuous_apply k).comp (hv.continuous.comp continuous_snd)
  let W : C(ℝ × Y, ℝ) := ⟨fun p => η p.1 p.2 ^ 2 *
    (v p.2 ⬝ᵥ MonopoleFloer.starCurvature he u (z p.1).1 p.2), hη2.continuous.mul
      (continuous_finsetSum _ fun k _ => (hv' k).mul (hF k).continuous)⟩
  let R₁ : C(ℝ × Y, ℝ) := ⟨fun p => l p.1 p.2 ⬝ᵥ MonopoleFloer.starCurvature he u (z p.1).1 p.2,
    continuous_finsetSum _ fun k _ => (hl' k).mul (hF k).continuous⟩
  let R₂ : C(ℝ × Y, ℝ) := ⟨fun p => (l p.1 p.2 ⬝ᵥ v p.2) *
    (r * |1 - ‖alphaPath he u v z p.1 p.2‖ ^ 2|), (continuous_finsetSum _ fun k _ =>
      (hl' k).mul (hv' k)).mul hG⟩
  let Q : C(ℝ × Y, ℝ) := ⟨fun p => η p.1 p.2 ^ 2 * ∑ k, v p.2 k *
    frameCurl he (fun i y => connectionDeriv z p.1 y i) k p.2, hη2.continuous.mul
      (continuous_finsetSum _ fun k _ => (hv' k).mul ((continuous_apply k).comp hcA.continuous))⟩
  let P : C(ℝ × Y, ℝ) := ⟨fun p => η p.1 p.2 * ‖imQ (connectionDeriv z p.1 p.2)‖,
    hη.smooth.continuous.mul hA'.norm⟩
  have e1 : slabIntegral he U (-S) S (R₁ + Q) = 0 := by
    have h6 (t : ℝ) (y : Y) : HasDerivAt (fun s => W (s, y)) ((R₁ + Q) (t, y)) t := by
      have h7 : HasDerivAt (fun s => v y ⬝ᵥ MonopoleFloer.starCurvature he u (z s).1 y)
          (∑ k, v y k * frameCurl he (fun i y => connectionDeriv z t y i) k y) t :=
        HasDerivAt.fun_sum fun k _ => HasDerivAt.const_mul (v y k) (by
          have h8 := ((hF k).differentiableAt y t).hasDerivAt
          rwa [deriv_starCurvature ha] at h8)
      refine ((hη2.differentiableAt y t).hasDerivAt.mul h7).congr_deriv ?_
      change _ = ∑ k, deriv (fun s => η s y ^ 2) t * v y k * _ + η t y ^ 2 * ∑ k, _
      simp only [dotProduct, Finset.mul_sum, mul_assoc]
    have h7 (t : ℝ) (ht : t ∉ Ioo (-S) S) (y : Y) : W (t, y) = 0 := by
      change η t y ^ 2 * _ = 0
      simp [hη0 t y fun h => ht h.1]
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hasDerivAt_setIntegral_frameVolume he U h6 t)
      ((continuous_setIntegral_frameVolume he U _).intervalIntegrable _ _)).trans ?_
    simp [h7 S (by simp), h7 (-S) (by simp)]
  have e2 : |slabIntegral he U (-S) S Q| ≤ K' * slabIntegral he U (-S) S P :=
    h₃ η hη.smooth hη.nonneg hη.le (fun i => hη.abs_pathDeriv_le (some i))
      (fun t y hy => hη0 t y fun h => hy h.2) (connectionDeriv z) P Q hA (fun _ _ => rfl)
      (fun _ _ => rfl) _ _ hSS
  have e3 : slabIntegral he U (-S) S P ≤ C₁ * _ := h₁ η hη r (by linarith) z hz.toIsPathOn
    fun t ht y hy => norm_sq_le_of_norm_sq_betaPart_le (hvU y hy) (hn y) hr0 hκ (by linarith)
      (hz.norm_sq_betaPath_le t ht y hy)
  have e4 : ∫ t in (-S)..S, ∫ y in U, deriv (fun s => η s y ^ 2) t *
      (r * |1 - ‖alphaPath he u v z t y‖ ^ 2|) ∂frameVolume e = slabIntegral he U (-S) S R₂ := by
    refine intervalIntegral.integral_congr fun t _ => setIntegral_congr_fun hU.measurableSet
      fun y hy => ?_
    have h6 : l t y ⬝ᵥ v y = deriv (fun s => η s y ^ 2) t * (v y ⬝ᵥ v y) := by
      simp only [l, dotProduct, Finset.mul_sum, mul_assoc]
    rw [hvU y hy, mul_one] at h6
    exact congrArg (· * _) h6.symm
  rw [e4]
  change |slabIntegral he U (-S) S (R₁ + R₂)| ≤ _ at h5
  rw [map_add] at e1 h5
  have hx := Real.sqrt_nonneg (1 + ∫ t in (-S)..S, ∫ y in U,
    η t y ^ 2 * (r * |1 - ‖alphaPath he u v z t y‖ ^ 2|) ∂frameVolume e)
  generalize √(1 + ∫ t in (-S)..S, ∫ y in U,
    η t y ^ 2 * (r * |1 - ‖alphaPath he u v z t y‖ ^ 2|) ∂frameVolume e) = x at *
  have e5 := e2.trans (mul_le_mul_of_nonneg_left e3 hK')
  have e6 : 0 ≤ (C₁ + κ) * x := by positivity
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [abs_le.1 h5, abs_le.1 e5]

end SeibergWitten.LargeField
