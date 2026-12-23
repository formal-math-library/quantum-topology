/-
The angle of the exchange of two copies of a manifold in the handles of an aligned field.
-/
import Canon.Lemmas.Calculus.SmoothTransition
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedDirection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BarrierGrowth
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeStrip
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineScale
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleCores
import Canon.Lemmas.SeibergWitten.LargeField.FrameEstimates
import Canon.Lemmas.SeibergWitten.VortexSurface.PathCalculus

/-!
# The angle of an exchange on a manifold

Two copies of a manifold exchange the fields near the rays of the handles. The angle of the exchange
along a ray extends to the manifold: the exchange is complete in a thin box about the ray, and there
is none off the handles.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.exchangeAngle`: the angle on the manifold.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.exchangeAngle_axis`: **the angle on the ray.**
* `SeibergWitten.HeegaardPlug.exists_exchange_le`: **the exchange is slow.**
-/

open Filter Manifold Metric Real Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {w d : ℝ}

/-- The exchange in a handle: it is zero off a thin box about the ray. -/
def FineScale.exchangeBox (s : FineScale w d) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  s.exchangePart (p 0) * smoothTransition (9 * p 0 + 9 / 4) *
    smoothTransition (25 / 8 - 200 * (p 1 ^ 2 + p 2 ^ 2))

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- **The angle of the exchange on the manifold**: zero near the rays, and a right angle off the
handles. -/
def AlignedField.exchangeAngle (N : AlignedField F A H P ν ε δ μ B) (s : FineScale w d) (y : M) :
    ℝ :=
  π / 2 * (1 - N.coreFunction (fun _ => s.exchangeBox) y)

/-! ### The exchange in a handle -/

section Box

variable (s : FineScale w d)

theorem FineScale.contDiff_exchangeBox : ContDiff ℝ ∞ s.exchangeBox := by
  have h0 (i : Fin 3) : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i := by fun_prop
  exact ((s.contDiff_exchangePart.comp (h0 0)).mul
    (smoothTransition.contDiff.comp (((contDiff_const.mul (h0 0)).add contDiff_const)))).mul
    (smoothTransition.contDiff.comp (contDiff_const.sub
      (contDiff_const.mul (((h0 1).pow 2).add ((h0 2).pow 2)))))

theorem FineScale.room_pos : 0 < s.room := by linarith [s.nine_le_room]

theorem FineScale.right_pos : 0 < s.right := by
  linarith [s.hasLongRay.one_le, s.nine_le_room, s.hasLongRay.add_le, s.hasLongRay.lt]

/-- The box about the ray. -/
theorem FineScale.mem_of_mem_tsupport {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ tsupport s.exchangeBox) :
    p 0 ∈ Icc (-1 / 4) (s.right + 3 / 4 * s.room) ∧ p 1 ^ 2 + p 2 ^ 2 ≤ 1 / 64 := by
  have h0 := s.room_pos
  have h1 : IsClosed {p : EuclideanSpace ℝ (Fin 3) |
      p 0 ∈ Icc (-1 / 4) (s.right + 3 / 4 * s.room) ∧ p 1 ^ 2 + p 2 ^ 2 ≤ 1 / 64} :=
    (isClosed_Icc.preimage (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 0)).inter
      (isClosed_Iic.preimage
        (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 1 ^ 2 + p 2 ^ 2))
  refine closure_minimal (fun p hp => ?_) h1 hp
  have h2 : s.exchangePart (p 0) * smoothTransition (9 * p 0 + 9 / 4) *
    smoothTransition (25 / 8 - 200 * (p 1 ^ 2 + p 2 ^ 2)) ≠ 0 := hp
  have h3 {x : ℝ} (h : smoothTransition x ≠ 0) : 0 < x := by
    by_contra h'
    exact h (smoothTransition.zero_of_nonpos (not_lt.1 h'))
  have h4 := h3 (left_ne_zero_of_mul (left_ne_zero_of_mul h2))
  have h5 := h3 (right_ne_zero_of_mul (left_ne_zero_of_mul h2))
  have h6 := h3 (right_ne_zero_of_mul h2)
  have h7 : 4 * (p 0 - s.right) / s.room < 3 := by linarith
  rw [div_lt_iff₀ h0] at h7
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

/-- The box is in a ball. -/
theorem FineScale.tsupport_exchangeBox_subset :
    tsupport s.exchangeBox ⊆ ball 0 (s.right + s.room) := by
  intro p hp
  obtain ⟨⟨h1, h2⟩, h3⟩ := s.mem_of_mem_tsupport hp
  have h4 := s.nine_le_room
  have h5 := s.right_pos
  rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg p) (by linarith), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three]
  rcases le_total 0 (p 0) with h6 | h6 <;> nlinarith

end Box

/-- The derivative of a step is bounded. -/
private theorem exists_abs_deriv_smoothTransition_le :
    ∃ K : ℝ, 0 < K ∧ ∀ x, |deriv smoothTransition x| ≤ K := by
  obtain ⟨K, hK⟩ := smoothTransition.exists_norm_iteratedFDeriv_le 1
  refine ⟨max K 1, lt_max_of_lt_right one_pos, fun x => le_max_of_le_left ?_⟩
  simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hK x

private theorem hasDerivAt_smoothTransition (x : ℝ) :
    HasDerivAt smoothTransition (deriv smoothTransition x) x :=
  ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero x).hasDerivAt

/-- The exchange along a ray is slow. -/
private theorem exists_abs_deriv_exchangePart_le : ∃ K : ℝ, 0 < K ∧
    ∀ {w d : ℝ} (s : FineScale w d) (r : ℝ), |deriv s.exchangePart r| ≤ K := by
  obtain ⟨K, hK, h⟩ := exists_abs_deriv_smoothTransition_le
  refine ⟨K, hK, fun {w d} s r => ?_⟩
  have h0 := s.nine_le_room
  have h1 : HasDerivAt (fun r => 3 - 4 * (r - s.right) / s.room) (-(4 / s.room)) r := by
    simpa using ((((hasDerivAt_id r).sub_const s.right).const_mul 4).div_const s.room).const_sub 3
  rw [show deriv s.exchangePart r = _ from ((hasDerivAt_smoothTransition _).comp r h1).deriv,
    abs_mul, abs_neg, abs_of_pos (div_pos four_pos s.room_pos)]
  refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (h _)
  rw [div_le_one s.room_pos]
  linarith

/-- The exchange in a handle is slow. -/
private theorem exists_abs_fderiv_exchangeBox_le : ∃ K : ℝ, 0 < K ∧
    ∀ {w d : ℝ} (s : FineScale w d) {p : EuclideanSpace ℝ (Fin 3)}, p ∈ tsupport s.exchangeBox →
      ∀ v : EuclideanSpace ℝ (Fin 3), (∀ i, |v i| ≤ 1) → |fderiv ℝ s.exchangeBox p v| ≤ K := by
  obtain ⟨K, hK, h⟩ := exists_abs_deriv_smoothTransition_le
  obtain ⟨K', hK', h'⟩ := exists_abs_deriv_exchangePart_le
  refine ⟨109 * K + K', by positivity, fun {w d} s {p} hp v hv => ?_⟩
  have hp' := (s.mem_of_mem_tsupport hp).2
  let e (j : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj j
  have he (j : Fin 3) : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q j) (e j) p :=
    (e j).hasFDerivAt
  have h1 (x : ℝ) : HasDerivAt (fun x => 25 / 8 - 200 * x) (-200) x := by
    simpa using ((hasDerivAt_id x).const_mul (200 : ℝ)).const_sub (25 / 8)
  have h2 : HasDerivAt (fun r => 9 * r + 9 / 4) 9 (p 0) := by
    simpa using ((hasDerivAt_id (p 0)).const_mul (9 : ℝ)).add_const (9 / 4)
  have h3 := ((s.contDiff_exchangePart.differentiable (by simp) (p 0)).hasDerivAt.mul
    ((hasDerivAt_smoothTransition _).comp (p 0) h2)).comp_hasFDerivAt p (he 0)
  have h4 := ((hasDerivAt_smoothTransition _).comp _ (h1 _)).comp_hasFDerivAt p
    (((he 1).pow 2).add ((he 2).pow 2))
  have h5 : fderiv ℝ s.exchangeBox p v =
      s.exchangePart (p 0) * smoothTransition (9 * p 0 + 9 / 4) *
        (deriv smoothTransition (25 / 8 - 200 * (p 1 ^ 2 + p 2 ^ 2)) *
          (-400 * (p 1 * v 1 + p 2 * v 2))) +
      smoothTransition (25 / 8 - 200 * (p 1 ^ 2 + p 2 ^ 2)) *
        ((deriv s.exchangePart (p 0) * smoothTransition (9 * p 0 + 9 / 4) +
          s.exchangePart (p 0) * (deriv smoothTransition (9 * p 0 + 9 / 4) * 9)) * v 0) := by
    refine (congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => A v) (h3.mul h4).fderiv).trans ?_
    simp only [e, add_apply, smul_apply, Pi.add_apply, Pi.mul_apply,
      Function.comp_apply, smul_eq_mul, EuclideanSpace.coe_proj, nsmul_eq_mul]
    push_cast
    ring
  have h6 (x : ℝ) : |smoothTransition x| ≤ 1 :=
    abs_le.2 ⟨by linarith [smoothTransition.nonneg x], smoothTransition.le_one x⟩
  have h7 {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  have h8 : |p 1| ≤ 1 / 8 := abs_le_of_sq_le_sq (by linarith [sq_nonneg (p 2)]) (by norm_num)
  have h9 : |p 2| ≤ 1 / 8 := abs_le_of_sq_le_sq (by linarith [sq_nonneg (p 1)]) (by norm_num)
  have h10 {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a + b| ≤ A + B :=
    (abs_add_le a b).trans (add_le_add ha hb)
  rw [h5]
  refine (h10 (h7 (h7 (h6 _) (h6 _)) (h7 (h _) (h7 (abs_neg _).le
    (h10 (h7 h8 (hv 1)) (h7 h9 (hv 2))))))
    (h7 (h6 _) (h7 (h10 (h7 (h' s _) (h6 _)) (h7 (h6 _) (h7 (h _) le_rfl))) (hv 0)))).trans ?_
  norm_num
  linarith

/-! ### The exchange on the manifold -/

section Handles

variable (N : AlignedField F A H P ν ε δ μ B) (s : FineScale w d) (j : Fin g ⊕ Fin g)

/-- The same function in all handles. -/
theorem AlignedField.exchangeAngle_handle {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B) :
    N.exchangeAngle s (N.handle j p) = π / 2 * (1 - s.exchangeBox p) := by
  rw [exchangeAngle, N.coreFunction_handle hp]

/-- On the axes the angle depends on the distance from the zero only. -/
theorem AlignedField.exchangeAngle_axis {r : ℝ} (hr : r ∈ Ico 0 B) :
    N.exchangeAngle s (N.handle j (spacePoint (r, 0))) = π / 2 * (1 - s.exchangePart r) := by
  have h1 : spacePoint (r, 0) ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B := by
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) (hr.1.trans hr.2.le), norm_spacePoint_sq]
    simpa using pow_lt_pow_left₀ hr.2 hr.1 two_ne_zero
  have h2 : smoothTransition (9 * r + 9 / 4) = 1 :=
    smoothTransition.one_of_one_le (by linarith [hr.1])
  have h3 : smoothTransition (25 / 8) = 1 := smoothTransition.one_of_one_le (by norm_num)
  rw [N.exchangeAngle_handle s j h1]
  simp [FineScale.exchangeBox, spacePoint, h2, h3]

variable (hB : s.right + s.room ≤ B)
include hB

/-- In a box about the ray the exchange is complete. -/
theorem AlignedField.eventually_exchangeAngle_eq_zero {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p 0 ∈ Ico (-1 / 8) (s.right + s.room / 2)) (hp' : p 1 ^ 2 + p 2 ^ 2 ≤ 1 / 100) :
    ∀ᶠ y in 𝓝 (N.handle j p), N.exchangeAngle s y = 0 := by
  have h0 := s.nine_le_room
  have h1 : p ∈ ball 0 B := by
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg p) (by linarith [s.right_pos]),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have h2 : (s.right + s.room) ^ 2 ≤ B ^ 2 := by gcongr; linarith [s.right_pos]
    rcases le_total 0 (p 0) with h6 | h6 <;> nlinarith [hp.1, hp.2, s.right_pos]
  have h2 (i : Fin 3) : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q i := by fun_prop
  have h3 : ∀ᶠ q in 𝓝 p, s.exchangeBox q = 1 := by
    have h4 : ∀ᶠ q in 𝓝 p, q 0 < s.right + s.room / 2 :=
      (h2 0).continuousAt.eventually (gt_mem_nhds hp.2)
    have h5 : ∀ᶠ q in 𝓝 p, -5 / 36 < q 0 :=
      (h2 0).continuousAt.eventually (lt_mem_nhds (by linarith [hp.1]))
    have h6 : ∀ᶠ q in 𝓝 p, q 1 ^ 2 + q 2 ^ 2 < 17 / 1600 :=
      (((h2 1).pow 2).add ((h2 2).pow 2)).continuousAt.eventually (gt_mem_nhds (by
        simp only [Pi.add_apply, Pi.pow_apply]
        linarith))
    filter_upwards [h4, h5, h6] with q h4 h5 h6
    have h7 : 4 * (q 0 - s.right) / s.room ≤ 2 := by
      rw [div_le_iff₀ s.room_pos]
      linarith
    rw [FineScale.exchangeBox, FineScale.exchangePart, smoothTransition.one_of_one_le (by linarith),
      smoothTransition.one_of_one_le (by linarith), smoothTransition.one_of_one_le (by linarith),
      one_mul, one_mul]
  have h4 : p ∈ (N.handle j).source := (N.isScaled j).source_eq ▸ h1
  rw [← (N.handle j).map_nhds_eq h4, eventually_map]
  filter_upwards [h3, isOpen_ball.mem_nhds h1] with q hq hq'
  rw [N.exchangeAngle_handle s j hq', hq, sub_self, mul_zero]

variable [T2Space M]

theorem AlignedField.contMDiff_exchangeAngle : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (N.exchangeAngle s) :=
  contMDiff_const.mul (contMDiff_const.sub (N.contMDiff_coreFunction hB
    (fun _ => s.tsupport_exchangeBox_subset) fun _ => s.contDiff_exchangeBox))

theorem AlignedField.tsupport_cos_exchangeAngle_subset :
    tsupport (fun y => cos (N.exchangeAngle s y)) ⊆
      ⋃ j, (N.core (s.right + s.room) j).target := by
  have h1 : Function.support (fun y => cos (N.exchangeAngle s y)) ⊆
      Function.support (N.coreFunction fun _ => s.exchangeBox) := fun y hy h => hy <| by
    change cos (π / 2 * (1 - N.coreFunction (fun _ => s.exchangeBox) y)) = 0
    rw [h, sub_zero, mul_one, cos_pi_div_two]
  exact (closure_mono h1).trans
    (N.tsupport_coreFunction_subset hB fun _ => s.tsupport_exchangeBox_subset)

end Handles

/-- The frame of a handle is the standard one near the ray. -/
private theorem abs_frame_le (H : Handle w d) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : ((⟨p 0, p 1⟩ : ℂ), p 2) ∈ rayDomain H.tubeLength H.tubeWidth) (i j : Fin 3) :
    |(show EuclideanSpace ℝ (Fin 3) from H.frame i p) j| ≤ 1 := by
  let a : Fin 3 → ℝ := Pi.single i 1
  have h1 : spacePoint (⟨p 0, p 1⟩, p 2) = p := by
    ext k
    fin_cases k <;> rfl
  have h2 : ![a 0, a 1, a 2] = a := by
    ext k
    fin_cases k <;> rfl
  have h3 := H.vector_spacePoint hp (⟨a 0, a 1⟩, a 2)
  have h4 : H.vector a p = H.frame i p := by
    simp [a, ExactField.vector, Pi.single_apply, ite_smul]
  rw [h1, h2, h4] at h3
  rw [h3, show (spacePoint (⟨a 0, a 1⟩, a 2)) j = ![a 0, a 1, a 2] j from rfl, h2]
  simp only [a, Pi.single_apply]
  split_ifs <;> simp

/-- The exchange on the manifold is slow. -/
private theorem exists_norm_exchange_le : ∃ K : ℝ, 0 < K ∧ ∀ {w d : ℝ} (s : FineScale w d),
    s.handle.tubeWidth = 1 / 2 →
    ∀ {M S : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [TopologicalSpace S]
      [ChartedSpace ℂ S] {g : ℕ} {ι : S → M} {a b : Fin g → Circle → S}
      {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
      {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
      {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
      (N : AlignedField F A H P ν ε δ μ B), 0 < μ → s.right + s.room ≤ B →
      s.handle.IsRaised H s.left s.right → ∀ y,
        ‖VortexSurface.pathGradient N.frame (fun _ => N.exchangeAngle s) 0 y‖ ≤ K / μ := by
  obtain ⟨K, hK, h⟩ := exists_abs_fderiv_exchangeBox_le
  refine ⟨4 * K, by positivity, fun {w d} s hw {M S} _ _ _ _ {o} _ _ {g ι a b c thin T L F A H P ν
    ε δ μ B} N hμ hB hH y => ?_⟩
  have h0 := N.contMDiff_exchangeAngle s hB
  rw [VortexSurface.pathGradient_eq, deriv_const, Quaternion.coe_zero, zero_add]
  refine (LargeField.norm_imQ_le_of_abs_le (B := 2 * K / μ) fun i => ?_).trans_eq (by ring)
  by_cases hy : ∃ j, y ∈ (N.core (s.right + s.room) j).target
  · obtain ⟨j, hj⟩ := hy
    have h1 := (N.core (s.right + s.room) j).map_target hj
    rw [N.source_core hB] at h1
    have h2 := (N.core (s.right + s.room) j).right_inv hj
    obtain ⟨p, hp⟩ : ∃ p, p = (N.core (s.right + s.room) j).symm y := ⟨_, rfl⟩
    rw [← hp] at h1 h2
    replace h2 : N.handle j p = y := h2
    replace h1 := ball_subset_ball hB h1
    have h3 := (N.isScaled j).gradient_eq hμ.ne' (k := π / 2) (G := fun q => 1 - s.exchangeBox q)
      (h0.mdifferentiable (by simp) _) h1
      ((s.contDiff_exchangeBox.differentiable (by simp) p).const_sub 1)
      (by filter_upwards [isOpen_ball.mem_nhds h1] with q hq using N.exchangeAngle_handle s j hq)
    have h4 : |H.gradient (fun q => 1 - s.exchangeBox q) p i| ≤ K := by
      have h5 : H.gradient (fun q => 1 - s.exchangeBox q) p i =
          -fderiv ℝ s.exchangeBox p (H.frame i p) := by
        rw [ExactField.gradient, frameDeriv, mfderiv_eq_fderiv, fderiv_const_sub]
        rfl
      rw [h5, abs_neg]
      by_cases h6 : p ∈ tsupport s.exchangeBox
      · refine h s h6 _ fun k => ?_
        rw [hH.frame_eq]
        obtain ⟨⟨h7, h8⟩, h9⟩ := s.mem_of_mem_tsupport h6
        refine abs_frame_le s.handle ?_ i k
        rw [hw]
        rcases le_or_gt (p 0) 0 with h10 | h10
        · refine .inl ?_
          change ‖(⟨p 0, p 1⟩ : ℂ)‖ ^ 2 + p 2 ^ 2 < 1
          rw [Complex.sq_norm, Complex.normSq_mk]
          nlinarith
        · exact .inr ⟨⟨h10, by linarith [s.hasLongRay.add_le_tubeLength, s.room_pos]⟩,
            abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (p 2)]) (by norm_num),
            abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (p 1)]) (by norm_num)⟩
      · rw [fderiv_of_notMem_tsupport ℝ h6]
        exact (abs_zero (α := ℝ)).trans_le hK.le
    change |N.gradient (N.exchangeAngle s) y i| ≤ _
    rw [← h2, h3, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by positivity),
      mul_div_right_comm]
    exact mul_le_mul (by gcongr; linarith [pi_le_four]) h4 (abs_nonneg _) (by positivity)
  · have h1 : y ∉ tsupport (N.coreFunction fun _ => s.exchangeBox) := fun h => hy <| mem_iUnion.1 <|
      N.tsupport_coreFunction_subset hB (fun _ => s.tsupport_exchangeBox_subset) h
    have h2 : N.exchangeAngle s =ᶠ[𝓝 y] fun _ => π / 2 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h1] with z hz
      change π / 2 * (1 - N.coreFunction (fun _ => s.exchangeBox) z) = π / 2
      rw [hz, Pi.zero_apply, sub_zero, mul_one]
    rw [frameDeriv, h2.mfderiv_eq, mfderiv_const]
    exact (abs_zero (α := ℝ)).trans_le (by positivity)

/-- **The exchange is slow**, with an absolute bound: its scale is that of the handles. -/
theorem exists_exchange_le : ∃ K : ℝ, 0 < K ∧ ∀ {w d : ℝ} (s : FineScale w d),
    s.handle.tubeWidth = 1 / 2 →
    (∀ k x₀ x : ℝ, 0 ≤ k → |deriv (s.stripAngle k x₀) x| ≤ K * k) ∧
    ∀ {M S : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [TopologicalSpace S]
      [ChartedSpace ℂ S] {g : ℕ} {ι : S → M} {a b : Fin g → Circle → S}
      {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
      {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
      {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
      (N : AlignedField F A H P ν ε δ μ B), 0 < μ → s.right + s.room ≤ B →
      s.handle.IsRaised H s.left s.right → ∀ y,
        ‖VortexSurface.pathGradient N.frame (fun _ => N.exchangeAngle s) 0 y‖ ≤ K / μ := by
  obtain ⟨K, hK, h⟩ := FineScale.exists_abs_deriv_stripAngle_le
  obtain ⟨K', hK', h'⟩ := exists_norm_exchange_le
  refine ⟨K + K', by positivity, fun {w d} s hw => ⟨fun k x₀ x hk => (h s x₀ x hk).trans ?_,
    fun {M S} _ _ _ _ {o} _ _ {g ι a b c thin T L F A H P ν ε δ μ B} N hμ hB hH y =>
      (h' s hw N hμ hB hH y).trans ?_⟩⟩ <;> gcongr <;> linarith

end SeibergWitten.HeegaardPlug
