/-
Functions on the product of the line with a three-manifold in coordinates.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxCoordinates
import Canon.Lemmas.SeibergWitten.LargeField.LineCurvature
import Canon.Lemmas.SeibergWitten.LargeField.MaximumPrinciple
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Functions in coordinates

A function with compact support in coordinates of `ℝ × Y` is a function on `ℝ × Y`. Its derivatives
along the time and a frame of `Y` are given by vector fields in the coordinates. So there are
functions with support in a small ball and with bounded derivatives.

## Main definition

* `SeibergWitten.LargeField.boxFrame he Φ`: the time and the frame in the coordinates `Φ`.

## Main results

* `SeibergWitten.LargeField.exists_isSmoothFunctionFamily_box`: functions in coordinates.
* `SeibergWitten.LargeField.exists_barrier_of_norm_le`, `SeibergWitten.LargeField.exists_barrier`:
  functions with support in a small ball.
-/

open scoped Manifold ContDiff Topology Matrix Quaternion RealInnerProductSpace
open Set Filter Metric Manifold FurtherProofs.MonopoleKnot EmbeddedContact

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {X : Y → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)}
  {Φ : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {V : Set (ℂ × ℂ)} {p : ℂ × ℂ}

/-- **A function in coordinates** with compact support is a function on `ℝ × Y`. -/
theorem exists_isSmoothFunctionFamily_box [T2Space Y] (hΦ : IsBox X V Φ J) (hV : IsOpen V)
    {g : ℂ × ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (hgV : tsupport g ⊆ V) :
    ∃ h : ℝ → Y → ℝ, IsSmoothFunctionFamily h ∧ (∀ p ∈ V, h (Φ p).1 (Φ p).2 = g p) ∧
      ∀ x ∉ Φ '' tsupport g, ∀ᶠ p in 𝓝 x, h p.1 p.2 = 0 := by
  classical
  let h (x : ℝ × Y) : ℝ := if x ∈ Φ '' V then g (Function.invFunOn Φ V x) else 0
  have h1 (p : ℂ × ℂ) (hp : p ∈ V) : h (Φ p) = g p := by
    simp only [h, if_pos (mem_image_of_mem Φ hp)]
    rw [hΦ.injOn.leftInvOn_invFunOn hp]
  have h2 (x : ℝ × Y) (hx : x ∉ Φ '' tsupport g) : ∀ᶠ p in 𝓝 x, h p = 0 := by
    have h3 : IsClosed (Φ '' tsupport g) :=
      (hgc.isCompact.image_of_continuousOn (hΦ.contMDiffOn.continuousOn.mono hgV)).isClosed
    filter_upwards [h3.isOpen_compl.mem_nhds hx] with p hp
    by_cases h4 : p ∈ Φ '' V
    · obtain ⟨q, hq, rfl⟩ := h4
      rw [h1 q hq]
      exact image_eq_zero_of_notMem_tsupport fun h5 => hp (mem_image_of_mem Φ h5)
    · exact if_neg h4
  refine ⟨fun t y => h (t, y), fun x => ?_, h1, h2⟩
  by_cases hx : x ∈ Φ '' V
  · obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨Ψ, hΨ, hΨp⟩ := hΦ.exists_leftInverse hV hp
    refine (hg.contMDiff.contMDiffAt.comp (Φ p) hΨ).congr_of_eventuallyEq ?_
    have h3 : ∀ᶠ q in 𝓝 p, h (Φ q) = g (Ψ (Φ q)) := by
      filter_upwards [hΨp, hV.mem_nhds hp] with q hq hqV
      rw [hq, h1 q hqV]
    rw [← hΦ.map_nhds hV hp]
    exact h3
  · exact contMDiffAt_const.congr_of_eventuallyEq (h2 x fun h4 => hx (image_mono hgV h4))

section Frame

/-- The units are orthonormal. -/
theorem inner_pathUnit (i j : Option (Fin 3)) :
    ⟪pathUnit i, pathUnit j⟫ = if j = i then 1 else 0 := by
  rcases i with _ | i <;> rcases j with _ | j
  · simp [pathUnit]
  · simp [pathUnit, Quaternion.inner_def, imQ_re]
  · simp [pathUnit, Quaternion.inner_def, imQ_re]
  · simp [pathUnit, inner_imQ, Pi.single_apply, eq_comm]

variable {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- The time and the frame of `ℝ × Y` in coordinates. -/
def boxFrame (Φ : ℂ × ℂ → ℝ × Y) (i : Option (Fin 3)) (p : ℂ × ℂ) : ℂ × ℂ :=
  (boxQuaternion he Φ p).inverse (pathUnit i)

theorem isInvertible_boxQuaternion (hp : Function.Injective (boxDeriv Φ p)) :
    (boxQuaternion he Φ p).IsInvertible := by
  have h1 := boxQuaternion_injective (he := he) hp
  have h2 : Function.Surjective (boxQuaternion he Φ p) := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 h1
    simp [Module.finrank_prod, Quaternion.finrank_eq_four]
  exact ⟨ContinuousLinearEquiv.ofBijective (boxQuaternion he Φ p) (LinearMap.ker_eq_bot.2 h1)
    (LinearMap.range_eq_top.2 h2), rfl⟩

theorem contDiffOn_boxFrame (hΦ : IsBox X V Φ J) (hV : IsOpen V) (i : Option (Fin 3)) :
    ContDiffOn ℝ ∞ (boxFrame he Φ i) V := by
  have h1 : ContDiffOn ℝ ∞ (boxQuaternion he Φ) V :=
    ContDiffOn.sum fun i _ => (contDiffOn_boxComponent he hV hΦ.contMDiffOn i).smulRight
      contDiffOn_const
  intro p hp
  have h2 := isInvertible_boxQuaternion he (hΦ.injective_boxDeriv p hp)
  exact (h2.contDiffAt_map_inverse.comp_contDiffWithinAt p (h1 p hp)).clm_apply
    contDiffWithinAt_const

variable {he}

/-- The derivative of a function in coordinates along the frame. -/
theorem pathDeriv_box (hΦ : IsBox X V Φ J) (hV : IsOpen V) {h : ℝ → Y → ℝ}
    (hh : IsSmoothFunctionFamily h) {g : ℂ × ℂ → ℝ} (hg : ∀ p ∈ V, h (Φ p).1 (Φ p).2 = g p)
    (hp : p ∈ V) (i : Option (Fin 3)) :
    pathDeriv e i h (Φ p).1 (Φ p).2 = fderiv ℝ g p (boxFrame he Φ i p) := by
  have h1 := hasFDerivAt_comp_box he hh
    ((hΦ.contMDiffOn.contMDiffAt (hV.mem_nhds hp)).mdifferentiableAt (by simp))
  have h2 : (fun q => h (Φ q).1 (Φ q).2) =ᶠ[𝓝 p] g := by
    filter_upwards [hV.mem_nhds hp] with q hq using hg q hq
  rw [← h2.fderiv_eq, h1.fderiv]
  have h3 : boxQuaternion he Φ p (boxFrame he Φ i p) = pathUnit i :=
    (isInvertible_boxQuaternion he (hΦ.injective_boxDeriv p hp)).self_apply_inverse _
  have h4 (j : Option (Fin 3)) : boxComponent he Φ p j (boxFrame he Φ i p) =
      if j = i then 1 else 0 := by
    rw [← inner_boxQuaternion, h3, inner_pathUnit]
  simp only [_root_.sum_apply, ContinuousLinearMap.smulRight_apply, h4, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The derivative and the Laplacian of a function in coordinates. -/
theorem pathLaplacian_box (hΦ : IsBox X V Φ J) (hV : IsOpen V) {h : ℝ → Y → ℝ}
    (hh : IsSmoothFunctionFamily h) {g : ℂ × ℂ → ℝ} (hgs : ContDiff ℝ ∞ g)
    (hg : ∀ p ∈ V, h (Φ p).1 (Φ p).2 = g p) (hp : p ∈ V) :
    pathLaplacian e h (Φ p).1 (Φ p).2 =
      ∑ i, (fderiv ℝ (fderiv ℝ g) p (boxFrame he Φ i p) (boxFrame he Φ i p) +
        fderiv ℝ g p (fderiv ℝ (boxFrame he Φ i) p (boxFrame he Φ i p))) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pathDeriv_box (he := he) hΦ hV (hh.pathDeriv he i)
    (fun q hq => pathDeriv_box (he := he) hΦ hV hh hg hq i) hp]
  have h1 := ((hgs.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p).hasFDerivAt
  have h2 := (((contDiffOn_boxFrame he hΦ hV i).contDiffAt (hV.mem_nhds hp)).differentiableAt
    (by simp)).hasFDerivAt
  rw [(h1.clm_apply h2).fderiv]
  simp [add_comm]

end Frame

/-- Functions with support in a small ball. -/
theorem exists_bump_le : ∃ D, 0 ≤ D ∧ ∀ (p : ℂ × ℂ) (s : ℝ), 0 < s → ∃ g : ℂ × ℂ → ℝ,
    ContDiff ℝ ∞ g ∧ g p = s ∧ tsupport g ⊆ closedBall p s ∧ (∀ x, ‖fderiv ℝ g x‖ ≤ D) ∧
      ∀ x v, |fderiv ℝ (fderiv ℝ g) x v v| ≤ D / s * ‖v‖ ^ 2 := by
  obtain ⟨χ, h0, -, hχ, -, h1⟩ := exists_contDiff_tsupport_subset (E := ℂ × ℂ) (n := ⊤)
    (closedBall_mem_nhds (0 : ℂ × ℂ) one_pos)
  have hχ' : ContDiff ℝ ∞ (fderiv ℝ χ) := hχ.fderiv_right (by simp)
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : ℂ × ℂ) 1).exists_bound_of_continuousOn
    (f := fderiv ℝ χ) hχ'.continuous.continuousOn
  obtain ⟨D', hD'⟩ := (isCompact_closedBall (0 : ℂ × ℂ) 1).exists_bound_of_continuousOn
    (f := fderiv ℝ (fderiv ℝ χ)) (hχ'.continuous_fderiv (by simp)).continuousOn
  have h2 : 0 ≤ D := (norm_nonneg _).trans (hD 0 (by simp))
  have h3 (x : ℂ × ℂ) : ‖fderiv ℝ χ x‖ ≤ max D D' := by
    by_cases hx : x ∈ closedBall (0 : ℂ × ℂ) 1
    · exact (hD x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport fun h => hx (h0 (tsupport_fderiv_subset ℝ h)), norm_zero]
      exact h2.trans (le_max_left _ _)
  have h4 (x v : ℂ × ℂ) : |fderiv ℝ (fderiv ℝ χ) x v v| ≤ max D D' * ‖v‖ ^ 2 := by
    by_cases hx : x ∈ closedBall (0 : ℂ × ℂ) 1
    · refine ((fderiv ℝ (fderiv ℝ χ) x).le_opNorm₂ v v).trans ?_
      rw [mul_assoc, ← sq]
      gcongr
      exact (hD' x hx).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport fun h => hx (h0 (tsupport_fderiv_subset ℝ
        (tsupport_fderiv_subset ℝ h)))]
      simpa using mul_nonneg (h2.trans (le_max_left D D')) (sq_nonneg ‖v‖)
  refine ⟨max D D', h2.trans (le_max_left _ _), fun p s hs => ?_⟩
  have hl (x : ℂ × ℂ) : HasFDerivAt (fun x => s⁻¹ • (x - p)) (s⁻¹ • .id ℝ (ℂ × ℂ)) x :=
    ((hasFDerivAt_id x).sub_const p).const_smul s⁻¹
  have h5 (x : ℂ × ℂ) : HasFDerivAt (fun x => s * χ (s⁻¹ • (x - p)))
      (fderiv ℝ χ (s⁻¹ • (x - p))) x := by
    refine ((((hχ.differentiable (by simp)) _).hasFDerivAt.comp x (hl x)).const_mul s).congr_fderiv
      (ContinuousLinearMap.ext fun v => ?_)
    simp [hs.ne']
  have h6 : fderiv ℝ (fun x => s * χ (s⁻¹ • (x - p))) = fun x => fderiv ℝ χ (s⁻¹ • (x - p)) :=
    funext fun x => (h5 x).fderiv
  have h7 (x : ℂ × ℂ) : HasFDerivAt (fun x => fderiv ℝ χ (s⁻¹ • (x - p)))
      (s⁻¹ • fderiv ℝ (fderiv ℝ χ) (s⁻¹ • (x - p))) x := by
    refine (((hχ'.differentiable (by simp)) _).hasFDerivAt.comp x (hl x)).congr_fderiv
      (ContinuousLinearMap.ext fun v => ?_)
    simp
  refine ⟨fun x => s * χ (s⁻¹ • (x - p)), by fun_prop, by simp [h1],
    closure_minimal (fun x hx => ?_) isClosed_closedBall, fun x => ?_, fun x v => ?_⟩
  · have h8 := h0 (subset_tsupport χ (right_ne_zero_of_mul hx))
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hs.le,
      inv_mul_le_iff₀ hs, mul_one] at h8
    rwa [mem_closedBall_iff_norm]
  · rw [h6]
    exact h3 _
  · rw [h6, (h7 x).fderiv]
    have h8 := mul_le_mul_of_nonneg_left (h4 (s⁻¹ • (x - p)) v) (inv_nonneg.2 hs.le)
    simp only [_root_.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hs)]
    exact h8.trans_eq (by ring)

/-- **Barriers in coordinates**, uniform over the coordinates: functions with support in a small
ball where the time and the frame have bounded derivatives. -/
theorem exists_barrier_of_norm_le [T2Space Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (B : ℝ) :
    ∃ c, 0 < c ∧ ∀ {X V Φ J}, IsBox X V Φ J → IsOpen V → ∀ p s, 0 < s → s ≤ 1 →
      closedBall p s ⊆ V → (∀ q ∈ closedBall p s, ∀ i, ‖boxFrame he Φ i q‖ ≤ B ∧
        ‖fderiv ℝ (boxFrame he Φ i) q‖ ≤ B) → ∃ h : ℝ → Y → ℝ, IsSmoothFunctionFamily h ∧
          (∀ t y, ∑ i, pathDeriv e i h t y ^ 2 ≤ 1) ∧ (∀ t y, -(1 / s) ≤ pathLaplacian e h t y) ∧
          h (Φ p).1 (Φ p).2 = c * s ∧ ∀ t y, 0 < h t y → (t, y) ∈ Φ '' closedBall p s := by
  obtain ⟨D, hD, hg⟩ := exists_bump_le
  set C := 2 * (D * |B|) + 8 * (D * |B| ^ 2)
  have hC : 0 ≤ C := by positivity
  refine ⟨1 / (C + 1), by positivity, fun {X V Φ J} hΦ hV p s hs hs1 hpV hB => ?_⟩
  obtain ⟨g, g1, g2, g3, g4, g5⟩ := hg p s hs
  have hgV : tsupport g ⊆ V := g3.trans hpV
  obtain ⟨h, h1, h2, h3⟩ := exists_isSmoothFunctionFamily_box hΦ hV g1
    ((isCompact_closedBall p s).of_isClosed_subset (isClosed_tsupport g) g3) hgV
  have h4 (t : ℝ) (y : Y) :
      ∑ i, pathDeriv e i h t y ^ 2 ≤ C ^ 2 ∧ |pathLaplacian e h t y| ≤ C / s := by
    by_cases hx : (t, y) ∈ Φ '' tsupport g
    · obtain ⟨q, hq, hqe⟩ := hx
      obtain rfl : (Φ q).1 = t := congrArg Prod.fst hqe
      obtain rfl : (Φ q).2 = y := congrArg Prod.snd hqe
      have k1 (i : Option (Fin 3)) := (hB q (g3 hq) i).1.trans (le_abs_self B)
      have k2 (i : Option (Fin 3)) := (hB q (g3 hq) i).2.trans (le_abs_self B)
      have k3 (v : ℂ × ℂ) : |fderiv ℝ g q v| ≤ D * ‖v‖ := (fderiv ℝ g q).le_of_opNorm_le (g4 q) v
      have k4 (i : Option (Fin 3)) := (k3 (boxFrame he Φ i q)).trans
        (mul_le_mul_of_nonneg_left (k1 i) hD)
      constructor
      · have k5 (i : Option (Fin 3)) : pathDeriv e i h (Φ q).1 (Φ q).2 ^ 2 ≤ (D * |B|) ^ 2 := by
          rw [pathDeriv_box (he := he) hΦ hV h1 h2 (hgV hq), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (k4 i) 2
        refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => k5 i).trans ?_
        have k6 : (2 * (D * |B|)) ^ 2 ≤ C ^ 2 := by
          gcongr
          exact le_add_of_nonneg_right (by positivity)
        refine le_trans (le_of_eq ?_) k6
        simp
        ring
      · rw [pathLaplacian_box (he := he) hΦ hV h1 g1 h2 (hgV hq)]
        have k5 (i : Option (Fin 3)) :
            |fderiv ℝ (fderiv ℝ g) q (boxFrame he Φ i q) (boxFrame he Φ i q) +
              fderiv ℝ g q (fderiv ℝ (boxFrame he Φ i) q (boxFrame he Φ i q))| ≤
            2 * (D * |B| ^ 2) / s := by
          have k6 := (g5 q (boxFrame he Φ i q)).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (k1 i) 2) (div_nonneg hD hs.le))
          have k7 := ((fderiv ℝ (boxFrame he Φ i) q).le_of_opNorm_le (k2 i)
            (boxFrame he Φ i q)).trans (mul_le_mul_of_nonneg_left (k1 i) (abs_nonneg B))
          have k8 := (k3 _).trans (mul_le_mul_of_nonneg_left k7 hD)
          have k9 : D * (|B| * |B|) ≤ D * (|B| * |B|) / s := by
            rw [le_div_iff₀ hs]
            exact mul_le_of_le_one_right (by positivity) hs1
          refine (abs_add_le _ _).trans ((add_le_add k6 (k8.trans k9)).trans_eq ?_)
          ring
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_card_nsmul _ _ _ fun i _ => k5 i).trans ?_)
        rw [← sub_nonneg]
        have k6 : 0 ≤ 2 * (D * |B|) / s := by positivity
        refine k6.trans_eq ?_
        simp [C]
        ring
    · have k1 := h3 (t, y) hx
      have k2 : ∀ᶠ p in 𝓝 (t, y), ∀ i, pathDeriv e i h p.1 p.2 = 0 := by
        filter_upwards [k1.eventually_nhds] with p hp i
        rw [pathDeriv_congr (f := h) (g := fun _ _ => 0) hp i, pathDeriv_const]
      have k3 (i : Option (Fin 3)) : pathDeriv e i (pathDeriv e i h) t y = 0 := by
        rw [pathDeriv_congr (g := fun _ _ => 0) (k2.mono fun p hp => hp i) i, pathDeriv_const]
      have k4 := k2.self_of_nhds
      simp only at k4
      simp only [pathLaplacian, k3, k4]
      constructor
      · simp
        positivity
      · simp
        positivity
  have h5 : C / (C + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have h6 : 0 ≤ C / (C + 1) := by positivity
  refine ⟨fun t y => 1 / (C + 1) * h t y, h1.const_smul (1 / (C + 1)), fun t y => ?_,
    fun t y => ?_, congrArg (1 / (C + 1) * ·)
      ((h2 p (hpV (mem_closedBall_self hs.le))).trans g2),
    fun t y hty => ?_⟩
  · simp only [pathDeriv_const_mul _ h1, mul_pow, ← Finset.mul_sum]
    calc (1 / (C + 1)) ^ 2 * ∑ i, pathDeriv e i h t y ^ 2 ≤ (1 / (C + 1)) ^ 2 * C ^ 2 := by
          gcongr
          exact (h4 t y).1
      _ = (C / (C + 1)) ^ 2 := by ring
      _ ≤ 1 := pow_le_one₀ h6 h5
  · rw [pathLaplacian_const_mul he h1]
    have h7 := (abs_le.1 (h4 t y).2).1
    calc -(1 / s) ≤ -(C / (C + 1) * (1 / s)) := by
          gcongr
          exact mul_le_of_le_one_left (by positivity) h5
      _ = 1 / (C + 1) * -(C / s) := by ring
      _ ≤ _ := by gcongr
  · by_contra h7
    have h8 : h t y = 0 := (h3 (t, y) fun h8 => h7 (image_mono g3 h8)).self_of_nhds
    simp [h8] at hty

/-- **Barriers in coordinates**: functions with support in a small ball and bounded derivatives. -/
theorem exists_barrier [T2Space Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hΦ : IsBox X V Φ J)
    (hV : IsOpen V) {U : Set (ℂ × ℂ)} (hUc : IsCompact (closure U)) (hUV : closure U ⊆ V) :
    ∃ c, 0 < c ∧ ∀ p s, 0 < s → s ≤ 1 → closedBall p s ⊆ U → ∃ h : ℝ → Y → ℝ,
      IsSmoothFunctionFamily h ∧ (∀ t y, ∑ i, pathDeriv e i h t y ^ 2 ≤ 1) ∧
      (∀ t y, -(1 / s) ≤ pathLaplacian e h t y) ∧ h (Φ p).1 (Φ p).2 = c * s ∧
      ∀ t y, 0 < h t y → (t, y) ∈ Φ '' closedBall p s := by
  have hE := contDiffOn_boxFrame he hΦ hV
  obtain ⟨B, hB⟩ := hUc.exists_bound_of_continuousOn (f := fun p i => boxFrame he Φ i p)
    (continuousOn_pi.2 fun i => (hE i).continuousOn.mono hUV)
  obtain ⟨B', hB'⟩ := hUc.exists_bound_of_continuousOn
    (f := fun p i => fderiv ℝ (boxFrame he Φ i) p) (continuousOn_pi.2 fun i =>
      ((hE i).fderiv_of_isOpen (m := ∞) hV (by simp)).continuousOn.mono hUV)
  obtain ⟨c, hc, H⟩ := exists_barrier_of_norm_le he (max B B')
  exact ⟨c, hc, fun p s hs hs1 hp => H hΦ hV p s hs hs1 ((hp.trans subset_closure).trans hUV)
    fun q hq i => ⟨((norm_le_pi_norm (fun i => boxFrame he Φ i q) i).trans
      (hB q (subset_closure (hp hq)))).trans (le_max_left _ _),
        ((norm_le_pi_norm (fun i => fderiv ℝ (boxFrame he Φ i) q) i).trans
          (hB' q (subset_closure (hp hq)))).trans (le_max_right _ _)⟩⟩

end SeibergWitten.LargeField
