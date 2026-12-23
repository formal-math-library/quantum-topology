/-
Coordinates along holomorphic curves near points of the curve.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CurrentWeight
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CurrentsInBoxes
import Canon.Lemmas.SeibergWitten.LargeField.TimeShift
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisChartLimit

/-!
# Coordinates near other points

Coordinates along a holomorphic curve give coordinates along it near each of its points, on smaller
balls, and coordinates along the translates of the curve.

## Main results

* `SeibergWitten.VortexPosition.IsAxisChart.comp_smul`: coordinates on smaller balls.
* `SeibergWitten.VortexPosition.IsAxisChart.raise`: translates.
-/

open EmbeddedContact Metric SeibergWitten.LargeField Set
open scoped ContDiff Manifold Topology

noncomputable section

/-- The derivatives of a function on a smaller scale. -/
theorem norm_iteratedFDeriv_comp_smul_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (c : E) {t : ℝ} (h0 : 0 < t) (k : ℕ)
    (x : E) : ‖iteratedFDeriv ℝ k (fun x => f (c + t • x)) x‖ ≤
      t ^ k * ‖iteratedFDeriv ℝ k f (c + t • x)‖ := by
  let g : E ≃L[ℝ] E := .smulLeft (Units.mk0 t h0.ne')
  have h2 := g.iteratedFDerivWithin_comp_right (fun x => f (c + x)) (x := x) uniqueDiffOn_univ
    (mem_univ _) k
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ,
    iteratedFDeriv_comp_add_left] at h2
  refine (congrArg norm h2).trans_le ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _
    _).trans ?_)
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h3 : ‖(g : E →L[ℝ] E)‖ ≤ t := ContinuousLinearMap.opNorm_le_bound _ h0.le fun y =>
    (norm_smul t y).trans_le (by rw [Real.norm_of_nonneg h0.le])
  simpa using pow_le_pow_left₀ (norm_nonneg _) h3 k

/-- The derivatives of a multiple of a function on a smaller scale. -/
theorem norm_iteratedFDeriv_smul_comp_smul_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {c : E} {t : ℝ} {x : E}
    (hf : ContDiffAt ℝ ∞ f (c + t • x)) (h0 : 0 < t) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun x => t • f (c + t • x)) x‖ ≤
      t ^ (k + 1) * ‖iteratedFDeriv ℝ k f (c + t • x)‖ := by
  have hk : (k : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have h1 : ContDiffAt ℝ k (fun x => f (c + t • x)) x :=
    (hf.of_le hk).comp x (contDiffAt_const.add (contDiffAt_id.const_smul t))
  rw [iteratedFDeriv_const_smul_apply' h1, norm_smul, Real.norm_of_nonneg h0.le, pow_succ',
    mul_assoc]
  gcongr
  exact norm_iteratedFDeriv_comp_smul_le f c h0 k x

namespace SeibergWitten.VortexPosition

variable {K t : ℝ} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {ζ : ℂ}

/-- The ball of radius two on a smaller scale near a point of `ℂ × {0}`. -/
theorem add_smul_mem_ball (h0 : 0 < t) (hζ : ‖ζ‖ + 2 * t ≤ 2) {p : ℂ × ℂ} (hp : p ∈ ball 0 2) :
    (ζ, 0) + t • p ∈ ball (0 : ℂ × ℂ) 2 := by
  rw [mem_ball_zero_iff] at hp ⊢
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, Real.norm_of_nonneg h0.le, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
  nlinarith

/-- The bound of the derivatives is not important. -/
theorem IsAlongAxis.mono (h : IsAlongAxis J K) {K' : ℝ} (hK : K ≤ K') : IsAlongAxis J K' where
  contDiffOn := h.contDiffOn
  isNearlyStandard := h.isNearlyStandard.of_le hK
  apply_eq := h.apply_eq
  norm_iteratedFDeriv_le p hp := (h.norm_iteratedFDeriv_le p hp).trans hK

/-- **Structures on smaller balls** near a point of `ℂ × {0}` are nearly constant. -/
theorem IsAlongAxis.comp_smul (h : IsAlongAxis J K) (h0 : 0 < t) (h1 : t ≤ 1)
    (hζ : ‖ζ‖ + 2 * t ≤ 2) : IsAlongAxis (fun p => J ((ζ, 0) + t • p)) (t * K) := by
  have hA {p : ℂ × ℂ} (hp : p ∈ ball 0 2) := add_smul_mem_ball h0 hζ hp
  refine ⟨h.contDiffOn.comp (contDiff_const.add (contDiff_id.const_smul t)).contDiffOn
    fun p hp => hA hp, ⟨fun p hp => h.isNearlyStandard.apply_apply _ (hA hp), fun p hp =>
      h.isNearlyStandard.norm_sub_smul_le _ (hA hp), fun p q hp hq => ?_⟩, fun ξ hξ x => ?_,
        fun p hp => (norm_iteratedFDeriv_comp_smul_le J _ h0 2 p).trans ?_⟩
  · refine (h.isNearlyStandard.norm_sub_le _ _ (hA hp) (hA hq)).trans_eq ?_
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg h0.le]
    ring
  · have h2 := hA (p := (ξ, 0)) (by simpa using hξ)
    rw [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero] at h2 ⊢
    exact h.apply_eq _ (by simpa using h2) x
  · have h2 := h.norm_iteratedFDeriv_le _ (hA hp)
    have h3 := (norm_nonneg _).trans h2
    calc _ ≤ t ^ 2 * K := by gcongr
      _ ≤ t * K := by
        rw [sq, mul_assoc]
        exact mul_le_of_le_one_left (by positivity) h1

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → Y → Fin 3 → ℝ}
  {Z : Set (ℝ × Y)} {Ψ : ℂ × ℂ → ℝ × Y}

section FieldChart

variable {U V : Set (ℂ × ℂ)} {c : ℂ × ℂ} (h : MovingPath.IsFieldChart he v K V Ψ J) (hV : IsOpen V)
include h hV

/-- The differential of coordinates on a smaller scale. -/
theorem _root_.SeibergWitten.MovingPath.IsFieldChart.boxQuaternion_comp_smul {p : ℂ × ℂ}
    (hp : c + t • p ∈ V) : boxQuaternion he (fun p => Ψ (c + t • p)) p =
      t • boxQuaternion he Ψ (c + t • p) := by
  have h1 : HasFDerivAt (fun p : ℂ × ℂ => c + t • p) (t • .id ℝ (ℂ × ℂ)) p :=
    ((hasFDerivAt_id p).const_smul t).const_add _
  have h2 := boxQuaternion_eq_comp (he := he) (Φ := fun p => Ψ (c + t • p)) (Φ' := Ψ)
    (Θ := fun p => c + t • p) .rfl (h.contMDiffOn.contMDiffAt (hV.mem_nhds hp)) h1.differentiableAt
  rw [h2, h1.fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]

/-- **Coordinates on a smaller scale** for a moving field. -/
theorem _root_.SeibergWitten.MovingPath.IsFieldChart.comp_smul (hU : IsOpen U) (h0 : 0 < t)
    (h1 : t ≤ 1) (hUV : MapsTo (fun p => c + t • p) U V) :
    MovingPath.IsFieldChart he v (K / t) U (fun p => Ψ (c + t • p)) fun p => J (c + t • p) := by
  have hb {p : ℂ × ℂ} (hp : p ∈ U) := h.boxQuaternion_comp_smul hV (hUV hp)
  have hK {p : ℂ × ℂ} (hp : p ∈ U) : 0 ≤ K :=
    (norm_nonneg _).trans (h.norm_iteratedFDeriv_le _ (hUV hp) 0 (by simp))
  have h2 : ContDiff ℝ ∞ fun p : ℂ × ℂ => c + t • p :=
    contDiff_const.add (contDiff_id.const_smul t)
  refine ⟨h.contMDiffOn.comp h2.contMDiff.contMDiffOn hUV,
    h.injOn.comp (fun p _ q _ hpq => smul_right_injective _ h0.ne' (add_left_cancel hpq)) hUV,
      h.contDiffOn.comp h2.contDiffOn hUV, ⟨fun p hp => h.isNearlyStandard.apply_apply _ (hUV hp),
        fun p hp => h.isNearlyStandard.norm_sub_smul_le _ (hUV hp), fun p q hp hq => ?_⟩,
          fun p hp x => ?_, fun p hp x => ?_, fun p hp k hk => ?_⟩
  · refine (h.isNearlyStandard.norm_sub_le _ _ (hUV hp) (hUV hq)).trans ?_
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg h0.le]
    refine mul_le_mul (le_div_self (hK hp) h0 h1) (mul_le_of_le_one_left (norm_nonneg _) h1)
      (by positivity) (div_nonneg (hK hp) h0.le)
  · simp only [hb hp, smul_apply, h.boxQuaternion_apply _ (hUV hp), mul_smul_comm]
  · refine (h.norm_le _ (hUV hp) x).trans_eq ?_
    rw [hb hp, smul_apply, norm_smul, Real.norm_of_nonneg h0.le]
    field_simp
  · have h5 : boxQuaternion he (fun p => Ψ (c + t • p)) =ᶠ[𝓝 p]
        fun p => t • boxQuaternion he Ψ (c + t • p) := by
      filter_upwards [hU.mem_nhds hp] with q hq using hb hq
    refine (congrArg norm (h5.iteratedFDeriv ℝ k).self_of_nhds).trans_le
      ((norm_iteratedFDeriv_smul_comp_smul_le ((h.contDiffOn_boxQuaternion hV).contDiffAt
        (hV.mem_nhds (hUV hp))) h0 k).trans ?_)
    have h6 := h.norm_iteratedFDeriv_le _ (hUV hp) k hk
    have h7 := hK hp
    refine le_trans ?_ (le_div_self h7 h0 h1)
    calc _ ≤ 1 * K := by gcongr; exact pow_le_one₀ h0.le h1
      _ = K := one_mul K

end FieldChart

/-- The differential of coordinates on a smaller ball. -/
theorem boxQuaternion_comp_smul (h : MovingPath.IsAxisChart he v K Z Ψ J) (h0 : 0 < t)
    (hζ : ‖ζ‖ + 2 * t ≤ 2) {p : ℂ × ℂ} (hp : p ∈ ball 0 2) :
    boxQuaternion he (fun p => Ψ ((ζ, 0) + t • p)) p =
      t • boxQuaternion he Ψ ((ζ, 0) + t • p) :=
  h.toIsFieldChart.boxQuaternion_comp_smul isOpen_ball (add_smul_mem_ball h0 hζ hp)

/-- **Coordinates on smaller balls** near a point of the curve. -/
theorem _root_.SeibergWitten.MovingPath.IsAxisChart.comp_smul
    (h : MovingPath.IsAxisChart he v K Z Ψ J) (h0 : 0 < t) (h1 : t ≤ 1) (hζ : ‖ζ‖ + 2 * t ≤ 2) :
    MovingPath.IsAxisChart he v (K / t) Z (fun p => Ψ ((ζ, 0) + t • p)) fun p =>
      J ((ζ, 0) + t • p) := by
  have hA {p : ℂ × ℂ} (hp : p ∈ ball 0 2) := add_smul_mem_ball h0 hζ hp
  have hK : 0 ≤ K := (norm_nonneg _).trans
    (h.isAlongAxis.norm_iteratedFDeriv_le 0 (mem_ball_self two_pos))
  have h2 := (h.isAlongAxis.comp_smul h0 h1 hζ).mono
    ((mul_le_of_le_one_left hK h1).trans (le_div_self hK h0 h1))
  refine ⟨h.toIsFieldChart.comp_smul isOpen_ball isOpen_ball h0 h1 fun p => hA, h2.apply_eq,
    h2.norm_iteratedFDeriv_le, fun p hp => ?_⟩
  rw [h.mem_iff _ (hA hp)]
  simp [h0.ne']

/-- Coordinates on a small ball about the centre. -/
theorem _root_.SeibergWitten.MovingPath.IsAxisChart.comp_smul_zero {s : ℝ}
    (h : MovingPath.IsAxisChart he v K Z Ψ J) (hs : 0 < s) (hs1 : s ≤ 1) :
    MovingPath.IsAxisChart he v (K / s) Z (fun p => Ψ (s • p)) (fun p => J (s • p)) ∧
      IsAlongAxis (fun p => J (s • p)) (s * K) ∧ ∀ p ∈ ball (0 : ℂ × ℂ) 2, ∀ x,
        ‖boxQuaternion he (fun p => Ψ (s • p)) p x‖ ≤ s * K * ‖x‖ := by
  have h1 : ‖(0 : ℂ)‖ + 2 * s ≤ 2 := by simpa using hs1
  have h2 := h.comp_smul hs hs1 h1
  have h3 := h.isAlongAxis.comp_smul hs hs1 h1
  have h4 {p : ℂ × ℂ} (hp : p ∈ ball 0 2) := boxQuaternion_comp_smul h hs h1 hp
  have h5 {p : ℂ × ℂ} (hp : p ∈ ball 0 2) :=
    h.norm_iteratedFDeriv_le _ (add_smul_mem_ball hs h1 hp) 0 (by simp)
  simp only [Prod.mk_zero_zero, zero_add, norm_iteratedFDeriv_zero] at h2 h3 h4 h5
  refine ⟨h2, h3, fun p hp x => ?_⟩
  rw [h4 hp, smul_apply, norm_smul, Real.norm_of_nonneg hs.le, mul_assoc]
  gcongr
  exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact h5 hp)

/-- The differential of translated coordinates. -/
theorem boxQuaternion_raise (a : ℝ) :
    boxQuaternion he (fun p => raise a (Ψ p)) = boxQuaternion he Ψ := by
  funext p
  have h (i : Option (Fin 3)) :
      boxComponent he (fun p => raise a (Ψ p)) p i = boxComponent he Ψ p i := by
    rcases i with _ | k
    · exact fderiv_add_const a
    · exact ContinuousLinearMap.ext fun x =>
        congrArg (fun w => (he.toBasisAt (mem_univ (Ψ p).2)).equivFun w.2 k)
          (DFunLike.congr_fun (LargeField.boxDeriv_raise Ψ a p) x)
  simp only [boxQuaternion, h]

/-- **Coordinates along translates.** -/
theorem _root_.SeibergWitten.MovingPath.IsAxisChart.raise (h : MovingPath.IsAxisChart he v K Z Ψ J)
    (a : ℝ) : MovingPath.IsAxisChart he (fun t => v (t - a)) K (raise a '' Z)
      (fun p => raise a (Ψ p)) J where
  contMDiffOn :=
    ((contDiff_id.add contDiff_const : ContDiff ℝ ∞ fun s : ℝ => s + a).contMDiff.comp_contMDiffOn
      (contMDiff_fst.comp_contMDiffOn h.contMDiffOn)).prodMk
        (contMDiff_snd.comp_contMDiffOn h.contMDiffOn)
  injOn p hp q hq hpq :=
    h.injOn hp hq (by simpa [EmbeddedContact.raise, Prod.ext_iff] using hpq)
  contDiffOn := h.contDiffOn
  isNearlyStandard := h.isNearlyStandard
  boxQuaternion_apply p hp x := by
    rw [boxQuaternion_raise, h.boxQuaternion_apply p hp]
    simp [EmbeddedContact.raise]
  norm_le := by
    rw [boxQuaternion_raise]
    exact h.norm_le
  norm_iteratedFDeriv_le := by
    rw [boxQuaternion_raise]
    exact h.norm_iteratedFDeriv_le
  apply_eq := h.apply_eq
  norm_iteratedFDeriv_structure_le := h.norm_iteratedFDeriv_structure_le
  mem_iff p hp := by
    rw [mem_image_raise_iff, ← h.mem_iff p hp]
    simp [EmbeddedContact.raise]

end SeibergWitten.VortexPosition
