/-
Regular trajectories on the blow-up have no obstructions.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Gauge
import Canon.Lemmas.MonopoleFloer.BlownUp.TestPaths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.LinearFlow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Unobstructed

/-!
# Regular trajectories have no obstructions

Let the linearised equation along a trajectory have a solution for the product of an obstruction
with a bump function.  The scalar product of the two grows in time and tends to zero at both ends.
So the obstruction vanishes.

## Main result

* `MonopoleFloer.IsObstructionWithin.eq_zero_of_isRegularWithin`
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter
open SeibergWitten (contMDiff_direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {T : Set (ℝ → Tangent Y)}
  {γ : ℝ → BlownUp Y} {κ : ℝ → Tangent Y}

/-- The scalar product of an obstruction with a path of variations that converges tends to zero. -/
theorem IsObstructionWithin.tendsto_tangentInner (hκ : IsObstructionWithin he u q T γ κ)
    {l : Filter ℝ} (hl : l ≤ cocompact ℝ) {v : ℝ → Tangent Y}
    (hv : ∀ t, IsSmoothField ((v t).1, (v t).2.2)) {w : Tangent Y}
    (hw : IsSmoothField (w.1, w.2.2)) (h : TendsToTangent e l v w) :
    Tendsto (fun t => tangentInner e (κ t) (v t)) l (𝓝 0) := by
  obtain ⟨C, δ, hδ, hC⟩ := hκ.exists_tangentInner_le
  have hκs (t : ℝ) := (hκ.isTangentAlong.2 t).1
  have h0 (t : ℝ) : 0 ≤ tangentInner e (κ t) (κ t) :=
    add_nonneg (fieldInner_self_nonneg _ _) (mul_self_nonneg _)
  have h1 : Tendsto (fun t => √(4 * tangentInner e (κ t) (κ t))) l (𝓝 0) := by
    have h2 : Tendsto (fun t : ℝ => -δ * |t|) l atBot :=
      ((tendsto_norm_cocompact_atTop (E := ℝ)).const_mul_atTop_of_neg
        (neg_lt_zero.2 hδ)).mono_left hl
    simpa using ((squeeze_zero h0 hC (by simpa using
      (Real.tendsto_exp_atBot.comp h2).const_mul C)).const_mul 4).sqrt
  have h2 := h1.mul ((((tendsToField_iff he hv hw).1 ⟨h.1, h.2.2⟩ 0).add_const
    (fieldNorm e 0 (w.1, w.2.2))).add h.2.1.abs)
  rw [zero_mul] at h2
  refine squeeze_zero_norm (fun t => ?_) h2
  rw [mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_fieldInner_le he (hκs t) (hv t)).trans (mul_le_mul (Real.le_sqrt_of_sq_le
      ((fieldNorm_zero_sq_le_fieldInner he (hκs t)).trans ?_)) ?_ (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _))
    · rw [tangentInner]
      linarith [mul_self_nonneg (κ t).2.1]
    · simpa only [sub_add_cancel] using fieldNorm_add_le he 0
        (x := ((v t).1, (v t).2.2) - (w.1, w.2.2)) ⟨(hv t).1.sub hw.1, (hv t).2.sub hw.2⟩ hw
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right (Real.abs_le_sqrt ?_) (abs_nonneg _)
    rw [tangentInner]
    linarith [fieldInner_self_nonneg ((κ t).1, (κ t).2.2) e, h0 t, mul_self_nonneg (κ t).2.1]

/-- **Regular trajectories have no obstructions.** -/
theorem IsObstructionWithin.eq_zero_of_isRegularWithin
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {a a' : CriticalClass he u q} (hγ : IsTrajectory he u q a a' γ)
    (hT : T = univ ∨ T = boundaryVariations) (hr : IsRegularWithin he u q T γ)
    (hκ : IsObstructionWithin he u q T γ κ) : κ = 0 := by
  funext t₀
  have hn := contMDiff_direction he u hu hu0
  let χ : ContDiffBump t₀ := ⟨1, 2, one_pos, one_lt_two⟩
  have hTs {v : ℝ → Tangent Y} (hv : v ∈ T) (χ : ℝ → ℝ) : (fun t => χ t • v t) ∈ T := by
    obtain rfl | rfl := hT
    · trivial
    · intro t
      simp [hv t]
  have hκs (t : ℝ) := (hκ.isTangentAlong.2 t).1
  have hχκ := hκ.isTangentAlong.smul χ.contDiff
  obtain ⟨v, hvT, hv, hvL⟩ := hr (fun t => χ t • κ t) (hTs hκ.mem χ) hχκ ⟨|t₀| + 2, fun t ht => by
    rw [χ.zero_of_le_dist (show (2 : ℝ) ≤ dist t t₀ by
      rw [Real.dist_eq]
      linarith [abs_sub_abs_le_abs_sub t t₀]), zero_smul]⟩
  have h1 (t : ℝ) : HasDerivAt (fun t => tangentInner e (κ t) (v t))
      (χ t * tangentInner e (κ t) (κ t)) t := by
    refine (hκ.hasDerivAt_tangentInner hv.1 (fun χ _ => hTs hvT χ) (hvL ▸ hχκ.1) t).congr_deriv ?_
    rw [hvL]
    simpa using tangentInner_smul_add_smul he (hκs t) (hκs t) (hκs t) (χ t) 0
  have h2 : Monotone fun t => tangentInner e (κ t) (v t) :=
    monotone_of_hasDerivAt_nonneg h1 fun t => mul_nonneg χ.nonneg
      (add_nonneg (fieldInner_self_nonneg _ _) (mul_self_nonneg _))
  obtain ⟨-, hγc, -, ⟨c, ⟨hc, -⟩, hγ₁⟩, c', ⟨hc', -⟩, hγ₂⟩ := hγ
  obtain ⟨hv, ⟨d, w, hd, ⟨f, hf, rfl⟩, h3⟩, d', w', hd', ⟨f', hf', rfl⟩, h4⟩ := hv
  obtain rfl := hd.unique hγ₁
  obtain rfl := hd'.unique hγ₂
  have h5 := hκ.tendsto_tangentInner atBot_le_cocompact (fun t => (hv.2 t).1)
    (isSmoothField_gaugeDirection he hn hc.1.1 hf) h3
  have h6 := hκ.tendsto_tangentInner atTop_le_cocompact (fun t => (hv.2 t).1)
    (isSmoothField_gaugeDirection he hn hc'.1.1 hf') h4
  have h7 : (fun t => tangentInner e (κ t) (v t)) = fun _ => 0 := funext fun t =>
    le_antisymm (h2.ge_of_tendsto h6 t) (h2.le_of_tendsto h5 t)
  have h8 := h1 t₀
  rw [h7, χ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one), one_mul] at h8
  have h9 := h8.unique (hasDerivAt_const t₀ (0 : ℝ))
  rw [tangentInner, add_eq_zero_iff_of_nonneg (fieldInner_self_nonneg _ _) (mul_self_nonneg _),
    mul_self_eq_zero] at h9
  have h10 := Prod.ext_iff.1 (eq_zero_of_fieldInner_self he (hκs t₀) h9.1)
  exact Prod.ext h10.1 (Prod.ext h9.2 h10.2)

end MonopoleFloer
