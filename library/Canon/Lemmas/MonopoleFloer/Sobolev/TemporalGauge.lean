/-
Paths of Sobolev class are carried into temporal gauge.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TimePrimitive
import Canon.Lemmas.MonopoleFloer.Sobolev.CriticalPoints
import Canon.Lemmas.MonopoleFloer.Sobolev.GaugeBounds
import Canon.Lemmas.MonopoleFloer.Sobolev.LocalBounds

/-!
# Temporal gauge

A path of configurations of class `L²_k` whose gauge class moves against the gradient moves against
the gradient itself after gauge transformations of class `L²_{k+1}` which depend on the time.  The
one-form at the time zero can be made co-closed.

## Main results

* `MonopoleFloer.velocityDefect_gauge`: the velocity after the gauge transformations.
* `MonopoleFloer.exists_jetNorm_sub_le`: functions that move slowly in `L²_k`.
* `MonopoleFloer.IsSobolevTrajectory.exists_temporalGauge`: **temporal gauge**.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields contMDiff_slice continuous_jetNorm jetNorm
  jetNorm_add_le jetNorm_clm_le jetNorm_nonneg)
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]

section Velocity

variable {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {γ : ℝ → BlownUp Y} (hγ : IsSmoothTangentPath (coordinates γ)) {θ : ℝ → Y → ℝ}
  (hθ : FarTopology.InstantonClosed.IsSmoothFamily θ)
include hu hu0 hγ hθ

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] in
/-- Gauge transformations which depend on the time keep a path smooth. -/
theorem isSmoothTangentPath_gauge_exp : IsSmoothTangentPath (coordinates fun t =>
    (γ t).gauge he u fun y => Complex.exp (θ t y * Complex.I)) :=
  ⟨isSmoothFamily_gaugeField he hu hu0 hγ.1 (G := fun t y => Complex.exp (θ t y * Complex.I))
    ((show ContDiff ℝ ∞ fun t : ℝ => Complex.exp (t * Complex.I) from
      (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp).comp_contMDiff hθ)
    fun _ _ => Complex.norm_exp_ofReal_mul_I _, hγ.2⟩

/-- **The velocity in another gauge**: the gauge transformations `exp (i θ)` with `θ' = -ξ` take
away the gauge direction of `ξ`. -/
theorem velocityDefect_gauge {q : Field Y → Field Y} (hq : IsTame he u q)
    (hc : ∀ t, IsConfiguration e (γ t)) {ξ : ℝ → Y → ℝ} {t : ℝ}
    (hd : ∀ y, HasDerivAt (fun s => θ s y) (-ξ t y) t) :
    velocityDefect he u q (fun t => (γ t).gauge he u fun y => Complex.exp (θ t y * Complex.I))
      (fun _ => 0) t = turnTangent he u (fun y => Complex.exp (θ t y * Complex.I))
        (velocityDefect he u q γ ξ t) := by
  have hg : (fun y => Complex.exp (θ t y * Complex.I)) ∈ gaugeGroup Y := by
    simpa only [one_mul] using exp_mem_gaugeGroup (contMDiff_slice hθ t) 1
  have h1 {γ : ℝ → BlownUp Y} (hγ : IsSmoothTangentPath (coordinates γ)) :
      timeDeriv 1 (fun t => ((coordinates γ t).1, (coordinates γ t).2.2)) t =
        ((tangentTimeDeriv (coordinates γ) t).1, (tangentTimeDeriv (coordinates γ) t).2.2) := by
    have h := hasDerivAt_timeDeriv hγ.1 t
    exact Prod.ext (funext₂ fun y k => (hasDerivAt_pi.1 (h y).1 k).deriv.symm)
      (funext fun y => (h y).2.deriv.symm)
  have h2 := timeDeriv_gaugeField_exp he hu0 hθ hγ.1 t
  rw [h1 hγ, show (fun y => -deriv (fun s => θ s y) t) = ξ t from
    funext fun y => by rw [(hd y).deriv, neg_neg]] at h2
  have h3 := (h1 (isSmoothTangentPath_gauge_exp (he := he) hu hu0 hγ hθ)).symm.trans h2
  have h4 : tangentTimeDeriv (coordinates fun t => (γ t).gauge he u
      fun y => Complex.exp (θ t y * Complex.I)) t =
        turnTangent he u (fun y => Complex.exp (θ t y * Complex.I))
          (tangentTimeDeriv (coordinates γ) t) - gaugeDirection he u ((γ t).gauge he u
            fun y => Complex.exp (θ t y * Complex.I)) (ξ t) :=
    Prod.ext (congrArg Prod.fst h3 :) (Prod.ext (sub_zero _).symm (congrArg Prod.snd h3 :))
  have h6 := turnTangent_add (he := he) (u := u) (g := fun y => Complex.exp (θ t y * Complex.I))
    (velocityDefect he u q γ ξ t) (gaugeDirection he u (γ t) (ξ t))
  rw [turnTangent_gaugeDirection hu0, velocityDefect, sub_add_cancel, turnTangent_add,
    ← blownGradient_gauge hu hu0 hq hg (hc t).1] at h6
  rw [velocityDefect_zero, h4, sub_add_eq_add_sub, h6, add_sub_cancel_right]
  rfl

end Velocity

variable {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- **Functions that move slowly** in `L²_k`. -/
theorem exists_jetNorm_sub_le {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (θ ξ : ℝ → Y → ℝ) (K : Set ℝ) (B : ℝ),
      FarTopology.InstantonClosed.IsSmoothFamily θ →
      (∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (ξ t)) → (∀ t y, HasDerivAt (fun s => θ s y) (ξ t y) t) →
      Convex ℝ K → (∀ t ∈ K, jetNorm e.toFun k (ξ t) ≤ B) → ∀ s ∈ K, ∀ t ∈ K,
        jetNorm e.toFun k (θ t - θ s) ≤ C * B * |t - s| := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator (e := e) hu hu0 hn
  have hj := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨A, hA⟩ := hj.exists_norm_embed_le k
  obtain ⟨D, hD⟩ := hj.exists_jetNorm_le k
  obtain ⟨v, hv⟩ := exists_norm_eq SpinorPair zero_le_one
  set L : ℝ →L[ℝ] SpinorPair := .toSpanSingleton ℝ v
  have hL : ‖L‖ = 1 := by rw [ContinuousLinearMap.norm_toSpanSingleton, hv]
  have hLi (r : ℝ) : innerSL ℝ v (L r) = r := by
    simp [L, hv]
  refine ⟨|D| * |A|, by positivity, fun θ ξ K B hθ hξ hd hK hB s hs t ht => ?_⟩
  set p : ℝ → FrameFields e.isFrame SpinorPair := fun t =>
    .mk e.isFrame (fun y => L (θ t y)) (L.contMDiff.comp (contMDiff_slice hθ t))
  set w : ℝ → FrameFields e.isFrame SpinorPair := fun t =>
    .mk e.isFrame (fun y => L (ξ t y)) (L.contMDiff.comp (hξ t))
  have h1 (r : ℝ) (hr : r ∈ K) : ‖hT.embed k (w r)‖ ≤ |A| * B := by
    have h2 := jetNorm_clm_le e.isFrame L k (hξ r)
    rw [hL, one_mul] at h2
    exact (hA (w r)).trans (mul_le_mul (le_abs_self A) (h2.trans (hB r hr)) (jetNorm_nonneg _ _)
      (abs_nonneg A))
  have h2 := hK.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => hT.embed k (p t))
    (fun r _ => (hj.hasDerivAt_embed (L.contMDiff.comp hθ) (v := w r)
      (fun y => L.hasFDerivAt.comp_hasDerivAt r (hd r y)) k).hasDerivWithinAt) h1 hs ht
  rw [← map_sub, Real.norm_eq_abs] at h2
  have h3 := jetNorm_clm_le e.isFrame (innerSL ℝ v) k (p t - p s).contMDiff
  rw [innerSL_apply_norm, hv, one_mul] at h3
  have h4 : (fun y => innerSL ℝ v ((p t - p s) y)) = θ t - θ s := funext fun y => by
    rw [← hLi ((θ t - θ s) y), Pi.sub_apply, map_sub]
    rfl
  rw [h4] at h3
  refine h3.trans ((hD _).trans ((mul_le_mul (le_abs_self D) h2 (norm_nonneg _)
    (abs_nonneg D)).trans_eq (by ring)))

/-- The integrals over the time of functions that form Cauchy sequences form Cauchy sequences. -/
private theorem eventually_primitive_lt {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
    {k : ℕ} {θ ξ : ℕ → ℝ → Y → ℝ} (hθ : ∀ n, FarTopology.InstantonClosed.IsSmoothFamily (θ n))
    (hξ : ∀ n, FarTopology.InstantonClosed.IsSmoothFamily (ξ n))
    (hd : ∀ n t y, HasDerivAt (fun s => θ n s y) (-ξ n t y) t)
    (h : ∀ t r : ℝ, 0 < r → ∀ᶠ p : (ℕ × ℕ) × ℝ in atTop ×ˢ 𝓝 t,
      jetNorm e.toFun k (ξ p.1.2 p.2 - ξ p.1.1 p.2) < r)
    (h0 : ∀ r : ℝ, 0 < r → ∀ᶠ p : ℕ × ℕ in atTop, jetNorm e.toFun k (θ p.2 0 - θ p.1 0) < r)
    (t : ℝ) {r : ℝ} (hr : 0 < r) : ∀ᶠ p : (ℕ × ℕ) × ℝ in atTop ×ˢ 𝓝 t,
      jetNorm e.toFun k (θ p.1.2 p.2 - θ p.1.1 p.2) < r := by
  obtain ⟨C, hC, hC'⟩ := exists_jetNorm_sub_le (e := e) hu hu0 k
  have hT : 0 < |t| + 1 := by positivity
  have h3 := eventually_forall_mem_of_prod (isCompact_Icc (a := -(|t| + 1)) (b := |t| + 1))
    (P := fun (p : ℕ × ℕ) s => jetNorm e.toFun k (ξ p.2 s - ξ p.1 s) <
      r / (2 * (C + 1) * (|t| + 1))) fun s _ => h s _ (by positivity)
  filter_upwards [(h3.and (h0 (r / 2) (half_pos hr))).prod_mk (Icc_mem_nhds
    (show -(|t| + 1) < t by linarith [neg_abs_le t]) (show t < |t| + 1 by
      linarith [le_abs_self t]))] with p hp
  have h4 := hC' (fun t => θ p.1.1 t - θ p.1.2 t) (fun t => ξ p.1.2 t - ξ p.1.1 t) _ _
    ((hθ p.1.1).sub (hθ p.1.2))
    (fun t => (contMDiff_slice (hξ p.1.2) t).sub (contMDiff_slice (hξ p.1.1) t))
    (fun t y => ((hd p.1.1 t y).sub (hd p.1.2 t y)).congr_deriv (by simp [neg_add_eq_sub]))
    (convex_Icc _ _) (fun s hs => (hp.1.1 s hs).le) p.2 hp.2 0 ⟨by linarith, hT.le⟩
  have h5 : |0 - p.2| ≤ |t| + 1 := by
    rw [zero_sub, abs_neg]
    exact abs_le.2 hp.2
  have h6 : jetNorm e.toFun k (θ p.1.2 p.2 - θ p.1.1 p.2) ≤ jetNorm e.toFun k
      (θ p.1.2 0 - θ p.1.1 0) + jetNorm e.toFun k
        (θ p.1.1 0 - θ p.1.2 0 - (θ p.1.1 p.2 - θ p.1.2 p.2)) := by
    refine (congrArg (jetNorm e.toFun k) ?_).trans_le (jetNorm_add_le e.isFrame k
      ((contMDiff_slice (hθ p.1.2) 0).sub (contMDiff_slice (hθ p.1.1) 0))
      (((contMDiff_slice (hθ p.1.1) 0).sub (contMDiff_slice (hθ p.1.2) 0)).sub
        ((contMDiff_slice (hθ p.1.1) p.2).sub (contMDiff_slice (hθ p.1.2) p.2))))
    funext y
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  have h8 : C * (r / (2 * (C + 1) * (|t| + 1))) * |0 - p.2| ≤ r / 2 := by
    refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans ?_
    have h9 : C * (r / (2 * (C + 1) * (|t| + 1))) * (|t| + 1) = C / (C + 1) * (r / 2) := by
      field_simp
    rw [h9]
    exact mul_le_of_le_one_left (half_pos hr).le ((div_le_one (by linarith)).2 (by linarith))
  exact h6.trans_lt (by linarith [hp.1.2, h4.trans h8])

variable [ConnectedSpace Y]

/-- **Paths of Sobolev class in temporal gauge**, with a co-closed one-form at the time zero. -/
theorem IsSobolevTrajectory.exists_temporalGauge {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {q : Field Y → Field Y}
    (hq : IsTame he u q) {k : ℕ} (hk : 2 ≤ k) {c : ℕ → ℝ → BlownUp Y} {ξ : ℕ → ℝ → Y → ℝ}
    (h : IsSobolevTrajectory he u q k c ξ) :
    ∃ θ : ℕ → ℝ → Y → ℝ,
      (∀ n, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ n p.1 p.2) ∧
      (∀ t r : ℝ, 0 < r → ∀ᶠ p : (ℕ × ℕ) × ℝ in atTop ×ˢ 𝓝 t,
        jetNorm e (k + 1) (θ p.1.2 p.2 - θ p.1.1 p.2) < r) ∧
      IsSobolevTrajectory he u q k
        (fun n t => (c n t).gauge he u fun y => Complex.exp (θ n t y * Complex.I)) (fun _ _ => 0) ∧
      ∀ n, orbitAdjoint he u 0 (((c n 0).gauge he u fun y =>
        Complex.exp (θ n 0 y * Complex.I)).form, 0) = 0 := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨f, hf, hfc, hf0, -⟩ := exists_coclosed_cauchy (e := e) hu hu0 hk
    (fun n => h.isConfiguration n 0) fun r hr =>
      (h.isNear 0 r hr).curry.mono fun p hp => hp.self_of_nhds
  choose θ hθ hθ0 hθd using fun n => FarTopology.InstantonClosed.exists_timePrimitive
    (f := fun t y => -ξ n t y) (h.contMDiff n).neg (hf n)
  obtain rfl : (fun n => θ n 0) = f := funext₂ fun n y => hθ0 n y
  have hg (n : ℕ) (t : ℝ) : (fun y => Complex.exp (θ n t y * Complex.I)) ∈ gaugeGroup Y := by
    simpa only [one_mul] using exp_mem_gaugeGroup (contMDiff_slice (hθ n) t) 1
  have hγ (n : ℕ) :=
    isSmoothTangentPath_gauge_exp (he := he) hu hu0 (h.isSmoothTangentPath n) (hθ n)
  have hγ' (n : ℕ) (t : ℝ) := (h.isConfiguration n t).gauge hn (hg n t) hu0
  have h1 (t r : ℝ) (hr : 0 < r) := eventually_primitive_lt hu hu0 hθ h.contMDiff hθd h.jetNorm_lt
    hfc t hr
  refine ⟨θ, hθ, h1, ⟨hγ, hγ', fun _ => contMDiff_const, fun t r hr => ?_,
    fun t r hr => .of_forall fun p => ?_, fun t r hr => (h.velocity_lt t r hr).mono fun p hp => ?_⟩,
    hf0⟩
  · obtain ⟨R, hR⟩ := h.exists_fieldNorm_le t
    obtain ⟨R', hR'⟩ := exists_jetNorm_le_of_prod hθ (h1 t 1 one_pos)
    exact eventually_isNear_gauge hu hu0 hk (R := max R R')
      (c := fun p : (ℕ × ℕ) × ℝ => c p.1.1 p.2) (c' := fun p => c p.1.2 p.2)
      (f := fun p => θ p.1.1 p.2) (f' := fun p => θ p.1.2 p.2) (fun _ => h.isConfiguration _ _)
      (fun _ => h.isConfiguration _ _) (fun p => contMDiff_slice (hθ p.1.1) p.2)
      (fun p => contMDiff_slice (hθ p.1.2) p.2) ((tendsto_fst_prod.eventually (hR.and hR')).mono
        fun p hp => ⟨hp.1.trans (le_max_left _ _), hp.2.trans (le_max_right _ _)⟩)
      (fun r hr => (h.isNear t r hr).and (h1 t r hr)) hr
  · rw [sub_zero]
    exact (jetNorm_zero he (k + 1)).trans_lt hr
  · rw [velocityDefect_gauge hu hu0 (h.isSmoothTangentPath p.1) (hθ p.1) hq (h.isConfiguration p.1)
      (hθd p.1 p.2)]
    generalize velocityDefect he u q (c p.1) (ξ p.1) p.2 = v at hp ⊢
    exact ⟨(fieldNorm_zero_turnField (he := he) hu0 (hg p.1 p.2) (v.1, v.2.2)).trans_lt hp.1, hp.2⟩

end MonopoleFloer
