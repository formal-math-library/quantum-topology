/-
The number `Λ` and the linearised flow equation along smooth paths on the blow-up.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.LinearisedFlow

/-!
# The rate along paths on the blow-up

The distance from the boundary changes along the flow at the rate `Λ`.  This number is smooth along
smooth paths, and the linearised equation takes smooth paths of variations to smooth ones.  The rate
converges along paths that converge to a point of the boundary.

## Main results

* `MonopoleFloer.isSmoothTangentPath_linearisedFlow`: the linearised equation.
* `MonopoleFloer.contDiff_rate`: the rate along smooth paths.
* `MonopoleFloer.IsTame.tendsto_fieldNorm_fieldDerivative`: the derivatives of tame perturbations.
* `MonopoleFloer.tendsto_rate`: the rate at limits in the boundary.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot
open EllipticFredholm (toCompletion norm_toCompletion denseRange_toCompletion)
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

/-- **The derivatives of tame perturbations are continuous** in all orders from the second on. -/
theorem IsTame.tendsto_fieldNorm_fieldDerivative (hq : IsTame he u q) {ι : Type*} {l : Filter ι}
    {k m : ℕ} (hk : 2 ≤ k) {x : ι → Field Y} {x₀ : Field Y} {h : Fin m → ι → Field Y}
    {h₀ : Fin m → Field Y} (hx : ∀ i, IsSmoothField (x i)) (hx₀ : IsSmoothField x₀)
    (hh : ∀ j i, IsSmoothField (h j i)) (hh₀ : ∀ j, IsSmoothField (h₀ j))
    (h1 : Tendsto (fun i => fieldNorm e k (x i - x₀)) l (𝓝 0))
    (h2 : ∀ j, Tendsto (fun i => fieldNorm e k (h j i - h₀ j)) l (𝓝 0)) :
    Tendsto (fun i => fieldNorm e k (fieldDerivative q (fun j => h j i) (x i) -
      fieldDerivative q h₀ x₀)) l (𝓝 0) := by
  set κ := toCompletion (pathSeminorm he k)
  have hn : ∀ z, ‖κ z‖ = pathNormNat e k z.1 := norm_toCompletion (pathSeminorm he k)
  obtain ⟨G, hG, hd⟩ := exists_contDiff_slicewise hq hk (denseRange_toCompletion _) hn
    (κ := κ) (C := 1) fun z => (hn z).trans_le (one_mul _).ge
  let c {h : Field Y} (hh : IsSmoothField h) : smoothPaths Y :=
    ⟨fun _ => h, isSmoothFamily_const hh⟩
  have hc {y : ι → Field Y} {y₀ : Field Y} (hy : ∀ i, IsSmoothField (y i)) (hy₀ : IsSmoothField y₀)
      (h : Tendsto (fun i => fieldNorm e k (y i - y₀)) l (𝓝 0)) :
      Tendsto (fun i => κ (c (hy i))) l (𝓝 (κ (c hy₀))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine h.congr fun i => ?_
    rw [← map_sub, hn]
    exact (pathNormNat_const k _).symm
  have h3 := (((hG.continuous_iteratedFDeriv (m := m) (by exact_mod_cast le_top)).tendsto _).comp
    (hc hx hx₀ h1)).eval (tendsto_pi_nhds.2 fun j => hc (hh j) (hh₀ j) (h2 j))
  refine (tendsto_iff_norm_sub_tendsto_zero.1 h3).congr fun i => ?_
  have h4 (z : smoothPaths Y) (h : Fin m → smoothPaths Y) :
      iteratedFDeriv ℝ m G (κ z) (fun i => κ (h i)) = κ (hq.isSmoothMap.onPaths h z) := hd m z h
  rw [Function.comp_apply, h4, h4, ← map_sub, hn, ← pathNormNat_const]
  rfl

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {γ : ℝ → BlownUp Y}

include hu hu0 hq

/-- **The linearised equation** takes smooth paths of variations to smooth paths. -/
theorem isSmoothTangentPath_linearisedFlow (hγ : IsSmoothTangentPath (coordinates γ))
    {v : ℝ → Tangent Y} (hv : IsSmoothTangentPath v) :
    IsSmoothTangentPath (linearisedFlow he u q γ v) := by
  have hf : ContDiff ℝ ∞ (Prod.fst : ℝ × ℝ → ℝ) := contDiff_fst
  have h0 : ContDiff ℝ ∞ fun t : ℝ => (t, (0 : ℝ)) := contDiff_id.prodMk contDiff_const
  obtain ⟨h1, h2⟩ := isSmoothFamily_blownGradient hu hu0 hq
    (isSmoothFamily_add (isSmoothFamily_comp hγ.1 hf)
      (isSmoothFamily_smul (isSmoothFamily_comp hv.1 hf) contDiff_snd))
    (r := fun p : ℝ × ℝ => (γ p.1).radius + p.2 * (v p.1).2.1)
    ((hγ.2.comp hf).add (contDiff_snd.mul (hv.2.comp hf)))
  have h3 := isSmoothFamily_add (isSmoothFamily_timeDeriv hv.1 1)
    (isSmoothFamily_comp (isSmoothFamily_deriv (z := fun t s => ((blownGradient he u q
      ((γ t).move s (v t))).1, (blownGradient he u q ((γ t).move s (v t))).2.2)) h1) h0)
  have h4 (t : ℝ) (y : Y) := contDiff_of_isSmoothFamily (isSmoothFamily_comp h1
    ((contDiff_const (c := t)).prodMk contDiff_id)) y
  refine ⟨?_, ?_⟩
  · refine Eq.mp (congrArg IsSmoothFamily (funext fun t => ?_)) h3
    rw [timeDeriv_one]
    refine Prod.ext (funext fun y => ?_) rfl
    have h5 := (contDiff_of_isSmoothFamily hv.1 y).1
    refine congrArg₂ (· + ·) (deriv_pi fun k => (contDiff_pi.1 h5 k).differentiable (by simp) t)
      (deriv_pi fun k => (contDiff_pi.1 (h4 t y).1 k).differentiable (by simp) 0)
  · have h5 : ContDiff ℝ ∞ fun t => fderiv ℝ (fun s => (blownGradient he u q
        ((γ t).move s (v t))).2.1) 0 1 :=
      ContDiff.fderiv_apply (f := fun t s => (blownGradient he u q ((γ t).move s (v t))).2.1) h2
        contDiff_const contDiff_const (by simp)
    exact (contDiff_infty_iff_deriv.1 hv.2).2.add h5

/-- **The rate is smooth** along smooth paths. -/
theorem contDiff_rate (hγ : IsSmoothTangentPath (coordinates γ)) :
    ContDiff ℝ ∞ fun t => rate he u q (γ t) := by
  have h := contDiff_fieldInner he (z := fun t => ((0, (γ t).spinor) : Field Y))
    (w := fun t => (0, spinorGradient he u q (γ t))) ⟨contMDiff_const, hγ.1.2⟩
    ⟨contMDiff_const, contMDiff_spinorGradient_family hu hu0 hq hγ.1 hγ.2⟩
  simpa [fieldInner, rate] using h

/-- The mean value theorem for the rate. -/
private theorem exists_rate_eq {c : BlownUp Y} (hc : IsSmoothField (c.form, c.spinor))
    (hr : 0 ≤ c.radius) : ∃ s ∈ Icc 0 c.radius, rate he u q c = ∫ y, ⟪c.spinor y,
      ((gradient he u q (c.form, c.spinor)).2 + (fieldDerivative q ![((0, c.spinor) : Field Y)]
        (c.form, s • c.spinor)).2 + (-1 : ℝ) • (q (c.form, c.spinor)).2) y⟫ ∂frameVolume e := by
  have hφ : IsSmoothField ((0, c.spinor) : Field Y) := ⟨contMDiff_const, hc.2⟩
  have ha : IsSmoothField ((c.form, 0) : Field Y) := ⟨hc.1, contMDiff_const⟩
  have hz (s : ℝ) : IsSmoothField ((c.form, s • c.spinor) : Field Y) := by
    simpa using isSmoothField_add_smul ha hφ s
  have hD (s : ℝ) := isSmoothField_fieldDerivative hq.smooth (hz s) hφ
  have hv (w : Y → ℍ[ℝ]) : (gradient he u q (c.form, c.spinor)).2 + w +
      (-1 : ℝ) • (q (c.form, c.spinor)).2 = diracOperator he u c.form c.spinor + w :=
    funext fun y => by
      simp [gradient]
      abel
  simp only [hv]
  rcases hr.eq_or_lt with h0 | h0
  · have h1 : blownPerturbation q c =
        (fieldDerivative q ![((0, c.spinor) : Field Y)] (c.form, (0 : ℝ) • c.spinor)).2 :=
      funext fun y => by
        rw [blownPerturbation, if_neg (not_not.2 h0.symm)]
        simp [fieldDerivative]
    exact ⟨0, ⟨le_rfl, hr⟩, h1 ▸ rfl⟩
  · have h1 (s : ℝ) : HasDerivAt
        (fun s : ℝ => fieldInner e (q (c.form, s • c.spinor)) (0, c.spinor))
        (fieldInner e (fieldDerivative q ![(0, c.spinor)] (c.form, s • c.spinor)) (0, c.spinor))
          s := by
      have h2 := hasDerivAt_fieldInner he hq.smooth (hz s) hφ hφ
      rw [← sub_self s] at h2
      refine (h2.comp_sub_const s s).congr_of_eventuallyEq (.of_forall fun t => ?_)
      simp [← add_smul]
    obtain ⟨s, hs, h2⟩ := exists_hasDerivAt_eq_slope _ _ h0
      (fun s _ => (h1 s).continuousAt.continuousWithinAt) fun s _ => h1 s
    refine ⟨s, Ioo_subset_Icc_self hs, ?_⟩
    have := isLocallyFiniteMeasure_frameVolume he
    have hi {w : Y → ℍ[ℝ]} (hw : Continuous w) :
        Integrable (fun y => ⟪c.spinor y, w y⟫) (frameVolume e) :=
      (hc.2.continuous.inner hw).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hG := isSmoothMap_gradient (he := he) (contMDiff_direction he u hu hu0) hq.smooth
    have hP : Continuous (diracOperator he u c.form c.spinor) := by
      have h3 := hv 0
      rw [add_zero, add_zero] at h3
      exact h3 ▸ (isSmoothField_apply hG hc).2.continuous.add
        ((isSmoothField_apply hq.smooth hc).2.continuous.const_smul (-1 : ℝ))
    have hI {w : Y → ℍ[ℝ]} (hw : Continuous w) :
        ∫ y, ⟪c.spinor y, (diracOperator he u c.form c.spinor + w) y⟫ ∂frameVolume e =
          ∫ y, ⟪c.spinor y, diracOperator he u c.form c.spinor y⟫ ∂frameVolume e +
            ∫ y, ⟪c.spinor y, w y⟫ ∂frameVolume e := by
      rw [← integral_add (hi hP) (hi hw)]
      simp only [Pi.add_apply, inner_add_right]
    have h3 : spinorGradient he u q c = diracOperator he u c.form c.spinor +
        c.radius⁻¹ • (q c.blowDown).2 := funext fun y => congrArg (_ + ·) (if_pos h0.ne')
    have h4 (x : Field Y) : fieldInner e x (0, c.spinor) =
        ∫ y, ⟪c.spinor y, x.2 y⟫ ∂frameVolume e := by
      simp [fieldInner, real_inner_comm]
    have h5 := apply_snd_eq_zero hq hu0 (contMDiff_direction he u hu hu0) hc.1
    have h6 : Continuous (c.radius⁻¹ • (q c.blowDown).2) :=
      (isSmoothField_apply hq.smooth (hz c.radius)).2.continuous.const_smul _
    rw [rate, h3, hI h6, hI (hD s).2.continuous, ← h4 (fieldDerivative q _ _), h2, h4, h4]
    simp [h5, real_inner_smul_right, integral_const_mul, div_eq_inv_mul, BlownUp.blowDown]

/-- **The rate is continuous** at the boundary of the blow-up. -/
theorem tendsto_rate [ConnectedSpace Y] {l : Filter ℝ} [l.IsCountablyGenerated] {c : BlownUp Y}
    (hγ : ∀ t, IsSmoothField ((γ t).form, (γ t).spinor))
    (hr : ∀ t, 0 ≤ (γ t).radius) (hc : IsSmoothField (c.form, c.spinor)) (hr' : c.radius = 0)
    (h : TendsToPoint e l γ c) :
    Tendsto (fun t => rate he u q (γ t)) l (𝓝 (rate he u q c)) := by
  choose s hs hsr using fun t => exists_rate_eq hu hu0 hq (hγ t) (hr t)
  obtain ⟨s₀, hs₀, hsr₀⟩ := exists_rate_eq hu hu0 hq hc hr'.ge
  obtain rfl : s₀ = 0 := le_antisymm (hs₀.2.trans_eq hr') hs₀.1
  have hs' : Tendsto s l (𝓝 0) := squeeze_zero (fun t => (hs t).1) (fun t => (hs t).2) (hr' ▸ h.2.1)
  have hG := isSmoothMap_gradient (he := he) (contMDiff_direction he u hu hu0) hq.smooth
  have hφ {c : BlownUp Y} (hc : IsSmoothField (c.form, c.spinor)) :
      IsSmoothField ((0, c.spinor) : Field Y) := ⟨contMDiff_const, hc.2⟩
  have hm {f : Y → ℍ[ℝ]} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) (s : ℝ) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (s • f) :=
    ((s • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff (n := ∞)).comp hf
  have ha {c : BlownUp Y} (hc : IsSmoothField (c.form, c.spinor)) (s : ℝ) :
      IsSmoothField ((c.form, s • c.spinor) : Field Y) := ⟨hc.1, hm hc.2 s⟩
  have hD {c : BlownUp Y} (hc : IsSmoothField (c.form, c.spinor)) (s : ℝ) :=
    isSmoothField_fieldDerivative hq.smooth (ha hc s) (hφ hc)
  -- limits in all orders from the second on suffice
  have key {z : ℝ → Field Y} {x : Field Y} (hz : ∀ t, IsSmoothField (z t)) (hx : IsSmoothField x)
      (h : ∀ k, 2 ≤ k → Tendsto (fun t => fieldNorm e k (z t - x)) l (𝓝 0)) :
      TendsToField e l z x :=
    (tendsToField_iff he hz hx).2 fun k => squeeze_zero (fun _ => Real.sqrt_nonneg _)
      (fun _ => fieldNorm_mono (k.le_add_right 2) _) (h _ (by omega))
  have h1 := (tendsToField_iff he hγ hc).1 ⟨h.1, h.2.2⟩
  have h2 := (tendsToField_iff he (fun t => ha (hγ t) (s t)) (ha hc 0)).1
    ⟨h.1, tendsSmoothly_smul he (fun t => (hγ t).2) hc.2 hs' h.2.2⟩
  have h3 := (tendsToField_iff he (fun t => hφ (hγ t)) (hφ hc)).1
    ⟨fun w ε hε => .of_forall fun t x => by simpa using hε, h.2.2⟩
  have h4 := key (fun t => isSmoothField_apply hG (hγ t)) (isSmoothField_apply hG hc)
    fun k hk => by
      obtain ⟨ε, hε, C, -, hC⟩ := exists_fieldNorm_gradient_near hu hu0 hq hk hc
      refine squeeze_zero' (.of_forall fun t => Real.sqrt_nonneg _) ?_
        (by simpa using (h1 (k + 1)).const_mul C)
      filter_upwards [(h1 k).eventually_le_const hε] with t ht using hC _ (hγ t) ht
  have h5 := key (fun t => isSmoothField_apply hq.smooth (hγ t)) (isSmoothField_apply hq.smooth hc)
    fun k hk => hq.tendsto_fieldNorm_fieldDerivative (m := 0) (h := Fin.elim0) (h₀ := Fin.elim0) hk
      hγ hc (fun j => j.elim0) (fun j => j.elim0) (h1 k) fun j => j.elim0
  have h6 := key (fun t => hD (hγ t) (s t)) (hD hc 0) fun k hk =>
    hq.tendsto_fieldNorm_fieldDerivative (m := 1) (h := fun _ t => (0, (γ t).spinor))
      (h₀ := fun _ => (0, c.spinor)) hk (fun t => ha (hγ t) (s t)) (ha hc 0)
        (fun _ t => hφ (hγ t)) (fun _ => hφ hc) (h2 k) fun _ => h3 k
  have hq' {c : BlownUp Y} (hc : IsSmoothField (c.form, c.spinor)) :=
    (isSmoothField_apply hq.smooth hc).2
  have hGD {c : BlownUp Y} (hc : IsSmoothField (c.form, c.spinor)) (s : ℝ) :=
    (isSmoothField_apply hG hc).2.add (hD hc s).2
  have h7 := tendsSmoothly_add he (fun t => hGD (hγ t) (s t)) (fun t => hm (hq' (hγ t)) (-1))
    (hGD hc 0) (hm (hq' hc) (-1)) (tendsSmoothly_add he (fun t => (isSmoothField_apply hG (hγ t)).2)
      (fun t => (hD (hγ t) (s t)).2) (isSmoothField_apply hG hc).2 (hD hc 0).2 h4.2 h6.2)
        (tendsSmoothly_smul he (fun t => hq' (hγ t)) (hq' hc) tendsto_const_nhds h5.2)
  simp only [hsr₀, hsr]
  exact tendsto_integral_inner he (fun t => (hγ t).2.continuous)
    (fun t => ((hGD (hγ t) (s t)).add (hm (hq' (hγ t)) (-1))).continuous) hc.2.continuous
      ((hGD hc 0).add (hm (hq' hc) (-1))).continuous h.2.2 h7

end MonopoleFloer
