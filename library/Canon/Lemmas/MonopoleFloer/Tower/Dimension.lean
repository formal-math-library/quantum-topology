/-
The dimensions of the moduli spaces over a reducible zero of monopole Floer theory.
-/
import Canon.Lemmas.MonopoleFloer.DimensionUnique
import Canon.Lemmas.MonopoleFloer.Tower.CurlFlow
import Canon.Lemmas.MonopoleFloer.Tower.Solutions
import Canon.Lemmas.MonopoleFloer.Tower.Variation

/-!
# The dimension at trajectories over a flat connection

The solutions of the linearised equation along a trajectory over a flat connection that decay modulo
gauge are tangent to the boundary of the blow-up, and they come from the sums of the eigenvectors
between the ends of the trajectory.  So the moduli spaces have even dimensions.

## Main results

* `MonopoleFloer.HasOneZero.exists_variation`: the solutions.
* `MonopoleFloer.HasOneZero.hasDimensionWithin_path_iff`: the dimension.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ}

variable (h : HasOneZero he u q a) (F : DiracBasis he u q a) {z : ℤ →₀ ℂ}
  (hz : z.support.Nonempty)

/-- The variation of a path over a flat connection by a second solution solves the linearised
equation. -/
private theorem linearisedFlow_variation (hz : z ≠ 0) (x : ℤ →₀ ℂ) :
    linearisedFlow he u q (F.path z) (fun t => (0, 0, F.variation h z t x)) = 0 := by
  funext t
  have hφ : IsSmoothFunctionFamily fun t => (F.path z t).spinor :=
    (F.isSmoothTangentPath_path h hz).1.2
  have h1 := h.hessian_eq (hφ.contMDiff t) (v := (0, 0, F.variation h z t x))
    ⟨contMDiff_const, (F.isSmoothFunctionFamily_variation h hz x).contMDiff t⟩
  have h2 : diracVariation he u q a 0 (F.path z t).spinor = 0 :=
    funext fun y => by simp [diracVariation]
  refine (congrArg (tangentTimeDeriv _ t + ·) h1).trans (Prod.ext (funext fun y =>
    funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_)))
  · have h3 := SeibergWitten.Cylinder.frameCurl_zero_form (he := he) k y
    simpa [tangentTimeDeriv] using h3
  · simp [tangentTimeDeriv]
  · have h3 := (F.hasDerivAt_variation h hz x t y).deriv
    simp only [tangentTimeDeriv, Prod.snd_add, Pi.add_apply, h2, h3, Pi.zero_apply,
      inner_zero_right, integral_zero, zero_add]
    exact neg_add_cancel _

/-- The variation of a path over a flat connection by a sum of the eigenvectors between the ends
decays modulo gauge. -/
private theorem isDecaying_variation {x : ℤ →₀ ℂ}
    (hx : ∀ n ∈ x.support, z.support.min' hz ≤ n ∧ n ≤ z.support.max' hz) :
    IsDecaying he u (F.path z) fun t => (0, 0, F.variation h z t x) := by
  have hz0 : z ≠ 0 := Finsupp.support_nonempty_iff.1 hz
  have hs := F.isSmoothFunctionFamily_variation h hz0 x
  have hl {l : Filter ℝ} [l.IsCountablyGenerated] {n : ℤ} (hn : n ∈ z.support)
      (hl : ∀ k ∈ z.support, k ≠ n →
        Tendsto (fun t => Real.exp (-((F.value k - F.value n) * t))) l (𝓝 0))
      (hl' : ∀ k ∈ x.support, k ≠ n →
        Tendsto (fun t => Real.exp (-((F.value k - F.value n) * t))) l (𝓝 0)) :
      ∃ c w, TendsToPoint e l (F.path z) c ∧ IsOrbitTangent he u c w ∧
        TendsToTangent e l (fun t => (0, 0, F.variation h z t x)) w := by
    have hn0 : z n ≠ 0 := Finsupp.mem_support_iff.1 hn
    refine ⟨_, _, F.tendsToPoint_path h hl hn0, ⟨fun _ => (x n / z n).im, contMDiff_const, rfl⟩,
      ?_, tendsto_const_nhds, F.tendsSmoothly_variation h x hn0 hl hl'⟩
    have h1 : (gaugeDirection (e := e) he u ⟨a, 0, F.line n (‖z n‖⁻¹ • z n)⟩
        fun _ => (x n / z n).im).1 = 0 := by
      funext y k
      simp [gaugeDirection, FrameHodge.frameDeriv_constant]
    rw [h1]
    exact fun w ε hε => .of_forall fun t y => by simpa using hε
  refine ⟨⟨⟨⟨contMDiff_const, hs⟩, contDiff_const⟩, fun t => ⟨⟨contMDiff_const, hs.contMDiff t⟩,
    F.integral_inner_variation h hz0 x t⟩⟩, ?_, ?_⟩
  · exact hl (z.support.max'_mem hz) (F.tendsto_exp_atBot z.support.le_max')
      (F.tendsto_exp_atBot fun n hn => (hx n hn).2)
  · exact hl (z.support.min'_mem hz) (F.tendsto_exp_atTop fun k hk => z.support.min'_le k hk)
      (F.tendsto_exp_atTop fun n hn => (hx n hn).1)

include h in
/-- **Solutions of the linearised equation** from the eigenvectors between the ends. -/
theorem HasOneZero.exists_variation {x : ℤ →₀ ℂ}
    (hx : ∀ n ∈ x.support, z.support.min' hz ≤ n ∧ n ≤ z.support.max' hz) :
    ∃ v ∈ boundaryVariations, IsDecaying he u (F.path z) v ∧
      linearisedFlow he u q (F.path z) v = 0 ∧
      v 0 = (0, 0, fun y => F.flow x 0 y -
        (∫ y, ⟪(F.path z 0).spinor y, F.flow x 0 y⟫ ∂frameVolume e) • (F.path z 0).spinor y) := by
  have hz0 : z ≠ 0 := Finsupp.support_nonempty_iff.1 hz
  set N := √(∫ y, ‖F.flow z 0 y‖ ^ 2 ∂frameVolume e)
  have h0 : N ≠ 0 := (Real.sqrt_pos.2 (F.integral_norm_sq_flow_pos h hz0 0)).ne'
  refine ⟨fun t => (0, 0, F.variation h z t (N • x)), fun t => rfl,
    isDecaying_variation h F hz fun n hn => hx n (Finsupp.support_smul hn),
    linearisedFlow_variation h F hz0 _, Prod.ext rfl (Prod.ext rfl ?_)⟩
  exact ((F.variation h z 0).map_smul N x).trans (smul_inv_smul₀ h0 _)

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The end of a decaying path of variations over a flat connection. -/
private theorem exists_tendsSmoothly_gaugeDirection {l : Filter ℝ} [l.NeBot] {φ : Y → ℍ[ℝ]}
    {γ : ℝ → BlownUp Y} {w : ℝ → Tangent Y} (hφ : TendsSmoothly e l (fun t => (γ t).spinor) φ)
    (hw : ∃ c w', TendsToPoint e l γ c ∧ IsOrbitTangent he u c w' ∧ TendsToTangent e l w w') :
    ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
      TendsSmoothly e l (fun t => (w t).1) (fun y k => -2 * frameDeriv e k f y) ∧
      Tendsto (fun t => (w t).2.1) l (𝓝 0) ∧ TendsSmoothly e l (fun t => (w t).2.2) fun y =>
        f y • spinorSMul (direction he u y) Complex.I (φ y) := by
  obtain ⟨c, _, hc, ⟨f, hf, rfl⟩, h1, h2, h3⟩ := hw
  have h4 : c.spinor = φ := funext fun y =>
    tendsto_nhds_unique (tendsto_of_tendsSmoothly hc.2.2 y) (tendsto_of_tendsSmoothly hφ y)
  exact ⟨f, hf, h1, h2, h4 ▸ h3⟩

/-- **The decaying solutions** of the linearised equation come from the eigenvectors between the
ends and from the gauge directions. -/
private theorem exists_eq_variation_add {w : ℝ → Tangent Y} (hw : IsDecaying he u (F.path z) w)
    (hw0 : linearisedFlow he u q (F.path z) w = 0) : ∃ x : ℤ →₀ ℂ,
      (∀ n ∈ x.support, z.support.min' hz ≤ n ∧ n ≤ z.support.max' hz) ∧
        ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ ∀ t, w t =
          (0, 0, F.variation h z t x) + gaugeDirection (e := e) he u (F.path z t) f := by
  have hz0 : z ≠ 0 := Finsupp.support_nonempty_iff.1 hz
  have hφ : IsSmoothFunctionFamily fun t => (F.path z t).spinor :=
    (F.isSmoothTangentPath_path h hz0).1.2
  obtain ⟨⟨⟨⟨hb, hη⟩, hr⟩, hwt⟩, h₀, h₁⟩ := hw
  obtain ⟨f₀, hf₀, hb₀, hr₀, hη₀⟩ :=
    exists_tendsSmoothly_gaugeDirection (F.tendsToPoint_path_atBot h hz).2.2 h₀
  obtain ⟨f₁, hf₁, hb₁, hr₁, hη₁⟩ :=
    exists_tendsSmoothly_gaugeDirection (F.tendsToPoint_path_atTop h hz).2.2 h₁
  have key (t : ℝ) := (congrArg (tangentTimeDeriv w t + ·)
    (h.hessian_eq (hφ.contMDiff t) (hwt t).1)).symm.trans (congrFun hw0 t)
  obtain ⟨f, hf, hbf⟩ := h.exists_eq_frameDeriv_of_flow (b := fun t => (w t).1) hb
    (fun t y k => eq_neg_of_add_eq_zero_left (congrFun (congrFun (congrArg Prod.fst (key t)) y) k))
      hf₀ hf₁ hb₀ hb₁
  have h0 (c : ℝ) (hc : 0 < c) : Tendsto (fun t => Real.exp (c * t)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hc)
  have h1 (c : ℝ) (hc : 0 < c) : Tendsto (fun t => Real.exp (-c * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hc))
  have hr0 := F.eq_zero_of_rate h hz (r := fun t => (w t).2.1) (fun t =>
    (hr.differentiable (by simp) t).hasDerivAt.congr_deriv
      (eq_neg_of_add_eq_zero_left (congrArg (fun v : Tangent Y => v.2.1) (key t))))
        (fun c hc => by simpa using (h0 c hc).mul hr₀) fun c hc => by simpa using (h1 c hc).mul hr₁
  have hI {ψ : Y → ℍ[ℝ]} (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) :=
    contMDiff_spinorSMul (contMDiff_direction he u h.contMDiff_field h.field_ne_zero)
      (g := fun _ => Complex.I) contMDiff_const hψ
  let A (y : Y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip
    (f y • spinorSMul (direction he u y) Complex.I 1)
  have hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ A :=
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.contMDiff.comp (hf.smul (hI contMDiff_const))
  have hA' (ψ : ℍ[ℝ]) (y : Y) : A y ψ = f y • spinorSMul (direction he u y) Complex.I ψ := by
    simp [A, spinorSMul]
  set ζ : ℝ → Y → ℍ[ℝ] := fun t y =>
    f y • spinorSMul (direction he u y) Complex.I ((F.path z t).spinor y) with hζ'
  have hζ : IsSmoothFunctionFamily ζ :=
    (contMDiff_bilin (ContinuousLinearMap.id ℝ (ℍ[ℝ] →L[ℝ] ℍ[ℝ])) (hA.comp contMDiff_snd)
      hφ).congr fun p => (hA' _ _).symm
  have hg (t : ℝ) := h.linearisedFlow_gaugeDirection (φ := fun t => (F.path z t).spinor) hφ
    (fun t y => (F.hasDerivAt_path h hz0 t y).deriv) (f := fun _ => f) (hf.comp contMDiff_snd) t
  have hbs : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y k => -2 * frameDeriv e k f y :=
    hbf 0 ▸ (hwt 0).1.1
  have key' (t : ℝ) := (congrArg (tangentTimeDeriv (fun t =>
    gaugeDirection (e := e) he u (F.path z t) f) t + ·) (h.hessian_eq (hφ.contMDiff t)
      (v := gaugeDirection (e := e) he u (F.path z t) f) ⟨hbs, hζ.contMDiff t⟩)).symm.trans (hg t)
  have hD {ψ : Y → ℍ[ℝ]} (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) :=
    contMDiff_reducibleDirac h.contMDiff_field h.field_ne_zero h.isTame h.contMDiff hψ
  have hint {ψ ρ : Y → ℍ[ℝ]} (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ)
      (hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ρ) : Integrable (fun y => ⟪ψ y, ρ y⟫) (frameVolume e) :=
    integrable_frameVolume he (hψ.continuous.inner hρ.continuous)
  have hζη := IsSmoothFunctionFamily.sub (u := fun t => (w t).2.2) hη hζ
  have hflow (t : ℝ) (y : Y) : HasDerivAt (fun s => (w s).2.2 y - ζ s y)
      (-(reducibleDirac he u q a (fun y => (w t).2.2 y - ζ t y) y -
        rate he u q (F.path z t) • ((w t).2.2 y - ζ t y) -
          (2 * ∫ y, ⟪reducibleDirac he u q a (F.path z t).spinor y, (w t).2.2 y - ζ t y⟫
            ∂frameVolume e) • (F.path z t).spinor y)) t := by
    have h1 := congrFun (congrArg (fun v : Tangent Y => v.2.2) (key t)) y
    have h2 := congrFun (congrArg (fun v : Tangent Y => v.2.2) (key' t)) y
    simp only [tangentTimeDeriv, gaugeDirection, Prod.snd_add, Pi.add_apply, ← hbf t, deriv_const,
      zero_smul] at h1 h2
    have h3 := reducibleDirac_add h.contMDiff_field h.field_ne_zero h.isTame h.contMDiff
      (hζη.contMDiff t) (hζ.contMDiff t)
    have h4 := integral_sub (hint (hD (hφ.contMDiff t)) (hwt t).1.2)
      (hint (hD (hφ.contMDiff t)) (hζ.contMDiff t))
    rw [show (fun y => (w t).2.2 y - ζ t y) + ζ t = (w t).2.2 from
      funext fun y => sub_add_cancel _ _] at h3
    simp only [← inner_sub_right] at h4
    refine ((IsSmoothFunctionFamily.differentiableAt (u := fun t => (w t).2.2) hη y
      t).hasDerivAt.sub (hζ.differentiableAt y t).hasDerivAt).congr_deriv ?_
    rw [h4, eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left h2, h3, Pi.add_apply]
    change _ = -(_ - rate he u q ⟨a, 0, (F.path z t).spinor⟩ • _ - _)
    simp only [hζ']
    module
  have hlim {l : Filter ℝ} [l.IsCountablyGenerated] {g : Y → ℝ}
      (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) {n : ℤ} {v : ℂ}
      (hl : TendsSmoothly e l (fun t => (F.path z t).spinor) (F.line n v))
      (hl' : TendsSmoothly e l (fun t => (w t).2.2) fun y =>
        g y • spinorSMul (direction he u y) Complex.I (F.line n v y)) {ξ : Y → ℍ[ℝ]}
      (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ) {E : ℝ → ℝ} (hE : Tendsto E l (𝓝 0)) :
      Tendsto (fun t => E t * ∫ y, ⟪ξ y, (w t).2.2 y - ζ t y⟫ ∂frameVolume e) l (𝓝 0) := by
    have h1 := tendsSmoothly_clm_apply he hφ.contMDiff (F.contMDiff_line h n v) hA hl
    simp only [hA'] at h1
    have h2 : TendsSmoothly e l (fun _ => ξ) ξ := fun w ε hε => .of_forall fun t y => by
      simpa using hε
    have h3 {g : Y → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) :=
      (hg.smul (hI (F.contMDiff_line h n v))).continuous
    have h4 := hE.mul ((tendsto_integral_inner he (fun _ => hξ.continuous) (fun t =>
      (hwt t).1.2.continuous) hξ.continuous (h3 hg) h2 hl').sub (tendsto_integral_inner he
        (fun _ => hξ.continuous) (fun t => (hζ.contMDiff t).continuous) hξ.continuous (h3 hf) h2
          h1))
    rw [zero_mul] at h4
    refine h4.congr fun t => congrArg (E t * ·) ?_
    simp only [inner_sub_right]
    exact (integral_sub (hint hξ (hwt t).1.2) (hint hξ (hζ.contMDiff t))).symm
  obtain ⟨x, hx, hx'⟩ := F.exists_eq_variation h hz (η := fun t y => (w t).2.2 y - ζ t y) hζη
    (fun t => by simpa [inner_sub_right, hζ', real_inner_smul_right, inner_spinorSMul_I] using
      (hwt t).2) hflow
    (fun _ hξ c hc => hlim hf₀ (F.tendsToPoint_path_atBot h hz).2.2 hη₀ hξ (h0 c hc))
    fun _ hξ c hc => hlim hf₁ (F.tendsToPoint_path_atTop h hz).2.2 hη₁ hξ (h1 c hc)
  refine ⟨x, hx, f, hf, fun t => ?_⟩
  rw [← hx']
  exact Prod.ext (by simp [gaugeDirection, hbf]) (Prod.ext (by simp [gaugeDirection, hr0])
    (funext fun y => by simp [gaugeDirection, hζ']))

include h in
/-- The solutions that come from the eigenvectors between the ends, one end excluded, form a basis
modulo gauge. -/
private theorem hasDimensionWithin_path [ConnectedSpace Y] {T : Set (ℝ → Tangent Y)}
    (hT : boundaryVariations ⊆ T) {k : ℕ}
    (hk : (k : ℤ) = 2 * (z.support.max' hz - z.support.min' hz)) :
    HasDimensionWithin he u q T (F.path z) k := by
  have hz0 : z ≠ 0 := Finsupp.support_nonempty_iff.1 hz
  set m := z.support.min' hz
  set M := z.support.max' hz
  have hzM : z M ≠ 0 := Finsupp.mem_support_iff.1 (z.support.max'_mem hz)
  have hk' : Module.finrank ℝ (Set.Ico m M →₀ ℂ) = k := by
    have h1 := Int.card_fintype_Ico_of_le m M (z.support.min'_le_max' hz)
    rw [Module.finrank_finsupp, Complex.finrank_real_complex]
    omega
  let B := (Module.finBasisOfFinrankEq ℝ (Set.Ico m M →₀ ℂ) hk').map
    (Finsupp.supportedEquivFinsupp (Set.Ico m M)).symm
  have hB (x : Finsupp.supported ℂ ℝ (Set.Ico m M)) (n : ℤ) (hn : n ∈ (x : ℤ →₀ ℂ).support) :
      m ≤ n ∧ n < M := (Finsupp.mem_supported _ _).1 x.2 hn
  have hsum (t : ℝ) (c : Fin k → ℝ) : ∑ i, c i • ((0, 0, F.variation h z t (B i)) : Tangent Y) =
      (0, 0, F.variation h z t (B.equivFun.symm c : ℤ →₀ ℂ)) := by
    simp [Module.Basis.equivFun_symm_apply, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  refine ⟨fun i t => (0, 0, F.variation h z t (B i)), fun i => ⟨hT fun t => rfl,
    isDecaying_variation h F hz fun n hn => ⟨(hB _ n hn).1, (hB _ n hn).2.le⟩,
      linearisedFlow_variation h F hz0 _⟩, fun w _ hw hw0 => ?_⟩
  obtain ⟨x, hx, f, hf, hwt⟩ := exists_eq_variation_add h F hz hw hw0
  simp only [hsum]
  set μ := x M / z M with hμ
  have hxM : (x - μ • z) M = 0 := by simp [hμ, div_mul_cancel₀ _ hzM]
  have hx₀ : x - μ • z ∈ Finsupp.supported ℂ ℝ (Set.Ico m M) := by
    refine (Finsupp.mem_supported _ _).2 fun n hn => ?_
    have h1 : m ≤ n ∧ n ≤ M := by
      rcases Finset.mem_union.1 (Finsupp.support_sub hn) with h1 | h1
      · exact hx n h1
      · exact ⟨z.support.min'_le n (Finsupp.support_smul h1),
          z.support.le_max' n (Finsupp.support_smul h1)⟩
    exact ⟨h1.1, h1.2.lt_of_ne fun h2 => Finsupp.mem_support_iff.1 hn (h2 ▸ hxM)⟩
  have hd {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (y : Y) :
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f y := hf.mdifferentiableAt (by simp)
  have hf' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => f y + μ.im := hf.add contMDiff_const
  have hwt' (t : ℝ) : w t = (0, 0, F.variation h z t (x - μ • z)) +
      gaugeDirection (e := e) he u (F.path z t) fun y => f y + μ.im := by
    rw [hwt, map_sub, F.variation_smul_self h hz0]
    refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext rfl (funext fun y => ?_))
    · simp [gaugeDirection, frameDeriv_fun_add e k (hd hf y) (hd contMDiff_const y),
        frameDeriv_fun_const]
    · simp [gaugeDirection, add_smul]
  refine ⟨B.equivFun ⟨_, hx₀⟩, ⟨_, hf', fun t => ?_⟩, fun c ⟨g, hg, hwg⟩ => ?_⟩
  · simpa only [LinearEquiv.symm_apply_apply] using hwt' t
  have h1 := (hwt' 0).symm.trans (hwg 0)
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
  have h2 (y : Y) : f y + μ.im - g y = f y₀ + μ.im - g y₀ := by
    refine eq_of_frameDeriv_eq_zero he (fun y => hd (hf'.sub hg) y) (fun k y => ?_) y y₀
    have h3 := congrFun (congrFun (congrArg Prod.fst h1) y) k
    simp only [gaugeDirection, Prod.fst_add, zero_add] at h3
    exact (congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] ℝ => L (e k y))
      ((hd hf' y).hasMFDerivAt.sub (hd hg y).hasMFDerivAt).mfderiv).trans
        (sub_eq_zero.2 (mul_left_cancel₀ (by simp) h3))
  have h3 : F.variation h z 0 ((B.equivFun.symm c : ℤ →₀ ℂ) - (x - μ • z)) = fun y =>
      (f y₀ + μ.im - g y₀) • spinorSMul (direction he u y) Complex.I ((F.path z 0).spinor y) := by
    funext y
    have h4 := congrFun (congrArg (fun v : Tangent Y => v.2.2) h1) y
    simp only [gaugeDirection, Prod.snd_add, Pi.add_apply] at h4
    rw [map_sub, Pi.sub_apply, ← h2 y]
    linear_combination (norm := module) -h4
  obtain ⟨v, hv⟩ := F.exists_eq_smul h hz0 _ h3
  refine (LinearEquiv.symm_apply_eq _).1 (Subtype.ext (sub_eq_zero.1 (hv.trans ?_)))
  have h4 : (B.equivFun.symm c : ℤ →₀ ℂ) M = 0 := by
    by_contra h4
    exact (hB _ M (Finsupp.mem_support_iff.2 h4)).2.false
  have h5 := DFunLike.congr_fun hv M
  rw [Finsupp.sub_apply, h4, hxM, sub_zero, Finsupp.smul_apply, smul_eq_mul, eq_comm] at h5
  rw [(mul_eq_zero.1 h5).resolve_right hzM, zero_smul]

include h in
/-- **The dimension at a trajectory over a flat connection**, also inside the boundary. -/
theorem HasOneZero.hasDimensionWithin_path_iff [ConnectedSpace Y] {T : Set (ℝ → Tangent Y)}
    (hT : boundaryVariations ⊆ T) {k : ℕ} : HasDimensionWithin he u q T (F.path z) k ↔
      (k : ℤ) = 2 * (z.support.max' hz - z.support.min' hz) := by
  refine ⟨fun hk => ?_, hasDimensionWithin_path h F hz hT⟩
  have h1 := z.support.min'_le_max' hz
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h1)
  have h2 := hk.eq_of_hasDimensionWithin he u q (hasDimensionWithin_path h F hz hT (k := 2 * m)
    (by rw [hm]; simp))
  rw [h2, hm]
  simp

end MonopoleFloer
