/-
Frames along the sheets of a holomorphic disc at its ends.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RealisedField

/-!
# Frames at the ends of a disc

For late and for early times each sheet of a holomorphic disc is a strip between two edges, which
lie in collars of two curves. In a coordinate of the surface the frames of the collars are complex
linear and depend on the point only. As the strip converges to a point they can be joined by a frame
whose derivatives tend to zero.

## Main results

* `SeibergWitten.HeegaardPlug.IsSqueeze.exists_frame`: the frame of a collar.
* `SeibergWitten.HeegaardPlug.exists_endFrame`: the frame at an end.
-/

open Complex Filter HeegaardFloer Manifold Metric Set Topology
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {w δ : ℝ}
  {P : ℂ → S} {ν : ℂ × ℝ → ℂ}

/-- A smooth map to a Riemann surface in a holomorphic coordinate. -/
private theorem chart_comp {q : S} {z : ℂ} (hP : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P z)
    (hz : P z ∈ (chartAt ℂ q).source) : ContDiffAt ℝ ∞ (fun z => chartAt ℂ q (P z)) z ∧
      ∃ A : ℂ →L[ℂ] ℂ, ∀ v : ℂ, fderiv ℝ (fun z => chartAt ℂ q (P z)) z v =
        A (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z v) := by
  have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (chartAt ℂ q) (P z) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q) hz
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ q) (P z) :=
    ⟨h1.1, (h1.2.restrict_scalars ℝ).of_le le_top⟩
  obtain ⟨A, hA⟩ := exists_hasMFDerivAt (h1.mdifferentiableAt (by simp))
  refine ⟨(h2.comp z hP).contDiffAt, A, fun v => ?_⟩
  have h3 := (hA.comp z (hP.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  exact (congrArg (· v) ((mfderiv_eq_fderiv (𝕜 := ℝ)).symm.trans h3) :)

/-- **The frame of a collar** in a holomorphic coordinate `φ`: it is complex linear, and depends on
the point of the surface only. -/
theorem IsSqueeze.exists_frame (hν : IsSqueeze w δ P ν)
    (hP : ∀ z : ℂ, |z.im| < δ → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P z ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z))
    (hPw : ∀ z z' : ℂ, |z.im| < δ → |z'.im| < δ → (P z = P z' ↔ ∃ n : ℤ, z' = z + n * w)) {x : ℂ}
    (hx : |x.im| < δ) {y₀ : S} (h0 : P x = y₀) :
    let φ := chartAt ℂ y₀
    ∃ (a : ℂ → ℂ) (V : Set ℂ) (C r : ℝ), IsOpen V ∧ φ y₀ ∈ V ∧ ContDiffOn ℝ ∞ a V ∧ 0 < r ∧
      a (φ y₀) = r * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P x (1 : ℂ)) ∧
      (∀ s ∈ φ.source, φ s ∈ V → ∃ z : ℂ, |z.im| < δ ∧ P z = s) ∧
      ∀ z : ℂ, |z.im| < δ → P z ∈ φ.source → φ (P z) ∈ V →
        DifferentiableAt ℝ (fun z => φ (P z)) z ∧ ‖fderiv ℝ (fun z => φ (P z)) z‖ ≤ C ∧
          ∀ y : ℂ, fderiv ℝ (fun z => φ (P z)) z
            ((√(ν (z, 0)).im)⁻¹ • (y.re + y.im * ν (z, 0) : ℂ)) = a (φ (P z)) * y := by
  subst h0
  intro φ
  let Q (z : ℂ) : ℂ := φ (P z)
  have hxs : P x ∈ φ.source := mem_chart_source ℂ (P x)
  have hQ (z : ℂ) (hz : |z.im| < δ) (hzs : P z ∈ φ.source) : ContDiffAt ℝ ∞ Q z :=
    (chart_comp (hP z hz).1 hzs).1
  -- the local inverse
  let T : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P x
  have hQx : HasFDerivAt Q T x := by
    have h1 : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) x P) T (range 𝓘(ℝ, ℂ))
      (extChartAt 𝓘(ℝ, ℂ) x x) := ((hP x hx).1.mdifferentiableAt (by simp)).hasMFDerivAt.2
    simp only [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h1
    exact h1
  obtain ⟨e, he⟩ : ∃ e : ℂ ≃L[ℝ] ℂ, (e : ℂ →L[ℝ] ℂ) = T := by
    refine ⟨(LinearMap.linearEquivOfInjective (T : ℂ →ₗ[ℝ] ℂ) (hP x hx).2
      rfl).toContinuousLinearEquiv, ?_⟩
    ext1 v
    rfl
  have hQe : HasFDerivAt Q (e : ℂ →L[ℝ] ℂ) x := he ▸ hQx
  let k := (hQ x hx hxs).toOpenPartialHomeomorph Q hQe (by simp)
  have hkx : x ∈ k.source := (hQ x hx hxs).mem_toOpenPartialHomeomorph_source hQe (by simp)
  have hδ : IsOpen {z : ℂ | |z.im| < δ} := isOpen_lt (by fun_prop) continuous_const
  have hQd : ContinuousAt (fderiv ℝ Q) x :=
    ((hQ x hx hxs).fderiv_right (m := 0) (by simp)).continuousAt
  let W : Set ℂ := {z | |z.im| < δ ∧ P z ∈ φ.source ∧ ‖fderiv ℝ Q z‖ < ‖fderiv ℝ Q x‖ + 1 ∧
    fderiv ℝ Q z ∈ range ((↑) : (ℂ ≃L[ℝ] ℂ) → ℂ →L[ℝ] ℂ)}
  have hW : W ∈ 𝓝 x := by
    have h1 : ∀ᶠ z in 𝓝 x, ‖fderiv ℝ Q z‖ < ‖fderiv ℝ Q x‖ + 1 :=
      hQd.norm.eventually_lt_const (lt_add_one _)
    have h2 : range ((↑) : (ℂ ≃L[ℝ] ℂ) → ℂ →L[ℝ] ℂ) ∈ 𝓝 (fderiv ℝ Q x) := by
      rw [hQe.fderiv]
      exact ContinuousLinearEquiv.nhds e
    filter_upwards [hδ.mem_nhds hx, (hP x hx).1.continuousAt.preimage_mem_nhds
      (φ.open_source.mem_nhds hxs), h1, hQd.preimage_mem_nhds h2] with z h3 h4 h5 h6
    exact ⟨h3, h4, h5, h6⟩
  let V : Set ℂ := interior (k.target ∩ k.symm ⁻¹' W)
  have hV (s : ℂ) (hs : s ∈ V) : s ∈ k.target ∧ k.symm s ∈ W :=
    (interior_subset hs : s ∈ k.target ∩ k.symm ⁻¹' W)
  let a (s : ℂ) : ℂ := ((√(ν (k.symm s, 0)).im)⁻¹ : ℝ) * fderiv ℝ Q (k.symm s) 1
  refine ⟨a, V, ‖fderiv ℝ Q x‖ + 1, (√(ν (x, 0)).im)⁻¹, isOpen_interior, ?_, fun s hs => ?_,
    inv_pos.2 (Real.sqrt_pos.2 (hν.im_pos x 0 hx)), ?_, fun s hs hsV => ?_, fun z hz hzs hzV => ?_⟩
  · refine mem_interior_iff_mem_nhds.2 (inter_mem (k.open_target.mem_nhds (k.map_source hkx))
      ((k.continuousAt_symm (k.map_source hkx)).preimage_mem_nhds ?_))
    rwa [k.left_inv hkx]
  · obtain ⟨h1, h2, h3, -, e', he'⟩ := hV s hs
    have h4 : ContDiffAt ℝ ∞ k.symm s := k.contDiffAt_symm h1
      (he' ▸ ((hQ _ h2 h3).differentiableAt (by simp)).hasFDerivAt) (hQ _ h2 h3)
    have h5 : ContDiffAt ℝ ∞ (fun s => ν (k.symm s, 0)) s := by
      have h6 : ContDiffAt ℝ ∞ ν (k.symm s, 0) := hν.contDiffOn.contDiffAt
        ((hδ.prod isOpen_univ).mem_nhds ⟨h2, mem_univ _⟩)
      exact h6.comp s (h4.prodMk contDiffAt_const)
    have h6 : ContDiffAt ℝ ∞ (fun s => (ν (k.symm s, 0)).im) s :=
      imCLM.contDiff.contDiffAt.comp s h5
    have h7 : 0 < (ν (k.symm s, 0)).im := hν.im_pos _ 0 h2
    have h8 : ContDiffAt ℝ ∞ (fun s => fderiv ℝ Q (k.symm s)) s :=
      ContDiffAt.comp (g := fderiv ℝ Q) s ((hQ _ h2 h3).fderiv_right (by simp)) h4
    exact ((ofRealCLM.contDiff.contDiffAt.comp s ((h6.sqrt h7.ne').inv
      (Real.sqrt_pos.2 h7).ne')).mul (h8.clm_apply contDiffAt_const)).contDiffWithinAt
  · have h1 : k.symm (Q x) = x := k.left_inv hkx
    change ((√(ν (k.symm (Q x), 0)).im)⁻¹ : ℝ) * fderiv ℝ Q (k.symm (Q x)) 1 = _
    rw [h1, hQx.fderiv]
    rfl
  · obtain ⟨h1, h2, h3, -⟩ := hV _ hsV
    exact ⟨_, h2, φ.injOn h3 hs (k.right_inv h1)⟩
  · obtain ⟨h1, h2, h3, h4, -⟩ := hV _ hzV
    obtain ⟨z', hz'⟩ : ∃ z', z' = k.symm (φ (P z)) := ⟨_, rfl⟩
    have h5 : Q z' = Q z := hz' ▸ k.right_inv h1
    rw [← hz'] at h2 h3 h4
    obtain ⟨n, hn⟩ := (hPw z z' hz h2).1 (φ.injOn hzs h3 h5.symm)
    have h6 : fderiv ℝ Q z = fderiv ℝ Q z' := by
      rw [hn, ← fderiv_comp_add_right]
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [hδ.mem_nhds hz] with z'' hz''
      exact congrArg φ ((hPw z'' (z'' + n * w) hz'' (by simpa using hz'')).2 ⟨n, rfl⟩)
    have h7 : ν (z, 0) = ν (z', 0) := by
      have h8 : Function.Periodic (fun z : ℂ => ν (z, 0)) (w : ℂ) := fun z => hν.add_period z 0
      rw [hn]
      exact (h8.int_mul n z).symm
    obtain ⟨-, A, hA⟩ := chart_comp (hP z hz).1 hzs
    refine ⟨(hQ z hz hzs).differentiableAt (by simp), h6 ▸ h4.le, fun y => ?_⟩
    have h8 : fderiv ℝ Q z (ν (z, 0)) = I * fderiv ℝ Q z 1 := by
      rw [hA, hA, hν.mfderiv_apply z 0 hz (by norm_num), ← smul_eq_mul, map_smul, smul_eq_mul]
    have h9 : fderiv ℝ Q z ((√(ν (z, 0)).im)⁻¹ • (y.re + y.im * ν (z, 0) : ℂ)) =
        ((√(ν (z, 0)).im)⁻¹ : ℝ) * (y.re * fderiv ℝ Q z 1 + y.im * fderiv ℝ Q z (ν (z, 0))) := by
      have h10 : (y.re + y.im * ν (z, 0) : ℂ) = y.re • (1 : ℂ) + y.im • ν (z, 0) := by simp
      rw [h10, map_smul, map_add, map_smul, map_smul]
      simp only [real_smul]
    refine h9.trans ?_
    change _ = ((√(ν (k.symm (φ (P z)), 0)).im)⁻¹ : ℝ) * fderiv ℝ Q (k.symm (φ (P z))) 1 * y
    rw [← hz', h8, h6, h7]
    conv_rhs => rw [← re_add_im y]
    ring

/-- **Two frames along the ends of a holomorphic function** are joined by one that hardly turns. -/
theorem exists_joined_frame {a₁ a₂ : ℂ → ℂ} {V : Set ℂ} {s₀ : ℂ} (hV : IsOpen V) (hs : s₀ ∈ V)
    (h₁ : ContDiffOn ℝ ∞ a₁ V) (h₂ : ContDiffOn ℝ ∞ a₂ V) (h : a₁ s₀ = a₂ s₀) (h₀ : a₁ s₀ ≠ 0) :
    ∃ C : ℝ, ∀ κ > 0, ∃ ρ > 0, ∀ {U : Set ℂ} {f : ℂ → ℂ}, IsOpen U → DifferentiableOn ℂ f U →
      (∀ z ∈ U, z.re ∈ Icc 0 1 ∧ ‖f z - s₀‖ < ρ ∧ ‖deriv f z‖ < ρ) →
      ∃ k : ℂ → ℂ, ContDiffOn ℝ ∞ k U ∧
        ∀ z ∈ U, ‖k z‖ ≤ C ∧ 1 ≤ C * ‖k z‖ ∧ ‖fderiv ℝ k z‖ ≤ κ ∧
          (z.re ≤ 1 / 3 → k z = a₁ (f z)) ∧ (2 / 3 ≤ z.re → k z = a₂ (f z)) := by
  let χ (x : ℝ) : ℝ := Real.smoothTransition (3 * x - 1)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (by fun_prop)
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    (hχ.continuous_deriv (by simp)).continuousOn
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0 (by simp))
  let b (s : ℂ) : ℂ := a₂ s - a₁ s
  have hb : ContDiffOn ℝ ∞ b V := h₂.sub h₁
  have hb0 : b s₀ = 0 := by simp [b, h]
  obtain ⟨m, hm⟩ : ∃ m, m = ‖a₁ s₀‖ := ⟨_, rfl⟩
  have hm0 : 0 < m := hm ▸ norm_pos_iff.2 h₀
  obtain ⟨B, hB⟩ : ∃ B, B = ‖fderiv ℝ a₁ s₀‖ + ‖fderiv ℝ b s₀‖ + 1 := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  refine ⟨2 * m + 2 * m⁻¹, fun κ hκ => ?_⟩
  -- a neighbourhood
  have h3 : ∀ᶠ s in 𝓝 s₀, s ∈ V ∧ ‖fderiv ℝ a₁ s‖ < B ∧ ‖fderiv ℝ b s‖ < B ∧
      ‖a₁ s - a₁ s₀‖ < m / 4 ∧ ‖b s‖ < min (m / 4) (κ / (2 * (D + 1))) := by
    have h4 : ContinuousAt (fderiv ℝ a₁) s₀ :=
      ((h₁.contDiffAt (hV.mem_nhds hs)).fderiv_right (m := 0) (by simp)).continuousAt
    have h5 : ContinuousAt (fderiv ℝ b) s₀ :=
      ((hb.contDiffAt (hV.mem_nhds hs)).fderiv_right (m := 0) (by simp)).continuousAt
    have h6 : ContinuousAt (fun s => ‖a₁ s - a₁ s₀‖) s₀ :=
      ((h₁.contDiffAt (hV.mem_nhds hs)).continuousAt.sub continuousAt_const).norm
    have h7 : ContinuousAt (fun s => ‖b s‖) s₀ := (hb.contDiffAt (hV.mem_nhds hs)).continuousAt.norm
    refine Filter.Eventually.and (hV.mem_nhds hs) ((h4.norm.eventually_lt_const ?_).and
      ((h5.norm.eventually_lt_const ?_).and ((h6.eventually_lt_const ?_).and
        (h7.eventually_lt_const ?_))))
    · rw [hB]
      linarith [norm_nonneg (fderiv ℝ b s₀)]
    · rw [hB]
      linarith [norm_nonneg (fderiv ℝ a₁ s₀)]
    · simpa using hm0
    · change ‖b s₀‖ < _
      rw [hb0, norm_zero]
      positivity
  obtain ⟨ρ, hρ, h4⟩ := Metric.eventually_nhds_iff.1 h3
  refine ⟨min ρ (κ / (4 * B)), by positivity, fun {U f} hU hf hfU => ?_⟩
  have h5 (z : ℂ) (hz : z ∈ U) := h4 (y := f z)
    (by rw [dist_eq_norm]; exact (hfU z hz).2.1.trans_le (min_le_left _ _))
  have hfc : ContDiffOn ℝ ∞ f U := (hf.contDiffOn hU).restrict_scalars ℝ
  have hχc : ContDiff ℝ ∞ fun z : ℂ => (χ z.re : ℂ) :=
    ofRealCLM.contDiff.comp (hχ.comp reCLM.contDiff)
  have hac : ContDiffOn ℝ ∞ (fun z => a₁ (f z)) U := h₁.comp hfc fun z hz => (h5 z hz).1
  have hbc : ContDiffOn ℝ ∞ (fun z => b (f z)) U := hb.comp hfc fun z hz => (h5 z hz).1
  have hχ1 (z : ℂ) : ‖(χ z.re : ℂ)‖ ≤ 1 := by
    rw [norm_real, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have h6 (z : ℂ) (hz : z ∈ U) : ‖a₁ (f z) + χ z.re * b (f z) - a₁ s₀‖ ≤ m / 2 := by
    obtain ⟨-, -, -, h6, h7⟩ := h5 z hz
    have h8 : ‖χ z.re * b (f z)‖ ≤ ‖b (f z)‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 z)
    have h9 := norm_add_le (a₁ (f z) - a₁ s₀) (χ z.re * b (f z))
    rw [← add_sub_right_comm] at h9
    linarith [h7.trans_le (min_le_left _ _)]
  refine ⟨fun z => a₁ (f z) + χ z.re * b (f z), hac.add (hχc.contDiffOn.mul hbc),
    fun z hz => ⟨?_, ?_, ?_, fun h6 => ?_, fun h6 => ?_⟩⟩
  · have h7 := norm_sub_norm_le (a₁ (f z) + χ z.re * b (f z)) (a₁ s₀)
    have h8 : 0 < m⁻¹ := inv_pos.2 hm0
    rw [← hm] at h7
    linarith [h6 z hz]
  · have h7 := norm_sub_norm_le (a₁ s₀) (a₁ (f z) + χ z.re * b (f z))
    rw [norm_sub_rev, ← hm] at h7
    have h8 : m / 2 ≤ ‖a₁ (f z) + χ z.re * b (f z)‖ := by linarith [h6 z hz]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h8 (by positivity))
    field_simp
    nlinarith
  · obtain ⟨h7, h8, h9, -, h10⟩ := h5 z hz
    have hfz : HasFDerivAt f _ z :=
      (hf.differentiableAt (hU.mem_nhds hz)).hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have i1 := (((h₁.contDiffAt (hV.mem_nhds h7)).differentiableAt (by simp)).hasFDerivAt.comp z
      hfz)
    have i2 := (((hb.contDiffAt (hV.mem_nhds h7)).differentiableAt (by simp)).hasFDerivAt.comp z
      hfz)
    have i3 := ofRealCLM.hasFDerivAt.comp z (((hχ.differentiable (by simp)) z.re).hasFDerivAt.comp z
      reCLM.hasFDerivAt)
    have i4 : HasFDerivAt (fun z => a₁ (f z) + χ z.re * b (f z)) _ z := i1.add (i3.mul i2)
    rw [i4.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ hκ.le fun v => ?_
    have i5 : ‖v * deriv f z‖ ≤ ‖v‖ * (κ / (4 * B)) := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((hfU z hz).2.2.le.trans (min_le_right _ _)) (norm_nonneg v)
    have i6 : B * (‖v‖ * (κ / (4 * B))) = κ * ‖v‖ / 4 := by field_simp
    have i7 : ‖fderiv ℝ a₁ (f z) (v * deriv f z)‖ ≤ κ * ‖v‖ / 4 :=
      i6 ▸ (fderiv ℝ a₁ (f z)).le_of_opNorm_le_of_le h8.le i5
    have i8 : ‖χ z.re * fderiv ℝ b (f z) (v * deriv f z)‖ ≤ κ * ‖v‖ / 4 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ1 z)).trans
        (i6 ▸ (fderiv ℝ b (f z)).le_of_opNorm_le_of_le h9.le i5)
    have i9 : ‖b (f z) * (v.re * deriv χ z.re)‖ ≤ κ * ‖v‖ / 2 := by
      rw [norm_mul, norm_mul, norm_real, norm_real]
      calc _ ≤ κ / (2 * (D + 1)) * (‖v‖ * D) := by
            gcongr
            · exact (h10.trans_le (min_le_right _ _)).le
            · exact abs_re_le_norm v
            · exact hD _ (hfU z hz).1
        _ ≤ κ / (2 * (D + 1)) * (‖v‖ * (D + 1)) := by gcongr; linarith
        _ = _ := by field_simp
    have i10 := norm_add₃_le (a := fderiv ℝ a₁ (f z) (v * deriv f z))
      (b := χ z.re * fderiv ℝ b (f z) (v * deriv f z)) (c := b (f z) * (v.re * deriv χ z.re))
    rw [add_assoc] at i10
    simp
    linarith
  · have h7 : χ z.re = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [h7]
  · have h7 : χ z.re = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp [h7, b]

/-- The derivative of a holomorphic function on a strip tends to zero at an end where the function
converges. -/
theorem exists_norm_deriv_lt {f : ℂ → ℂ} {s₀ : ℂ} {ℓ ς R₀ ρ : ℝ} (hℓ : 0 < ℓ) (hς : |ς| = 1)
    (hf : ∀ ζ : ℂ, ζ.re ∈ Ioo 0 1 → R₀ < ς * ζ.im → DifferentiableAt ℂ f ζ)
    (hf0 : ∀ ρ > 0, ∃ R, ∀ ζ : ℂ, ζ.re ∈ Ioo 0 1 → R < ς * ζ.im → ‖f ζ - s₀‖ ≤ ρ) (hρ : 0 < ρ) :
    ∃ R, ∀ ζ : ℂ, ζ.re ∈ Icc ℓ (1 - ℓ) → R < ς * ζ.im → ‖deriv f ζ‖ < ρ := by
  obtain ⟨R, hR⟩ := hf0 (ρ * (ℓ / 2) / 2) (by positivity)
  refine ⟨max R R₀ + ℓ, fun ζ hζ h => ?_⟩
  have h1 (x : ℂ) (hx : x ∈ closedBall ζ (ℓ / 2)) : x.re ∈ Ioo 0 1 ∧ max R R₀ < ς * x.im := by
    have h2 : ‖x - ζ‖ ≤ ℓ / 2 := mem_closedBall_iff_norm.1 hx
    have h3 := abs_le.1 ((abs_re_le_norm (x - ζ)).trans h2)
    have h4 : |ς * (x - ζ).im| ≤ ℓ / 2 := by
      rw [abs_mul, hς, one_mul]
      exact (abs_im_le_norm (x - ζ)).trans h2
    have h5 := abs_le.1 h4
    rw [sub_im, mul_sub] at h5
    rw [sub_re] at h3
    exact ⟨⟨by linarith [hζ.1], by linarith [hζ.2]⟩, by linarith⟩
  have h2 : DiffContOnCl ℂ (fun x => f x - s₀) (ball ζ (ℓ / 2)) := by
    refine DifferentiableOn.diffContOnCl fun x hx => ?_
    have h3 := h1 x (closure_ball_subset_closedBall hx)
    exact ((hf x h3.1 ((le_max_right _ _).trans_lt h3.2)).sub_const s₀).differentiableWithinAt
  have h3 := norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hℓ) h2 fun x hx =>
    hR x (h1 x (sphere_subset_closedBall hx)).1 ((le_max_left _ _).trans_lt
      (h1 x (sphere_subset_closedBall hx)).2)
  rw [deriv_sub_const] at h3
  refine h3.trans_lt ?_
  rw [div_lt_iff₀ (half_pos hℓ)]
  nlinarith

/-- The frame of the tangent planes of a surface in the coordinates of a collar. -/
def collarFrame (ν : ℂ × ℝ → ℂ) (z y : ℂ) : ℂ :=
  (√(ν (z, 0)).im)⁻¹ • (y.re + y.im * ν (z, 0) : ℂ)

/-- **A frame at an end of a sheet of a disc**: it is complex linear, and near the edges it is the
frame of the collars up to a constant factor. -/
theorem exists_endFrame {P₁ P₂ : ℂ → S} {ν₁ ν₂ : ℂ × ℝ → ℂ} {K κ ℓ ς R₀ x₁ x₂ : ℝ} (hℓ : 0 < ℓ)
    (hκ : 0 < κ)
    (hP₁ : ∀ z : ℂ, |z.im| < δ → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P₁ z ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P₁ z))
    (hP₂ : ∀ z : ℂ, |z.im| < δ → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P₂ z ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P₂ z))
    (hPw₁ : ∀ z z' : ℂ, |z.im| < δ → |z'.im| < δ → (P₁ z = P₁ z' ↔ ∃ n : ℤ, z' = z + n * w))
    (hPw₂ : ∀ z z' : ℂ, |z.im| < δ → |z'.im| < δ → (P₂ z = P₂ z' ↔ ∃ n : ℤ, z' = z + n * w))
    (hν₁ : IsSqueeze w δ P₁ ν₁) (hν₂ : IsSqueeze w δ P₂ ν₂) (hδ : 0 < δ) {X₁ X₂ : ℂ → ℂ}
    (hX₁ : ContDiffOn ℝ ∞ X₁ {z | z.re ∈ Ioo 0 ℓ}) (hX₂ : ContDiffOn ℝ ∞ X₂ {z | z.re ∈ Ioo 0 ℓ})
    (hXK₁ : ∀ z : ℂ, z.re ∈ Ioo 0 ℓ →
      |(X₁ z).im| ≤ δ / 2 ∧ ‖fderiv ℝ X₁ z‖ ≤ K * Real.exp (-κ * |z.im|))
    (hXK₂ : ∀ z : ℂ, z.re ∈ Ioo 0 ℓ →
      |(X₂ z).im| ≤ δ / 2 ∧ ‖fderiv ℝ X₂ z‖ ≤ K * Real.exp (-κ * |z.im|)) {p : ℂ → S}
    (hς : ς = 1 ∨ ς = -1)
    (hp : ∀ ζ : ℂ, ζ.re ∈ Ioo 0 1 → R₀ < ς * ζ.im → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω p ζ)
    (hpX : ∀ z : ℂ, z.re ∈ Ioo 0 ℓ → R₀ < ς * z.im →
      p ⟨1 - z.re, z.im⟩ = P₁ (X₁ z) ∧ p z = P₂ (X₂ z))
    (hpx : P₁ x₁ = P₂ x₂ ∧ ∀ U ∈ 𝓝 (P₁ x₁), ∃ R : ℝ, ∀ ζ : ℂ,
      ζ.re ∈ Ioo 0 1 → R < ς * ζ.im → p ζ ∈ U)
    (hx : LinearIndependent ℝ ![(show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P₁ x₁ (1 : ℂ)),
      (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P₂ x₂ (1 : ℂ))]) :
    let φ := chartAt ℂ (P₁ x₁)
    ∃ (u : ℂ) (C : ℝ), u.im ≠ 0 ∧ ∀ κ' > 0, ∃ (R : ℝ) (k : ℂ → ℂ), R₀ ≤ R ∧
      let U : Set ℂ := {ζ | ζ.re ∈ Ioo 0 1 ∧ R < ς * ζ.im}
      DifferentiableOn ℂ (fun ζ => φ (p ζ)) U ∧ ContDiffOn ℝ ∞ k U ∧ ∀ ζ ∈ U, p ζ ∈ φ.source ∧
        (∃ z : ℂ, |z.im| < δ ∧ P₁ z = p ζ) ∧ ‖φ (p ζ) - φ (P₁ x₁)‖ < κ' ∧
        ‖deriv (fun ζ => φ (p ζ)) ζ‖ < κ' ∧ ‖k ζ‖ ≤ C ∧ 1 ≤ C * ‖k ζ‖ ∧ ‖fderiv ℝ k ζ‖ ≤ κ' ∧
        (ζ.re < ℓ → ζ.re ≤ 1 / 3 → ∀ y,
          fderiv ℝ (fun z => φ (P₂ z)) (X₂ ζ) (collarFrame ν₂ (X₂ ζ) y) = k ζ * y) ∧
        (1 - ℓ < ζ.re → 2 / 3 ≤ ζ.re → ∀ y, let z : ℂ := ⟨1 - ζ.re, ζ.im⟩
          fderiv ℝ (fun z => φ (P₁ z)) (X₁ z) (collarFrame ν₁ (X₁ z) (u * y)) = k ζ * y) := by
  intro φ
  obtain ⟨a₁, V₁, C₁, r₁, hV₁, hs₁, ha₁, hr₁, ha₁0, hs₁', h₁⟩ :=
    hν₁.exists_frame hP₁ hPw₁ (x := x₁) (by simpa using hδ) rfl
  obtain ⟨a₂, V₂, C₂, r₂, hV₂, hs₂, ha₂, hr₂, ha₂0, -, h₂⟩ :=
    hν₂.exists_frame hP₂ hPw₂ (x := x₂) (by simpa using hδ) hpx.1.symm
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, s₀ = φ (P₁ x₁) := ⟨_, rfl⟩
  rw [← hs₀] at hs₁ hs₂ ha₁0 ha₂0 ⊢
  obtain ⟨b₁, hb₁⟩ : ∃ b : ℂ, b = (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P₁ x₁ (1 : ℂ)) := ⟨_, rfl⟩
  obtain ⟨b₂, hb₂⟩ : ∃ b : ℂ, b = (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P₂ x₂ (1 : ℂ)) := ⟨_, rfl⟩
  rw [← hb₁] at ha₁0
  rw [← hb₂] at ha₂0
  rw [← hb₁, ← hb₂, LinearIndependent.pair_iff] at hx
  have ha₁1 : a₁ s₀ ≠ 0 := by
    rw [ha₁0]
    refine mul_ne_zero (ofReal_ne_zero.2 hr₁.ne') fun h0 => ?_
    have h3 := (hx 1 0 (by simp [h0])).1
    exact one_ne_zero h3
  have ha₂1 : a₂ s₀ ≠ 0 := by
    rw [ha₂0]
    refine mul_ne_zero (ofReal_ne_zero.2 hr₂.ne') fun h0 => ?_
    have h3 := (hx 0 1 (by simp [h0])).2
    exact one_ne_zero h3
  obtain ⟨u, hu⟩ : ∃ u, u = a₂ s₀ / a₁ s₀ := ⟨_, rfl⟩
  have hu' : a₂ s₀ = u * a₁ s₀ := by rw [hu, div_mul_cancel₀ _ ha₁1]
  have hu0 : u.im ≠ 0 := fun h0 => by
    have h3 : u = (u.re : ℂ) := Complex.ext rfl (by simpa using h0)
    have h4 := (hx (u.re * r₁) (-r₂) (by
      rw [ha₁0, ha₂0, h3] at hu'
      simp only [real_smul]
      push_cast
      linear_combination -hu')).2
    linarith
  obtain ⟨C, hC⟩ := exists_joined_frame (hV₁.inter hV₂) ⟨hs₁, hs₂⟩ (ha₂.mono inter_subset_right)
    (contDiffOn_const.mul (ha₁.mono inter_subset_left)) hu' ha₂1
  refine ⟨u, C, hu0, fun κ' hκ' => ?_⟩
  obtain ⟨ρ, hρ, h3⟩ := hC κ' hκ'
  have hρ' : 0 < min ρ κ' := lt_min hρ hκ'
  have hφ : φ.source ∩ φ ⁻¹' (V₁ ∩ V₂ ∩ ball s₀ (min ρ κ')) ∈ 𝓝 (P₁ x₁) :=
    (φ.isOpen_inter_preimage ((hV₁.inter hV₂).inter isOpen_ball)).mem_nhds
      ⟨mem_chart_source ℂ _, ⟨hs₀ ▸ hs₁, hs₀ ▸ hs₂⟩, hs₀ ▸ mem_ball_self hρ'⟩
  obtain ⟨R₁, hR₁⟩ := hpx.2 _ hφ
  let f (ζ : ℂ) : ℂ := φ (p ζ)
  have hfd (ζ : ℂ) (hζ : ζ.re ∈ Ioo 0 1) (h : max R₀ R₁ < ς * ζ.im) : DifferentiableAt ℂ f ζ := by
    have h4 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ (p ζ) := contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas _) (hR₁ ζ hζ ((le_max_right _ _).trans_lt h)).1
    exact (h4.comp ζ (hp ζ hζ ((le_max_left _ _).trans_lt h))).contDiffAt.differentiableAt (by simp)
  have hς1 : |ς| = 1 := by rcases hς with rfl | rfl <;> simp
  have hf0 (r : ℝ) (hr : 0 < r) :
      ∃ R, ∀ ζ : ℂ, ζ.re ∈ Ioo 0 1 → R < ς * ζ.im → ‖f ζ - s₀‖ ≤ r := by
    have h4 : φ.source ∩ φ ⁻¹' (ball s₀ r) ∈ 𝓝 (P₁ x₁) :=
      (φ.isOpen_inter_preimage isOpen_ball).mem_nhds
        ⟨mem_chart_source ℂ _, hs₀ ▸ mem_ball_self hr⟩
    obtain ⟨R, hR⟩ := hpx.2 _ h4
    exact ⟨R, fun ζ h5 h6 => (mem_ball_iff_norm.1 (hR ζ h5 h6).2).le⟩
  obtain ⟨R₂, hR₂⟩ := exists_norm_deriv_lt hℓ hς1 hfd hf0 hρ'
  obtain ⟨D, hD⟩ : ∃ D, D = (|C₁| + |C₂| + 1) * (|K| + 1) := ⟨_, rfl⟩
  obtain ⟨R₃, hR₃⟩ : ∃ R₃, ∀ x ≥ R₃, D * Real.exp (-κ * x) < min ρ κ' := by
    have h4 : Tendsto (fun x => D * Real.exp (-κ * x)) atTop (𝓝 (D * 0)) :=
      (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hκ))).const_mul D
    rw [mul_zero] at h4
    exact eventually_atTop.1 (h4.eventually_lt_const hρ')
  obtain ⟨R, hR⟩ : ∃ R, R = max (max R₀ R₁) (max R₂ R₃) := ⟨_, rfl⟩
  have hRm {x : ℝ} (h : R < x) : R₀ < x ∧ R₁ < x ∧ R₂ < x ∧ R₃ < x := by
    rw [hR, max_lt_iff, max_lt_iff, max_lt_iff] at h
    exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩
  have hD' {A B : ℂ →L[ℝ] ℂ} {v ζ : ℂ} (hA : ‖A‖ ≤ |C₁| + |C₂| + 1)
      (hB : ‖B‖ ≤ K * Real.exp (-κ * |ζ.im|)) (hv : ‖v‖ ≤ 1) (h : R < ς * ζ.im) :
      ‖A (B v)‖ < min ρ κ' := by
    refine lt_of_le_of_lt ?_ (hR₃ _ (hRm h).2.2.2.le)
    have h4 : ς * ζ.im ≤ |ζ.im| := by
      have h4 := le_abs_self (ς * ζ.im)
      rwa [abs_mul, hς1, one_mul] at h4
    have h5 : ‖B v‖ ≤ (|K| + 1) * Real.exp (-κ * (ς * ζ.im)) := by
      refine (B.le_of_opNorm_le_of_le hB hv).trans ?_
      rw [mul_one]
      exact mul_le_mul (by linarith [le_abs_self K]) (Real.exp_le_exp.2 (by nlinarith))
        (Real.exp_pos _).le (by positivity)
    refine (A.le_of_opNorm_le_of_le hA h5).trans_eq ?_
    rw [hD]
    ring
  have hdf (ζ : ℂ) (hζ : ζ.re ∈ Ioo 0 1) (h : R < ς * ζ.im) : deriv f ζ = fderiv ℝ f ζ 1 := by
    have h4 := (hfd ζ hζ (max_lt (hRm h).1 (hRm h).2.1)).hasDerivAt.hasFDerivAt.restrictScalars ℝ
    rw [h4.fderiv]
    simp
  have hf' (ζ : ℂ) (hζ : ζ.re ∈ Ioo 0 1) (h : R < ς * ζ.im) : ‖deriv f ζ‖ < min ρ κ' := by
    have ho : IsOpen {z : ℂ | z.re ∈ Ioo 0 ℓ ∧ R₀ < ς * z.im} :=
      (isOpen_Ioo.preimage continuous_re).inter
        (isOpen_lt continuous_const (continuous_const.mul continuous_im))
    rcases lt_or_ge ζ.re ℓ with h4 | h4
    · have h5 : f =ᶠ[𝓝 ζ] fun ζ => φ (P₂ (X₂ ζ)) := by
        filter_upwards [ho.mem_nhds ⟨⟨hζ.1, h4⟩, (hRm h).1⟩] with z hz
        exact congrArg φ (hpX z hz.1 hz.2).2
      have h6 := hR₁ ζ hζ (hRm h).2.1
      rw [(hpX ζ ⟨hζ.1, h4⟩ (hRm h).1).2] at h6
      obtain ⟨h7, h8⟩ := hXK₂ ζ ⟨hζ.1, h4⟩
      obtain ⟨i1, i2, -⟩ := h₂ (X₂ ζ) (by linarith) h6.1 h6.2.1.2
      have i3 := ((hX₂.contDiffAt ((isOpen_Ioo.preimage continuous_re).mem_nhds
        ⟨hζ.1, h4⟩)).differentiableAt (by simp)).hasFDerivAt
      have i4 : HasFDerivAt (fun ζ => φ (P₂ (X₂ ζ))) _ ζ := i1.hasFDerivAt.comp ζ i3
      rw [hdf ζ hζ h, h5.fderiv_eq, i4.fderiv]
      exact hD' (i2.trans (by linarith [le_abs_self C₂, abs_nonneg C₁])) h8 (by simp) h
    rcases lt_or_ge (1 - ℓ) ζ.re with h5 | h5
    · let r (ζ : ℂ) : ℂ := 1 - conj ζ
      have hr (ζ : ℂ) : r ζ = ⟨1 - ζ.re, ζ.im⟩ := by apply Complex.ext <;> simp [r]
      have hrd : HasFDerivAt r (-(conjCLE : ℂ →L[ℝ] ℂ)) ζ := conjCLE.hasFDerivAt.const_sub 1
      have hrζ : (r ζ).re ∈ Ioo 0 ℓ ∧ R₀ < ς * (r ζ).im := by
        rw [hr]
        exact ⟨⟨by simpa using hζ.2, by simp; linarith⟩, (hRm h).1⟩
      have h6 : f =ᶠ[𝓝 ζ] fun ζ => φ (P₁ (X₁ (r ζ))) := by
        filter_upwards [hrd.continuousAt.preimage_mem_nhds (ho.mem_nhds hrζ)] with z hz
        rw [← (hpX (r z) hz.1 hz.2).1, hr]
        simp [f]
      have h7 : p ζ = P₁ (X₁ (r ζ)) := by
        rw [← (hpX (r ζ) hrζ.1 hrζ.2).1, hr]
        simp
      have h8 := hR₁ ζ hζ (hRm h).2.1
      rw [h7] at h8
      obtain ⟨h9, h10⟩ := hXK₁ (r ζ) hrζ.1
      obtain ⟨i1, i2, -⟩ := h₁ (X₁ (r ζ)) (by linarith) h8.1 h8.2.1.1
      have i3 := ((hX₁.contDiffAt ((isOpen_Ioo.preimage continuous_re).mem_nhds
        hrζ.1)).differentiableAt (by simp)).hasFDerivAt
      have i4 : HasFDerivAt (fun ζ => φ (P₁ (X₁ (r ζ)))) _ ζ :=
        HasFDerivAt.comp (g := fun z => φ (P₁ z)) (f := fun ζ => X₁ (r ζ)) ζ i1.hasFDerivAt
          (i3.comp ζ hrd)
      rw [hdf ζ hζ h, h6.fderiv_eq, i4.fderiv]
      refine hD' (v := -conj 1) (ζ := ζ) (i2.trans (by linarith [le_abs_self C₁, abs_nonneg C₂]))
        ?_ (by simp) h
      simpa [hr] using h10
    · exact hR₂ ζ ⟨h4, h5⟩ (hRm h).2.2.1
  have hU : IsOpen {ζ : ℂ | ζ.re ∈ Ioo 0 1 ∧ R < ς * ζ.im} :=
    (isOpen_Ioo.preimage continuous_re).inter
      (isOpen_lt continuous_const (continuous_const.mul continuous_im))
  have hfU : DifferentiableOn ℂ f {ζ | ζ.re ∈ Ioo 0 1 ∧ R < ς * ζ.im} := fun ζ hζ =>
    (hfd ζ hζ.1 (max_lt (hRm hζ.2).1 (hRm hζ.2).2.1)).differentiableWithinAt
  have hfs (ζ : ℂ) (hζ : ζ.re ∈ Ioo 0 1 ∧ R < ς * ζ.im) : ‖f ζ - s₀‖ < min ρ κ' :=
    mem_ball_iff_norm.1 (hR₁ ζ hζ.1 (hRm hζ.2).2.1).2.2
  obtain ⟨k, hk, hk'⟩ := h3 hU hfU fun ζ hζ => ⟨Ioo_subset_Icc_self hζ.1,
    (hfs ζ hζ).trans_le (min_le_left _ _), (hf' ζ hζ.1 hζ.2).trans_le (min_le_left _ _)⟩
  refine ⟨R, k, by rw [hR]; exact (le_max_left _ _).trans (le_max_left _ _), hfU, hk,
    fun ζ hζ => ?_⟩
  obtain ⟨h4, h5, h6, h7, h8⟩ := hk' ζ hζ
  have h9 := hR₁ ζ hζ.1 (hRm hζ.2).2.1
  refine ⟨h9.1, hs₁' _ h9.1 h9.2.1.1, (hfs ζ hζ).trans_le (min_le_right _ _),
    (hf' ζ hζ.1 hζ.2).trans_le (min_le_right _ _), h4, h5, h6, fun i1 i2 y => ?_,
    fun i1 i2 y => ?_⟩
  · have i3 := (hpX ζ ⟨hζ.1.1, i1⟩ (hRm hζ.2).1).2
    rw [i3] at h9
    have i4 := (hXK₂ ζ ⟨hζ.1.1, i1⟩).1
    rw [h7 i2, show f ζ = φ (P₂ (X₂ ζ)) from congrArg φ i3]
    exact (h₂ (X₂ ζ) (by linarith) h9.1 h9.2.1.2).2.2 y
  · intro z
    have hz : z.re ∈ Ioo 0 ℓ := ⟨sub_pos.2 hζ.1.2, by simp only [z]; linarith⟩
    have i3 : p ζ = P₁ (X₁ z) := by
      rw [← (hpX z hz (hRm hζ.2).1).1]
      simp [z]
    rw [i3] at h9
    have i4 := (hXK₁ z hz).1
    rw [h8 i2, show f ζ = φ (P₁ (X₁ z)) from congrArg φ i3]
    refine ((h₁ (X₁ z) (by linarith) h9.1 h9.2.1.1).2.2 (u * y)).trans ?_
    ring

end SeibergWitten.HeegaardPlug
