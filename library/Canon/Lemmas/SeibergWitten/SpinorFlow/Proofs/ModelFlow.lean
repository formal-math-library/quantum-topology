/-
The spectral flow from the monopoles of a vortex model in terms of degrees.
-/
import Canon.Lemmas.SeibergWitten.SpinorFlow.Proofs.StationaryDegree
import Canon.Lemmas.SeibergWitten.VortexLine.ModelOrbits
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The flow from monopoles near vortices

For large perturbations there are monopoles near the vortices of a model. The spectral flow from a
gauge transform of such a monopole to large spinors is the degree of each pair near it, up to the
indices of the closed orbits and the turns of the pair along them.

## Main results

* `SeibergWitten.VortexLine.VortexModel.sub_eq_sum_turns`: degrees for different sections over the
  tubes.
* `SeibergWitten.VortexLine.VortexModel.eventually_flow_eq`: the flow.
-/

open EmbeddedContact Filter Manifold Manifold3 MeasureTheory MonopoleFloer Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.PlaneVortex
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten

/-- Sections near a vacuum can be joined by a segment without zeros. -/
theorem zero_notMem_segment {a b h x : ℍ[ℝ]} (hx : ‖x‖ = 1) (ha : ‖a * h - x‖ < 1)
    (hb : ‖b * h - x‖ < 1) : (0 : ℍ[ℝ]) ∉ segment ℝ a b := by
  rintro ⟨s, t, hs, ht, hst, h0⟩
  have h1 : (s • a + t • b) * h - x = s • (a * h - x) + t • (b * h - x) := by
    conv_lhs => rw [← one_smul ℝ x, ← hst, add_mul, smul_mul_assoc, smul_mul_assoc]
    module
  rw [h0, zero_mul, zero_sub] at h1
  have h2 := norm_add_le (s • (a * h - x)) (t • (b * h - x))
  rw [← h1, norm_neg, hx, norm_smul, norm_smul, Real.norm_of_nonneg hs,
    Real.norm_of_nonneg ht] at h2
  have h3 := mul_le_mul_of_nonneg_left (le_max_left ‖a * h - x‖ ‖b * h - x‖) hs
  have h4 := mul_le_mul_of_nonneg_left (le_max_right ‖a * h - x‖ ‖b * h - x‖) ht
  have h5 := add_le_add h3 h4
  rw [← add_mul, hst, one_mul] at h5
  exact ((h2.trans h5).trans_lt (max_lt ha hb)).false

section Near

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {ι : Type*} {T : ι → LinearTube e}
  {g : ℕ → ℂ → ℝ} {m : ι → ℕ}

/-- Off the tubes the part `α` of a monopole of the model is near the vacuum. -/
theorem VortexLine.VortexModel.norm_alphaPath_mul_turn_sub_le (M : VortexModel he u v T (1 / 2) g m)
    (hv : ∀ y, v y ⬝ᵥ v y = 1) {q a : ι → ℂ → ℂ} {C r : ℝ} (hr : 0 < r) {w : MonopoleFloer.Field Y}
    (hw : IsApproximate T (1 / 2) q a M.vacuum M.correction C (√r) (conjugateField he u M.turn w))
    {y : Y} (hy : ∀ i, y ∉ (T i).image ((T i).radius / 4)) :
    ‖alphaPath he u v (fun _ => (w.1, (√r)⁻¹ • w.2)) 0 y * M.turn y - M.vacuum.2 y‖ ≤
      C / √r := by
  have h0 : 0 < √r := Real.sqrt_pos.2 hr
  have h1 := (hw.norm_vacuum_le y hy).2
  rw [show √(2 * (1 / 2) : ℝ) = 1 by norm_num, mul_one] at h1
  have h2 : alphaPath he u v (fun _ => (w.1, (√r)⁻¹ • w.2)) 0 y * M.turn y =
      alphaPart (v y) (direction he M.field y)
        ((√r)⁻¹ • (conjugateField he u M.turn w).2 y) := by
    rw [← alphaPath_conjugateField M.normSq_turn M.imQ_direction y]
    exact congrArg (alphaPart _ _) (smul_mul_assoc (√r)⁻¹ (w.2 y) (M.turn y))
  rw [h2]
  refine (norm_alphaPart_sub_le (hv y) (dotProduct_direction_self he M.field (M.field_ne_zero y))
    (M.isVortexSet.isVacuum.imQ_mul y (notMem_iUnion_orbit hy))).trans ?_
  have h3 : (√r)⁻¹ • (conjugateField he u M.turn w).2 y - M.vacuum.2 y =
      (√r)⁻¹ • ((conjugateField he u M.turn w).2 y - √r • M.vacuum.2 y) := by
    rw [smul_sub, inv_smul_smul₀ h0.ne']
  rw [h3, norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_eq_div]
  gcongr

end Near

section Degree

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {ι : Type*} [Fintype ι]
  {T : ι → LinearTube e} {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {L : ℝ}
  {g : ℕ → ℂ → ℝ} {m : ι → ℕ}

/-- **Degrees near the vacuum of a model** for different sections over the tubes. -/
theorem VortexLine.VortexModel.sub_eq_sum_turns (hα : IsReebFrame o he α v) (hL : IsFlatBelow v L T)
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y))
    (hu0 : ∀ y, u y ≠ 0) (hT : ∀ i, (T i).IsAdapted he u v 0)
    (hg : ∀ d, IsRadialVortex (1 / 2) d (g d)) (M : VortexModel he u v T (1 / 2) g m)
    (hm : ∑ i, m i * (T i).period < L) {C Λ : ℝ} {w : ℝ → MonopoleFloer.Field Y}
    (hw : ∀ᶠ r in atTop, IsStationary he u (perturbation v 0 r) (w r) ∧
      IsApproximate T (1 / 2) (fun i => realConnection (g (m i)))
        (fun i z => z ^ m i * Real.exp (g (m i) z)) M.vacuum M.correction C (√r)
        (conjugateField he u M.turn (w r)) ∧
      |∫ y, (fun k => α y fun _ => e k y) ⬝ᵥ starCurvature he u (w r).1 y ∂frameVolume e| ≤ Λ)
    {A : Y → ℍ[ℝ]} (hA : ∀ y, (∀ i, y ∉ (T i).image ((T i).radius / 4)) →
      ‖A y * M.turn y - M.vacuum.2 y‖ < 1) {β β' : Y → ℍ[ℝ]}
    (hβ : SpinorFlow.IsTubeSection hα.orientedFrame T v (direction he u) β)
    (hβ' : SpinorFlow.IsTubeSection hα.orientedFrame T v (direction he u) β') {χ χ' : ι → ℤ}
    {k k' : ℝ} (hk : SpinorFlow.HasTubeDegree hα.orientedFrame T v (direction he u) β A χ k)
    (hk' : SpinorFlow.HasTubeDegree hα.orientedFrame T v (direction he u) β' A χ' k') :
    k' - k = (∑ i, m i * (χ' i - χ i) : ℤ) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hvs : IsStableField he v := ⟨hα.contMDiff, hα.dotProduct_self, hα.codifferential_eq_zero⟩
  have hT1 (i : ι) : ∀ y ∈ (T i).image (T i).radius, v y = ![1, 0, 0] := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hT i).field_eq p hp
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 (hw.and (eventually_gt_atTop 0))
  let r (n : ℕ) : ℝ := r₀ + n
  have hr : Tendsto r atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hr1 (n : ℕ) := hr₀ (r n) (by simp [r])
  have hsq (n : ℕ) : √(2 * (1 / 2) * √(r n) ^ 2) = √(r n) := by
    rw [Real.sq_sqrt (hr1 n).2.le]
    norm_num
  have h1 := SpinorFlow.eventually_sub_eq_sum_turns_of_isStationary hα hL hu hu0 hT hr
    (fun n => (hr1 n).2) (fun n => (hr1 n).1.1) hm (fun δ hδ hδ' => by
      obtain ⟨ε, ρ₀, hε, h1⟩ := M.exists_isNearOrbits (by norm_num) hg hu hu0 hvs hT hL.disjoint
        hδ hδ'
      obtain ⟨ρ₁, h2⟩ := exists_isNear_of_isApproximate (T := T) (x := M.vacuum)
        (fun i => isFramed_pow (by norm_num) (hg (m i)).contDiff (hg (m i)).isVortex)
        (fun i => (M.isVortexSet.isCorrection i).isDecaying) C hε
      filter_upwards [(Real.tendsto_sqrt_atTop.comp hr).eventually_ge_atTop ρ₀,
        (Real.tendsto_sqrt_atTop.comp hr).eventually_ge_atTop ρ₁] with n h3 h4
      refine h1 _ h3 (w (r n)) (h2 _ h4 _ (hr1 n).1.2.1) (fun _ => 1)
        (const_mem_gaugeGroup norm_one) _ ⟨(hr1 n).1.1.smooth.1,
          ((√(r n))⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp (hr1 n).1.1.smooth.2⟩
        fun y => ?_
      simp only [Function.comp_apply, hsq, gaugeField_one]
      simp) (fun n => (hr1 n).1.2.2) hβ hβ'
  obtain ⟨n, h2, h3⟩ := (h1.and (((tendsto_const_nhds (x := C)).div_atTop
    (Real.tendsto_sqrt_atTop.comp hr)).eventually_lt_const one_pos)).exists
  have h4 (y : Y) (hy : ∀ i, y ∉ (T i).image ((T i).radius / 4)) :=
    (M.norm_alphaPath_mul_turn_sub_le hα.dotProduct_self (hr1 n).2 (hr1 n).1.2.1 hy).trans_lt h3
  have h5 {β : Y → ℍ[ℝ]} (hβ : SpinorFlow.IsTubeSection hα.orientedFrame T v (direction he u) β)
      {χ : ι → ℤ} {k : ℝ}
      (h : SpinorFlow.HasTubeDegree hα.orientedFrame T v (direction he u) β A χ k) :=
    h.of_segment hT1 hL.disjoint hβ hn.continuous hn1
      (A' := alphaPath he u v (fun _ => ((w (r n)).1, (√(r n))⁻¹ • (w (r n)).2)) 0)
      ((isSmoothFunctionFamily_alphaPath hn hα.contMDiff ⟨(hr1 n).1.1.smooth.1.comp contMDiff_snd,
        ((√(r n))⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp
          ((hr1 n).1.1.smooth.2.comp contMDiff_snd)⟩).contMDiff 0).continuous
      (fun y => imQ_mul_alphaPart (hα.dotProduct_self y) (hn1 y)) fun y hy =>
        zero_notMem_segment (M.isVortexSet.isVacuum.norm_eq_one y (notMem_iUnion_orbit hy))
          (hA y hy) (h4 y hy)
  exact h2 _ _ _ _ (h5 hβ hk) (h5 hβ' hk')

end Degree

section Flow

variable (D : SliceDatum) {o : Manifold.Orientation (𝓡 3) D.Slice}
  {c₀ : MonopoleFloer.Field D.Slice} {α : (y : D.Slice) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {v : D.Slice → Fin 3 → ℝ} {ι : Type*} [Fintype ι] {T : ι → LinearTube D.frame} {L : ℝ}
  {g : ℕ → ℂ → ℝ} {m : ι → ℕ} {Φ : ι → ℝ → ℂ →L[ℝ] ℂ}

/-- **From the monopoles of a model to large spinors**: the flow in terms of the degree of a pair
near a gauge transform of the monopole. -/
theorem VortexLine.VortexModel.eventually_flow_eq (hq : D.perturbation = fun _ => c₀)
    (hα : IsReebFrame o D.isLocalFrameOn α v) (hL : IsFlatBelow v L T)
    (hT : ∀ i, (T i).IsAdapted D.isLocalFrameOn D.field v 0)
    (hg : ∀ d, IsRadialVortex (1 / 2) d (g d))
    (M : VortexModel D.isLocalFrameOn D.field v T (1 / 2) g m) (hm : ∑ i, m i * (T i).period < L)
    {C Λ : ℝ} {w : ℝ → MonopoleFloer.Field D.Slice}
    (hw : ∀ᶠ r in atTop, IsStationary D.isLocalFrameOn D.field (perturbation v 0 r) (w r) ∧
      IsApproximate T (1 / 2) (fun i => realConnection (g (m i)))
        (fun i z => z ^ m i * Real.exp (g (m i) z)) M.vacuum M.correction C (√r)
        (conjugateField D.isLocalFrameOn D.field M.turn (w r)) ∧
      |∫ y, (fun k => α y fun _ => D.frame k y) ⬝ᵥ
        starCurvature D.isLocalFrameOn D.field (w r).1 y ∂frameVolume D.frame| ≤ Λ)
    (hΦ0 : ∀ i, Φ i 0 = ContinuousLinearMap.id ℝ ℂ) (hΦ : ∀ i t z, HasDerivAt (fun s => Φ i s z)
      (VortexLine.flow ((T i).rotation t) ((T i).shear t) (Φ i t z)) t) :
    ∀ᶠ r in atTop, ∀ γ ∈ gaugeGroup D.Slice, ∀ ζ : MonopoleFloer.Field D.Slice,
      (∀ y, ‖ζ.2 y - (√r)⁻¹ • (gaugeField D.isLocalFrameOn D.field γ (w r)).2 y‖ ≤ 1 / 16) →
      ∀ β χ k, SpinorFlow.IsTubeSection hα.orientedFrame T v
        (direction D.isLocalFrameOn D.field) β →
      SpinorFlow.HasTubeDegree hα.orientedFrame T v (direction D.isLocalFrameOn D.field) β
        (alphaPath D.isLocalFrameOn D.field v (fun _ => ζ) 0) χ k →
      ∀ z, IsSmoothField z → (∀ y, z.2 y ≠ 0) → ∃ t₀ : ℝ, ∀ t ≥ t₀,
        (D.flow (gaugeField D.isLocalFrameOn D.field γ (w r)) (z.1, t • z.2) : ℝ) =
          k - SpinorFlow.spinorDegree hα.orientedFrame z.2 - (∑ i, (m i * χ i +
            ∑ k ∈ Finset.Icc 1 (m i), conleyZehnderIndex (Φ i) (k * (T i).period)) : ℤ) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := contMDiff_direction D.isLocalFrameOn D.field hu hu0
  have hn1 (y : D.Slice) := dotProduct_direction_self D.isLocalFrameOn D.field (hu0 y)
  have hT1 (i : ι) : ∀ y ∈ (T i).image (T i).radius, v y = ![1, 0, 0] := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hT i).field_eq p hp
  obtain ⟨ρ₀, hρ₀⟩ := SpinorFlow.exists_flow_gaugeField_eq D hq hα hL.disjoint (κ := 1 / 2)
    (by norm_num) M.contMDiff_field M.field_ne_zero M.contMDiff_turn M.normSq_turn M.imQ_direction
    M.isVortexSet hΦ0 hΦ (fun i k hk z hz => hL.eq_zero_of_apply_eq (hΦ0 i) (hΦ i)
      (Finset.mem_Icc.1 hk).1 hz) (fun A hA β β' χ χ' k k' hβ hβ' hk hk' =>
        M.sub_eq_sum_turns hα hL hu hu0 hT hg hm hw hA hβ hβ' hk hk') C
  filter_upwards [hw, Real.tendsto_sqrt_atTop.eventually_ge_atTop ρ₀, eventually_gt_atTop 0,
    ((tendsto_const_nhds (x := C)).div_atTop Real.tendsto_sqrt_atTop).eventually_lt_const
      (show (0 : ℝ) < 1 / 2 by norm_num)] with r hwr hr hr0 hCr γ hγ ζ hζ β χ k hβ hk z hz hz0
  let he := D.isLocalFrameOn
  let w' : MonopoleFloer.Field D.Slice := ((w r).1, (√r)⁻¹ • (w r).2)
  let A := alphaPath he D.field v (fun _ => w') 0
  have hAx (y : D.Slice) (hy : ∀ i, y ∉ (T i).image ((T i).radius / 4)) :
      ‖A y * M.turn y - M.vacuum.2 y‖ < 1 / 2 :=
    (M.norm_alphaPath_mul_turn_sub_le hα.dotProduct_self hr0 hwr.2.1 hy).trans_lt hCr
  have hws : IsSmoothField w' :=
    ⟨hwr.1.smooth.1, ((√r)⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hwr.1.smooth.2⟩
  have hα' {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) :
      Continuous (alphaPath he D.field v (fun _ => x) 0) :=
    ((isSmoothFunctionFamily_alphaPath hn hα.contMDiff
      ⟨hx.1.comp contMDiff_snd, hx.2.comp contMDiff_snd⟩).contMDiff 0).continuous
  have hA (y : D.Slice) : alphaPath he D.field v (fun _ => gaugeField he D.field γ w') 0 y =
      spinorSMul (direction he D.field y) (γ y) (A y) := alphaPath_gaugeField _ _ _
  refine hρ₀ (√r) hr (w r) hwr.2.1 γ hγ A (hα' hws)
    (fun y => imQ_mul_alphaPart (hα.dotProduct_self y) (hn1 y))
    (fun y hy => (hAx y hy).trans (by norm_num)) β χ k hβ
    (hk.of_segment hT1 hL.disjoint hβ hn.continuous hn1 ?_ (fun y => ?_) fun y hy => ?_) z hz hz0
  · simp only [← hA]
    exact hα' (isSmoothField_gaugeField hn hγ hws)
  · rw [← hA]
    exact imQ_mul_alphaPart (hα.dotProduct_self y) (hn1 y)
  · rw [← hA]
    set a := alphaPath he D.field v (fun _ => ζ) 0 y
    set b := alphaPath he D.field v (fun _ => gaugeField he D.field γ w') 0 y with hb
    have h1 : ‖a - b‖ ≤ 1 / 16 := by
      have h1 : a - b = alphaPart (v y) (direction he D.field y)
          (ζ.2 y - (√r)⁻¹ • (gaugeField he D.field γ (w r)).2 y) := by
        have h1 : (gaugeField he D.field γ w').2 y = (√r)⁻¹ • (gaugeField he D.field γ (w r)).2 y :=
          SeibergWitten.spinorSMul_smul _ _ _ _
        simp only [a, b, alphaPath, alphaPart, h1, mul_sub, sub_mul]
        module
      have h2 := norm_alphaPart_sub_le (hα.dotProduct_self y) (hn1 y) (ψ := 0)
        (φ := ζ.2 y - (√r)⁻¹ • (gaugeField he D.field γ (w r)).2 y) (by rw [mul_zero, zero_mul])
      rw [sub_zero, sub_zero, ← h1] at h2
      exact h2.trans (hζ y)
    have h2 : 1 / 2 < ‖b‖ := by
      rw [hb, hA, norm_spinorSMul (direction_sq_add_sq_add_sq he D.field (hu0 y)) (hγ.2 y)]
      have h2 := norm_sub_norm_le (M.vacuum.2 y) (A y * M.turn y)
      rw [norm_sub_rev, M.isVortexSet.isVacuum.norm_eq_one y (notMem_iUnion_orbit hy), norm_mul,
        ← Real.sqrt_sq (norm_nonneg (M.turn y)), sq, ← Quaternion.normSq_eq_norm_mul_self,
        M.normSq_turn, Real.sqrt_one, mul_one] at h2
      linarith [hAx y hy]
    have h3 : 0 < ‖b‖ := lt_of_le_of_lt (by norm_num) h2
    refine zero_notMem_segment (h := (‖b‖⁻¹ : ℝ)) (x := b * (‖b‖⁻¹ : ℝ)) ?_ ?_ (by simp)
    · rw [norm_mul, Quaternion.norm_coe, norm_inv, norm_norm, mul_inv_cancel₀ h3.ne']
    · rw [← sub_mul, norm_mul, Quaternion.norm_coe, norm_inv, norm_norm, ← div_eq_mul_inv,
        div_lt_one h3]
      exact h1.trans_lt (lt_of_le_of_lt (by norm_num) h2)

end Flow

end SeibergWitten
