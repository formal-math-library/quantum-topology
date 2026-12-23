/-
Graphs of holomorphic functions in the pages of a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HolomorphicBoxes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugSequence
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisChartExists
import Canon.Lemmas.SeibergWitten.VortexPosition.BoxChange
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartChange
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartOperator
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartUnion
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphChart

/-!
# Graphs in the pages

In a coordinate of the Heegaard surface a part of a holomorphic disc is the graph of a holomorphic
function. It is a holomorphic curve in the pages of the plug. If the frame of its normal directions
is complex linear in the surface, only the coefficient of order zero of the linearised equation
depends on it.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.exists_norm_pageChart_le`: coordinates of the pages.
* `SeibergWitten.HeegaardPlug.PlugField.exists_isSurfaceChart_graph`: graphs in the pages.
-/

open Complex EmbeddedContact Filter Metric Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexPosition SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

/-- The map to the pages, made narrower, in a coordinate of the surface. -/
def PlugField.pageChart (F : PlugField o ι a b c thin T L) (ε : ℝ)
    (κ : OpenPartialHomeomorph S ℂ) (x : ℂ × ℂ) : ℝ × M :=
  F.pageMap (ε + (1 - 2 * ε : ℝ) * x.1, κ.symm x.2)

/-- **Coordinates of the pages** near a point of the surface. -/
theorem PlugField.exists_norm_pageChart_le [T1Space S] (F : PlugField o ι a b c thin T L) {ε : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4))
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧ F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    {κ : OpenPartialHomeomorph S ℂ} (hκ : κ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {s₀ : ℂ}
    (hs : s₀ ∈ κ.target) (hc : κ.symm s₀ ≠ c.symm 0) :
    ∃ ρ > 0, ball s₀ ρ ⊆ κ.target ∧ IsComplexChart F.isFrame (fun _ => F.field)
      {x | x.1.re ∈ Ioo 0 1 ∧ x.2 ∈ ball s₀ ρ} (F.pageChart ε κ) (fun _ => I • .id ℝ (ℂ × ℂ)) ∧
      InjOn (F.pageChart ε κ) {x | x.1.re ∈ Ioo 0 1 ∧ x.2 ∈ ball s₀ ρ} ∧
      ∀ x₁ x₂ : ℝ, 0 < x₁ → x₂ < 1 → ∃ K, ∀ x : ℂ × ℂ, x.1.re ∈ Icc x₁ x₂ → x.2 ∈ ball s₀ ρ →
        ∀ w, let B := boxQuaternion F.isFrame (F.pageChart ε κ) x
          ‖w‖ ≤ K * ‖B w‖ ∧ ‖B w‖ ≤ K * ‖w‖ := by
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = 1 - 2 * ε := ⟨_, rfl⟩
  have hc₁0 : 0 < c₁ := by linarith [hε.2]
  -- the part of the pages where the structure is a product
  let U : Set (S × ℝ) := {x | x ∈ F.page.source ∧ x.2 ∈ Ioo (1 + ε) (2 - ε)}
  have hU : IsOpen U := F.page.open_source.inter (isOpen_Ioo.preimage continuous_snd)
  let V : Set (ℂ × ℂ) := {x | x.2 ∈ κ.target ∧ (κ.symm x.2, 2 - x.1.re) ∈ U}
  let Φ (x : ℂ × ℂ) : ℝ × M := F.pageMap (x.1, κ.symm x.2)
  have hΦ : IsBox (leftMul F.isFrame F.field) V Φ fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ) :=
    F.toExactField.isBox_discMap F.isSmoothChart_page (fun _ hx => hx.1)
      (fun q hq => (hF q hq.1 hq.2).1) (fun q hq => (hF q hq.1 hq.2).2) hκ
  have hV : IsOpen V := by
    have h1 : ContinuousOn (fun x : ℂ × ℂ => (κ.symm x.2, 2 - x.1.re)) (Prod.snd ⁻¹' κ.target) :=
      (κ.continuousOn_symm.comp continuousOn_snd fun _ hx => hx).prodMk (by fun_prop)
    exact h1.isOpen_inter_preimage (κ.open_target.preimage continuous_snd) hU
  let A : ℂ × ℂ →L[ℝ] ℂ × ℂ := (c₁ • ContinuousLinearMap.id ℝ ℂ).prodMap (.id ℝ ℂ)
  let H (x : ℂ × ℂ) : ℂ × ℂ := ((ε : ℂ), 0) + A x
  have hAa (x : ℂ × ℂ) : A x = (c₁ * x.1, x.2) := Prod.ext (by simp [A]) (by simp [A])
  have hH (x : ℂ × ℂ) : HasFDerivAt H A x := A.hasFDerivAt.const_add _
  have hHc : ContDiff ℝ ∞ H := contDiff_const.add A.contDiff
  have hHΦ : F.pageChart ε κ = fun x => Φ (H x) := funext fun x => by
    simp only [PlugField.pageChart, Φ, H, hAa, hc₁, Prod.fst_add, Prod.snd_add, zero_add]
  -- the disc
  obtain ⟨ρ, hρ, hρs⟩ : ∃ ρ > 0, closedBall s₀ ρ ⊆ κ.target ∩ κ.symm ⁻¹' {c.symm 0}ᶜ :=
    nhds_basis_closedBall.mem_iff.1 ((κ.symm.isOpen_inter_preimage
      isOpen_compl_singleton).mem_nhds ⟨hs, hc⟩)
  have hHV (x : ℂ × ℂ) (h1 : x.1.re ∈ Ioo 0 1) (h2 : x.2 ∈ closedBall s₀ ρ) : H x ∈ V := by
    obtain ⟨h3, h4⟩ := hρs h2
    have h5 : (H x).1.re = ε + c₁ * x.1.re := by simp [H, hAa]
    have h6 : (H x).2 = x.2 := by simp [H, hAa]
    have h7 : 2 - (H x).1.re ∈ Ioo (1 + ε) (2 - ε) := by
      have h7 := mul_pos hc₁0 h1.1
      have h8 := mul_pos hc₁0 (sub_pos.2 h1.2)
      rw [h5]
      constructor <;> linarith
    refine ⟨h6 ▸ h3, ?_, h7⟩
    rw [F.page_source]
    have h8 : 1 < 2 - (H x).1.re ∧ 2 - (H x).1.re < 2 := by
      constructor <;> linarith [h7.1, h7.2, hε.1]
    exact ⟨h6 ▸ h4, ⟨by linarith, by linarith⟩, fun h => absurd h h8.1.not_ge,
      fun h => absurd h h8.2.not_ge⟩
  have hO : IsOpen {x : ℂ × ℂ | x.1.re ∈ Ioo 0 1 ∧ x.2 ∈ ball s₀ ρ} :=
    ((isOpen_Ioo.preimage continuous_re).preimage continuous_fst).inter
      (isOpen_ball.preimage continuous_snd)
  have hOV : MapsTo H {x : ℂ × ℂ | x.1.re ∈ Ioo 0 1 ∧ x.2 ∈ ball s₀ ρ} V :=
    fun x hx => hHV x hx.1 (ball_subset_closedBall hx.2)
  have hΦc : IsComplexChart F.isFrame (fun _ => F.field) V Φ fun _ => I • .id ℝ (ℂ × ℂ) := by
    refine ⟨hV, hΦ.contMDiffOn, contDiffOn_const, fun x hx a => ?_⟩
    have h1 := (hΦ.contMDiffOn.contMDiffAt (hV.mem_nhds hx)).mdifferentiableAt (by simp)
    rw [← boxDeriv_eq_mfderiv h1, ← boxDeriv_eq_mfderiv h1]
    exact (hΦ.boxDeriv_apply x hx a).symm
  refine ⟨ρ, hρ, fun x hx => (hρs (ball_subset_closedBall hx)).1, ?_, ?_, fun x₁ x₂ h₁ h₂ => ?_⟩
  · rw [hHΦ]
    refine hΦc.comp hO hHc.contDiffOn hOV contDiffOn_const fun x hx a => ?_
    rw [(hH x).fderiv]
    exact Prod.ext (by simp [hAa]; ring) (by simp [hAa])
  · intro x hx y hy hxy
    rw [hHΦ] at hxy
    have h1 := hΦ.injOn (hOV hx) (hOV hy) hxy
    have h2 : A x = A y := add_left_cancel h1
    rw [hAa, hAa, Prod.mk.injEq] at h2
    exact Prod.ext (mul_left_cancel₀ (ofReal_ne_zero.2 hc₁0.ne') h2.1) h2.2
  · let Q : Set (ℂ × ℂ) := (fun t : ℝ × ℂ => H ((t.1 : ℂ), t.2)) '' (Icc x₁ x₂ ×ˢ closedBall s₀ ρ)
    have hQ : IsCompact Q := (isCompact_Icc.prod (isCompact_closedBall _ _)).image
      (hHc.continuous.comp (by fun_prop))
    have hQV : Q ⊆ V := by
      rintro _ ⟨t, ht, rfl⟩
      exact hHV _ (by simpa using ⟨h₁.trans_le ht.1.1, ht.1.2.trans_lt h₂⟩) ht.2
    obtain ⟨K₁, hK₁0, hK₁⟩ := exists_norm_le_boxQuaternion (he := F.isFrame) hΦ hV hQ hQV
    obtain ⟨K₂, hK₂⟩ := hQ.exists_bound_of_continuousOn (f := boxQuaternion F.isFrame Φ)
      ((continuousOn_boxQuaternion (he := F.isFrame) hV hΦ.contMDiffOn).mono hQV)
    refine ⟨2 * K₁ + K₂, fun x hx hxs w => ?_⟩
    have h3 : H ((x.1.re : ℂ), x.2) ∈ Q := ⟨(x.1.re, x.2), ⟨hx, ball_subset_closedBall hxs⟩, rfl⟩
    let ψ (y : ℂ × ℂ) : ℂ × ℂ := H y - ((c₁ * x.1.im : ℝ) * I, 0)
    have hψx : ψ x = H ((x.1.re : ℂ), x.2) := by
      refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [ψ, H, hAa]
    have hψ : HasFDerivAt ψ A x := (hH x).sub_const _
    have h4 : boxQuaternion F.isFrame (F.pageChart ε κ) x =
        (boxQuaternion F.isFrame Φ (H ((x.1.re : ℂ), x.2))).comp A := by
      have h5 := boxQuaternion_raise_comp (he := F.isFrame) (Φ := Φ) (ψ := ψ) (p := x)
        (c₁ * x.1.im) (by
          rw [hψx]
          exact (hΦ.contMDiffOn.contMDiffAt (hV.mem_nhds (hQV h3))).of_le (by simp))
        hψ.differentiableAt
      rw [hψ.fderiv, hψx] at h5
      rw [← h5]
      congr 1
      funext y
      rw [hHΦ]
      refine Prod.ext ?_ ?_
      · simp [Φ, ψ, PlugField.pageMap, discMap, raise]
        ring
      · simp [Φ, ψ, PlugField.pageMap, discMap, raise]
    intro B
    have h5 : B w = boxQuaternion F.isFrame Φ (H ((x.1.re : ℂ), x.2)) (A w) := by
      simp only [B, h4]
      rfl
    have h6 : ‖A w‖ ≤ ‖w‖ := by
      rw [hAa, Prod.norm_mk, Prod.norm_def, norm_mul, norm_real, Real.norm_of_nonneg hc₁0.le]
      refine max_le_max ?_ le_rfl
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hε.1])
    have h7 : ‖w‖ ≤ 2 * ‖A w‖ := by
      rw [hAa, Prod.norm_mk, Prod.norm_def, norm_mul, norm_real, Real.norm_of_nonneg hc₁0.le]
      refine max_le ?_ ?_
      · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) two_pos.le)
        nlinarith [norm_nonneg w.1, hε.2]
      · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) two_pos.le)
        linarith [norm_nonneg w.2]
    have h8 := hK₁ _ h3 (A w)
    have h9 := ContinuousLinearMap.le_of_opNorm_le _ (hK₂ _ h3) (A w)
    have h10 : 0 ≤ K₂ := (norm_nonneg _).trans (hK₂ _ h3)
    rw [h5]
    constructor
    · nlinarith [norm_nonneg (boxQuaternion F.isFrame Φ (H ((x.1.re : ℂ), x.2)) (A w))]
    · nlinarith [norm_nonneg w, norm_nonneg (A w)]

/-- **Graphs of holomorphic functions in the pages** are parts of holomorphic curves. The frame of
the normal directions is complex linear in the surface. -/
theorem PlugField.exists_isSurfaceChart_graph [T1Space S] (F : PlugField o ι a b c thin T L) {ε : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4))
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧ F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    {κ : OpenPartialHomeomorph S ℂ} (hκ : κ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {s₀ : ℂ}
    (hs : s₀ ∈ κ.target) (hc : κ.symm s₀ ≠ c.symm 0) {x₁ x₂ : ℝ} (h₁ : 0 < x₁) (h₂ : x₂ < 1)
    (C : ℝ) :
    ∃ ρ > 0, ∃ K : ℝ, ∀ {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → M → Fin 3 → ℝ}
      {U : Set ℂ} {f k : ℂ → ℂ}, IsOpen U → (∀ z ∈ U, z.re ∈ Icc x₁ x₂) →
      DifferentiableOn ℂ f U → (∀ z ∈ U, ‖f z - s₀‖ < ρ ∧ ‖deriv f z‖ ≤ 1) →
      ContDiffOn ℝ ∞ k U → (∀ z ∈ U, ‖k z‖ ≤ C ∧ 1 ≤ C * ‖k z‖) →
      (∀ z ∈ U, ∀ᶠ x in 𝓝 (F.pageChart ε κ (z, f z)),
        v x.1 x.2 = F.field x.2 ∧ ∀ i, e i x.2 = F.frame i x.2) →
      ∃ E : ℂ → ℂ →L[ℝ] ℍ[ℝ], IsSurfaceChart he v K U (fun z => F.pageChart ε κ (z, f z)) E
          (fun _ => .mul ℝ ℂ I) (fun _ => -.id ℝ ℂ)
          (fun z => .mul ℝ ℂ ((I * fderiv ℝ k z 1 - fderiv ℝ k z I) / k z)) ∧
        ∀ z ∈ U, MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F.pageChart ε κ) (z, f z) ∧
          ∀ y : ℂ, mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F.pageChart ε κ) (z, f z)
            ((0 : ℂ), k z * y) = tangentVector e (F.pageChart ε κ (z, f z)) (E z y) := by
  obtain ⟨ρ, hρ, hρs, hG, hGi, hK⟩ := F.exists_norm_pageChart_le hε hF hκ hs hc
  obtain ⟨K, hK⟩ := hK x₁ x₂ h₁ h₂
  refine ⟨ρ, hρ, K * (2 * |C| + 2), fun {e he v U f k} hU hU1 hf hfρ hk hkC hv => ?_⟩
  let O : Set (ℂ × ℂ) := {x | x.1.re ∈ Ioo 0 1 ∧ x.2 ∈ ball s₀ ρ}
  have hfO (z : ℂ) (hz : z ∈ U) : (z, f z) ∈ O :=
    ⟨⟨h₁.trans_le (hU1 z hz).1, (hU1 z hz).2.trans_lt h₂⟩, mem_ball_iff_norm.2 (hfρ z hz).1⟩
  -- the structure of the moving field near the curve
  let O' : Set (ℂ × ℂ) := O ∩ interior {x | let y := F.pageChart ε κ x
    v y.1 y.2 = F.field y.2 ∧ ∀ i, e i y.2 = F.frame i y.2}
  have hfO' (z : ℂ) (hz : z ∈ U) : (z, f z) ∈ O' := ⟨hfO z hz, mem_interior_iff_mem_nhds.2
    ((hG.contMDiffOn.contMDiffAt (hG.isOpen.mem_nhds (hfO z hz))).continuousAt.eventually
      (hv z hz))⟩
  have hG' : IsComplexChart he v O' (F.pageChart ε κ) fun _ => I • .id ℝ (ℂ × ℂ) := by
    refine ⟨hG.isOpen.inter isOpen_interior, hG.contMDiffOn.mono inter_subset_left,
      contDiffOn_const, fun x hx a => ?_⟩
    obtain ⟨h3, h4⟩ := interior_subset hx.2
    rw [Flat.leftMul_congr (he := F.isFrame) h4 (v := F.field) h3]
    exact hG.leftMul_apply x hx.1 a
  -- the derivatives
  have hfc : ContDiffOn ℝ ∞ f U := (hf.contDiffOn hU).restrict_scalars ℝ
  have hk0 (z : ℂ) (hz : z ∈ U) : k z ≠ 0 := fun h0 => by
    have h3 := (hkC z hz).2
    rw [h0, norm_zero, mul_zero] at h3
    exact absurd h3 (by norm_num)
  have hf' (z : ℂ) (hz : z ∈ U) (a : ℂ) : fderiv ℝ f z a = deriv f z * a := by
    have h3 := (hf.differentiableAt (hU.mem_nhds hz)).hasDerivAt.hasFDerivAt.restrictScalars ℝ
    rw [h3.fderiv]
    simp [mul_comm]
  have hkd (z : ℂ) (hz : z ∈ U) := ((hk.contDiffAt (hU.mem_nhds hz)).differentiableAt
    (by simp)).hasFDerivAt
  have hkd' (z : ℂ) (hz : z ∈ U) (a b : ℂ) :
      fderiv ℝ (ContinuousLinearMap.mul ℝ ℂ ∘ k) z a b = fderiv ℝ k z a * b := by
    rw [((ContinuousLinearMap.mul ℝ ℂ).hasFDerivAt.comp z (hkd z hz)).fderiv]
    rfl
  obtain ⟨J, hJ, hJ'⟩ := hG'.exists_graph hU hfc
    ((ContinuousLinearMap.mul ℝ ℂ).contDiff.comp_contDiffOn hk) fun z hz x y hxy =>
      mul_left_cancel₀ (hk0 z hz) hxy
  let ψ (x : ℂ × ℂ) : ℂ × ℂ := (x.1, f x.1 + k x.1 * x.2)
  have hψ0 (z : ℂ) : ψ (z, 0) = (z, f z) := by simp [ψ]
  have hψ (z : ℂ) (hz : z ∈ U) : DifferentiableAt ℝ ψ (z, 0) ∧
      ∀ a, fderiv ℝ ψ (z, 0) a = (a.1, deriv f z * a.1 + k z * a.2) := by
    have h3 : HasFDerivAt (fun x : ℂ × ℂ => f x.1) _ (z, 0) :=
      HasFDerivAt.comp (g := f) (z, 0) ((hfc.contDiffAt (hU.mem_nhds hz)).differentiableAt
        (by simp)).hasFDerivAt hasFDerivAt_fst
    have h4 : HasFDerivAt (fun x : ℂ × ℂ => k x.1) _ (z, 0) :=
      HasFDerivAt.comp (g := k) (z, 0) (hkd z hz) hasFDerivAt_fst
    have h5 : HasFDerivAt ψ _ (z, 0) := hasFDerivAt_fst.prodMk (h3.add (h4.mul hasFDerivAt_snd))
    refine ⟨h5.differentiableAt, fun a => ?_⟩
    rw [h5.fderiv]
    refine Prod.ext ?_ ?_ <;> simp [hf' z hz]
  let Ψ (x : ℂ × ℂ) : ℝ × M := F.pageChart ε κ (ψ x)
  have hGd (z : ℂ) (hz : z ∈ U) :
      ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (F.pageChart ε κ) (z, f z) :=
    hG.contMDiffOn.contMDiffAt (hG.isOpen.mem_nhds (hfO z hz))
  have hB (z : ℂ) (hz : z ∈ U) (a : ℂ × ℂ) : boxQuaternion he Ψ (z, 0) a =
      boxQuaternion he (F.pageChart ε κ) (z, f z) (a.1, deriv f z * a.1 + k z * a.2) := by
    have h4 := boxQuaternion_comp (he := he) (g := ψ) (p := (z, 0)) (Φ := F.pageChart ε κ)
      (by rw [hψ0]; exact (hGd z hz).of_le (by simp)) (hψ z hz).1
    rw [h4, ContinuousLinearMap.comp_apply, (hψ z hz).2, hψ0]
  have hBF (z : ℂ) (hz : z ∈ U) (a : ℂ × ℂ) : boxQuaternion he (F.pageChart ε κ) (z, f z) a =
      boxQuaternion F.isFrame (F.pageChart ε κ) (z, f z) a := by
    refine injective_tangentVector he (p := F.pageChart ε κ (z, f z)) ?_
    rw [tangentVector_boxQuaternion, ← tangentVector_boxQuaternion (he := F.isFrame)]
    simp only [tangentVector, (interior_subset (hfO' z hz).2).2]
    rfl
  have hΨi : InjOn (fun z => Ψ (z, 0)) U := fun z hz z' hz' h => by
    have h3 : F.pageChart ε κ (z, f z) = F.pageChart ε κ (z', f z') := by
      rw [← hψ0, ← hψ0]
      exact h
    exact congrArg Prod.fst (hGi (hfO z hz) (hfO z' hz') h3)
  have hΨK (z : ℂ) (hz : z ∈ U) (a : ℂ × ℂ) :
      ‖a‖ ≤ K * (2 * |C| + 2) * ‖boxQuaternion he Ψ (z, 0) a‖ ∧
        ‖boxQuaternion he Ψ (z, 0) a‖ ≤ K * (2 * |C| + 2) * ‖a‖ := by
    obtain ⟨D, hD⟩ : ∃ D : ℂ × ℂ, D = (a.1, deriv f z * a.1 + k z * a.2) := ⟨_, rfl⟩
    rw [hB z hz, ← hD, hBF z hz]
    obtain ⟨h3, h4⟩ := hK (z, f z) (hU1 z hz) (hfO z hz).2 D
    have hK0 : 0 ≤ K := by
      have h5 := (hK (z, f z) (hU1 z hz) (hfO z hz).2 (1, 0)).1
      by_contra h6
      have h7 : ‖((1 : ℂ), (0 : ℂ))‖ = 1 := by simp [Prod.norm_mk]
      rw [h7] at h5
      exact absurd (h5.trans (mul_nonpos_of_nonpos_of_nonneg (not_le.1 h6).le (norm_nonneg _)))
        (by norm_num)
    obtain ⟨h5, h6⟩ := hkC z hz
    have h7 : ‖deriv f z * a.1‖ ≤ ‖a.1‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hfρ z hz).2
    have h8 : ‖a.1‖ ≤ ‖D‖ := by
      rw [hD]
      exact norm_fst_le (a.1, deriv f z * a.1 + k z * a.2)
    have h9 : ‖a‖ ≤ (2 * |C| + 2) * ‖D‖ := by
      refine max_le (by nlinarith [abs_nonneg C, norm_nonneg D]) ?_
      have h10 : ‖k z * a.2‖ ≤ 2 * ‖D‖ := by
        have h10 : k z * a.2 = D.2 - deriv f z * a.1 := by
          rw [hD]
          ring
        rw [h10]
        linarith [norm_sub_le D.2 (deriv f z * a.1), norm_snd_le D]
      rw [norm_mul] at h10
      have h11 := mul_le_mul_of_nonneg_right h6 (norm_nonneg a.2)
      have h12 := mul_le_mul_of_nonneg_left h10 (abs_nonneg C)
      nlinarith [le_abs_self C, norm_nonneg D, mul_nonneg (norm_nonneg (k z)) (norm_nonneg a.2)]
    have h10 : ‖D‖ ≤ (2 * |C| + 2) * ‖a‖ := by
      have h11 := norm_fst_le a
      have h12 := norm_snd_le a
      rw [hD]
      refine max_le (by nlinarith [abs_nonneg C, norm_nonneg a]) ((norm_add_le _ _).trans ?_)
      rw [norm_mul (k z)]
      have h13 := mul_le_mul (h5.trans (le_abs_self C)) h12 (norm_nonneg _) (abs_nonneg C)
      nlinarith [mul_nonneg (abs_nonneg C) (norm_nonneg a), norm_nonneg a]
    have h11 : 0 ≤ 2 * |C| + 2 := by positivity
    constructor
    · calc ‖a‖ ≤ (2 * |C| + 2) * ‖D‖ := h9
        _ ≤ _ := (mul_le_mul_of_nonneg_left h3 h11).trans_eq (by ring)
    · exact h4.trans ((mul_le_mul_of_nonneg_left h10 hK0).trans_eq (by ring))
  have hE := hJ.isSurfaceChart (K := K * (2 * |C| + 2)) hU (fun z hz => by
      refine ⟨hz, ?_⟩
      simpa using hfO' z hz) hΨi hΨK
  refine ⟨_, hE.congr fun x hx => ⟨?_, rfl, ?_, ?_, ?_⟩, fun z hz =>
    ⟨(hGd z hz).mdifferentiableAt (by simp), fun y => ?_⟩⟩
  · simp
  · ext1 b
    obtain ⟨h3, -, -⟩ := hJ' x hx (hfO' x hx) b
    simp at h3
    refine mul_left_cancel₀ (hk0 x hx) (Eq.trans ?_ h3.symm)
    simp
    ring
  · ext1 b
    obtain ⟨-, h3, -⟩ := hJ' x hx (hfO' x hx) b
    rw [h3]
    simp
  · ext1 b
    obtain ⟨-, -, h3⟩ := hJ' x hx (hfO' x hx) b
    simp [hkd' x hx] at h3
    have := hk0 x hx
    refine mul_left_cancel₀ this (Eq.trans ?_ h3.symm)
    simp
    field_simp
  · have h4 : boxQuaternion he Ψ (z, 0) (0, y) =
        boxQuaternion he (F.pageChart ε κ) (z, f z) (0, k z * y) := by
      rw [hB z hz]
      simp
    refine (boxDeriv_eq_mfderiv ((hGd z hz).mdifferentiableAt (by simp)) _).symm.trans
      ((tangentVector_boxQuaternion (he := he) _ _ _).symm.trans ?_)
    rw [← h4]
    rfl

end SeibergWitten.HeegaardPlug
