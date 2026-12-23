/-
Coordinates on the surfaces of holomorphic discs in the product of the line and a three-manifold.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetChart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShortLines
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisChartExists
import Canon.Lemmas.SeibergWitten.VortexPosition.BoxChange
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartOperator

/-!
# Charts of the pages

The points of the tuples of a holomorphic disc give a holomorphic curve between the pages of a plug.
Coordinates along these points are coordinates of the curve, also if the strip is made narrower.
Lengths in the coordinates and in the product agree up to a factor that does not depend on the width
of the strip.

## Main results

* `SeibergWitten.HeegaardPlug.IsSheetChart.isComplexChart`: coordinates of the product.
* `SeibergWitten.HeegaardPlug.IsSheetChart.exists_isSurfaceChart_of_isCompact`: coordinates of the
  curve.
-/

open Complex EmbeddedContact Filter Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexPosition SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The derivative of the map that makes the strip narrower. -/
def narrowDeriv (ε μ : ℝ) : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
  (1 - 2 * ε + 2 * μ) • (ContinuousLinearMap.inl ℝ ℂ ℂ ∘L .fst ℝ ℂ ℂ) + .inr ℝ ℂ ℂ ∘L .snd ℝ ℂ ℂ

theorem narrowDeriv_apply (ε μ : ℝ) (a : ℂ × ℂ) :
    narrowDeriv ε μ a = ((1 - 2 * ε + 2 * μ) • a.1, a.2) := by
  simp [narrowDeriv]

theorem hasMFDerivAt_narrowPoint (ε μ : ℝ) (q : ℂ × S) :
    HasMFDerivAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (narrowPoint ε μ) q
      (narrowDeriv ε μ) := by
  have h₁ : HasMFDerivAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) (Prod.fst : ℂ × S → ℂ) q
    (.fst ℝ ℂ ℂ) := hasMFDerivAt_fst _
  have h₂ : HasMFDerivAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) (Prod.snd : ℂ × S → S) q
    (.snd ℝ ℂ ℂ) := hasMFDerivAt_snd _
  have h₃ : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (fun ζ : ℂ => ((ε - μ : ℝ) : ℂ) + (1 - 2 * ε + 2 * μ : ℝ) * ζ) q.1
      ((1 - 2 * ε + 2 * μ : ℝ) • ContinuousLinearMap.id ℝ ℂ) := by
    have h₄ := (((ContinuousLinearMap.id ℝ ℂ).hasFDerivAt (x := q.1)).const_smul
      (1 - 2 * ε + 2 * μ : ℝ)).const_add ((ε - μ : ℝ) : ℂ)
    refine HasFDerivAt.hasMFDerivAt (h₄.congr_of_eventuallyEq (.of_forall fun ζ => ?_))
    simp
  exact ((h₃.comp q h₁).prodMk h₂).congr_mfderiv
    (ContinuousLinearMap.ext fun a : ℂ × ℂ => (narrowDeriv_apply ε μ a).symm)

theorem contMDiff_narrowPoint (ε μ : ℝ) : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
    (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (narrowPoint (S := S) ε μ) := by
  have h₃ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (fun ζ : ℂ => ((ε - μ : ℝ) : ℂ) + (1 - 2 * ε + 2 * μ : ℝ) * ζ) :=
    (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff
  exact (h₃.comp contMDiff_fst).prodMk contMDiff_snd

theorem contMDiffAt_discMap {h : S → ℝ} {f : S × ℝ → M} {q : ℂ × S}
    (hh : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ h q.2)
    (hf : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f (q.2, 2 - q.1.re)) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (discMap h f) q := by
  have h₂ : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ im q.1 := imCLM.contDiff.contMDiff.contMDiffAt
  have h₃ : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun ζ => 2 - re ζ) q.1 :=
    (contDiff_const.sub reCLM.contDiff).contMDiff.contMDiffAt
  exact (((h₂.comp q contMDiffAt_fst).sub (hh.comp q contMDiffAt_snd)).prodMk
      (hf.comp q (contMDiffAt_snd.prodMk
        (ContMDiffAt.comp q (g := fun ζ : ℂ => 2 - ζ.re) h₃ contMDiffAt_fst))))

variable [IsManifold (𝓡 3) ∞ M] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  (F : PlugField o ι a b c thin T L) {ε μ : ℝ} {G₀ : ℂ × ℂ → ℂ × S} {x₀ : ℂ × ℂ}

/-- The derivative of coordinates along the points of a disc. -/
theorem PlugField.hasMFDerivAt_pageMap
    (hG : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) G₀ x₀)
    (hF : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) F.pageMap
      (narrowPoint ε μ (G₀ x₀))) :
    HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun x => F.pageMap (narrowPoint ε μ (G₀ x))) x₀
      ((mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) F.pageMap
        (narrowPoint ε μ (G₀ x₀))).comp ((narrowDeriv ε μ).comp
          (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) G₀ x₀))) :=
  hF.hasMFDerivAt.comp x₀ ((hasMFDerivAt_narrowPoint ε μ (G₀ x₀)).comp x₀ hG.hasMFDerivAt)

/-- Near a point, lengths in coordinates along the points of a disc agree with those in the product
up to a factor which does not depend on the width of the strip. -/
private theorem exists_eventually_norm_le [IsManifold 𝓘(ℂ) ω S]
    (hG : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ G₀ x₀)
    (hi : Function.Injective (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) G₀ x₀))
    {U : Set (S × ℝ)} (hU : IsOpen U) (hUs : U ⊆ F.page.source)
    (hUp : ∀ q ∈ U, F.toExactField.IsProductAt F.height F.page q ∧
      F.field (F.page q) ⬝ᵥ F.field (F.page q) = 1) {m : ℝ}
    (hm : 1 - 2 * ε + 2 * m ≠ 0)
    (h₀ : ((G₀ x₀).2, 2 - (narrowPoint ε m (G₀ x₀)).1.re) ∈ U) :
    ∃ K : ℝ, ∀ᶠ y : ℝ × ℂ × ℂ in 𝓝 (m, x₀), ∀ w : ℂ × ℂ,
      let B := boxQuaternion F.isFrame (fun x => F.pageMap (narrowPoint ε y.1 (G₀ x))) y.2
      ‖w‖ ≤ K * ‖B w‖ ∧ ‖B w‖ ≤ K * ‖w‖ := by
  let κ := chartAt ℂ (G₀ x₀).2
  have hκ : κ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := IsManifold.chart_mem_maximalAtlas _
  have hκ₀ : (G₀ x₀).2 ∈ κ.source := mem_chart_source ℂ _
  let V : Set (ℂ × ℂ) := {x | x.2 ∈ κ.target ∧ (κ.symm x.2, 2 - x.1.re) ∈ U}
  let Φ (x : ℂ × ℂ) : ℝ × M := F.pageMap (x.1, κ.symm x.2)
  have hΦ : IsBox (leftMul F.isFrame F.field) V Φ fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ) :=
    F.toExactField.isBox_discMap F.isSmoothChart_page hUs (fun q hq => (hUp q hq).1)
      (fun q hq => (hUp q hq).2) hκ
  have hV : IsOpen V := by
    have h1 : ContinuousOn (fun x : ℂ × ℂ => (κ.symm x.2, 2 - x.1.re)) (Prod.snd ⁻¹' κ.target) :=
      (κ.continuousOn_symm.comp continuousOn_snd fun _ hx => hx).prodMk (by fun_prop)
    exact h1.isOpen_inter_preimage (κ.open_target.preimage continuous_snd) hU
  let f (x : ℂ × ℂ) : ℂ × ℂ := ((G₀ x).1, κ (G₀ x).2)
  have hf : ContDiffAt ℝ ∞ f x₀ := by
    have h1 := (contMDiffOn_of_mem_maximalAtlas hκ).contMDiffAt (κ.open_source.mem_nhds hκ₀)
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ κ (G₀ x₀).2 :=
      ⟨h1.1, (h1.2.restrict_scalars ℝ).of_le le_top⟩
    exact (contMDiffAt_iff_contDiffAt.1 hG.fst).prodMk
      (contMDiffAt_iff_contDiffAt.1 (h2.comp x₀ hG.snd))
  let θ (y : ℝ × ℂ × ℂ) : ℂ × ℂ :=
    (((ε - y.1 : ℝ) : ℂ) + (1 - 2 * ε + 2 * y.1 : ℝ) * (f y.2).1, (f y.2).2)
  have hθ : ContinuousAt θ (m, x₀) := by
    have h1 : ContinuousAt (fun y : ℝ × ℂ × ℂ => f y.2) (m, x₀) :=
      ContinuousAt.comp (g := f) hf.continuousAt continuousAt_snd
    exact ((by fun_prop : Continuous fun y : ℝ × ℂ × ℂ => ((ε - y.1 : ℝ) : ℂ)).continuousAt.add
      ((by fun_prop : Continuous fun y : ℝ × ℂ × ℂ =>
        ((1 - 2 * ε + 2 * y.1 : ℝ) : ℂ)).continuousAt.mul h1.fst)).prodMk h1.snd
  have hθV : θ (m, x₀) ∈ V := by
    refine ⟨κ.map_source hκ₀, ?_⟩
    change (κ.symm (κ (G₀ x₀).2), _) ∈ U
    rwa [κ.left_inv hκ₀]
  let B (y : ℝ × ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℍ[ℝ] :=
    boxQuaternion F.isFrame (fun x => F.pageMap (narrowPoint ε y.1 (G₀ x))) y.2
  have hB : ∀ᶠ y in 𝓝 (m, x₀), boxQuaternion F.isFrame Φ (θ y) ∘L narrowDeriv ε y.1 ∘L
      fderiv ℝ f y.2 = B y := by
    have h1 : ∀ᶠ x in 𝓝 x₀, (G₀ x).2 ∈ κ.source :=
      hG.continuousAt.snd.eventually_mem (κ.open_source.mem_nhds hκ₀)
    have h2 : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ f x := by
      filter_upwards [(hf.of_le (m := 1) (by simp)).eventually (by simp)] with x hx
        using hx.differentiableAt (by simp)
    filter_upwards [hθ.eventually_mem (hV.mem_nhds hθV),
      continuousAt_snd.eventually h1.eventually_nhds, continuousAt_snd.eventually h2]
      with y hyV hy hyf
    have h3 : HasFDerivAt (fun x => θ (y.1, x)) (narrowDeriv ε y.1 ∘L fderiv ℝ f y.2) y.2 := by
      refine (((narrowDeriv ε y.1).hasFDerivAt.comp y.2 hyf.hasFDerivAt).const_add
        ((((ε - y.1 : ℝ) : ℂ), 0) : ℂ × ℂ)).congr_of_eventuallyEq (.of_forall fun x => ?_)
      simp [θ, narrowDeriv_apply]
    have h4 := boxQuaternion_comp (he := F.isFrame) (g := fun x => θ (y.1, x)) (p := y.2)
      ((hΦ.contMDiffOn.contMDiffAt (hV.mem_nhds hyV)).of_le (by simp)) h3.differentiableAt
    rw [h3.fderiv] at h4
    refine h4.symm.trans (boxQuaternion_congr (hy.mono fun x hx => ?_))
    change F.pageMap (_, κ.symm (κ (G₀ x).2)) = _
    rw [κ.left_inv hx]
    rfl
  have hpage (q : S × ℝ) (hq : q ∈ U) : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ F.page q :=
    F.isSmoothChart_page.contMDiffOn.contMDiffAt (F.page.open_source.mem_nhds (hUs hq))
  have hBc : ContinuousAt B (m, x₀) := by
    refine ContinuousAt.congr ?_ hB
    have h1 : ContinuousAt (fun y => boxQuaternion F.isFrame Φ (θ y)) (m, x₀) :=
      ContinuousAt.comp (g := boxQuaternion F.isFrame Φ) ((continuousOn_boxQuaternion hV
        hΦ.contMDiffOn).continuousAt (hV.mem_nhds hθV)) hθ
    have h2 : Continuous fun y : ℝ × ℂ × ℂ => narrowDeriv ε y.1 := by
      unfold narrowDeriv
      fun_prop
    have h3 : ContinuousAt (fun y : ℝ × ℂ × ℂ => fderiv ℝ f y.2) (m, x₀) :=
      ContinuousAt.comp (g := fderiv ℝ f) (hf.fderiv_right (m := 0) (by simp)).continuousAt
        continuousAt_snd
    exact h1.clm_comp (h2.continuousAt.clm_comp h3)
  have hB₀ : (B (m, x₀)).IsInvertible := by
    refine isInvertible_boxQuaternion _ ?_
    have h1 := (hUp _ h₀).1.contMDiffAt
    have h2 : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) F.pageMap
        (narrowPoint ε m (G₀ x₀)) :=
      (contMDiffAt_discMap (q := narrowPoint ε m (G₀ x₀)) h1 (hpage _ h₀)).mdifferentiableAt
        (by simp)
    rw [boxDeriv_eq (F.hasMFDerivAt_pageMap (hG.mdifferentiableAt (by simp)) h2)]
    have h3 : Function.Injective (narrowDeriv ε m) := by
      intro a b hab
      simp only [narrowDeriv_apply, Prod.mk.injEq] at hab
      exact Prod.ext (smul_right_injective ℂ hm hab.1)
        hab.2
    have hpi : F.page.MDifferentiable (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) :=
      ⟨F.isSmoothChart_page.contMDiffOn.mdifferentiableOn (by simp),
        F.isSmoothChart_page.contMDiffOn_symm.mdifferentiableOn (by simp)⟩
    exact (injective_mfderiv_discMap (h1.mdifferentiableAt (by simp))
      ((hpage _ h₀).mdifferentiableAt (by simp)) (hpi.mfderiv_injective (hUs h₀))).comp (h3.comp hi)
  set C := ‖(B (m, x₀)).inverse‖ + 1
  have hC : 0 < C := by positivity
  refine ⟨2 * C + ‖B (m, x₀)‖ + (2 * C)⁻¹, ?_⟩
  have h0 : Tendsto (fun y => ‖B y - B (m, x₀)‖) (𝓝 (m, x₀)) (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero (f := B)).1 hBc
  filter_upwards [h0.eventually_lt_const (by positivity : 0 < (2 * C)⁻¹)] with y hy w
  have h1 : ‖B y w - B (m, x₀) w‖ ≤ (2 * C)⁻¹ * ‖w‖ := (B y - B (m, x₀)).le_of_opNorm_le hy.le w
  have h2 : ‖w‖ ≤ C * ‖B (m, x₀) w‖ := by
    have h2 := (B (m, x₀)).inverse.le_of_opNorm_le (c := C) (by simp [C]) (B (m, x₀) w)
    rwa [hB₀.inverse_apply_self] at h2
  have h3 := (B (m, x₀)).le_opNorm w
  have h4 : C * ((2 * C)⁻¹ * ‖w‖) = ‖w‖ / 2 := by field_simp
  have h5 := norm_sub_norm_le (B (m, x₀) w) (B y w)
  have h6 := norm_sub_norm_le (B y w) (B (m, x₀) w)
  rw [norm_sub_rev] at h5
  constructor
  · change ‖w‖ ≤ _ * ‖B y w‖
    have h7 : ‖w‖ ≤ C * (‖B y w‖ + (2 * C)⁻¹ * ‖w‖) :=
      h2.trans (mul_le_mul_of_nonneg_left (by linarith) hC.le)
    have h8 : 0 ≤ (‖B (m, x₀)‖ + (2 * C)⁻¹) * ‖B y w‖ := by positivity
    nlinarith
  · change ‖B y w‖ ≤ _ * ‖w‖
    have h8 : 0 ≤ 2 * C * ‖w‖ := by positivity
    nlinarith

variable {q : ℂ → SymmetricProductSpace S g} {N₀ : Set (ℂ × ℂ)} {J₀ : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}

/-- **Coordinates along the points of a disc** are coordinates of the product of the line and the
three-manifold, for each moving field that is equal to the field of the plug there. -/
theorem IsSheetChart.isComplexChart (h : IsSheetChart q N₀ G₀ J₀) (hε : 0 < ε)
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧ F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → M → Fin 3 → ℝ}
    (hev : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → ∀ k,
      e k (F.page x) = F.frame k (F.page x) ∧ ∀ t, v t (F.page x) = F.field (F.page x)) :
    IsComplexChart he v {x | x ∈ N₀ ∧ (narrowPoint ε μ (G₀ x)).1.re ∈ Ioo ε (1 - ε) ∧
      (G₀ x).2 ≠ c.symm 0} (fun x => F.pageMap (narrowPoint ε μ (G₀ x))) J₀ := by
  let s (x : ℂ × ℂ) : S × ℝ := ((G₀ x).2, 2 - (narrowPoint ε μ (G₀ x)).1.re)
  let D := {x | x ∈ N₀ ∧ (narrowPoint ε μ (G₀ x)).1.re ∈ Ioo ε (1 - ε) ∧ (G₀ x).2 ≠ c.symm 0}
  have hs {x : ℂ × ℂ} (hx : x ∈ D) : s x ∈ F.page.source ∧ (s x).2 ∈ Ioo (1 + ε) (2 - ε) := by
    have h₁ : (s x).2 ∈ Ioo (1 + ε) (2 - ε) := ⟨by linarith [hx.2.1.2], by linarith [hx.2.1.1]⟩
    exact ⟨PlugField.mem_page_source_of_mem_Ioo hx.2.2
      ⟨by linarith [h₁.1], by linarith [h₁.2]⟩, h₁⟩
  have hG {x : ℂ × ℂ} (hx : x ∈ N₀) : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ G₀ x :=
    h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hx)
  have hp {x : ℂ × ℂ} (hx : x ∈ D) : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ F.page (s x) :=
    F.isSmoothChart_page.contMDiffOn.contMDiffAt (F.page.open_source.mem_nhds (hs hx).1)
  have hm {x : ℂ × ℂ} (hx : x ∈ D) : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ F.pageMap (narrowPoint ε μ (G₀ x)) :=
    contMDiffAt_discMap (q := narrowPoint ε μ (G₀ x)) (hF _ (hs hx).1 (hs hx).2).1.contMDiffAt
      (hp hx)
  refine ⟨isOpen_iff_eventually.2 fun x hx => ?_, fun x hx => ((hm hx).comp x
    ((contMDiff_narrowPoint ε μ).contMDiffAt.comp x (hG hx.1))).contMDiffWithinAt,
    h.contDiffOn.mono fun x hx => hx.1, fun x hx a => ?_⟩
  · have h₁ := (contMDiff_narrowPoint (S := S) ε μ).continuous.continuousAt.comp
      (hG hx.1).continuousAt
    have h₂ : ContinuousAt s x := (hG hx.1).continuousAt.snd.prodMk
      (continuousAt_const.sub (continuous_re.continuousAt.comp h₁.fst))
    filter_upwards [h.isOpen.mem_nhds hx.1, h₂.eventually_mem ((F.page.open_source.inter
      (isOpen_Ioo.preimage continuous_snd)).mem_nhds (hs hx))] with y hy hys
    exact ⟨hy, ⟨by linarith [hys.2.2], by linarith [hys.2.1]⟩, (F.page_source ▸ hys.1).1⟩
  · obtain ⟨h₁, h₂⟩ := hF _ (hs hx).1 (hs hx).2
    have h₃ (k : Fin 3) : e k (F.pageMap (narrowPoint ε μ (G₀ x))).2 =
        F.frame k (F.pageMap (narrowPoint ε μ (G₀ x))).2 ∧ ∀ t,
          v t (F.pageMap (narrowPoint ε μ (G₀ x))).2 =
            F.field (F.pageMap (narrowPoint ε μ (G₀ x))).2 := hev _ (hs hx).1 (hs hx).2 k
    rw [Flat.leftMul_congr (he := F.isFrame) (fun k => (h₃ k).1) ((h₃ 0).2 _),
      (F.hasMFDerivAt_pageMap ((hG hx.1).mdifferentiableAt (by simp))
        ((hm hx).mdifferentiableAt (by simp))).mfderiv]
    refine (h₁.leftMul_mfderiv ((hp hx).mdifferentiableAt (by simp)) h₂ _).trans
      (congrArg (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) F.pageMap
        (narrowPoint ε μ (G₀ x))) ?_)
    refine Eq.trans ?_ (congrArg (narrowDeriv ε μ) (h.smul_mfderiv x hx.1 a).symm)
    rw [narrowDeriv_apply]
    refine (congrArg (I • ·) (narrowDeriv_apply ε μ _)).trans ?_
    exact Prod.ext (smul_comm _ _ _) rfl

/-- **Charts of the pages**: coordinates along the points of a disc are coordinates of its surface.
The constant is the same for all pairs of a width and a point in a compact set. -/
theorem IsSheetChart.exists_isSurfaceChart_of_isCompact [IsManifold 𝓘(ℂ) ω S]
    (h : IsSheetChart q N₀ G₀ J₀) (hε : ε ∈ Ioc 0 (1 / 4)) {Q : Set (ℝ × ℂ)} (hQ : IsCompact Q)
    (hQN : ∀ y ∈ Q, 0 ≤ y.1 ∧ (y.2, 0) ∈ N₀ ∧
      (narrowPoint ε y.1 (G₀ (y.2, 0))).1.re ∈ Ioo ε (1 - ε) ∧ (G₀ (y.2, 0)).2 ≠ c.symm 0)
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {μ : ℝ} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → M → Fin 3 → ℝ},
      (∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → ∀ k,
        e k (F.page x) = F.frame k (F.page x) ∧ ∀ t, v t (F.page x) = F.field (F.page x)) →
      let G₁ x := F.pageMap (narrowPoint ε μ (G₀ x))
      IsSurfaceChart he v K (interior {z | (μ, z) ∈ Q}) (fun z => G₁ (z, 0))
        (fun z => (boxQuaternion he G₁ (z, 0)).comp (.inr ℝ ℂ ℂ))
        (curveLead J₀) (curveTurn J₀) (curveTerm J₀) := by
  -- the part of the pages where the structure is a product
  let U : Set (S × ℝ) := {x | x ∈ F.page.source ∧ x.2 ∈ Ioo (1 + ε) (2 - ε)}
  have hU : IsOpen U := F.page.open_source.inter (isOpen_Ioo.preimage continuous_snd)
  have hQU (y : ℝ × ℂ) (hy : y ∈ Q) :
      ((G₀ (y.2, 0)).2, 2 - (narrowPoint ε y.1 (G₀ (y.2, 0))).1.re) ∈ U := by
    obtain ⟨-, -, h₁, h₂⟩ := hQN y hy
    have h₃ : 2 - (narrowPoint ε y.1 (G₀ (y.2, 0))).1.re ∈ Ioo (1 + ε) (2 - ε) :=
      ⟨by linarith [h₁.2], by linarith [h₁.1]⟩
    exact ⟨PlugField.mem_page_source_of_mem_Ioo h₂
      ⟨by linarith [h₃.1, hε.1], by linarith [h₃.2, hε.1]⟩, h₃⟩
  -- lengths
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ y ∈ Q, ∀ w : ℂ × ℂ,
      let B := boxQuaternion F.isFrame (fun x => F.pageMap (narrowPoint ε y.1 (G₀ x))) (y.2, 0)
      ‖w‖ ≤ K * ‖B w‖ ∧ ‖B w‖ ≤ K * ‖w‖ := by
    refine hQ.induction_on (p := fun s => ∃ K : ℝ, ∀ y ∈ s, ∀ w : ℂ × ℂ,
      let B := boxQuaternion F.isFrame (fun x => F.pageMap (narrowPoint ε y.1 (G₀ x))) (y.2, 0)
      ‖w‖ ≤ K * ‖B w‖ ∧ ‖B w‖ ≤ K * ‖w‖) ⟨0, by simp⟩ (fun s t hst ⟨K, hK⟩ =>
        ⟨K, fun y hy => hK y (hst hy)⟩) (fun s t ⟨K, hK⟩ ⟨K', hK'⟩ => ⟨max K K', ?_⟩)
      fun y hy => ?_
    · rintro y (hy | hy) w
      · exact ⟨(hK y hy w).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
          (hK y hy w).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
      · exact ⟨(hK' y hy w).1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)),
          (hK' y hy w).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩
    · obtain ⟨K, hK⟩ := exists_eventually_norm_le F
        (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds (hQN y hy).2.1))
        (h.injective_mfderiv _ (hQN y hy).2.1) hU (fun _ hx => hx.1) (fun x hx => hF x hx.1 hx.2)
        (by linarith [hε.2, (hQN y hy).1] : 0 < 1 - 2 * ε + 2 * y.1).ne' (hQU y hy)
      have h₁ : Tendsto (fun y : ℝ × ℂ => (y.1, y.2, (0 : ℂ))) (𝓝 y) (𝓝 (y.1, y.2, 0)) :=
        Continuous.tendsto (by fun_prop) y
      exact ⟨_, mem_nhdsWithin_of_mem_nhds (h₁.eventually hK), K, fun y hy => hy⟩
  refine ⟨max K 1, le_max_right _ _, fun {μ e he v} hev => ?_⟩
  intro G₁
  have hG₁ := h.isComplexChart F (μ := μ) (he := he) hε.1 hF hev
  have hQi (z : ℂ) (hz : z ∈ interior {z | (μ, z) ∈ Q}) : (μ, z) ∈ Q :=
    interior_subset (s := {z | (μ, z) ∈ Q}) hz
  refine hG₁.isSurfaceChart isOpen_interior (fun z hz => (hQN _ (hQi z hz)).2) ?_ fun z hz a => ?_
  · intro z hz z' hz' hzz
    have hz := hQi z hz
    have hz' := hQi z' hz'
    have h₁ := F.page.injOn (hQU _ hz).1 (hQU _ hz').1 (congrArg Prod.snd hzz)
    have h₂ : (G₀ (z, 0)).2 = (G₀ (z', 0)).2 := congrArg Prod.fst h₁
    have h₃ : (narrowPoint ε μ (G₀ (z, 0))).1.im - F.height (G₀ (z, 0)).2 =
      (narrowPoint ε μ (G₀ (z', 0))).1.im - F.height (G₀ (z', 0)).2 := congrArg Prod.fst hzz
    rw [h₂, sub_left_inj] at h₃
    have h₄ : (narrowPoint ε μ (G₀ (z, 0))).1 = (narrowPoint ε μ (G₀ (z', 0))).1 :=
      Complex.ext (sub_right_injective (congrArg Prod.snd h₁)) h₃
    exact h.injOn (hQN _ hz).2.1 (hQN _ hz').2.1 (Prod.ext (mul_left_cancel₀ (ofReal_ne_zero.2
      (by linarith [hε.2, (hQN _ hz).1] : 0 < 1 - 2 * ε + 2 * μ).ne') (add_left_cancel h₄)) h₂)
  · have hz := hQi z hz
    have h₀ (k : Fin 3) : e k (G₁ (z, 0)).2 = F.frame k (G₁ (z, 0)).2 :=
      (hev _ (hQU _ hz).1 (hQU _ hz).2 k).1
    have h₁ : boxQuaternion he G₁ (z, 0) a = boxQuaternion F.isFrame G₁ (z, 0) a := by
      refine injective_tangentVector he ((tangentVector_boxQuaternion G₁ (z, 0) a).trans
        ((tangentVector_boxQuaternion (he := F.isFrame) G₁ (z, 0) a).symm.trans ?_))
      simp only [tangentVector, h₀]
      rfl
    have h₂ := hK _ hz a
    show ‖a‖ ≤ _ * ‖boxQuaternion he G₁ (z, 0) a‖ ∧ ‖boxQuaternion he G₁ (z, 0) a‖ ≤ _
    rw [h₁]
    exact ⟨h₂.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
      h₂.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩

/-- **Charts of the pages** for all small widths, with the same constant. -/
theorem IsSheetChart.exists_isSurfaceChart [IsManifold 𝓘(ℂ) ω S]
    {q : ℂ → SymmetricProductSpace S g} {N₀ : Set (ℂ × ℂ)}
    {J₀ : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (h : IsSheetChart q N₀ G₀ J₀)
    (F : PlugField o ι a b c thin T L) {ε : ℝ} (hε : ε ∈ Ioc 0 (1 / 4)) {Q : Set ℂ}
    (hQ : IsCompact Q) (hQN : ∀ z ∈ Q,
      (z, 0) ∈ N₀ ∧ (G₀ (z, 0)).1.re ∈ Ioo 0 1 ∧ (G₀ (z, 0)).2 ≠ c.symm 0)
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ μ₀ > 0, ∀ {μ : ℝ} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → M → Fin 3 → ℝ},
      0 < μ → μ ≤ μ₀ → (∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
        ∀ᶠ y in 𝓝 (F.page x), ∀ k, e k y = F.frame k y ∧ ∀ t, v t y = F.field y) →
      let G₁ x := F.pageMap (narrowPoint ε μ (G₀ x))
      ∃ E : ℂ → ℂ →L[ℝ] ℍ[ℝ], IsSurfaceChart he v K (interior Q) (fun z => G₁ (z, 0)) E
          (curveLead J₀) (curveTurn J₀) (curveTerm J₀) ∧
        ∀ z ∈ Q, ∀ y : ℂ, mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G₁ (z, 0) ((0 : ℂ), y) =
          tangentVector e (G₁ (z, 0)) (E z y) := by
  have hGc : ContinuousOn (fun z => (G₀ (z, 0)).1.re) Q := fun z hz =>
    (continuous_re.continuousAt.comp (ContinuousAt.comp (f := fun z : ℂ => (z, (0 : ℂ)))
      (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds (hQN z hz).1)).continuousAt.fst
        (by fun_prop))).continuousWithinAt
  obtain ⟨r, hr, hr₁⟩ := hQ.exists_forall_le' hGc fun z hz => (hQN z hz).2.1.1
  obtain ⟨r', hr', hr₂⟩ := hQ.exists_forall_le' (continuousOn_const.sub hGc)
    fun z hz => sub_pos.2 (hQN z hz).2.1.2
  set m := min (r / 4) (r' / 4)
  have hm {μ : ℝ} {z : ℂ} (h₀ : 0 ≤ μ) (h₁ : μ ≤ m) (hz : z ∈ Q) : (z, 0) ∈ N₀ ∧
      (narrowPoint ε μ (G₀ (z, 0))).1.re ∈ Ioo ε (1 - ε) ∧ (G₀ (z, 0)).2 ≠ c.symm 0 := by
    obtain ⟨h₁, h₂⟩ := le_min_iff.1 h₁
    refine ⟨(hQN z hz).1, ?_, (hQN z hz).2.2⟩
    have h₃ : r ≤ (G₀ (z, 0)).1.re := hr₁ z hz
    have h₄ : r' ≤ 1 - (G₀ (z, 0)).1.re := hr₂ z hz
    have h₅ : (narrowPoint ε μ (G₀ (z, 0))).1.re =
        ε - μ + (1 - 2 * ε + 2 * μ) * (G₀ (z, 0)).1.re := by
      simp [narrowPoint]
    rw [h₅]
    have h₆ : 0 ≤ 1 / 2 - 2 * ε + 2 * μ := by linarith [hε.2]
    have h₇ := mul_nonneg h₆ (hr.le.trans h₃)
    have h₈ := mul_nonneg h₆ (hr'.le.trans h₄)
    constructor <;> linarith
  obtain ⟨K, hK, hKQ⟩ := h.exists_isSurfaceChart_of_isCompact F hε (isCompact_Icc.prod hQ)
    (fun y hy => ⟨hy.1.1, hm hy.1.1 hy.1.2 hy.2⟩) hF
  refine ⟨K, hK, m, by positivity, fun {μ e he v} hμ hμ' hev => ?_⟩
  have hev' (x : S × ℝ) (hx : x ∈ F.page.source) (hx' : x.2 ∈ Ioo (1 + ε) (2 - ε)) (k : Fin 3) :=
    (hev x hx hx').self_of_nhds k
  have h₁ : {z | (μ, z) ∈ Icc 0 m ×ˢ Q} = Q := Set.ext fun z => and_iff_right ⟨hμ.le, hμ'⟩
  have h₂ := hKQ (μ := μ) (he := he) hev'
  have h₃ := h.isComplexChart F (μ := μ) (he := he) hε.1 hF hev'
  rw [h₁] at h₂
  refine ⟨_, h₂, fun z hz y => ?_⟩
  exact (boxDeriv_eq_mfderiv ((h₃.contMDiffOn.contMDiffAt (h₃.isOpen.mem_nhds
    (hm hμ.le hμ' hz))).mdifferentiableAt (by simp)) _).symm.trans
      (tangentVector_boxQuaternion _ _ _).symm

end SeibergWitten.HeegaardPlug
