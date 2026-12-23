/-
The speeds along a motion of all families of holomorphic functions are holomorphic.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Paths.VectorField
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Coordinates
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Covector

/-!
# Speeds along motions

A motion asks of one family of coordinates at each point that its speed be holomorphic.  The
antiholomorphic part of the derivative in time of any other smooth family of holomorphic
functions is that of the coordinates times the derivative, so its speed is holomorphic too.

## Main results

* `FarTopology.ConformalBlocks.differentiableAt_speed_change`: in one variable.
* `FarTopology.ConformalBlocks.PointedCurve.eventually_mdifferentiableAt_flowSpeed`: on a curve.
-/

open BordismB Filter Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

/-- A real-linear map of `ℂ` of a differentiable function commutes with `I` exactly when the
function is complex differentiable: the defect is measured at `1` and `I`. -/
theorem differentiableAt_of_defect {F : ℂ → ℂ} {F' : ℂ →L[ℝ] ℂ} {w : ℂ} (hF : HasFDerivAt F F' w)
    (h : F' Complex.I - Complex.I * F' 1 = 0) : DifferentiableAt ℂ F w :=
  differentiableAt_complex_iff_differentiableAt_real.2
    ⟨hF.differentiableAt, by rw [hF.fderiv, smul_eq_mul]; linear_combination h⟩

/-- **The speed of a second family.**  Two smooth families of functions, complex differentiable at
one time and with proportional differentials at all, the first with nonzero derivative: a field
along which the speed of the first is holomorphic gives the second a holomorphic speed. -/
theorem differentiableAt_speed_change {Z W : ℝ × ℂ → ℂ} {P : Set (ℝ × ℂ)} (hP : IsOpen P)
    (hZ : ContDiffOn ℝ ∞ Z P) (hW : ContDiffOn ℝ ∞ W P)
    (hdet : ∀ q ∈ P, fderiv ℝ W q (0, 1) * fderiv ℝ Z q (0, Complex.I) =
      fderiv ℝ W q (0, Complex.I) * fderiv ℝ Z q (0, 1))
    {t : ℝ} (hZt : ∀ u, (t, u) ∈ P → DifferentiableAt ℂ (fun v => Z (t, v)) u)
    (hWt : ∀ u, (t, u) ∈ P → DifferentiableAt ℂ (fun v => W (t, v)) u) {w : ℂ} (hw : (t, w) ∈ P)
    (hne : deriv (fun v => Z (t, v)) w ≠ 0) {g : ℂ → ℂ}
    (hg : DifferentiableAt ℂ
      (fun u => deriv (fun τ => Z (τ, u)) t + deriv (fun v => Z (t, v)) u * g u) w) :
    DifferentiableAt ℂ
      (fun u => deriv (fun τ => W (τ, u)) t + deriv (fun v => W (t, v)) u * g u) w := by
  set I := Complex.I
  have hslice : IsOpen {u : ℂ | (t, u) ∈ P} :=
    hP.preimage (continuous_const.prodMk continuous_id)
  -- the data of one family
  have hdata : ∀ F : ℝ × ℂ → ℂ, ContDiffOn ℝ ∞ F P →
      (∀ u, (t, u) ∈ P → DifferentiableAt ℂ (fun v => F (t, v)) u) →
      DifferentiableAt ℂ (deriv fun v => F (t, v)) w ∧
      fderiv ℝ F (t, w) (0, 1) = deriv (fun v => F (t, v)) w ∧
      fderiv ℝ F (t, w) (0, I) = I * deriv (fun v => F (t, v)) w ∧
      ∃ B : ℂ →L[ℝ] ℂ, HasFDerivAt (fun u => deriv (fun τ => F (τ, u)) t) B w ∧
        (∀ v : ℂ, HasDerivAt (fun τ => fderiv ℝ F (τ, w) (0, v)) (B v) t) := by
    intro F hF hFt
    set D : ℝ × ℂ → (ℝ × ℂ →L[ℝ] ℂ) := fderiv ℝ F
    have hd : ∀ q ∈ P, HasFDerivAt F (D q) q := fun q hq =>
      ((hF.differentiableOn (by simp)).differentiableAt (hP.mem_nhds hq)).hasFDerivAt
    have hD : HasFDerivAt D (fderiv ℝ D (t, w)) (t, w) :=
      (((hF.contDiffAt (hP.mem_nhds hw)).fderiv_right (m := 1)
        (WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero).hasFDerivAt
    set L := fderiv ℝ D (t, w)
    have hsymm : ∀ a b, L a b = L b a :=
      second_derivative_symmetric_of_eventually (eventually_of_mem (hP.mem_nhds hw) hd) hD
    have hon : DifferentiableOn ℂ (fun v => F (t, v)) {u : ℂ | (t, u) ∈ P} := fun u hu =>
      (hFt u hu).differentiableWithinAt
    have hsl : ∀ v : ℂ, D (t, w) (0, v) = deriv (fun v => F (t, v)) w * v := fun v => by
      have h1 : HasFDerivAt (fun v => F (t, v))
          ((D (t, w)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) w :=
        (hd _ hw).comp w (hasFDerivAt_prodMk_right t w)
      have h2 := (hFt w hw).hasDerivAt.complexToReal_fderiv
      exact DFunLike.congr_fun (h1.unique h2) v
    refine ⟨((hon.analyticOnNhd hslice) w hw).deriv.differentiableAt, by simpa using hsl 1,
      (hsl I).trans (mul_comm _ _), ((ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℂ))).comp
        L).comp (ContinuousLinearMap.inr ℝ ℝ ℂ), ?_, fun v => ?_⟩
    · have h1 := (((ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℂ))).hasFDerivAt).comp (t, w)
        hD).comp w (hasFDerivAt_prodMk_right t w)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hslice.mem_nhds hw] with u hu
      exact ((hd (t, u) hu).comp_hasDerivAt t (f := fun τ : ℝ => (τ, u))
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t u))).deriv
    · have h1 : HasFDerivAt (fun q => D q (0, v))
          ((ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), v)).comp L) (t, w) :=
        (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), v)).hasFDerivAt.comp (t, w) hD
      refine (h1.comp_hasDerivAt t (f := fun τ : ℝ => (τ, w))
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t w))).congr_deriv ?_
      show L ((1 : ℝ), (0 : ℂ)) ((0 : ℝ), v) = L ((0 : ℝ), v) ((1 : ℝ), (0 : ℂ))
      rw [hsymm]
  obtain ⟨haZ, hZ1, hZI, BZ, hBZ, hBZ'⟩ := hdata Z hZ hZt
  obtain ⟨haW, hW1, hWI, BW, hBW, hBW'⟩ := hdata W hW hWt
  set aZ := deriv fun v => Z (t, v)
  set aW := deriv fun v => W (t, v)
  -- the proportional differentials, differentiated in time
  have hCR : aZ w * (I * BW 1 - BW I) + aW w * (BZ I - I * BZ 1) = 0 := by
    have hzero : (fun τ => fderiv ℝ W (τ, w) (0, 1) * fderiv ℝ Z (τ, w) (0, I) -
        fderiv ℝ W (τ, w) (0, I) * fderiv ℝ Z (τ, w) (0, 1)) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (hP.mem_nhds hw)] with τ hτ
      exact sub_eq_zero.2 (hdet (τ, w) hτ)
    have h := (((hBW' 1).mul (hBZ' I)).sub ((hBW' I).mul (hBZ' 1))).congr_of_eventuallyEq hzero.symm
    have h0 := h.unique (hasDerivAt_const t (0 : ℂ))
    rw [hW1, hZI, hWI, hZ1] at h0
    linear_combination h0
  -- the field read in the coordinate
  have hgd : DifferentiableAt ℝ g w := by
    refine (((hg.restrictScalars ℝ).sub hBZ.differentiableAt).mul
      ((haZ.inv hne).restrictScalars ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [haZ.continuousAt.eventually_ne hne] with u hu
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.inv_apply, aZ] at hu ⊢
    rw [add_sub_cancel_left, mul_comm (deriv _ u), mul_assoc, mul_inv_cancel₀ hu, mul_one]
  set G := fderiv ℝ g w
  have hmul : ∀ {a : ℂ → ℂ} {B : ℂ →L[ℝ] ℂ} {F : ℝ × ℂ → ℂ}, DifferentiableAt ℂ a w →
      HasFDerivAt (fun u => deriv (fun τ => F (τ, u)) t) B w →
      HasFDerivAt (fun u => deriv (fun τ => F (τ, u)) t + a u * g u)
        (B + (a w • G + g w • fderiv ℝ a w)) w ∧
      ∀ c : ℂ, fderiv ℝ a w c = deriv a w * c := fun ha hB =>
    ⟨hB.add (((ha.restrictScalars ℝ).hasFDerivAt).mul hgd.hasFDerivAt), fun c => by
      rw [ha.hasDerivAt.complexToReal_fderiv.fderiv]; rfl⟩
  obtain ⟨hsZ, haZ'⟩ := hmul haZ hBZ
  obtain ⟨hsW, haW'⟩ := hmul haW hBW
  have hZ0 : BZ I - I * BZ 1 + aZ w * (G I - I * G 1) = 0 := by
    have h1 := (differentiableAt_complex_iff_differentiableAt_real.1 hg).2
    rw [hsZ.fderiv] at h1
    simp only [add_apply, smul_apply, smul_eq_mul,
      haZ'] at h1
    linear_combination h1
  refine differentiableAt_of_defect hsW ?_
  simp only [add_apply, smul_apply, smul_eq_mul, haW']
  refine mul_left_cancel₀ hne ?_
  linear_combination -hCR + aW w * hZ0

namespace PointedCurve

variable {S : MarkedSurface} {m : ℕ}

/-- The differentials of two holomorphic functions at a point are proportional. -/
theorem coordinateDifferential_mul_comm (C : ComplexStructure S.surface)
    {f f' : S.surface.carrier → ℂ} {y : S.surface.carrier}
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C.Curve) f y)
    (hf' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C.Curve) f' y)
    (v v' : TangentSpace (𝓡 2) y) :
    coordinateDifferential f y v * coordinateDifferential f' y v' =
      coordinateDifferential f y v' * coordinateDifferential f' y v := by
  have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (M := C.Curve) (n := ω) y
  have hy : y ∈ (chartAt ℂ (M := C.Curve) y).source := mem_chart_source ℂ (M := C.Curve) y
  have hes : MDifferentiableAt (M := S.surface.carrier) (𝓡 2) 𝓘(ℝ, ℂ)
      (chartAt ℂ (M := C.Curve) y) y :=
    ((C.contMDiffOn_chart _ (chart_mem_atlas ℂ (M := C.Curve) y)).contMDiffAt
      ((chartAt ℂ (M := C.Curve) y).open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  obtain ⟨a, ha⟩ := C.exists_eq_mul_of_mdifferentiableAt he hy hes hf
  obtain ⟨a', ha'⟩ := C.exists_eq_mul_of_mdifferentiableAt he hy hes hf'
  simp only [ha, ha']
  ring

/-- **All families have holomorphic speeds.**  If along `V` the speed of one family of
coordinates at `x` is holomorphic near `x`, so is that of every smooth family of functions
holomorphic for the curves of the nearby times. -/
theorem eventually_mdifferentiableAt_flowSpeed {c : ℝ → PointedCurve S m} {t : ℝ}
    {V : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y} {x : S.surface.carrier}
    {z : ℝ → S.surface.carrier → ℂ} (hz : IsCoordinateFamilyAt c z t x)
    {N : Set S.surface.carrier} (hN : N ∈ 𝓝 x)
    (hspeed : (c t).complexStructure.IsHolomorphicOn (flowSpeed z t V) N)
    {w : ℝ → S.surface.carrier → ℂ} {U : Set (ℝ × S.surface.carrier)} (hU : U ∈ 𝓝 (t, x))
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × S.surface.carrier => w q.1 q.2) U)
    (hwh : ∀ τ, (c τ).complexStructure.IsHolomorphicOn (w τ) {y | (τ, y) ∈ U}) :
    ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (c t).complexStructure.Curve)
      (flowSpeed w t V) y := by
  let C := (c t).complexStructure
  let := C.chartedSpace
  have : RiemannSurface S.surface.carrier := C.isRiemannSurface
  obtain ⟨Uz, hUz, hzs, hzh, hbij⟩ := hz
  obtain ⟨O, hOU, hO, hOmem⟩ := mem_nhds_iff.1 (inter_mem hUz hU)
  set e := chartAt ℂ x
  have he := chart_mem_atlas ℂ x
  have hxe : x ∈ e.source := mem_chart_source ℂ x
  have hef := C.contMDiffOn_chart e he
  have hdb : ∀ y ∈ e.source, Function.Bijective (coordinateDifferential e y) := fun y hy =>
    bijective_coordinateDifferential_of_preservesAt (C.preservesAt_chart e he y hy)
  have hes := contMDiffOn_symm_of_bijective hef hdb
  set j : ℝ × ℂ → ℝ × S.surface.carrier := fun q => (q.1, e.symm q.2)
  have hj : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ j (univ ×ˢ e.target) :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk
      (hes.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2)
  set P : Set (ℝ × ℂ) := (univ ×ˢ e.target) ∩ j ⁻¹' O
  have hP : IsOpen P :=
    hj.continuousOn.isOpen_inter_preimage (isOpen_univ.prod e.open_target) hO
  set Z : ℝ × ℂ → ℂ := fun q => z q.1 (e.symm q.2)
  set W : ℝ × ℂ → ℂ := fun q => w q.1 (e.symm q.2)
  have hZ : ContDiffOn ℝ ∞ Z P :=
    contMDiffOn_iff_contDiffOn.1 (hzs.comp (hj.mono inter_subset_left) fun q hq => (hOU hq.2).1)
  have hW : ContDiffOn ℝ ∞ W P :=
    contMDiffOn_iff_contDiffOn.1 (hw.comp (hj.mono inter_subset_left) fun q hq => (hOU hq.2).2)
  have hemax : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S.surface.carrier :=
    IsManifold.chart_mem_maximalAtlas x
  -- a family smooth near the graph read in the chart
  have hfam : ∀ (f : ℝ → S.surface.carrier → ℂ), ContDiffOn ℝ ∞ (fun q => f q.1 (e.symm q.2)) P →
      (∀ q ∈ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (c q.1).complexStructure.Curve) (f q.1)
        (e.symm q.2)) →
      (∀ q ∈ P, ∀ v : ℂ, fderiv ℝ (fun q => f q.1 (e.symm q.2)) q (0, v) =
        coordinateDifferential (f q.1) (e.symm q.2)
          (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e.symm q.2 v)) ∧
      (∀ u, (t, u) ∈ P → DifferentiableAt ℂ (fun v => f t (e.symm v)) u) ∧
      ∀ u, (t, u) ∈ P → flowSpeed f t V (e.symm u) = deriv (fun τ => f τ (e.symm u)) t +
        deriv (fun v => f t (e.symm v)) u * coordinateDifferential e (e.symm u) (V (e.symm u)) := by
    intro f hf hfh
    have hC : ∀ u, (t, u) ∈ P → DifferentiableAt ℂ (fun v => f t (e.symm v)) u := fun u hu =>
      mdifferentiableAt_iff_differentiableAt.1 ((hfh (t, u) hu).comp u
        (((contMDiffOn_symm_of_mem_maximalAtlas hemax).contMDiffAt
          (e.open_target.mem_nhds hu.1.2)).mdifferentiableAt (by simp)))
    have hsm : ∀ q ∈ P, MDifferentiableAt (M := S.surface.carrier) (𝓡 2) 𝓘(ℝ, ℂ) (f q.1)
        (e.symm q.2) := by
      intro q hq
      have hsrc := e.map_target hq.1.2
      have hd : DifferentiableAt ℝ (fun v => f q.1 (e.symm v)) (e (e.symm q.2)) := by
        rw [e.right_inv hq.1.2]
        exact (HasFDerivAt.comp q.2 (g := fun p : ℝ × ℂ => f p.1 (e.symm p.2))
          ((hf.differentiableOn (by simp)).differentiableAt (hP.mem_nhds hq)).hasFDerivAt
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)).differentiableAt
      refine ((hd.mdifferentiableAt).comp (e.symm q.2)
        ((hef.contMDiffAt (e.open_source.mem_nhds hsrc)).mdifferentiableAt
          (by simp))).congr_of_eventuallyEq ?_
      filter_upwards [e.open_source.mem_nhds hsrc] with y hy
      exact congrArg (f q.1) (e.left_inv hy).symm
    refine ⟨fun q hq v => ?_, hC, fun u hu => ?_⟩
    · have h1 : HasFDerivAt (fun v => f q.1 (e.symm v))
          ((fderiv ℝ (fun q => f q.1 (e.symm q.2)) q).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) q.2 :=
        HasFDerivAt.comp q.2 (g := fun p : ℝ × ℂ => f p.1 (e.symm p.2))
          ((hf.differentiableOn (by simp)).differentiableAt (hP.mem_nhds hq)).hasFDerivAt
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)
      have h2 := mfderiv_comp_apply q.2 (g := f q.1) (f := e.symm) (hsm q hq)
        ((hes.contMDiffAt (e.open_target.mem_nhds hq.1.2)).mdifferentiableAt (by simp)) v
      rw [show (f q.1 ∘ e.symm) = fun v => f q.1 (e.symm v) from rfl,
        h1.hasMFDerivAt.mfderiv] at h2
      exact h2
    · simp only [flowSpeed]
      refine congrArg (_ + ·) ?_
      have hsrc := e.map_target hu.1.2
      have hev : f t =ᶠ[𝓝 (e.symm u : S.surface.carrier)] fun y => f t (e.symm (e y)) := by
        filter_upwards [e.open_source.mem_nhds hsrc] with y hy
        exact congrArg (f t) (e.left_inv hy).symm
      have hd : HasDerivAt (fun v => f t (e.symm v)) (deriv (fun v => f t (e.symm v)) u)
          (e (e.symm u)) := by
        rw [e.right_inv hu.1.2]
        exact (hC u hu).hasDerivAt
      rw [hev.mfderiv_eq]
      exact DFunLike.congr_fun ((hd.complexToReal_fderiv.hasMFDerivAt).comp _
        ((hef.contMDiffAt (e.open_source.mem_nhds hsrc)).mdifferentiableAt
          (by simp)).hasMFDerivAt).mfderiv (V (e.symm u))
  obtain ⟨hZf, hZt, hZs⟩ := hfam z hZ fun q hq => hzh q.1 _ (hOU hq.2).1
  obtain ⟨hWf, hWt, hWs⟩ := hfam w hW fun q hq => hwh q.1 _ (hOU hq.2).2
  have hdet : ∀ q ∈ P, fderiv ℝ W q (0, 1) * fderiv ℝ Z q (0, Complex.I) =
      fderiv ℝ W q (0, Complex.I) * fderiv ℝ Z q (0, 1) := fun q hq => by
    rw [hWf q hq, hWf q hq, hZf q hq, hZf q hq]
    exact coordinateDifferential_mul_comm _ (hwh q.1 _ (hOU hq.2).2) (hzh q.1 _ (hOU hq.2).1) _ _
  have hxP : (t, e x) ∈ P := ⟨⟨trivial, e.map_source hxe⟩, by
    show (t, e.symm (e x)) ∈ O
    rwa [e.left_inv hxe]⟩
  have hne : deriv (fun v => Z (t, v)) (e x) ≠ 0 := by
    intro h0
    let one' : ℂ := 1
    obtain ⟨v, hv⟩ := hbij.2 one'
    have hev : z t =ᶠ[𝓝 (x : S.surface.carrier)] fun y => Z (t, e y) := by
      filter_upwards [e.open_source.mem_nhds hxe] with y hy
      exact congrArg (z t) (e.left_inv hy).symm
    have h := DFunLike.congr_fun (((hZt _ hxP).hasDerivAt.complexToReal_fderiv.hasMFDerivAt).comp x
      ((hef.contMDiffAt (e.open_source.mem_nhds hxe)).mdifferentiableAt
        (by simp)).hasMFDerivAt).mfderiv v
    rw [hev.mfderiv_eq] at hv
    refine one_ne_zero (α := ℂ) (hv.symm.trans (h.trans ?_))
    exact (congrArg (· * _) h0).trans (zero_mul _)
  have hcont : ContinuousAt (deriv fun v => Z (t, v)) (e x) := by
    have hon : DifferentiableOn ℂ (fun v => Z (t, v)) {u | (t, u) ∈ P} := fun u hu =>
      (hZt u hu).differentiableWithinAt
    exact ((hon.analyticOnNhd (hP.preimage (continuous_const.prodMk continuous_id))) _
      hxP).deriv.continuousAt
  obtain ⟨N', hN'N, hN'o, hN'x⟩ := mem_nhds_iff.1 hN
  filter_upwards [e.open_source.mem_nhds hxe, hN'o.mem_nhds hN'x,
    (e.continuousAt hxe).preimage_mem_nhds ((hP.preimage
      (continuous_const.prodMk continuous_id)).mem_nhds hxP),
    (e.continuousAt hxe).eventually (hcont.eventually_ne hne)] with y hye hyN hyP hyne
  have hev : ∀ᶠ u in 𝓝 (e y), (t, u) ∈ P ∧ e.symm u ∈ N' :=
    Filter.Eventually.and ((hP.preimage (continuous_const.prodMk continuous_id)).mem_nhds hyP)
      ((e.continuousAt_symm (e.map_source hye)).preimage_mem_nhds
        (hN'o.mem_nhds (by rwa [e.left_inv hye])))
  have hzd : DifferentiableAt ℂ (fun u => deriv (fun τ => Z (τ, u)) t +
      deriv (fun v => Z (t, v)) u * coordinateDifferential e (e.symm u) (V (e.symm u))) (e y) := by
    refine (mdifferentiableAt_iff_differentiableAt.1 ((hspeed _ (hN'N ?_)).comp (e y)
      (((contMDiffOn_symm_of_mem_maximalAtlas hemax).contMDiffAt
        (e.open_target.mem_nhds (e.map_source hye))).mdifferentiableAt
          (by simp)))).congr_of_eventuallyEq ?_
    · rwa [e.left_inv hye]
    · filter_upwards [hev] with u hu
      exact (hZs u hu.1).symm
  have hwd := differentiableAt_speed_change hP hZ hW hdet hZt hWt hyP hyne hzd
  have hwd' : DifferentiableAt ℂ (fun u => flowSpeed w t V (e.symm u)) (e y) :=
    hwd.congr_of_eventuallyEq (hev.mono fun u hu => hWs u hu.1)
  show MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := S.surface.carrier) (flowSpeed w t V) y
  have hed : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e : S.surface.carrier → ℂ) y :=
    mdifferentiableAt_atlas (I := 𝓘(ℂ)) he hye
  have h : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      ((fun u => flowSpeed w t V (e.symm u)) ∘ (e : S.surface.carrier → ℂ)) y :=
    (mdifferentiableAt_iff_differentiableAt.2 hwd').comp y hed
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hye] with u hu
  exact congrArg (flowSpeed w t V) (e.left_inv hu).symm

end PointedCurve

end FarTopology.ConformalBlocks

end
