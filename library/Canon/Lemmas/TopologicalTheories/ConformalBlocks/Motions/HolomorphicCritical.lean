/-
Moving critical points of functions which depend holomorphically on a parameter.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Motions.Frame
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.HolomorphicCurves
import Mathlib.Analysis.Complex.Conformal

/-!
# Critical values of holomorphic families of functions

Let the functions of a critical frame over a set of complex parameters be holomorphic in the
parameter at each point.  Then the critical values are holomorphic in the parameter, with the
derivative of the function at the fixed critical point as derivative, and so are the values of
all further such families at the moving critical points, which need not move holomorphically in
any fixed chart.

## Main results

* `FarTopology.ConformalBlocks.differentiableAt_fderiv_of_param`: derivatives of functions
  holomorphic in a parameter are holomorphic in it.
* `FarTopology.ConformalBlocks.PointedCurve.IsCriticalFrame.hasDerivAt_criticalValue`.
* `FarTopology.ConformalBlocks.PointedCurve.IsCriticalFrame.differentiableAt_comp_critical`.
-/

noncomputable section

open BordismB Filter Set Metric Asymptotics StableMappingClass.Moduli
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks

/-- The derivative in a parameter in which a function is holomorphic is linear over the complex
numbers. -/
theorem fderiv_param_of_differentiableAt {R : ℂ × ℂ → ℂ} {t z : ℂ}
    (hR : DifferentiableAt ℝ R (t, z)) (hh : DifferentiableAt ℂ (fun u => R (u, z)) t) (h : ℂ) :
    fderiv ℝ R (t, z) (h, 0) = h * fderiv ℝ R (t, z) (1, 0) := by
  have e : ∀ w : ℂ, fderiv ℝ R (t, z) (w, 0) = deriv (fun u => R (u, z)) t * w := fun w =>
    DFunLike.congr_fun ((hR.hasFDerivAt.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t z)).unique
      hh.hasDerivAt.complexToReal_fderiv) w
  rw [e, e, mul_one, mul_comm]

/-- **Derivatives of functions holomorphic in a parameter are holomorphic in it.** -/
theorem differentiableAt_fderiv_of_param {R : ℂ × ℂ → ℂ} {t z : ℂ}
    (hR : ContDiffAt ℝ ∞ R (t, z))
    (hh : ∀ᶠ q : ℂ × ℂ in 𝓝 (t, z), DifferentiableAt ℂ (fun u => R (u, q.2)) q.1) (w : ℂ × ℂ) :
    DifferentiableAt ℂ (fun u => fderiv ℝ R (u, z) w) t := by
  have hev : ∀ᶠ q in 𝓝 (t, z), DifferentiableAt ℝ R q :=
    ((hR.of_le (m := 1) (WithTop.coe_le_coe.2 le_top)).eventually (by simp)).mono
      fun q hq => hq.differentiableAt one_ne_zero
  have hL : HasFDerivAt (fderiv ℝ R) (fderiv ℝ (fderiv ℝ R) (t, z)) (t, z) :=
    ((hR.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt
      one_ne_zero).hasFDerivAt
  set L := fderiv ℝ (fderiv ℝ R) (t, z)
  have hd : ∀ a : ℂ × ℂ, HasFDerivAt (fun q => fderiv ℝ R q a)
      ((ContinuousLinearMap.apply ℝ ℂ a).comp L) (t, z) := fun a =>
    (ContinuousLinearMap.apply ℝ ℂ a).hasFDerivAt.comp (t, z) hL
  have h1 := (hd w).comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t z)
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h1.differentiableAt, ?_⟩
  rw [HasFDerivAt.fderiv (f := fun u => fderiv ℝ R (u, z) w) h1]
  have hzero : (fun q => fderiv ℝ R q (Complex.I, 0) -
      Complex.I * fderiv ℝ R q ((1 : ℂ), 0)) =ᶠ[𝓝 (t, z)] fun _ => 0 := by
    filter_upwards [hev, hh] with q hq hqh
    exact sub_eq_zero.2 (fderiv_param_of_differentiableAt hq hqh Complex.I)
  have h0 := DFunLike.congr_fun ((((hd _).sub ((hd _).const_mul Complex.I)).congr_of_eventuallyEq
    hzero.symm).unique (hasFDerivAt_const (0 : ℂ) (t, z))) w
  have hsymm : ∀ a b, L a b = L b a := second_derivative_symmetric_of_eventually
    (hev.mono fun q hq => hq.hasFDerivAt) hL
  show L (Complex.I, 0) w = Complex.I • L (1, 0) w
  rw [hsymm, hsymm (1, 0), smul_eq_mul]
  exact sub_eq_zero.1 h0

namespace PointedCurve

variable {S : MarkedSurface} {m : ℕ} {c : ℂ → PointedCurve S m} {J V : Set ℂ} {κ : Type*}
  [Fintype κ] {N M L : PointIndex S m → ℕ} {g f : ℂ → S.surface.carrier → ℂ}
  {x : κ → ℂ → S.surface.carrier} {e : κ → OpenPartialHomeomorph S.surface.carrier ℂ}
  {F : κ → ℂ → S.surface.carrier → ℂ} {s : ℂ}

/-- In a smooth chart a family holomorphic in the parameter is smooth and still holomorphic in
the parameter. -/
theorem IsFunctionFamily.eventually_differentiableAt_chart (hc : IsSmoothFamily c) (hJ : IsOpen J)
    (hV : IsOpen V) (hf : IsFunctionFamily c J L f) (hfV : IsHolomorphicInParameter c V f)
    {χ : OpenPartialHomeomorph S.surface.carrier ℂ}
    (hχ : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ χ.symm χ.target) (hs : s ∈ J) (hsV : s ∈ V)
    {y : S.surface.carrier} (hy : y ∉ range (c s).point) (hyχ : y ∈ χ.source) :
    ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => f q.1 (χ.symm q.2)) (s, χ y) ∧
      ∀ᶠ q : ℂ × ℂ in 𝓝 (s, χ y), DifferentiableAt ℂ (fun t => f t (χ.symm q.2)) q.1 := by
  have hmap : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞
      (fun q : ℂ × ℂ => (q.1, χ.symm q.2)) (s, χ y) :=
    contDiff_fst.contMDiff.contMDiffAt.prodMk
      ((hχ.contMDiffAt (χ.open_target.mem_nhds (χ.map_source hyχ))).comp (s, χ y)
        (f := fun q : ℂ × ℂ => q.2) contDiff_snd.contMDiff.contMDiffAt)
  have hmem : ((s, χ.symm (χ y)) : ℂ × S.surface.carrier) ∈
      {q : ℂ × S.surface.carrier | q.1 ∈ J ∩ V ∧ q.2 ∉ range (c q.1).point} := by
    rw [χ.left_inv hyχ]
    exact ⟨⟨hs, hsV⟩, hy⟩
  refine ⟨contMDiffAt_iff_contDiffAt.1 (((hf.contMDiffOn.contMDiffAt
    ((hc.isOpen_compl_points hJ).mem_nhds ⟨hmem.1.1, hmem.2⟩))).comp (s, χ y)
      (f := fun q : ℂ × ℂ => (q.1, χ.symm q.2)) hmap), ?_⟩
  filter_upwards [hmap.continuousAt.preimage_mem_nhds
    ((hc.isOpen_compl_points (hJ.inter hV)).mem_nhds hmem)] with q hq
  exact hfV q.1 hq.1.2 _ hq.2

/-- In its chart the derivative at a critical point vanishes. -/
theorem IsCriticalFrame.fderiv_chart_eq_zero (h : IsCriticalFrame c J N M g x e F) (hs : s ∈ J)
    (y : κ) : fderiv ℝ (fun v => g s ((e y).symm v)) (e y (x y s)) = 0 := by
  obtain ⟨hoff, hsrc⟩ := h.critical_mem y s hs
  have hg := h.isFunctionFamily.isHolomorphicOn s hs _ hoff
  have h0 := ((c s).complexStructure.eq_zero_or_bijective hg).resolve_right
    (h.not_bijective y s hs)
  have hed := ((h.contMDiffOn_chart y).2.contMDiffAt
    ((e y).open_target.mem_nhds ((e y).map_source hsrc))).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  ext v
  rw [← mfderiv_eq_fderiv]
  refine (mfderiv_comp_apply _ (g := g s) (f := (e y).symm) ?_ hed v).trans ?_
  · rw [(e y).left_inv hsrc]
    exact (c s).complexStructure.mdifferentiableAt_real hg
  · rw [(e y).left_inv hsrc, show mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (g s) (x y s) = 0 from h0]
    rfl

/-- **The critical values are holomorphic**, and differentiate as at fixed points. -/
theorem IsCriticalFrame.hasDerivAt_criticalValue (hc : IsSmoothFamily c) (hV : IsOpen V)
    (h : IsCriticalFrame c J N M g x e F) (hgV : IsHolomorphicInParameter c V g) (hs : s ∈ J)
    (hsV : s ∈ V) (y : κ) :
    HasDerivAt (fun t => g t (x y t)) (fderiv ℝ (fun t => g t (x y s)) s 1) s := by
  obtain ⟨hoff, hsrc⟩ := h.critical_mem y s hs
  obtain ⟨hR, hRh⟩ := h.isFunctionFamily.eventually_differentiableAt_chart hc h.isOpen hV hgV
    (h.contMDiffOn_chart y).2 hs hsV hoff hsrc
  set R : ℂ × ℂ → ℂ := fun q => g q.1 ((e y).symm q.2)
  set u : ℂ → ℂ := fun t => e y (x y t)
  have hd := (hR.differentiableAt (by simp)).hasFDerivAt
  have hu : DifferentiableAt ℝ u s :=
    ((contMDiffOn_iff_contDiffOn.1 ((h.contMDiffOn_chart y).1.comp (h.contMDiffOn_critical y)
      fun t ht => (h.critical_mem y t ht).2)).contDiffAt
        (h.isOpen.mem_nhds hs)).differentiableAt (by simp)
  have hfix : (fun t => g t (x y s)) = fun t => R (t, u s) := funext fun t => by
    simp only [R, u, (e y).left_inv hsrc]
  have hslice : ∀ w : ℂ, fderiv ℝ R (s, u s) (0, w) = 0 := fun w => by
    have h1 := (hd.comp (u s) (hasFDerivAt_prodMk_right (𝕜 := ℝ) s (u s))).fderiv
    rw [show R ∘ (fun v => (s, v)) = fun v => g s ((e y).symm v) from rfl,
      h.fderiv_chart_eq_zero hs y] at h1
    exact (DFunLike.congr_fun h1 w).symm
  have hval : HasFDerivAt (fun t => g t (x y t))
      ((fderiv ℝ R (s, u s)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) s := by
    refine ((hd.comp s (f := fun t => (t, u t)) ((hasFDerivAt_id s).prodMk hu.hasFDerivAt)
      ).congr_of_eventuallyEq ?_).congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    · exact eventually_of_mem (h.isOpen.mem_nhds hs) fun t ht => by
        simp only [R, u, Function.comp_apply, (e y).left_inv (h.critical_mem y t ht).2]
    · show fderiv ℝ R (s, u s) (w, fderiv ℝ u s w) = fderiv ℝ R (s, u s) (w, 0)
      rw [show ((w, fderiv ℝ u s w) : ℂ × ℂ) = (w, 0) + (0, fderiv ℝ u s w) by simp, map_add,
        hslice, add_zero]
  have hh : DifferentiableAt ℂ (fun t => R (t, u s)) s := hRh.self_of_nhds
  have hfder : fderiv ℝ (fun t => R (t, u s)) s =
      (fderiv ℝ R (s, u s)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ) :=
    HasFDerivAt.fderiv (f := fun t => R (t, u s))
      (hd.comp s (g := R) (hasFDerivAt_prodMk_left (𝕜 := ℝ) s (u s)))
  have hC : DifferentiableAt ℂ (fun t => g t (x y t)) s := by
    refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨hval.differentiableAt, ?_⟩
    rw [hval.fderiv]
    exact fderiv_param_of_differentiableAt (hR.differentiableAt (by simp)) hh Complex.I
  rw [hfix, hfder]
  refine hC.hasDerivAt.congr_deriv ?_
  have := DFunLike.congr_fun (hC.hasDerivAt.complexToReal_fderiv.unique hval) (1 : ℂ)
  simpa using this

/-- **Values of holomorphic families at moving critical points are holomorphic.** -/
theorem IsCriticalFrame.differentiableAt_comp_critical (hc : IsSmoothFamily c) (hV : IsOpen V)
    (h : IsCriticalFrame c J N M g x e F) (hgV : IsHolomorphicInParameter c V g)
    (hf : IsFunctionFamily c J L f) (hfV : IsHolomorphicInParameter c V f) (hs : s ∈ J)
    (hsV : s ∈ V) (y : κ) : DifferentiableAt ℂ (fun t => f t (x y t)) s := by
  obtain ⟨hoff, hsrc⟩ := h.critical_mem y s hs
  obtain ⟨hes, hes'⟩ := h.contMDiffOn_chart y
  obtain ⟨hR, hRh⟩ := h.isFunctionFamily.eventually_differentiableAt_chart hc h.isOpen hV hgV
    hes' hs hsV hoff hsrc
  obtain ⟨hG, hGh⟩ := hf.eventually_differentiableAt_chart hc h.isOpen hV hfV hes' hs hsV hoff
    hsrc
  set R : ℂ × ℂ → ℂ := fun q => g q.1 ((e y).symm q.2)
  set G : ℂ × ℂ → ℂ := fun q => f q.1 ((e y).symm q.2)
  set u : ℂ → ℂ := fun t => e y (x y t)
  have huJ : ContDiffOn ℝ ∞ u J := contMDiffOn_iff_contDiffOn.1
    (hes.comp (h.contMDiffOn_critical y) fun t ht => (h.critical_mem y t ht).2)
  have hu := ((huJ.contDiffAt (h.isOpen.mem_nhds hs)).differentiableAt (by simp)).hasFDerivAt
  -- the slice at `s` in a holomorphic chart of its curve
  let := (c s).complexStructure.chartedSpace
  have : RiemannSurface S.surface.carrier := (c s).complexStructure.isRiemannSurface
  set χ := chartAt ℂ (x y s)
  have hxχ : (e y).symm (e y (x y s)) ∈ χ.source := by
    rw [(e y).left_inv hsrc]; exact mem_chart_source ℂ (x y s)
  have hχ := (c s).complexStructure.contMDiffOn_chart χ (chart_mem_atlas ℂ (x y s))
  set Z : ℂ → ℂ := fun v => χ ((e y).symm v)
  have hu₀ : (e y).symm (u s) = x y s := (e y).left_inv hsrc
  have hes'' := hes'.contMDiffAt ((e y).open_target.mem_nhds ((e y).map_source hsrc))
  have hZ : ContDiffAt ℝ ∞ Z (u s) := contMDiffAt_iff_contDiffAt.1
    ((hχ.contMDiffAt (χ.open_source.mem_nhds hxχ)).comp (u s) hes'')
  set O : Set ℂ := χ.target ∩ χ.symm ⁻¹' (range (c s).point)ᶜ
  have hO : IsOpen O := χ.symm.isOpen_inter_preimage (finite_range _).isClosed.isOpen_compl
  have hzO : Z (u s) ∈ O := by
    refine ⟨χ.map_source hxχ, ?_⟩
    show χ.symm (χ ((e y).symm (u s))) ∉ range (c s).point
    rw [χ.left_inv hxχ, hu₀]
    exact hoff
  have hhol : ∀ (k : ℂ → S.surface.carrier → ℂ) (l : PointIndex S m → ℕ),
      IsFunctionFamily c J l k → DifferentiableOn ℂ (k s ∘ χ.symm) O := fun k l hk v hv =>
    (mdifferentiableAt_iff_differentiableAt.1
      ((show MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := S.surface.carrier) (k s) (χ.symm v) from
        hk.isHolomorphicOn s hs _ hv.2).comp (I' := 𝓘(ℂ)) v
        (((contMDiffOn_symm_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (n := ω) (x y s))).contMDiffAt
            (χ.open_target.mem_nhds hv.1)).mdifferentiableAt (by simp)))).differentiableWithinAt
  have hZO : ∀ᶠ v in 𝓝 (u s), Z v ∈ O ∧ (e y).symm v = χ.symm (Z v) ∧ DifferentiableAt ℝ Z v ∧
      (s, v) ∈ {q : ℂ × ℂ | DifferentiableAt ℝ R q} := by
    filter_upwards [hZ.continuousAt.preimage_mem_nhds (hO.mem_nhds hzO),
      hes''.continuousAt.preimage_mem_nhds
        (χ.open_source.mem_nhds hxχ),
      (hZ.of_le (m := 1) (WithTop.coe_le_coe.2 le_top)).eventually (by simp),
      (Continuous.prodMk_right s).continuousAt.eventually
        ((hR.of_le (m := 1) (WithTop.coe_le_coe.2 le_top)).eventually (by simp))]
      with v hv hvs hvd hvR
    exact ⟨hv, (χ.left_inv hvs).symm, hvd.differentiableAt one_ne_zero,
      hvR.differentiableAt one_ne_zero⟩
  -- the derivative of `g` in the chart and that of `f`
  set ρ : ℂ × ℂ → ℂ := fun q => fderiv ℝ R q (0, 1)
  set k : ℂ → ℂ := deriv (g s ∘ χ.symm)
  set ζ : ℂ → ℂ := fun v => fderiv ℝ Z v 1
  have hρeq : (fun v => ρ (s, v)) =ᶠ[𝓝 (u s)] fun v => k (Z v) * ζ v := by
    filter_upwards [hZO, hZO.eventually_nhds] with v hv' hev
    obtain ⟨hvO, -, hvd, hvR⟩ := hv'
    have h1 := ((((hhol g N h.isFunctionFamily).differentiableAt (hO.mem_nhds hvO)
      ).hasDerivAt.complexToReal_fderiv).comp v hvd.hasFDerivAt).congr_of_eventuallyEq
        (f₁ := R ∘ fun w => (s, w)) (hev.mono fun w hw => congrArg (g s) hw.2.1)
    exact DFunLike.congr_fun
      ((hvR.hasFDerivAt.comp v (hasFDerivAt_prodMk_right (𝕜 := ℝ) s v)).unique h1) 1
  have hzero : ∀ t ∈ J, DifferentiableAt ℝ R (t, u t) → ρ (t, u t) = 0 := fun t ht hd => by
    have h1 := (hd.hasFDerivAt.comp (u t) (hasFDerivAt_prodMk_right (𝕜 := ℝ) t (u t))).fderiv
    rw [show R ∘ (fun v => (t, v)) = fun v => g t ((e y).symm v) from rfl,
      h.fderiv_chart_eq_zero ht y] at h1
    exact (DFunLike.congr_fun h1 (1 : ℂ)).symm
  have hk0 : k (Z (u s)) = 0 := by
    have hmem := mem_chart_source ℂ (x y s)
    have h0 := ((c s).complexStructure.eq_zero_or_bijective
      (h.isFunctionFamily.isHolomorphicOn s hs _ hoff)).resolve_right (h.not_bijective y s hs)
    have hz : Z (u s) = χ (x y s) := congrArg χ hu₀
    have hd := (hhol g N h.isFunctionFamily).differentiableAt (hO.mem_nhds hzO)
    have h1 := hd.hasDerivAt.complexToReal_fderiv.fderiv
    have hinv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ χ.symm χ.target :=
      contMDiffOn_symm_of_bijective hχ fun y' hy' =>
        bijective_coordinateDifferential_of_preservesAt
          ((c s).complexStructure.preservesAt_chart χ (chart_mem_atlas ℂ (x y s)) y' hy')
    have h2 := mfderiv_comp_apply (Z (u s)) (g := g s) (f := χ.symm)
      (by
        rw [hz, χ.left_inv hmem]
        exact (c s).complexStructure.mdifferentiableAt_real
          (h.isFunctionFamily.isHolomorphicOn s hs _ hoff))
      ((hinv.contMDiffAt (χ.open_target.mem_nhds hzO.1)).mdifferentiableAt (by simp)) (1 : ℂ)
    rw [mfderiv_eq_fderiv, h1, hz, χ.left_inv hmem,
      show mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (g s) (x y s) = 0 from h0] at h2
    rw [hz]
    exact (mul_one _).symm.trans h2
  have hkd : DifferentiableAt ℂ k (Z (u s)) :=
    ((hhol g N h.isFunctionFamily).deriv hO).differentiableAt (hO.mem_nhds hzO)
  have hζd : DifferentiableAt ℝ ζ (u s) :=
    ((hZ.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero
      ).clm_apply (differentiableAt_const _)
  have hρd : DifferentiableAt ℝ ρ (s, u s) :=
    ((hR.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero
      ).clm_apply (differentiableAt_const _)
  set D : ℂ →L[ℝ] ℂ := fderiv ℝ Z (u s)
  have hZd := (hZ.differentiableAt (by simp)).hasFDerivAt
  have hρ' : ∀ w : ℂ,
      fderiv ℝ ρ (s, u s) (0, w) = deriv k (Z (u s)) * ζ (u s) * D w := fun w => by
    have h1 := (hρd.hasFDerivAt.comp (u s) (hasFDerivAt_prodMk_right (𝕜 := ℝ) s (u s)))
    have h2 := ((hkd.hasDerivAt.complexToReal_fderiv.comp (u s) hZd).mul
      hζd.hasFDerivAt).congr_of_eventuallyEq hρeq
    have h3 := DFunLike.congr_fun (h1.unique h2) w
    simp [hk0] at h3
    rw [h3]
    ring
  have hne : deriv k (Z (u s)) * ζ (u s) ≠ 0 := fun h0 => by
    have hρs : DifferentiableAt ℝ R (s, u s) := hR.differentiableAt (by simp)
    have h1 : HasFDerivAt (fun v => ρ (s, v)) (0 : ℂ →L[ℝ] ℂ) (u s) :=
      (hρd.hasFDerivAt.comp (u s) (hasFDerivAt_prodMk_right (𝕜 := ℝ) s (u s))).congr_fderiv
        (ContinuousLinearMap.ext fun w => (hρ' w).trans (by simp [h0]))
    have h2 : (fun v => v - u s) =O[𝓝 (u s)] fun v => ρ (s, v) := by
      refine (h.isBigO y s hs).congr' EventuallyEq.rfl ?_
      filter_upwards [hZO] with v hv
      have h3 := hv.2.2.2.hasFDerivAt.comp v (hasFDerivAt_prodMk_right (𝕜 := ℝ) s v)
      rw [show (fun v => g s ((e y).symm v)) = R ∘ fun v => (s, v) from rfl, h3.fderiv]
      rfl
    have h3 := h1.isLittleO
    simp only [hzero s hs hρs, sub_zero, zero_apply] at h3
    have hfr : ∃ᶠ v in 𝓝 (u s), ‖v - u s‖ ≠ 0 := by
      refine (frequently_nhdsWithin_iff.1 (.of_forall fun v => trivial :
        ∃ᶠ _ in 𝓝[≠] (u s), True)).mono fun v hv => ?_
      simpa [sub_eq_zero] using hv.2
    exact isLittleO_irrefl hfr (h2.norm_left.trans_isLittleO h3).norm_right
  -- the motion of the critical point
  have hu' : D (fderiv ℝ u s Complex.I) = Complex.I * D (fderiv ℝ u s 1) := by
    have h1 := (hρd.hasFDerivAt.comp s (f := fun t => (t, u t))
      ((hasFDerivAt_id s).prodMk hu)).congr_of_eventuallyEq (f₁ := fun _ => (0 : ℂ)) (by
        filter_upwards [h.isOpen.mem_nhds hs,
          (continuousAt_id.prodMk hu.continuousAt).tendsto.eventually
            ((hR.of_le (m := 1) (WithTop.coe_le_coe.2 le_top)).eventually (by simp))]
          with t ht htd
        exact (hzero t ht (htd.differentiableAt one_ne_zero)).symm)
    have h2 : ∀ w : ℂ,
        fderiv ℝ ρ (s, u s) (w, 0) + deriv k (Z (u s)) * ζ (u s) * D (fderiv ℝ u s w) = 0 :=
      fun w => by
        rw [← hρ', ← map_add]
        simpa using DFunLike.congr_fun (h1.unique (hasFDerivAt_const (0 : ℂ) s)) w
    have hρh : DifferentiableAt ℂ (fun t => ρ (t, u s)) s :=
      differentiableAt_fderiv_of_param hR hRh _
    have h3 := fderiv_param_of_differentiableAt hρd hρh Complex.I
    refine mul_left_cancel₀ hne ?_
    linear_combination h2 Complex.I - Complex.I * h2 1 - h3
  -- the values of `f`
  have hGd := (hG.differentiableAt (by simp)).hasFDerivAt
  have hval : HasFDerivAt (fun t => f t (x y t)) ((fderiv ℝ G (s, u s)).comp
      ((ContinuousLinearMap.id ℝ ℂ).prod (fderiv ℝ u s))) s :=
    (hGd.comp s (f := fun t => (t, u t)) ((hasFDerivAt_id s).prodMk hu)).congr_of_eventuallyEq
      (eventually_of_mem (h.isOpen.mem_nhds hs) fun t ht => by
        simp only [G, u, Function.comp_apply, (e y).left_inv (h.critical_mem y t ht).2])
  have hG' : ∀ w : ℂ,
      fderiv ℝ G (s, u s) (0, w) = deriv (f s ∘ χ.symm) (Z (u s)) * D w := fun w =>
    DFunLike.congr_fun ((hGd.comp (u s) (hasFDerivAt_prodMk_right (𝕜 := ℝ) s (u s))).unique
      ((((hhol f L hf).differentiableAt (hO.mem_nhds hzO)).hasDerivAt.complexToReal_fderiv.comp
        (u s) hZd).congr_of_eventuallyEq (hZO.mono fun v hv => congrArg (f s) hv.2.1))) w
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨hval.differentiableAt, ?_⟩
  rw [hval.fderiv]
  show fderiv ℝ G (s, u s) (Complex.I, fderiv ℝ u s Complex.I) =
    Complex.I * fderiv ℝ G (s, u s) (1, fderiv ℝ u s 1)
  have hsplit : ∀ a b : ℂ, fderiv ℝ G (s, u s) (a, b) =
      fderiv ℝ G (s, u s) (a, 0) + fderiv ℝ G (s, u s) (0, b) := fun a b => by
    rw [← map_add]
    simp
  rw [hsplit, hsplit 1, fderiv_param_of_differentiableAt hGd.differentiableAt hGh.self_of_nhds,
    hG', hG', hu']
  ring

end PointedCurve

end FarTopology.ConformalBlocks

end
