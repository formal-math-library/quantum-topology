/-
The motion along which a family of functions has a prescribed holomorphic speed.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Speed
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.CoordInv
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Motions from functions

Where the differential of a family of functions is bijective there is one field along which the
speed of the family is a given holomorphic function.  At a simple critical point at which the
given function agrees with the derivative in time the speeds of the coordinates along it are
bounded, so it extends to a motion; at the points the speeds of the coordinates are read from the
readings of the family.

## Main results

* `FarTopology.ConformalBlocks.ComplexStructure.eq_zero_or_bijective`: differentials of
  holomorphic functions.
* `FarTopology.ConformalBlocks.PointedCurve.flowSpeed_coordInv`: speeds next to the points.
* `FarTopology.ConformalBlocks.PointedCurve.exists_isMotion_of_function`: the motion.
-/

noncomputable section

open Filter Set Metric Asymptotics StableMappingClass.Moduli
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks

namespace ComplexStructure

variable {S : BordismB.ClosedOrientedManifold 2} (C : ComplexStructure S)

/-- A holomorphic function is differentiable for the smooth structure. -/
theorem mdifferentiableAt_real {f : S.carrier → ℂ} {y : S.carrier}
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C.Curve) f y) :
    MDifferentiableAt (M := S.carrier) (𝓡 2) 𝓘(ℝ, ℂ) f y := by
  let := C.chartedSpace
  have : RiemannSurface S.carrier := C.isRiemannSurface
  set χ := chartAt ℂ y
  have hy : y ∈ χ.source := mem_chart_source ℂ y
  have hd : DifferentiableAt ℂ (f ∘ χ.symm) (χ y) := by
    refine mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (I' := 𝓘(ℂ)) _ ?_
      (((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (n := ω) y)
        ).contMDiffAt (χ.open_target.mem_nhds (χ.map_source hy))).mdifferentiableAt (by simp)))
    rwa [χ.left_inv hy]
  refine (((hd.restrictScalars ℝ).mdifferentiableAt).comp y
    (((C.contMDiffOn_chart χ (chart_mem_atlas ℂ y)).contMDiffAt
      (χ.open_source.mem_nhds hy)).mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
  filter_upwards [χ.open_source.mem_nhds hy] with y' hy'
  exact congrArg f (χ.left_inv hy').symm

/-- The differential of a holomorphic function vanishes or is bijective. -/
theorem eq_zero_or_bijective {f : S.carrier → ℂ} {y : S.carrier}
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C.Curve) f y) :
    coordinateDifferential f y = 0 ∨ Function.Bijective (coordinateDifferential f y) := by
  let := C.chartedSpace
  have : RiemannSurface S.carrier := C.isRiemannSurface
  set χ := chartAt ℂ y
  have hy : y ∈ χ.source := mem_chart_source ℂ y
  have hχa : χ ∈ atlas ℂ S.carrier := chart_mem_atlas ℂ y
  obtain ⟨a, ha⟩ := C.exists_eq_mul_of_mdifferentiableAt (IsManifold.chart_mem_maximalAtlas y) hy
    (((C.contMDiffOn_chart χ hχa).contMDiffAt (χ.open_source.mem_nhds hy)).mdifferentiableAt
      (by simp)) hf
  rcases eq_or_ne a 0 with rfl | ha0
  · exact .inl (ContinuousLinearMap.ext fun v => by rw [ha, zero_mul]; rfl)
  · have hb := bijective_coordinateDifferential_of_preservesAt
      (C.preservesAt_chart χ hχa y hy)
    refine .inr ⟨fun v w h => hb.1 (mul_left_cancel₀ ha0 ?_), fun w => ?_⟩
    · exact (ha v).symm.trans (h.trans (ha w))
    · obtain ⟨v, hv⟩ := hb.2 (w / a)
      refine ⟨v, (ha v).trans ?_⟩
      show a * coordinateDifferential χ y v = w
      rw [hv, mul_div_cancel₀ _ ha0]

/-- The differential of a holomorphic function stays bijective next to a point at which it is. -/
theorem eventually_bijective {f : S.carrier → ℂ} {U : Set S.carrier} (hU : IsOpen U)
    (hf : C.IsHolomorphicOn f U) {x : S.carrier} (hx : x ∈ U)
    (hb : Function.Bijective (coordinateDifferential f x)) :
    ∀ᶠ y in 𝓝 x, Function.Bijective (coordinateDifferential f y) := by
  let := C.chartedSpace
  have : RiemannSurface S.carrier := C.isRiemannSurface
  set χ := chartAt ℂ x
  have hxχ : x ∈ χ.source := mem_chart_source ℂ x
  have hχ := C.contMDiffOn_chart χ (chart_mem_atlas ℂ x)
  set T : Set ℂ := χ.target ∩ χ.symm ⁻¹' U
  have hT : IsOpen T := χ.symm.isOpen_inter_preimage hU
  have hd : DifferentiableOn ℂ (f ∘ χ.symm) T := fun v hv =>
    (mdifferentiableAt_iff_differentiableAt.1 ((hf _ hv.2).comp (I' := 𝓘(ℂ)) v
      (((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (n := ω) x)
        ).contMDiffAt (χ.open_target.mem_nhds hv.1)).mdifferentiableAt (by simp))
      )).differentiableWithinAt
  have hread : ∀ y, y ∈ χ.source → y ∈ U → ∀ v, coordinateDifferential f y v =
      deriv (f ∘ χ.symm) (χ y) * coordinateDifferential χ y v := by
    intro y hy hyU v
    have hyT : χ y ∈ T :=
      ⟨χ.map_source hy, show χ.symm (χ y) ∈ U by rw [χ.left_inv hy]; exact hyU⟩
    have hev : f =ᶠ[𝓝 (y : S.carrier)] (f ∘ χ.symm) ∘ χ := by
      filter_upwards [χ.open_source.mem_nhds hy] with y' hy'
      exact congrArg f (χ.left_inv hy').symm
    rw [coordinateDifferential, hev.mfderiv_eq]
    exact DFunLike.congr_fun
      (((hd.differentiableAt (hT.mem_nhds hyT)).hasDerivAt.complexToReal_fderiv.hasMFDerivAt).comp y
        ((hχ.contMDiffAt (χ.open_source.mem_nhds hy)).mdifferentiableAt
          (by simp)).hasMFDerivAt).mfderiv v
  have hne : deriv (f ∘ χ.symm) (χ x) ≠ 0 := fun h0 => by
    obtain ⟨v, hv⟩ := hb.2 1
    rw [hread x hxχ hx, h0, zero_mul] at hv
    exact zero_ne_one hv
  have hxT : χ x ∈ T :=
    ⟨χ.map_source hxχ, show χ.symm (χ x) ∈ U by rw [χ.left_inv hxχ]; exact hx⟩
  filter_upwards [(χ.continuousAt hxχ).eventually
    (((hd.deriv hT).continuousOn.continuousAt (hT.mem_nhds hxT)).eventually_ne hne),
    χ.open_source.mem_nhds hxχ, hU.mem_nhds hx] with y hy hyχ hyU
  refine (C.eq_zero_or_bijective (hf y hyU)).resolve_left fun h0 => hy ?_
  obtain ⟨v, hv⟩ := (bijective_coordinateDifferential_of_preservesAt
    (C.preservesAt_chart χ (chart_mem_atlas ℂ x) y hyχ)).2 1
  have h := hread y hyχ hyU v
  rw [h0, show coordinateDifferential χ y v = 1 from hv, mul_one] at h
  exact h.symm

end ComplexStructure

namespace PointedCurve

open BordismB

variable {S : MarkedSurface} {m : ℕ} {c : ℝ → PointedCurve S m}

/-- **Speeds next to a point**: a family of functions read in the moving coordinate. -/
theorem flowSpeed_coordInv (hc : IsSmoothPath c) {t : ℝ} {i : PointIndex S m}
    {g : ℝ → S.surface.carrier → ℂ} {G : ℝ × ℂ → ℂ} {I : Set ℝ} (hI : I ∈ 𝓝 t) {r : ℝ} (hr : 0 < r)
    (hG : ∀ s ∈ ball (0 : ℂ) r, s ≠ 0 → DifferentiableAt ℝ G (t, s) ∧
      DifferentiableAt ℂ (fun u => G (t, u)) s)
    (hg : ∀ τ ∈ I, ∀ s ∈ ball (0 : ℂ) r, s ≠ 0 → g τ ((c τ).coordInv i s) = G (τ, s))
    (V : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), flowSpeed g t V ((c t).coordInv i s) =
        fderiv ℝ G (t, s) (1, 0) + deriv (fun u => G (t, u)) s *
          flowSpeed (fun τ => (c τ).coord i) t V ((c t).coordInv i s) ∧
      (coordinateDifferential (g t) ((c t).coordInv i s) = 0 →
        deriv (fun u => G (t, u)) s = 0) := by
  obtain ⟨U, hU, hdom, hsm⟩ := hc.2 t i
  obtain ⟨U', hUU, hU', hmem⟩ := mem_nhds_iff.1 hU
  have hci := (hc.eventually_coordInv t i).self_of_nhds
  have h0 : (c t).coordInv i 0 = (c t).point i := coordInv_zero _ i
  have hUev : ∀ᶠ s in 𝓝 (0 : ℂ), (t, (c t).coordInv i s) ∈ U' ∧
      s ∈ ((c t).insertion.coord i).target ∧ s ∈ ball (0 : ℂ) r := by
    refine Eventually.and ?_ (Eventually.and ?_ (ball_mem_nhds _ hr))
    · refine (continuousAt_const.prodMk
        (hci.2.continuousAt.comp (Continuous.prodMk_right t).continuousAt)).preimage_mem_nhds
        (hU'.mem_nhds ?_)
      show (t, (c t).coordInv i 0) ∈ U'
      rwa [h0]
    · exact ((c t).insertion.coord i).open_target.mem_nhds hci.1
  filter_upwards [hUev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s ⟨hsU, hst, hsr⟩
    (hs0 : s ≠ 0)
  set y := (c t).coordInv i s with hy
  have hys : (c t).coord i y = s := ((c t).insertion.coord i).right_inv hst
  obtain ⟨hGd, hGc⟩ := hG s hsr hs0
  -- near the point the family is its reading composed with the coordinate
  have hev : (fun q : ℝ × S.surface.carrier => g q.1 q.2) =ᶠ[𝓝 (t, y)]
      fun q => G (q.1, (c q.1).coord i q.2) := by
    have hcc : ContinuousAt (fun q : ℝ × S.surface.carrier => (c q.1).coord i q.2) (t, y) :=
      (hsm.contMDiffAt (mem_of_superset (hU'.mem_nhds hsU) hUU)).continuousAt
    filter_upwards [hU'.mem_nhds hsU, continuousAt_fst.preimage_mem_nhds hI,
      hcc.preimage_mem_nhds ((isOpen_ball.inter isOpen_compl_singleton).mem_nhds
        (show (c t).coord i y ∈ ball (0 : ℂ) r ∩ {(0 : ℂ)}ᶜ by rw [hys]; exact ⟨hsr, hs0⟩))]
      with q hqU hqI hq
    obtain ⟨hqr, hq0⟩ := hq
    rw [← hg q.1 hqI _ hqr hq0, (c q.1).coordInv_coord (hdom _ (hUU hqU))]
  have htime : HasDerivAt (fun τ => g τ y)
      (fderiv ℝ G (t, s) (1, deriv (fun τ => (c τ).coord i y) t)) t := by
    have hq : DifferentiableAt ℝ (fun τ => (c τ).coord i y) t := by
      have h := (hsm.contMDiffAt (mem_of_superset (hU'.mem_nhds hsU) hUU)).comp t
        (f := fun τ : ℝ => (τ, y)) (contMDiffAt_id.prodMk contMDiffAt_const)
      exact (contMDiffAt_iff_contDiffAt.1 h).differentiableAt (by simp)
    have hGd' : HasFDerivAt G (fderiv ℝ G (t, s)) (t, (c t).coord i y) := by
      rw [hys]; exact hGd.hasFDerivAt
    exact (hGd'.comp_hasDerivAt t (f := fun τ => (τ, (c τ).coord i y))
      ((hasDerivAt_id' t).prodMk hq.hasDerivAt)).congr_of_eventuallyEq
        ((Continuous.prodMk_left y).continuousAt.eventually hev)
  have hsl : HasFDerivAt (fun u => G (t, u))
      ((fderiv ℝ G (t, s)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) s :=
    hGd.hasFDerivAt.comp s (hasFDerivAt_prodMk_right t s)
  have hlin : ∀ v : ℂ, fderiv ℝ G (t, s) (0, v) = deriv (fun u => G (t, u)) s * v := fun v =>
    DFunLike.congr_fun (hsl.unique hGc.hasDerivAt.complexToReal_fderiv) v
  have hspace : ∀ v, coordinateDifferential (g t) y v =
      deriv (fun u => G (t, u)) s * coordinateDifferential ((c t).coord i) y v := fun v => by
    have hcd : MDifferentiableAt (M := S.surface.carrier) (𝓡 2) 𝓘(ℝ, ℂ) ((c t).coord i) y :=
      (((c t).contMDiffOn_coord i).contMDiffAt (((c t).insertion.coord i).open_source.mem_nhds
        (((c t).insertion.coord i).map_target hst))).mdifferentiableAt (by simp)
    have hev' : g t =ᶠ[𝓝 y] (fun u => G (t, u)) ∘ (c t).coord i :=
      (Continuous.prodMk_right t).continuousAt.eventually hev
    have hGs : HasDerivAt (fun u => G (t, u)) (deriv (fun u => G (t, u)) s) ((c t).coord i y) := by
      rw [hys]; exact hGc.hasDerivAt
    rw [coordinateDifferential, hev'.mfderiv_eq]
    exact DFunLike.congr_fun
      ((hGs.complexToReal_fderiv.hasMFDerivAt).comp y hcd.hasMFDerivAt).mfderiv v
  refine ⟨?_, fun h0 => ?_⟩
  swap
  · obtain ⟨v, hv⟩ := (bijective_coordinateDifferential_of_preservesAt
      ((c t).preservesAt_coord (((c t).insertion.coord i).map_target hst))).2 1
    have h := hspace v
    rw [h0, show coordinateDifferential ((c t).coord i) y v = 1 from hv, mul_one] at h
    exact h.symm
  simp only [flowSpeed]
  rw [htime.deriv, show (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (g t) y (V y) : ℂ) =
      coordinateDifferential (g t) y (V y) from rfl, hspace,
    show ((1 : ℝ), deriv (fun τ => (c τ).coord i y) t) =
      ((1 : ℝ), (0 : ℂ)) + (0, deriv (fun τ => (c τ).coord i y) t) by simp, map_add, hlin]
  show _ = _ + _ * (_ + coordinateDifferential ((c t).coord i) y (V y))
  ring

/-- **The motion of a family of functions and a function.** -/
theorem exists_isMotion_of_function (hc : IsSmoothPath c) {t : ℝ}
    {g : ℝ → S.surface.carrier → ℂ} {O : Set (ℝ × S.surface.carrier)} (hO : IsOpen O)
    (hOt : ∀ y ∉ range (c t).point, (t, y) ∈ O)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × S.surface.carrier => g q.1 q.2) O)
    (hgh : ∀ τ, (c τ).complexStructure.IsHolomorphicOn (g τ) {y | (τ, y) ∈ O})
    {φ : S.surface.carrier → ℂ}
    (hφ : (c t).complexStructure.IsHolomorphicOn φ (range (c t).point)ᶜ)
    (hcrit : ∀ y ∉ range (c t).point, ¬ Function.Bijective (coordinateDifferential (g t) y) →
      φ y = deriv (fun τ => g τ y) t ∧
      ∃ e : OpenPartialHomeomorph S.surface.carrier ℂ, y ∈ e.source ∧
        ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source ∧ ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ e.symm e.target ∧
        (fun v => v - e y) =O[𝓝 (e y)] fun v => fderiv ℝ (fun v => g t (e.symm v)) v 1)
    {ℓ : PointIndex S m → LaurentSeries ℂ}
    (hℓ : ∀ i, ∃ r > (0 : ℝ), ∃ I ∈ 𝓝 t, ∃ G : ℝ × ℂ → ℂ,
      (∀ s ∈ ball (0 : ℂ) r, s ≠ 0 → DifferentiableAt ℝ G (t, s) ∧
        DifferentiableAt ℂ (fun u => G (t, u)) s ∧ deriv (fun u => G (t, u)) s ≠ 0 ∧
        (c t).coordInv i s ∉ range (c t).point) ∧
      (∀ τ ∈ I, ∀ s ∈ ball (0 : ℂ) r, s ≠ 0 → g τ ((c τ).coordInv i s) = G (τ, s)) ∧
      (ℓ i).IsExpansionAtZero fun s =>
        (φ ((c t).coordInv i s) - fderiv ℝ G (t, s) (1, 0)) / deriv (fun u => G (t, u)) s) :
    ∃ V, IsMotion c t V ℓ := by
  classical
  set C := (c t).complexStructure
  let := C.chartedSpace
  have : RiemannSurface S.surface.carrier := C.isRiemannSurface
  set Ω : Set S.surface.carrier := (range (c t).point)ᶜ
  have hΩ : IsOpen Ω := (finite_range _).isClosed.isOpen_compl
  have hgt : C.IsHolomorphicOn (g t) Ω := fun y hy => hgh t y (hOt y hy)
  -- the field where the differential is bijective
  let V₀ : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y := fun y =>
    if h : Function.Bijective (coordinateDifferential (g t) y) then
      (h.2 (φ y - deriv (fun τ => g τ y) t)).choose
    else 0
  have hV₀ : ∀ V : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y, ∀ y,
      Function.Bijective (coordinateDifferential (g t) y) → V y = V₀ y →
        flowSpeed g t V y = φ y := fun V y h hV => by
    simp only [flowSpeed]
    rw [show (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (g t) y (V y) : ℂ) = φ y - deriv (fun τ => g τ y) t by
      rw [hV]
      show coordinateDifferential (g t) y (V₀ y) = _
      simp only [V₀, dif_pos h]
      exact (h.2 _).choose_spec]
    ring
  -- next to a regular point the family is one of coordinates with holomorphic speed
  have hregular : ∀ x ∈ Ω, Function.Bijective (coordinateDifferential (g t) x) →
      ∀ V : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y,
        (∀ᶠ y in 𝓝 x, Function.Bijective (coordinateDifferential (g t) y) ∧ V y = V₀ y) →
        IsCoordinateFamilyAt c g t x ∧
          ∃ N ∈ 𝓝 x, C.IsHolomorphicOn (flowSpeed g t V) N := by
    intro x hx hb V hV
    refine ⟨⟨O, hO.mem_nhds (hOt x hx), hg, hgh, hb⟩, ?_⟩
    obtain ⟨N, hNs, hNo, hxN⟩ := _root_.mem_nhds_iff.1 (hV.and (hΩ.mem_nhds hx))
    refine ⟨N, hNo.mem_nhds hxN, fun y hy => (hφ y (hNs hy).2).congr_of_eventuallyEq ?_⟩
    filter_upwards [hNo.mem_nhds hy] with y' hy'
    exact hV₀ V y' (hNs hy').1.1 (hNs hy').1.2
  -- next to a critical point
  have hfix : ∀ x ∈ Ω, ¬ Function.Bijective (coordinateDifferential (g t) x) →
      (∀ᶠ y in 𝓝[≠] x, Function.Bijective (coordinateDifferential (g t) y)) ∧
      ∃ z, IsCoordinateFamilyAt c z t x ∧ ∃ w : TangentSpace (𝓡 2) x, ∃ N ∈ 𝓝 x,
        C.IsHolomorphicOn (flowSpeed z t (Function.update V₀ x w)) N := by
    intro x hx hb
    obtain ⟨hφx, e, hxe, he, hes, hbig⟩ := hcrit x hx hb
    obtain ⟨z, hz⟩ := hc.1 t x
    obtain ⟨Uz, hUz, hzs, hzh, hzb⟩ := id hz
    obtain ⟨Oz, hOzU, hOz, hxOz⟩ := _root_.mem_nhds_iff.1 hUz
    set u := e x
    have hut : u ∈ e.target := e.map_source hxe
    set j : ℝ × ℂ → ℝ × S.surface.carrier := fun q => (q.1, e.symm q.2)
    have hj : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ j (univ ×ˢ e.target) :=
      contDiff_fst.contMDiff.contMDiffOn.prodMk
        (hes.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2)
    set T : Set (ℝ × ℂ) := (univ ×ˢ e.target) ∩ j ⁻¹' (O ∩ Oz)
    have hT : IsOpen T := hj.continuousOn.isOpen_inter_preimage
      (isOpen_univ.prod e.open_target) (hO.inter hOz)
    have huT : (t, u) ∈ T := ⟨⟨trivial, hut⟩, by
      show (t, e.symm (e x)) ∈ O ∩ Oz
      rw [e.left_inv hxe]; exact ⟨hOt x hx, hxOz⟩⟩
    set R : ℝ × ℂ → ℂ := fun q => g q.1 (e.symm q.2)
    set Z : ℝ × ℂ → ℂ := fun q => z q.1 (e.symm q.2)
    have hR : ContDiffOn ℝ ∞ R T :=
      contMDiffOn_iff_contDiffOn.1 (hg.comp (hj.mono inter_subset_left) fun q hq => hq.2.1)
    have hZ : ContDiffOn ℝ ∞ Z T :=
      contMDiffOn_iff_contDiffOn.1 (hzs.comp (hj.mono inter_subset_left) fun q hq => hOzU hq.2.2)
    have hslice : ∀ᶠ v in 𝓝 u, (t, v) ∈ T :=
      (Continuous.prodMk_right t).continuousAt.preimage_mem_nhds (hT.mem_nhds huT)
    -- derivatives read in the chart
    have hread : ∀ {f : ℝ → S.surface.carrier → ℂ}, ContDiffOn ℝ ∞ (fun q => f q.1 (e.symm q.2)) T →
        ∀ v, (t, v) ∈ T →
          MDifferentiableAt (M := S.surface.carrier) (𝓡 2) 𝓘(ℝ, ℂ) (f t) (e.symm v) →
          deriv (fun τ => f τ (e.symm v)) t =
              fderiv ℝ (fun q : ℝ × ℂ => f q.1 (e.symm q.2)) (t, v) (1, 0) ∧
            ∀ a : ℂ, fderiv ℝ (fun q : ℝ × ℂ => f q.1 (e.symm q.2)) (t, v) (0, a) =
              coordinateDifferential (f t) (e.symm v) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e.symm v a) ∧
              fderiv ℝ (fun v => f t (e.symm v)) v a =
                coordinateDifferential (f t) (e.symm v) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e.symm v a) := by
      intro f hf v hv hfd
      have hd := ((hf.contDiffAt (hT.mem_nhds hv)).differentiableAt (by simp)).hasFDerivAt
      have h1 := hd.comp v (hasFDerivAt_prodMk_right t v)
      have h2 : ∀ a : ℂ, fderiv ℝ (fun v => f t (e.symm v)) v a =
          coordinateDifferential (f t) (e.symm v) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e.symm v a) := fun a => by
        rw [← mfderiv_eq_fderiv]
        exact mfderiv_comp_apply v (g := f t) (f := e.symm) hfd
          ((hes.contMDiffAt (e.open_target.mem_nhds hv.1.2)).mdifferentiableAt (by simp)) a
      refine ⟨(hd.comp_hasDerivAt t (f := fun τ : ℝ => (τ, v))
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t v))).deriv, fun a => ⟨?_, h2 a⟩⟩
      rw [← h2 a]
      exact (DFunLike.congr_fun (h1 : HasFDerivAt (fun v => f t (e.symm v)) _ v).fderiv a).symm
    have hsm : ∀ {f : ℝ → S.surface.carrier → ℂ} {U : Set (ℝ × S.surface.carrier)}, IsOpen U →
        ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
          (fun q : ℝ × S.surface.carrier => f q.1 q.2) U →
        ∀ y, (t, y) ∈ U → MDifferentiableAt (M := S.surface.carrier) (𝓡 2) 𝓘(ℝ, ℂ) (f t) y :=
      fun hU hf y hy => ((hf.contMDiffAt (hU.mem_nhds hy)).comp y
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
    set ρ : ℂ → ℂ := fun v => fderiv ℝ (fun v => g t (e.symm v)) v 1
    have hne : ∀ᶠ v in 𝓝[≠] u, ρ v ≠ 0 ∧ (t, v) ∈ T := by
      obtain ⟨K, hK⟩ := hbig.bound
      filter_upwards [nhdsWithin_le_nhds hK, nhdsWithin_le_nhds hslice, self_mem_nhdsWithin]
        with v hv hvT hne
      refine ⟨fun h => hne (sub_eq_zero.1 (norm_le_zero_iff.1 ?_)), hvT⟩
      simpa [ρ, h] using hv
    have hbij : ∀ v, (t, v) ∈ T → ρ v ≠ 0 →
        Function.Bijective (coordinateDifferential (g t) (e.symm v)) := fun v hv h =>
      (C.eq_zero_or_bijective (hgh t _ hv.2.1)).resolve_left fun h0 => h (by
        show fderiv ℝ (fun v => g t (e.symm v)) v 1 = 0
        rw [((hread hR v hv (hsm hO hg _ hv.2.1)).2 1).2, h0]
        rfl)
    have hpunct : Tendsto e (𝓝[≠] x) (𝓝[≠] u) := by
      refine tendsto_nhdsWithin_iff.2
        ⟨(e.continuousAt hxe).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (e.open_source.mem_nhds hxe)]
        with y hy hys h
      exact hy (e.injOn hys hxe h)
    have hreg : ∀ᶠ y in 𝓝[≠] x, Function.Bijective (coordinateDifferential (g t) y) := by
      filter_upwards [hpunct.eventually hne, nhdsWithin_le_nhds (e.open_source.mem_nhds hxe)]
        with y hy hys
      have h := hbij _ hy.2 hy.1
      rwa [e.left_inv hys] at h
    refine ⟨hreg, z, hz, ?_⟩
    -- the speed of the coordinates is bounded next to the critical point
    set σ : S.surface.carrier → ℂ := flowSpeed z t V₀
    have hform : ∀ v, (t, v) ∈ T → ρ v ≠ 0 → σ (e.symm v) = fderiv ℝ Z (t, v) (1, 0) +
        fderiv ℝ Z (t, v) (0, 1) * ((φ (e.symm v) - fderiv ℝ R (t, v) (1, 0)) / ρ v) := by
      intro v hv h
      obtain ⟨hRt, hRs⟩ := hread hR v hv (hsm hO hg _ hv.2.1)
      obtain ⟨hZt, hZs⟩ := hread hZ v hv (hsm hOz (hzs.mono hOzU) _ hv.2.2)
      have hb' := hbij v hv h
      have hgV : coordinateDifferential (g t) (e.symm v) (V₀ (e.symm v)) =
          φ (e.symm v) - fderiv ℝ R (t, v) (1, 0) := by
        rw [← hRt]
        simp only [V₀, dif_pos hb']
        exact (hb'.2 _).choose_spec
      have hprop := coordinateDifferential_mul_comm C (hgh t _ hv.2.1)
        (hzh t _ (hOzU hv.2.2)) (V₀ (e.symm v)) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e.symm v (1 : ℂ))
      rw [hgV, ← (hZs 1).1, ← (hRs 1).2] at hprop
      show deriv (fun τ => z τ (e.symm v)) t +
        coordinateDifferential (z t) (e.symm v) (V₀ (e.symm v)) = _
      rw [hZt, mul_div_assoc', mul_comm (fderiv ℝ Z (t, v) (0, 1)), hprop,
        mul_div_cancel_left₀ _ h]
    -- the numerator vanishes to first order
    set num : ℂ → ℂ := fun v => φ (e.symm v) - fderiv ℝ R (t, v) (1, 0)
    have hnum : num =O[𝓝 u] ρ := by
      have hφd : DifferentiableAt ℝ (fun v => φ (e.symm v)) u :=
        ((MDifferentiableAt.comp (I' := 𝓡 2) u
          (show MDifferentiableAt (M := S.surface.carrier) (𝓡 2) 𝓘(ℝ, ℂ) φ (e.symm u) by
            rw [e.left_inv hxe]; exact C.mdifferentiableAt_real (hφ x hx))
          ((hes.contMDiffAt (e.open_target.mem_nhds hut)).mdifferentiableAt
            (by simp)))).differentiableAt
      have hRd : DifferentiableAt ℝ (fun v => fderiv ℝ R (t, v) (1, 0)) u :=
        ((((hR.contDiffAt (hT.mem_nhds huT)).fderiv_right (m := 1)
          (WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero).comp u
            (f := fun v : ℂ => (t, v)) ((differentiableAt_const t).prodMk differentiableAt_id)
          ).clm_apply (differentiableAt_const _)
      have h0 : num u = 0 := by
        simp only [num, u, e.left_inv hxe]
        rw [hφx, sub_eq_zero]
        simpa [R, u, e.left_inv hxe] using (hread hR u huT (hsm hO hg _ huT.2.1)).1
      have h1 := (hφd.sub hRd).hasFDerivAt.isBigO_sub
      refine IsBigO.trans ?_ hbig
      simpa [num, h0] using h1
    obtain ⟨K, hK⟩ := hnum.bound
    have hcont : ∀ a : ℝ × ℂ, ContinuousAt (fun v => fderiv ℝ Z (t, v) a) u := fun a =>
      (((hZ.continuousOn_fderiv_of_isOpen hT (by simp)).clm_apply
        continuousOn_const).continuousAt (hT.mem_nhds huT)).comp
          (Continuous.prodMk_right t).continuousAt
    have hbdd : ∀ᶠ y in 𝓝[≠] x, ‖σ y‖ ≤ ‖fderiv ℝ Z (t, u) (1, 0)‖ + 1 +
        (‖fderiv ℝ Z (t, u) (0, 1)‖ + 1) * |K| := by
      have hev : ∀ᶠ v in 𝓝[≠] u, ‖σ (e.symm v)‖ ≤ ‖fderiv ℝ Z (t, u) (1, 0)‖ + 1 +
          (‖fderiv ℝ Z (t, u) (0, 1)‖ + 1) * |K| := by
        filter_upwards [hne, nhdsWithin_le_nhds hK,
          nhdsWithin_le_nhds (((hcont (1, 0)).norm).eventually_le_const (lt_add_one _)),
          nhdsWithin_le_nhds (((hcont (0, 1)).norm).eventually_le_const (lt_add_one _))]
          with v ⟨hv, hvT⟩ hKv ha hb'
        rw [hform v hvT hv]
        refine (norm_add_le _ _).trans (add_le_add ha ?_)
        rw [norm_mul, norm_div]
        refine mul_le_mul hb' ?_ (div_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
        rw [div_le_iff₀ (norm_pos_iff.2 hv)]
        exact hKv.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _))
      filter_upwards [hpunct.eventually hev, nhdsWithin_le_nhds (e.open_source.mem_nhds hxe)]
        with y hy hys
      rwa [e.left_inv hys] at hy
    -- holomorphic off the point
    have hσ : ∀ᶠ y in 𝓝[≠] x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C.Curve) σ y := by
      filter_upwards [eventually_nhdsNE_eventually_nhds_iff.2 (hreg.and
        (nhdsWithin_le_nhds (hΩ.mem_nhds hx))), nhdsWithin_le_nhds
        ((Continuous.prodMk_right t).continuousAt.preimage_mem_nhds (hOz.mem_nhds hxOz))]
        with y hy hyz
      obtain ⟨hfam, N, hN, hhol⟩ := hregular y hy.self_of_nhds.2 hy.self_of_nhds.1 V₀
        (hy.mono fun y' h => ⟨h.1, rfl⟩)
      exact (eventually_mdifferentiableAt_flowSpeed hfam hN hhol
        (mem_of_superset (hOz.mem_nhds hyz) hOzU) hzs hzh).self_of_nhds
    -- remove the singularity
    set χ := chartAt ℂ x
    have hxχ : x ∈ χ.source := mem_chart_source ℂ x
    set ξ := χ x
    have hχs : Tendsto χ.symm (𝓝[≠] ξ) (𝓝[≠] x) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h := (χ.continuousAt_symm (χ.map_source hxχ)).tendsto
        rw [χ.left_inv hxχ] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (χ.open_target.mem_nhds (χ.map_source hxχ))] with v hv hvt h
        exact hv (show v = ξ by rw [← χ.right_inv hvt, show χ.symm v = x from h])
    obtain ⟨δ, hδ, hgood⟩ := Metric.mem_nhdsWithin_iff.1 ((hχs.eventually (hσ.and hbdd)).and
      (nhdsWithin_le_nhds (χ.open_target.mem_nhds (χ.map_source hxχ))))
    have hd : DifferentiableOn ℂ (σ ∘ χ.symm) (ball ξ δ \ {ξ}) := fun v hv => by
      obtain ⟨⟨hv1, -⟩, hvt⟩ := hgood hv
      exact (mdifferentiableAt_iff_differentiableAt.1 (hv1.comp (I' := 𝓘(ℂ)) v
        (((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (n := ω) x)
          ).contMDiffAt (χ.open_target.mem_nhds hvt)).mdifferentiableAt (by simp))
        )).differentiableWithinAt
    have hext := Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds ξ hδ) hd
      ⟨_, by rintro _ ⟨v, hv, rfl⟩; exact (hgood hv).1.2⟩
    obtain ⟨w, hw⟩ := hzb.2 (limUnder (𝓝[≠] ξ) (σ ∘ χ.symm) - deriv (fun τ => z τ x) t)
    refine ⟨w, χ.source ∩ χ ⁻¹' ball ξ δ, inter_mem (χ.open_source.mem_nhds hxχ)
      ((χ.continuousAt hxχ).preimage_mem_nhds (ball_mem_nhds ξ hδ)), fun y hy => ?_⟩
    have hopen : IsOpen (χ.source ∩ χ ⁻¹' ball ξ δ) := χ.isOpen_inter_preimage isOpen_ball
    change MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := S.surface.carrier) _ y
    refine MDifferentiableAt.congr_of_eventuallyEq
      (((hext.differentiableAt (isOpen_ball.mem_nhds hy.2)).mdifferentiableAt).comp (I' := 𝓘(ℂ)) y
        (mdifferentiableAt_atlas (chart_mem_atlas ℂ x) hy.1)) ?_
    filter_upwards [hopen.mem_nhds hy] with y' hy'
    by_cases hyx : y' = x
    · subst hyx
      show deriv (fun τ => z τ y') t + coordinateDifferential (z t) y'
        (Function.update V₀ y' w y') = _
      rw [Function.update_self, show coordinateDifferential (z t) y' w = _ from hw,
        Function.comp_apply, Function.update_self]
      ring
    · rw [Function.comp_apply, Function.update_of_ne fun h => hyx (χ.injOn hy'.1 hxχ h),
        Function.comp_apply, χ.left_inv hy'.1]
      simp only [σ, flowSpeed]
      rw [Function.update_of_ne hyx]
  -- the field
  choose hiso z hz w N hN hhol using hfix
  let V : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y := fun y =>
    if h : y ∈ Ω ∧ ¬ Function.Bijective (coordinateDifferential (g t) y) then w y h.1 h.2 else V₀ y
  have hV : ∀ y, Function.Bijective (coordinateDifferential (g t) y) → V y = V₀ y := fun y h =>
    dif_neg fun h' => h'.2 h
  refine ⟨V, fun x hx => ?_, fun i => ?_⟩
  · by_cases hb : Function.Bijective (coordinateDifferential (g t) x)
    · have hop := C.eventually_bijective hΩ hgt hx hb
      exact ⟨g, hregular x hx hb V (hop.mono fun y h => ⟨h, hV y h⟩)⟩
    · refine ⟨z x hx hb, hz x hx hb, ?_⟩
      obtain ⟨N', hN's, hN'o, hxN'⟩ := _root_.mem_nhds_iff.1
        (inter_mem (hN x hx hb) (eventually_nhdsWithin_iff.1 (hiso x hx hb)))
      refine ⟨N', hN'o.mem_nhds hxN', fun y hy => ?_⟩
      have h : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := S.surface.carrier)
          (flowSpeed (z x hx hb) t (Function.update V₀ x (w x hx hb))) y :=
        hhol x hx hb y (hN's hy).1
      change MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := S.surface.carrier) _ y
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [hN'o.mem_nhds hy] with y' hy'
      by_cases hyx : y' = x
      · subst hyx
        simp only [flowSpeed, Function.update_self]
        rw [show V y' = w y' hx hb from dif_pos ⟨hx, hb⟩]
      · simp only [flowSpeed]
        rw [Function.update_of_ne hyx, hV y' ((hN's hy').2 hyx)]
  · obtain ⟨r, hr, I, hI, G, hG, hread, hexp⟩ := hℓ i
    refine hexp.of_eventuallyEq ?_
    filter_upwards [flowSpeed_coordInv hc hI hr (fun s hs h => ⟨(hG s hs h).1, (hG s hs h).2.1⟩)
      hread V, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr), self_mem_nhdsWithin]
      with s ⟨hs, hcrit'⟩ hsr (hs0 : s ≠ 0)
    obtain ⟨hGd, hGc, hne, hnot⟩ := hG s hsr hs0
    have hb : Function.Bijective (coordinateDifferential (g t) ((c t).coordInv i s)) :=
      (C.eq_zero_or_bijective (hgt _ hnot)).resolve_left fun h0 => hne (hcrit' h0)
    rw [hV₀ V _ hb (hV _ hb)] at hs
    rw [hs, add_sub_cancel_left, mul_div_cancel_left₀ _ hne]

end PointedCurve

end FarTopology.ConformalBlocks

end
