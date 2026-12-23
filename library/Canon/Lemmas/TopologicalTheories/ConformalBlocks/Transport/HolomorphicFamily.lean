/-
Families of pointed curves which depend holomorphically on a complex parameter.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.FamilyExpansions
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.HolomorphicCurves
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Holomorphic families of pointed curves

On a holomorphic family of pointed curves the derivative `∂/∂p̄` of a family of functions is
again a function of the curve of the parameter, with expansions the derivatives of the expansions.  So families of functions with
normalised expansions have expansions holomorphic in the parameter, hence analytic along the real
line.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.IsFunctionFamily.isHolomorphicOn_paramDbar`.
* `FarTopology.ConformalBlocks.PointedCurve.IsFunctionFamily.paramDbar_mem_expansions`.
* `FarTopology.ConformalBlocks.contDiffOn_ofReal_of_wirtingerBar`: analyticity along the line.
-/

noncomputable section

open BordismB Filter Set Metric HahnSeries CFT StableMappingClass.Moduli
open scoped Topology Manifold ContDiff ComplexConjugate

namespace FarTopology.ConformalBlocks

/-- **Chain rule in the parameter**: along values `w` moving with the parameter, for a function
holomorphic in the value at the parameter in question. -/
theorem wirtingerBar_comp_param {G : ℂ × ℂ → ℂ} {w : ℂ → ℂ} {p : ℂ}
    (hG : DifferentiableAt ℝ G (p, w p)) (hs : DifferentiableAt ℂ (fun z => G (p, z)) (w p))
    (hw : DifferentiableAt ℝ w p) :
    wirtingerBar (fun q => G (q, w q)) p =
      wirtingerBar (fun q => G (q, w p)) p + deriv (fun z => G (p, z)) (w p) * wirtingerBar w p := by
  set D := fderiv ℝ G (p, w p)
  have h1 : HasFDerivAt (fun q => G (q, w q))
      (D.comp ((ContinuousLinearMap.id ℝ ℂ).prod (fderiv ℝ w p))) p :=
    hG.hasFDerivAt.comp p ((hasFDerivAt_id p).prodMk hw.hasFDerivAt)
  have h2 : HasFDerivAt (fun q => G (q, w p)) (D.comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) p :=
    hG.hasFDerivAt.comp p (hasFDerivAt_prodMk_left p (w p))
  have h3 : HasFDerivAt (fun z => G (p, z)) (D.comp (ContinuousLinearMap.inr ℝ ℂ ℂ)) (w p) :=
    hG.hasFDerivAt.comp (w p) (hasFDerivAt_prodMk_right p (w p))
  have hv : ∀ a b : ℂ, D (a, b) = D (a, 0) + deriv (fun z => G (p, z)) (w p) * b := fun a b => by
    have h4 : D (0, b) = deriv (fun z => G (p, z)) (w p) * b :=
      DFunLike.congr_fun (h3.unique hs.hasDerivAt.complexToReal_fderiv) b
    rw [← h4, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  simp only [wirtingerBar, h1.fderiv, h2.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.inl_apply]
  rw [hv 1, hv Complex.I]
  ring

/-- **The derivatives in parameter and point commute.** -/
theorem wirtinger_wirtingerBar_param {T : ℂ → ℂ → ℂ} {p z : ℂ}
    (hT : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => T q.1 q.2) (p, z)) :
    wirtinger (fun u => wirtingerBar (fun q => T q u) p) z =
        wirtingerBar (fun q => wirtinger (T q) z) p ∧
      wirtingerBar (fun u => wirtingerBar (fun q => T q u) p) z =
        wirtingerBar (fun q => wirtingerBar (T q) z) p := by
  set F : ℂ × ℂ → ℂ := fun q => T q.1 q.2
  have hd : ∀ᶠ q in 𝓝 (p, z), DifferentiableAt ℝ F q := by
    filter_upwards [(hT.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).eventually (by simp)] with q hq
      using hq.differentiableAt (by simp)
  have hL : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (p, z)) (p, z) :=
    ((hT.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt
      one_ne_zero).hasFDerivAt
  set L := fderiv ℝ (fderiv ℝ F) (p, z)
  have hsymm : ∀ a b, L a b = L b a :=
    second_derivative_symmetric_of_eventually (hd.mono fun q hq => hq.hasFDerivAt) hL
  have hev : ∀ a, HasFDerivAt (fun q => fderiv ℝ F q a)
      ((ContinuousLinearMap.apply ℝ ℂ a).comp L) (p, z) := fun a =>
    (ContinuousLinearMap.apply ℝ ℂ a).hasFDerivAt.comp (p, z) hL
  -- the two slices
  have hu : ∀ᶠ u in 𝓝 z, ∀ a, fderiv ℝ (fun q => T q u) p a = fderiv ℝ F (p, u) (a, 0) := by
    filter_upwards [(Continuous.prodMk_right p).continuousAt.eventually hd] with u hu a
    have h : HasFDerivAt (fun q => T q u)
        ((fderiv ℝ F (p, u)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) p :=
      hu.hasFDerivAt.comp p (f := fun q : ℂ => (q, u)) (hasFDerivAt_prodMk_left p u)
    rw [h.fderiv]
    rfl
  have hq : ∀ᶠ q in 𝓝 p, ∀ b, fderiv ℝ (T q) z b = fderiv ℝ F (q, z) (0, b) := by
    filter_upwards [(Continuous.prodMk_left z).continuousAt.eventually hd] with q hq b
    exact Beltrami.fderiv_slice (T := T) hq b
  have e1 : HasFDerivAt (fun u => wirtingerBar (fun q => T q u) p)
      ((2 : ℂ)⁻¹ • ((((ContinuousLinearMap.apply ℝ ℂ ((1 : ℂ), (0 : ℂ))).comp L).comp
          (ContinuousLinearMap.inr ℝ ℂ ℂ) +
        Complex.I • ((ContinuousLinearMap.apply ℝ ℂ (Complex.I, (0 : ℂ))).comp L).comp
          (ContinuousLinearMap.inr ℝ ℂ ℂ)))) z := by
    refine ((((hev _).comp z (hasFDerivAt_prodMk_right p z)).fun_add
      (((hev _).comp z (hasFDerivAt_prodMk_right p z)).const_smul Complex.I)).const_smul
        (2 : ℂ)⁻¹).congr_of_eventuallyEq ?_
    filter_upwards [hu] with u hu
    simp only [wirtingerBar, hu, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    ring
  have e2 : HasFDerivAt (fun q => wirtinger (T q) z)
      ((2 : ℂ)⁻¹ • ((((ContinuousLinearMap.apply ℝ ℂ ((0 : ℂ), (1 : ℂ))).comp L).comp
          (ContinuousLinearMap.inl ℝ ℂ ℂ) -
        Complex.I • ((ContinuousLinearMap.apply ℝ ℂ ((0 : ℂ), Complex.I)).comp L).comp
          (ContinuousLinearMap.inl ℝ ℂ ℂ)))) p := by
    refine ((((hev _).comp p (hasFDerivAt_prodMk_left p z)).fun_sub
      (((hev _).comp p (hasFDerivAt_prodMk_left p z)).const_smul Complex.I)).const_smul
        (2 : ℂ)⁻¹).congr_of_eventuallyEq ?_
    filter_upwards [hq] with q hq
    simp only [wirtinger, hq, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    ring
  have e3 : HasFDerivAt (fun q => wirtingerBar (T q) z)
      ((2 : ℂ)⁻¹ • ((((ContinuousLinearMap.apply ℝ ℂ ((0 : ℂ), (1 : ℂ))).comp L).comp
          (ContinuousLinearMap.inl ℝ ℂ ℂ) +
        Complex.I • ((ContinuousLinearMap.apply ℝ ℂ ((0 : ℂ), Complex.I)).comp L).comp
          (ContinuousLinearMap.inl ℝ ℂ ℂ)))) p := by
    refine ((((hev _).comp p (hasFDerivAt_prodMk_left p z)).fun_add
      (((hev _).comp p (hasFDerivAt_prodMk_left p z)).const_smul Complex.I)).const_smul
        (2 : ℂ)⁻¹).congr_of_eventuallyEq ?_
    filter_upwards [hq] with q hq
    simp only [wirtingerBar, hq, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    ring
  constructor
  · simp only [wirtinger, wirtingerBar] at e1 e2 ⊢
    simp only [e1.fderiv, e2.fderiv]
    simp only [smul_apply, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.apply_apply, smul_eq_mul, hsymm ((0 : ℂ), (1 : ℂ)),
      hsymm ((0 : ℂ), Complex.I)]
    ring
  · simp only [wirtingerBar] at e1 e3 ⊢
    simp only [e1.fderiv, e3.fderiv]
    simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.apply_apply, smul_eq_mul, hsymm ((0 : ℂ), (1 : ℂ)),
      hsymm ((0 : ℂ), Complex.I)]
    ring

/-- **A smooth function with `∂̄ = 0` is analytic along the real line.** -/
theorem contDiffOn_ofReal_of_wirtingerBar {a : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (ha : DifferentiableOn ℝ a U) (h : ∀ p ∈ U, wirtingerBar a p = 0) :
    ContDiffOn ℝ ω (fun t : ℝ => a t) ((↑) ⁻¹' U) := by
  have hd : DifferentiableOn ℂ a U := fun p hp =>
    (differentiableAt_of_wirtingerBar_eq_zero (ha.differentiableAt (hU.mem_nhds hp))
      (h p hp)).differentiableWithinAt
  exact ((hd.contDiffOn hU).restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff.contDiffOn
    fun t ht => ht

namespace PointedCurve

variable {S : MarkedSurface} {m : ℕ}

variable {C₀ : ComplexStructure S.surface} {c : ℂ → PointedCurve S m} {U : Set ℂ}
  {N : PointIndex S m → ℕ} {f : ℂ → S.surface.carrier → ℂ}

/-- The sets of points of a holomorphic family do not move. -/
theorem IsHolomorphicFamily.range_point_eq (hc : IsHolomorphicFamily c C₀ U) {p q : ℂ} (hp : p ∈ U)
    (hq : q ∈ U) : range (c p).point = range (c q).point :=
  congrArg range (funext (hc.point_eq p hp q hq))

/-- Off the points a family of functions is smooth at every point. -/
theorem IsFunctionFamily.contMDiffAt_off (hc : IsHolomorphicFamily c C₀ U)
    (hf : IsFunctionFamily c U N f) {p : ℂ} (hp : p ∈ U) {y : S.surface.carrier}
    (hy : y ∉ range (c p).point) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ (fun q : ℂ × S.surface.carrier => f q.1 q.2)
      (p, y) := by
  refine hf.contMDiffOn.contMDiffAt ?_
  have hopen : IsOpen (range (c p).point)ᶜ := (Set.finite_range _).isClosed.isOpen_compl
  filter_upwards [(hc.isOpen.prod hopen).mem_nhds ⟨hp, hy⟩] with q hq
  refine ⟨hq.1, ?_⟩
  rw [hc.range_point_eq hq.1 hp]
  exact hq.2

/-- **The derivative `∂/∂p̄` of a family of functions is holomorphic off the points.** -/
theorem IsFunctionFamily.isHolomorphicOn_paramDbar (hc : IsHolomorphicFamily c C₀ U)
    (hf : IsFunctionFamily c U N f) {p : ℂ} (hp : p ∈ U) :
    (c p).complexStructure.IsHolomorphicOn (fun y => wirtingerBar (fun q => f q y) p)
      (range (c p).point)ᶜ := by
  intro y hy
  set e : atlas ℂ C₀.Curve := ⟨_, chart_mem_atlas ℂ (M := C₀.Curve) y⟩
  have hye : y ∈ e.1.source := mem_chart_source ℂ (M := C₀.Curve) y
  have hy' : (e.1.symm (e.1 y) : S.surface.carrier) = y := e.1.left_inv hye
  set T : ℂ → ℂ → ℂ := fun q u => f q (e.1.symm u)
  obtain ⟨hW, hT⟩ := C₀.contDiffOn_reading
    (U := U ×ˢ (range (c p).point)ᶜ) (f := f)
    (fun q hq => (hf.contMDiffAt_off hc hq.1
      (by rw [hc.range_point_eq hq.1 hp]; exact hq.2)).contMDiffWithinAt)
    (hc.isOpen.prod (Set.finite_range _).isClosed.isOpen_compl) e
  set W := {q : ℂ × ℂ | q.2 ∈ e.1.target ∧
    (q.1, (e.1.symm q.2 : S.surface.carrier)) ∈ U ×ˢ (range (c p).point)ᶜ}
  set z := e.1 y
  have hpW : (p, z) ∈ W := ⟨e.1.map_source hye, hp, by rwa [hy']⟩
  have hTat : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => T q.1 q.2) (p, z) :=
    hT.contDiffAt (hW.mem_nhds hpW)
  obtain ⟨h1, h2⟩ := Beltrami.contDiffOn_wirtinger_param (T := T) hW hT
  set μ : ℂ → ℂ := fun q => Beltrami.coefficientOf (C₀.change (c q).complexStructure) e z
  have hμ : DifferentiableAt ℂ μ p := (hc.differentiableOn_coefficient e z hpW.1).differentiableAt (hc.isOpen.mem_nhds hp)
  have heq : (fun q => wirtingerBar (T q) z) =ᶠ[𝓝 p] fun q => μ q * wirtinger (T q) z := by
    filter_upwards [(Continuous.prodMk_left z).continuousAt.preimage_mem_nhds (hW.mem_nhds hpW)]
      with q hq
    refine C₀.wirtingerBar_eq_of_mdifferentiableAt (c q).complexStructure e hpW.1 ?_
    exact hf.isHolomorphicOn q hq.2.1 _ (by rw [hc.range_point_eq hq.2.1 hp]; exact hq.2.2)
  have hwd : DifferentiableAt ℝ (fun q => wirtinger (T q) z) p :=
    ((h1.contDiffAt (hW.mem_nhds hpW)).comp p
      (f := fun q : ℂ => (q, z)) (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  obtain ⟨hd1, hd2⟩ := wirtinger_wirtingerBar_param hTat
  have hkey : wirtingerBar (fun u => wirtingerBar (fun q => T q u) p) z =
      μ p * wirtinger (fun u => wirtingerBar (fun q => T q u) p) z := by
    rw [hd1, hd2, (wirtinger_congr heq).2, (wirtinger_mul (hμ.restrictScalars ℝ) hwd).2,
      (wirtinger_of_differentiableAt hμ).2, zero_mul, zero_add]
  have hDd : DifferentiableAt ℝ (fun u => wirtingerBar (fun q => T q u) p) z := by
    have h3 : ContDiffAt ℝ ∞ (fun u => wirtingerBar (fun q => T q u) p) z := by
      have hD := Beltrami.contDiffOn_wirtinger_param (T := fun u q => T q u)
        (W := Prod.swap ⁻¹' W) (hW.preimage continuous_swap)
        (hT.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun a ha => ha)
      exact (hD.2.contDiffAt ((hW.preimage continuous_swap).mem_nhds
        (show Prod.swap (z, p) ∈ W from hpW))).comp z
        (f := fun u : ℂ => (u, p)) (contDiffAt_id.prodMk contDiffAt_const)
    exact h3.differentiableAt (by simp)
  have h := C₀.mdifferentiableAt_of_wirtingerBar_eq (c p).complexStructure
    (f := fun y => wirtingerBar (fun q => f q y) p) e (e.1.map_source hye) hDd hkey
  rwa [hy'] at h

/-- The inverse coordinates of a holomorphic family, read in the coordinate of one parameter,
are holomorphic in the parameter there. -/
theorem IsHolomorphicFamily.eventually_differentiableAt_coordInv (hc : IsHolomorphicFamily c C₀ U)
    {p : ℂ} (hp : p ∈ U) (i : PointIndex S m) :
    ∀ᶠ s in 𝓝 (0 : ℂ),
      ((c p).coordInv i s ∈ (c p).coordDomain i ∧ (c p).coord i ((c p).coordInv i s) = s) ∧
        DifferentiableAt ℂ (fun q => (c p).coord i ((c q).coordInv i s)) p := by
  obtain ⟨O, hO, hdom, hcoord⟩ := hc.isSmoothFamily.2 p i
  obtain ⟨O', hO'O, hO'o, hO'c⟩ := mem_nhds_iff.1 hO
  have hinv := hc.isSmoothFamily.eventually_coordInv p i
  have hpre : ContinuousAt (fun b : ℂ × ℂ => (b.1, (c b.1).coordInv i b.2)) (p, 0) :=
    continuousAt_fst.prodMk hinv.self_of_nhds.2.continuousAt
  have hgood : ∀ᶠ b in 𝓝 (p, (0 : ℂ)), (b.1, (c b.1).coordInv i b.2) ∈ O' ∧
      DifferentiableAt ℂ (fun q => (c q).coord i ((c b.1).coordInv i b.2)) b.1 := by
    refine Eventually.and (hpre.preimage_mem_nhds (hO'o.mem_nhds ?_)) (hpre.eventually
      (p := fun a => DifferentiableAt ℂ (fun q => (c q).coord i a.2) a.1) ?_)
    · simpa [coordInv_zero] using hO'c
    · simpa [coordInv_zero] using hc.differentiableAt_coord i p hp
  filter_upwards [(Continuous.prodMk_right p).continuousAt.eventually
    (hgood.and (hinv.and hinv.eventually_nhds))] with s hs
  obtain ⟨⟨hsO, hsd⟩, ⟨hst, hsc⟩, hnear⟩ := hs
  set ξ := (c p).insertion.coord i
  set y := (c p).coordInv i s
  have hy : y ∈ ξ.source := ξ.map_target hst
  have hys : (c p).coord i y = s := ξ.right_inv hst
  refine ⟨⟨hy, hys⟩, ?_⟩
  -- the coordinates read in the coordinate of `p`
  set w : ℂ → ℂ := fun q => (c p).coord i ((c q).coordInv i s)
  set G : ℂ × ℂ → ℂ := fun b => (c b.1).coord i ((c p).coordInv i b.2)
  have hwp : w p = s := hys
  have hcp : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ ((c p).coord i) y :=
    ((c p).contMDiffOn_coord i).contMDiffAt (ξ.open_source.mem_nhds hy)
  have hw : ContDiffAt ℝ ∞ w p := contMDiffAt_iff_contDiffAt.1
    (hcp.comp p (hsc.comp p (f := fun q : ℂ => (q, s))
      (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt))
  have hG : ContDiffAt ℝ ∞ G (p, s) := contMDiffAt_iff_contDiffAt.1
    (((hcoord.mono hO'O).contMDiffAt (hO'o.mem_nhds hsO)).comp (p, s)
      (f := fun b : ℂ × ℂ => (b.1, (c p).coordInv i b.2))
      (contDiff_fst.contMDiff.contMDiffAt.prodMk
        (hsc.comp (p, s) (f := fun b : ℂ × ℂ => (p, b.2))
          (contDiff_const.prodMk contDiff_snd).contMDiff.contMDiffAt)))
  have hid : (fun u => G (p, u)) =ᶠ[𝓝 s] fun u => u := by
    filter_upwards [ξ.open_target.mem_nhds hst] with u hu
    exact ξ.right_inv hu
  have hconst : (fun q => G (q, w q)) =ᶠ[𝓝 p] fun _ => s := by
    have h1 : ∀ᶠ q in 𝓝 p, (c q).coordInv i s ∈ ξ.source :=
      (hsc.continuousAt.comp (f := fun q : ℂ => (q, s))
        (Continuous.prodMk_left s).continuousAt).preimage_mem_nhds (ξ.open_source.mem_nhds hy)
    have h2 : ∀ᶠ q in 𝓝 p, s ∈ ((c q).insertion.coord i).target := by
      filter_upwards [(Continuous.prodMk_left s).continuousAt.eventually hnear] with q hq using hq.1
    filter_upwards [h1, h2] with q hq1 hq2
    show (c q).coord i (ξ.symm (ξ ((c q).coordInv i s))) = s
    rw [ξ.left_inv hq1]
    exact ((c q).insertion.coord i).right_inv hq2
  have hcomp := wirtingerBar_comp_param (G := G) (w := w) (p := p)
    (by rw [hwp]; exact hG.differentiableAt (by simp))
    (by rw [hwp]; exact differentiableAt_id.congr_of_eventuallyEq hid)
    (hw.differentiableAt (by simp))
  rw [(wirtinger_congr hconst).2, (wirtinger_of_differentiableAt (differentiableAt_const s)).2,
    hwp, hid.deriv_eq, deriv_id'', one_mul] at hcomp
  have hG0 : wirtingerBar (fun q => G (q, s)) p = 0 := (wirtinger_of_differentiableAt hsd).2
  rw [hG0, zero_add] at hcomp
  exact differentiableAt_of_wirtingerBar_eq_zero (hw.differentiableAt (by simp)) hcomp.symm

/-- **At the points**: the derivative `∂/∂p̄` commutes with reading in the coordinates. -/
theorem IsFunctionFamily.eventually_paramDbar_coordInv (hc : IsHolomorphicFamily c C₀ U)
    (hf : IsFunctionFamily c U N f) {p : ℂ} (hp : p ∈ U) (i : PointIndex S m) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), wirtingerBar (fun q => f q ((c p).coordInv i s)) p =
      wirtingerBar (fun q => f q ((c q).coordInv i s)) p := by
  obtain ⟨V, -, hpV, r, hr, hdisc⟩ := hc.isSmoothFamily.exists_punctured_discs p
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (hc.eventually_differentiableAt_coordInv hp i),
    nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr),
    nhdsWithin_le_nhds ((Continuous.prodMk_right p).continuousAt.eventually
      (hc.isSmoothFamily.eventually_coordInv p i))] with s (hs0 : s ≠ 0) hs hsr hsi
  obtain ⟨⟨hy, hys⟩, hw⟩ := hs
  set ξ := (c p).insertion.coord i
  set y := (c p).coordInv i s
  have hyp : y ∉ range (c p).point := (hdisc p hpV i s hsr).2.2 hs0
  set w : ℂ → ℂ := fun q => (c p).coord i ((c q).coordInv i s)
  set G : ℂ × ℂ → ℂ := fun b => f b.1 ((c p).coordInv i b.2)
  have hwp : w p = s := hys
  have hG : ContDiffAt ℝ ∞ G (p, s) := contMDiffAt_iff_contDiffAt.1
    ((hf.contMDiffAt_off hc hp hyp).comp (p, s)
      (f := fun b : ℂ × ℂ => (b.1, (c p).coordInv i b.2))
      (contDiff_fst.contMDiff.contMDiffAt.prodMk
        (hsi.2.comp (p, s) (f := fun b : ℂ × ℂ => (p, b.2))
          (contDiff_const.prodMk contDiff_snd).contMDiff.contMDiffAt)))
  have hGs : DifferentiableAt ℂ (fun u => G (p, u)) s := by
    refine mdifferentiableAt_iff_differentiableAt.1 ?_
    exact (hf.isHolomorphicOn p hp y hyp).comp s (I' := 𝓘(ℂ))
      (((contMDiffOn_symm_of_mem_maximalAtlas ((c p).insertion.2 i).1).contMDiffAt
        (ξ.open_target.mem_nhds hsi.1)).mdifferentiableAt (by simp))
  have hev : (fun q => f q ((c q).coordInv i s)) =ᶠ[𝓝 p] fun q => G (q, w q) := by
    filter_upwards [(hsi.2.continuousAt.comp (f := fun q : ℂ => (q, s))
      (Continuous.prodMk_left s).continuousAt).preimage_mem_nhds (ξ.open_source.mem_nhds hy)] with q hq
    exact congrArg (f q) (ξ.left_inv hq).symm
  rw [(wirtinger_congr hev).2, wirtingerBar_comp_param (G := G) (w := w) (p := p)
    (by rw [hwp]; exact hG.differentiableAt (by simp)) (by rw [hwp]; exact hGs)
    (hw.restrictScalars ℝ), (wirtinger_of_differentiableAt hw).2, mul_zero, add_zero, hwp]

/-- **The derivatives `∂/∂p̄` of the expansions of a family expand a function of the curve.** -/
theorem IsFunctionFamily.paramDbar_mem_expansions (hc : IsHolomorphicFamily c C₀ U)
    (hf : IsFunctionFamily c U N f) {φ : ℂ → PointIndex S m → LaurentSeries ℂ}
    (hφ : ∀ q ∈ U, ∀ i, (φ q i).IsExpansionAtZero fun s => f q ((c q).coordInv i s))
    {p : ℂ} (hp : p ∈ U) :
    ∃ ψ ∈ (c p).insertion.expansions,
      (∀ i, (ψ i).IsExpansionAtZero fun s => wirtingerBar (fun q => f q ((c p).coordInv i s)) p) ∧
        ∀ i k, (ψ i).coeff k = wirtingerBar (fun q => (φ q i).coeff k) p := by
  have hU := hc.isOpen
  choose r hr H hH hHd hfH using hf.expansion
  choose d hd hde using fun i (v : ℂ) => exists_seriesFamily_div_pow
    (Q := fun q => fderiv ℝ (H i) q (v, 0)) hU (hr i)
    ((hH i).fderiv_of_isOpen (hU.prod isOpen_ball) (m := ∞) le_rfl |>.clm_apply contDiffOn_const)
    (fun q hq => differentiableOn_fderiv_param hU isOpen_ball (hH i) (hHd i) v hq) (N i)
  have hφH : ∀ i, ∀ q ∈ U, (φ q i).IsExpansionAtZero fun s => H i (q, s) / s ^ N i :=
    fun i q hq => by
    refine (hφ q hq i).of_eventuallyEq ?_
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) (hr i)), self_mem_nhdsWithin]
      with s hs (hs0 : s ≠ 0)
    exact hfH i q hq s hs hs0
  let ψ : PointIndex S m → LaurentSeries ℂ := fun i =>
    (2 : ℂ)⁻¹ • (d i 1 p + Complex.I • d i Complex.I p)
  have hψ : ∀ i, (ψ i).IsExpansionAtZero
      fun s => wirtingerBar (fun q => f q ((c p).coordInv i s)) p := fun i => by
    have h := (((hde i 1 p hp).add_series
      ((LaurentSeries.isExpansionAtZero_monomial 0 Complex.I).mul_series
        (hde i Complex.I p hp))).mul_series
      (LaurentSeries.isExpansionAtZero_monomial 0 (2 : ℂ)⁻¹))
    rw [show ψ i = (d i 1 p + single 0 Complex.I * d i Complex.I p) * single 0 (2 : ℂ)⁻¹ by
      rw [mul_comm]; simp [ψ, HahnSeries.single_zero_mul_eq_smul]]
    refine h.of_eventuallyEq ?_
    filter_upwards [hf.eventually_paramDbar_coordInv hc hp i,
      nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) (hr i)), self_mem_nhdsWithin]
      with s hs hsr (hs0 : s ≠ 0)
    have hev : (fun q => f q ((c q).coordInv i s)) =ᶠ[𝓝 p] fun q => H i (q, s) / s ^ N i :=
      eventually_of_mem (hU.mem_nhds hp) fun q hq => hfH i q hq s hsr hs0
    have hHs : ∀ v, fderiv ℝ (fun q => H i (q, s) / s ^ N i) p v =
        fderiv ℝ (H i) (p, s) (v, 0) / s ^ N i := fun v => by
      have h1 : HasFDerivAt (fun q => H i (q, s))
          ((fderiv ℝ (H i) (p, s)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) p :=
        (((hH i).contDiffAt ((hU.prod isOpen_ball).mem_nhds (show (p, s) ∈ U ×ˢ ball 0 (r i)
          from ⟨hp, hsr⟩))).differentiableAt (by simp)).hasFDerivAt.comp p
            (hasFDerivAt_prodMk_left p s)
      simp only [div_eq_mul_inv]
      rw [(h1.mul_const _).fderiv]
      simp [mul_comm]
    rw [hs, (wirtinger_congr hev).2, wirtingerBar, hHs, hHs]
    simp only [Pi.add_apply, Pi.mul_apply, zpow_zero, mul_one]
    ring
  refine ⟨ψ, mem_expansions_of_isHolomorphicOn _ (hf.isHolomorphicOn_paramDbar hc hp) hψ, hψ,
    fun i k => ?_⟩
  have hline : ∀ v, fderiv ℝ (fun q => (φ q i).coeff k) p v = (d i v p).coeff k := fun v => by
    have h1 := hasLineDerivAt_coeff_div_pow hU (hr i) (hH i) (hHd i) (hφH i) hp v (hde i v p hp) k
    obtain ⟨φ₀, hφ₀, hφ₀e⟩ := exists_seriesFamily_div_pow hU (hr i) (hH i) (hHd i) (N i)
    have hdd : DifferentiableAt ℝ (fun q => (φ q i).coeff k) p :=
      (((hφ₀.1 k).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).congr_of_eventuallyEq
        (eventually_of_mem (hU.mem_nhds hp) fun q hq =>
          congrArg (fun a : LaurentSeries ℂ => a.coeff k) ((hφH i q hq).eq_series (hφ₀e q hq)))
    exact ((hdd.hasFDerivAt.hasLineDerivAt v).unique h1)
  simp only [ψ, HahnSeries.coeff_smul, HahnSeries.coeff_add, smul_eq_mul, wirtingerBar, hline]
  ring

end PointedCurve

end FarTopology.ConformalBlocks

end
