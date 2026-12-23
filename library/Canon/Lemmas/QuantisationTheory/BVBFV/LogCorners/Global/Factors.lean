/-
The factors of the integrand of a graph have logarithmic corners.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.GraphFactors
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Global.Forms
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.TreeForms

/-!
# Factors of integrands in a patch

Read in a patch and in the coordinates of a model tree, a smooth form at a point, a smooth form at
a boundary point and a form smooth on the two-point space at two different points are smooth at
admissible coordinates, scales zero included.  So products of the factors of the integrand of a
graph are forms with logarithmic corners.

## Main results

* `QuantisationTheory.BVBFV.isBulkLogForm_value`: one factor.
* `QuantisationTheory.BVBFV.isBulkLogForm_wedgeForm_value`: products of factors.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open BVBFV
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n K m q : ℕ} {Q : PolarisedManifold n}

/-- The pull-back of a smooth form along a smooth map is smooth. -/
theorem contDiffOn_formPull {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {α : E → E [⋀^Fin q]→L[ℝ] ℝ} {t : Set E} {U s : Set X}
    {z : X → E} (hα : ContDiffOn ℝ ∞ α t) (hU : IsOpen U) (hsU : s ⊆ U) (hz : ContDiffOn ℝ ∞ z U)
    (hzt : MapsTo z s t) :
    ContDiffOn ℝ ∞ (fun x => (α (z x)).compContinuousLinearMap (fderiv ℝ z x)) s :=
  Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
    ((hα.comp (hz.mono hsU) hzt).prodMk
      ((hz.fderiv_of_isOpen hU (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).mono hsU))

namespace ModelTree

variable {P : Type} [DecidableEq P] [Fintype P] {wall : Finset P} (𝒯 : ModelTree P wall)

/-- Admissible coordinates give points of the half space. -/
theorem position_apply_zero_nonneg {c : TreeCoords P n} (hc : 𝒯.IsAdmissible c) (i : P) :
    0 ≤ 𝒯.position c i 0 := by
  by_cases hi : i ∈ wall
  · exact (𝒯.position_apply_zero_of_mem hi c).ge
  · rw [𝒯.position_apply_zero]
    exact mul_nonneg (𝒯.ratio_nonneg hc.1) (hc.2.1 i hi).le

/-- Near admissible coordinates with positive scales all coordinates give points of the half
space. -/
theorem eventually_position_apply_zero_nonneg {c : TreeCoords P n}
    (hc : c ∈ 𝒯.positiveCoords n) (i : P) :
    ∀ᶠ c' in 𝓝 c, 0 ≤ 𝒯.position c' i 0 := by
  by_cases hi : i ∈ wall
  · exact .of_forall fun c' => (𝒯.position_apply_zero_of_mem hi c').ge
  · exact (((continuous_apply (0 : Fin (n + 1))).comp
      (PiLp.continuous_ofLp 2 _ |>.comp (𝒯.contDiff_position i).continuous)).tendsto c).eventually
        (lt_mem_nhds (𝒯.position_apply_zero_pos hc.1 hc.2 hi)) |>.mono fun _ => le_of_lt

end ModelTree

namespace Patch

variable (C : Patch Q) (𝒯 : ModelTree (Fin K ⊕ Fin m) (boundaryWall K m))

theorem mdifferentiableWithinAt_toM {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : u ∈ C.domain)
    (h0 : 0 ≤ u 0) : MDifferentiableWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (𝓡∂ (n + 1)) C.toM {u | 0 ≤ u 0} u := by
  obtain ⟨x₀, v, O, hO, huO, hv, hC⟩ := C.exists_chart u hu h0
  have h := (mdifferentiableWithinAt_extChartAt_symm (I := 𝓡∂ (n + 1)) (hC u huO h0).1).comp
    (f := fun w => w - v) u
    ((differentiable_id.sub_const v) u).mdifferentiableAt.mdifferentiableWithinAt
    (u := range (𝓡∂ (n + 1))) (s := {u | 0 ≤ u 0}) fun w hw => by
      rw [mem_preimage, range_modelWithCornersEuclideanHalfSpace]
      simpa [hv] using hw
  exact h.congr_of_eventuallyEq (by
    filter_upwards [inter_mem_nhdsWithin _ (hO.mem_nhds huO)] with w hw
    exact (hC w hw.2 hw.1).2) (hC u huO h0).2

/-- The points of a configuration in a patch. -/
theorem configurationPoint_eq {X : Fin K ⊕ Fin m → EuclideanSpace ℝ (Fin (n + 1))}
    (p : Fin K ⊕ Fin m) (hp : X p ∈ C.domain) (hwall : p.isRight → X p 0 = 0) :
    configurationPoint Q.incl (C.bulkPoints X) (C.boundaryPoints X) p = C.toM (X p) := by
  rcases p with v | b
  · rfl
  · show Q.incl (C.toN _) = _
    rw [C.incl_toN _ (by rwa [horizontalLift_horizontalPart (hwall rfl)]),
      horizontalLift_horizontalPart (hwall rfl)]

/-- The velocity of a point of a configuration in a patch, read in tree coordinates. -/
theorem configurationPointDeriv_comp_eq {c : TreeCoords (Fin K ⊕ Fin m) n}
    (hc : c ∈ 𝒯.positiveCoords n) (p : Fin K ⊕ Fin m) (hp : 𝒯.position c p ∈ C.domain) :
    ((configurationPointDeriv Q.incl (C.boundaryPoints (𝒯.position c)) p).comp
        (C.configurationDeriv (𝒯.position c))).comp (fderiv ℝ 𝒯.position c) =
      (show TreeCoords (Fin K ⊕ Fin m) n →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
        mfderiv 𝓘(ℝ, TreeCoords (Fin K ⊕ Fin m) n) (𝓡∂ (n + 1))
          (fun c' => C.toM (𝒯.position c' p)) c) := by
  set f : TreeCoords (Fin K ⊕ Fin m) n → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun c' => 𝒯.position c' p with hf
  have hfd : DifferentiableAt ℝ f c := (𝒯.contDiff_position p).differentiable (by simp) c
  have hD : fderiv ℝ f c = (ContinuousLinearMap.proj p).comp (fderiv ℝ 𝒯.position c) :=
    fderiv_apply ((contDiff_pi.2 𝒯.contDiff_position).differentiable (by simp) c) p
  rcases p with v | b
  · have hH : f ⁻¹' {u | 0 ≤ u 0} ∈ 𝓝 c := 𝒯.eventually_position_apply_zero_nonneg hc _
    have h := ((C.mdifferentiableWithinAt_toM hp
      (𝒯.position_apply_zero_nonneg hc.1 _)).hasMFDerivWithinAt.comp c
        hfd.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt subset_rfl).hasMFDerivAt hH
    refine Eq.trans ?_ h.mfderiv.symm
    show _ = (C.tangentMap (f c)).comp (fderiv ℝ f c)
    rw [hD]
    rfl
  · set h₀ := horizontalPart (f c) with hh₀
    have hl : horizontalLift n h₀ = f c :=
      horizontalLift_horizontalPart (𝒯.position_apply_zero_of_mem (by simp) c)
    have hd : horizontalLift n h₀ ∈ C.domain := hl.symm ▸ hp
    have hg : DifferentiableAt ℝ (fun c' => horizontalProj n (f c')) c :=
      (horizontalProj n).differentiableAt.comp c hfd
    have hN : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) C.toN h₀ :=
      (C.contMDiffAt_toN _ hd).mdifferentiableAt (by simp)
    have hz : horizontalProj n (f c) = h₀ := horizontalProj_eq_horizontalPart _
    have h1 := (hz.symm ▸ hN).hasMFDerivAt.comp c hg.hasFDerivAt.hasMFDerivAt
    have h2 := (Q.smooth_incl.mdifferentiableAt (x := C.toN (horizontalProj n (f c)))
      (by simp)).hasMFDerivAt.comp c h1
    have heq : (fun c' => C.toM (f c')) =ᶠ[𝓝 c] Q.incl ∘ C.toN ∘ fun c' => horizontalProj n (f c') := by
      filter_upwards [(𝒯.contDiff_position (Sum.inr b)).continuous.tendsto c
        (C.isOpen_domain.mem_nhds hp)] with c' hc'
      have hl' : horizontalLift n (horizontalProj n (f c')) = f c' := by
        rw [horizontalProj_eq_horizontalPart]
        exact horizontalLift_horizontalPart (𝒯.position_apply_zero_of_mem (by simp) c')
      rw [comp_apply, comp_apply, C.incl_toN _ (hl'.symm ▸ hc'), hl']
    refine Eq.trans ?_ (h2.congr_of_eventuallyEq heq).mfderiv.symm
    have hDh : fderiv ℝ (fun c' => horizontalProj n (f c')) c =
        (horizontalProj n).comp (fderiv ℝ f c) :=
      ((horizontalProj n).hasFDerivAt.comp c hfd.hasFDerivAt).fderiv
    rw [hDh, hD, hz]
    rfl

end Patch

variable {G : GaugeData n Q.M Q.N}

/-- A smooth form at a point has logarithmic corners. -/
theorem isBulkLogForm_point (hincl : G.incl = Q.incl) (p : Fin K ⊕ Fin m)
    {f : (x : Q.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hf : Manifold.IsSmoothForm (𝓡∂ (n + 1)) f) :
    IsBulkLogForm fun x y => (PointFactor.point (k := K) (m := m) p q f).value G x y := by
  refine fun C => isHalfSpaceLogForm_of_isLogSmoothOn fun 𝒯 c₀ hc₀ hU => ?_
  obtain ⟨x₀, v, O', hO', huO, hv, hC⟩ := C.exists_chart _ (hU p)
    (𝒯.position_apply_zero_nonneg hc₀ p)
  have hp := 𝒯.contDiff_position (n := n) p
  refine ⟨(fun c => 𝒯.position c p) ⁻¹' (O' ∩ C.domain),
    (hO'.inter C.isOpen_domain).preimage hp.continuous, ⟨huO, hU p⟩,
    (isLogSmoothOn_of_contDiffOn (contDiffOn_formPull (hf x₀) isOpen_univ (subset_univ _)
      (hp.sub contDiff_const).contDiffOn
        fun c hc => (hC _ hc.1.1 (𝒯.position_apply_zero_nonneg hc.2 p)).1)).congr fun c hc => ?_⟩
  obtain ⟨⟨hcO, hcd⟩, hpos⟩ := hc
  have hev : ∀ᶠ c' in 𝓝 c, 𝒯.position c' p ∈ O' ∧ 0 ≤ 𝒯.position c' p 0 :=
    Eventually.and (hp.continuous.tendsto c (hO'.mem_nhds hcO))
      (𝒯.eventually_position_apply_zero_nonneg hpos p)
  have h := comp_mfderiv_eq (I := 𝓡∂ (n + 1)) f (f := fun c' => C.toM (𝒯.position c' p))
    (g := fun c' => 𝒯.position c' p - v) (z := c) (x₀ := x₀)
    ((hp.sub contDiff_const).differentiable (by simp) c)
    (hev.mono fun c' h => (hC _ h.1 h.2).1) (hev.mono fun c' h => (hC _ h.1 h.2).2)
  refine Eq.trans ?_ h
  rw [← C.configurationPointDeriv_comp_eq 𝒯 hpos p hcd,
    ← C.configurationPoint_eq p hcd fun h => 𝒯.position_apply_zero_of_mem (by simpa using h) c]
  cases G
  subst hincl
  rfl

/-- A smooth form at a boundary point has logarithmic corners. -/
theorem isBulkLogForm_boundary (b : Fin m)
    {f : (y : Q.N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ}
    (hf : Manifold.IsSmoothForm (𝓡 n) f) :
    IsBulkLogForm fun x y => (PointFactor.boundary (k := K) b q f).value G x y := by
  refine fun C => isHalfSpaceLogForm_of_isLogSmoothOn fun 𝒯 c₀ hc₀ hU => ?_
  set hb : TreeCoords (Fin K ⊕ Fin m) n → EuclideanSpace ℝ (Fin n) :=
    fun c => horizontalProj n (𝒯.position c (Sum.inr b)) with hhb
  have hlift : ∀ c, horizontalLift n (hb c) = 𝒯.position c (Sum.inr b) := fun c => by
    simp only [hhb, horizontalProj_eq_horizontalPart]
    exact horizontalLift_horizontalPart (𝒯.position_apply_zero_of_mem (by simp) c)
  set y₀ := C.toN (hb c₀)
  set e := extChartAt (𝓡 n) y₀
  have hd₀ : horizontalLift n (hb c₀) ∈ C.domain := (hlift c₀).symm ▸ hU _
  obtain ⟨W, hW', hWo, hW₀⟩ := eventually_nhds_iff.1
    (Eventually.and ((horizontalLift n).continuous.tendsto (hb c₀) (C.isOpen_domain.mem_nhds hd₀))
      ((C.contMDiffAt_toN _ hd₀).continuousAt (extChartAt_source_mem_nhds (I := 𝓡 n) y₀)))
  have hbC : ContDiff ℝ ∞ hb := (horizontalProj n).contDiff.comp (𝒯.contDiff_position _)
  have hg : ∀ h ∈ W, ContDiffAt ℝ ∞ (fun h => e (C.toN h)) h := fun h hh =>
    ((contMDiffAt_extChartAt' (by rw [← extChartAt_source (I := 𝓡 n)]; exact (hW' h hh).2)).comp h
      (C.contMDiffAt_toN h (hW' h hh).1)).contDiffAt
  have hgb : ∀ c ∈ hb ⁻¹' W, ContDiffAt ℝ ∞ (fun c => e (C.toN (hb c))) c := fun c hc =>
    (hg _ hc).comp c hbC.contDiffAt
  refine ⟨hb ⁻¹' W, hWo.preimage hbC.continuous, hW₀,
    (isLogSmoothOn_of_contDiffOn (contDiffOn_formPull (hf y₀) (hWo.preimage hbC.continuous)
      inter_subset_left (fun c hc => (hgb c hc).contDiffWithinAt)
        fun c hc => e.map_source (hW' _ hc.1).2)).congr fun c hc => ?_⟩
  have hev : ∀ᶠ h in 𝓝 (hb c), C.toN h ∈ e.source :=
    mem_of_superset (hWo.mem_nhds hc.1) fun h hh => (hW' h hh).2
  have h := comp_mfderiv_eq (I := 𝓡 n) f (f := C.toN) (g := fun h => e (C.toN h))
    (z := hb c) (x₀ := y₀) ((hg _ hc.1).differentiableAt (by simp))
    (hev.mono fun h hh => e.map_source hh) (hev.mono fun h hh => (e.left_inv hh).symm)
  rw [fderiv_fun_comp c ((hg _ hc.1).differentiableAt (by simp))
      (hbC.differentiable (by simp) c),
    show fderiv ℝ hb c = (horizontalProj n).comp ((ContinuousLinearMap.proj (Sum.inr b)).comp
        (fderiv ℝ 𝒯.position c)) by
      rw [← fderiv_apply ((contDiff_pi.2 𝒯.contDiff_position).differentiable (by simp) c) _]
      exact ((horizontalProj n).hasFDerivAt.comp c
        ((𝒯.contDiff_position (Sum.inr b)).differentiable (by simp) c).hasFDerivAt).fderiv]
  refine ContinuousAlternatingMap.ext fun w => ?_
  have hh := DFunLike.congr_fun h fun i => horizontalProj n (fderiv ℝ 𝒯.position c (w i) (Sum.inr b))
  simp only [ModelTree.pullbackForm, Patch.modelForm, PointFactor.value, Patch.boundaryPoints]
  exact hh

/-- A form smooth on the two-point space at two different points has logarithmic corners. -/
theorem isBulkLogForm_pair (hincl : G.incl = Q.incl) {p p' : Fin K ⊕ Fin m} (hpp : p ≠ p')
    {η : Q.PairForm q} (hη : IsSmoothOnTwoPoints Q η) :
    IsBulkLogForm fun x y => (PointFactor.pair p p' q η).value G x y := by
  refine fun C => isHalfSpaceLogForm_of_isLogSmoothOn fun 𝒯 c₀ hc₀ hU => ?_
  have hp := 𝒯.contDiff_position (n := n) p
  have hp' := 𝒯.contDiff_position (n := n) p'
  -- the form at positive scales in a chart at each of the two points
  have key : ∀ (x₀ x₀' : Q.M) (v v' : EuclideanSpace ℝ (Fin (n + 1)))
      (O O' : Set (EuclideanSpace ℝ (Fin (n + 1)))), IsOpen O → IsOpen O' →
      (∀ u ∈ O, 0 ≤ u 0 → u - v ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target ∧
        C.toM u = (extChartAt (𝓡∂ (n + 1)) x₀).symm (u - v)) →
      (∀ u ∈ O', 0 ≤ u 0 → u - v' ∈ (extChartAt (𝓡∂ (n + 1)) x₀').target ∧
        C.toM u = (extChartAt (𝓡∂ (n + 1)) x₀').symm (u - v')) →
      ∀ c ∈ 𝒯.positiveCoords n, 𝒯.position c p ∈ O ∩ C.domain →
        𝒯.position c p' ∈ O' ∩ C.domain →
        𝒯.pullbackForm (C.modelForm fun x y => (PointFactor.pair p p' q η).value G x y) c =
          (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀') η
            (𝒯.position c p - v, 𝒯.position c p' - v')).compContinuousLinearMap
              (fderiv ℝ (fun c' => (𝒯.position c' p - v, 𝒯.position c' p' - v')) c) := by
    intro x₀ x₀' v v' O O' hO hO' hC hC' c hc hcp hcp'
    have hev : ∀ᶠ c' in 𝓝 c, (𝒯.position c' p ∈ O ∧ 0 ≤ 𝒯.position c' p 0) ∧
        (𝒯.position c' p' ∈ O' ∧ 0 ≤ 𝒯.position c' p' 0) := by
      filter_upwards [hp.continuous.tendsto c (hO.mem_nhds hcp.1),
        𝒯.eventually_position_apply_zero_nonneg hc p,
        hp'.continuous.tendsto c (hO'.mem_nhds hcp'.1),
        𝒯.eventually_position_apply_zero_nonneg hc p'] with c' h1 h2 h3 h4
      exact ⟨⟨h1, h2⟩, h3, h4⟩
    have hd : DifferentiableAt ℝ (fun c' => 𝒯.position c' p - v) c :=
      (hp.sub contDiff_const).differentiable (by simp) c
    have hd' : DifferentiableAt ℝ (fun c' => 𝒯.position c' p' - v') c :=
      (hp'.sub contDiff_const).differentiable (by simp) c
    have h := comp_mfderiv_eq (I := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η
      (f := fun c' => (C.toM (𝒯.position c' p), C.toM (𝒯.position c' p')))
      (g := fun c' => (𝒯.position c' p - v, 𝒯.position c' p' - v')) (z := c) (x₀ := (x₀, x₀'))
      (hd.prodMk hd')
      (hev.mono fun c' h => by
        rw [extChartAt_prod]
        exact ⟨(hC _ h.1.1 h.1.2).1, (hC' _ h.2.1 h.2.2).1⟩)
      (hev.mono fun c' h => by
        simp only [comp_apply]
        rw [extChartAt_prod, (hC _ h.1.1 h.1.2).2, (hC' _ h.2.1 h.2.2).2]
        rfl)
    rw [mfderiv_prodMk (mfderiv_eq_of_eventuallyEq hd (hev.mono fun c' h => (hC _ h.1.1 h.1.2).1)
        (hev.mono fun c' h => (hC _ h.1.1 h.1.2).2)).1
      (mfderiv_eq_of_eventuallyEq hd' (hev.mono fun c' h => (hC' _ h.2.1 h.2.2).1)
        (hev.mono fun c' h => (hC' _ h.2.1 h.2.2).2)).1] at h
    refine Eq.trans ?_ h
    cases G
    subst hincl
    refine congrArg₂ (fun (a : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
        [⋀^Fin q]→L[ℝ] ℝ) L => a.compContinuousLinearMap L)
      (congrArg (fun z : Q.M × Q.M => (show (EuclideanSpace ℝ (Fin (n + 1)) ×
          EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ from η z))
        (Prod.ext (C.configurationPoint_eq p hcp.2 fun h =>
          𝒯.position_apply_zero_of_mem (by simpa using h) c)
          (C.configurationPoint_eq p' hcp'.2 fun h =>
            𝒯.position_apply_zero_of_mem (by simpa using h) c)))
      (congrArg₂ ContinuousLinearMap.prod (C.configurationPointDeriv_comp_eq 𝒯 hc p hcp.2)
        (C.configurationPointDeriv_comp_eq 𝒯 hc p' hcp'.2))
  have h₀ := 𝒯.position_apply_zero_nonneg hc₀
  obtain ⟨x₀, v, O, hO, huO, hv, hC⟩ := C.exists_chart _ (hU p) (h₀ p)
  by_cases hsame : 𝒯.position c₀ p' = 𝒯.position c₀ p
  · obtain ⟨φ, hφ, hφeq⟩ := 𝒯.exists_edge_extension hη x₀ hv hpp
    have hmem : ∀ c, 𝒯.IsAdmissible c → 𝒯.position c p ∈ O → 𝒯.position c p' ∈ O →
        𝒯.position c p - v ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target ∧
          𝒯.position c p' - v ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target := fun c hc h h' =>
      ⟨(hC _ h (𝒯.position_apply_zero_nonneg hc p)).1,
        (hC _ h' (𝒯.position_apply_zero_nonneg hc p')).1⟩
    refine ⟨(fun c => 𝒯.position c p) ⁻¹' (O ∩ C.domain) ∩
        (fun c => 𝒯.position c p') ⁻¹' (O ∩ C.domain),
      ((hO.inter C.isOpen_domain).preimage hp.continuous).inter
        ((hO.inter C.isOpen_domain).preimage hp'.continuous),
      ⟨⟨huO, hU p⟩, by rw [mem_preimage, hsame]; exact ⟨huO, hU p⟩⟩,
      (isLogSmoothOn_of_contDiffOn (hφ.mono fun c hc =>
        ⟨hc.2, hmem c hc.2 hc.1.1.1 hc.1.2.1⟩)).congr fun c hc => ?_⟩
    obtain ⟨⟨hcp, hcp'⟩, hpos⟩ := hc
    obtain ⟨h, h'⟩ := hmem c hpos.1 hcp.1 hcp'.1
    exact (key x₀ x₀ v v O O hO hO hC hC c hpos hcp hcp').trans (hφeq c hpos.1 h h' hpos.2).symm
  · obtain ⟨x₀', v', O', hO', huO', -, hC'⟩ := C.exists_chart _ (hU p') (h₀ p')
    obtain ⟨A, A', hA, hA', hAu, hAu', hdisj⟩ := t2_separation (Ne.symm hsame)
    refine ⟨(fun c => 𝒯.position c p) ⁻¹' (O ∩ C.domain ∩ A) ∩
        (fun c => 𝒯.position c p') ⁻¹' (O' ∩ C.domain ∩ A'),
      (((hO.inter C.isOpen_domain).inter hA).preimage hp.continuous).inter
        (((hO'.inter C.isOpen_domain).inter hA').preimage hp'.continuous),
      ⟨⟨⟨huO, hU p⟩, hAu⟩, ⟨huO', hU p'⟩, hAu'⟩,
      (isLogSmoothOn_of_contDiffOn (contDiffOn_pairPull hη (x₀, x₀') isOpen_univ (subset_univ _)
        ((hp.sub (contDiff_const (c := v))).prodMk (hp'.sub (contDiff_const (c := v')))).contDiffOn
          fun c hc => ?_)).congr fun c hc => ?_⟩
    · obtain ⟨⟨⟨⟨h, hd⟩, ha⟩, ⟨h', hd'⟩, ha'⟩, hadm⟩ := hc
      have hn := 𝒯.position_apply_zero_nonneg hadm p
      have hn' := 𝒯.position_apply_zero_nonneg hadm p'
      rw [extChartAt_prod]
      refine ⟨⟨(hC _ h hn).1, (hC' _ h' hn').1⟩, ?_⟩
      simp only [PartialEquiv.prod_symm, PartialEquiv.prod_coe]
      rw [← (hC _ h hn).2, ← (hC' _ h' hn').2]
      exact fun e => Set.disjoint_left.1 hdisj ha (C.injOn ⟨hd, hn⟩ ⟨hd', hn'⟩ e ▸ ha')
    · obtain ⟨⟨⟨hcp, -⟩, hcp', -⟩, hpos⟩ := hc
      exact key x₀ x₀' v v' O O' hO hO' hC hC' c hpos hcp hcp'

/-- **A regular factor has logarithmic corners.** -/
theorem isBulkLogForm_value (hincl : G.incl = Q.incl) (heta : IsSmoothOnTwoPoints Q G.eta)
    (s : PointFactor n K m Q.M Q.N) (hs : s.IsRegular) :
    IsBulkLogForm fun x y => s.value G x y := by
  cases s with
  | point p q f => exact isBulkLogForm_point hincl p hs
  | boundary b q f => exact isBulkLogForm_boundary b hs
  | edge p p' => exact isBulkLogForm_pair hincl hs heta
  | pair p p' q f => exact isBulkLogForm_pair hincl hs.1 hs.2

/-- **Products of regular factors have logarithmic corners.** -/
theorem isBulkLogForm_wedgeForm_value (hincl : G.incl = Q.incl)
    (heta : IsSmoothOnTwoPoints Q G.eta) (L : List (PointFactor n K m Q.M Q.N))
    (hL : ∀ s ∈ L, s.IsRegular) (N : ℕ) :
    IsBulkLogForm fun x y => _root_.BVBFV.wedgeForm N
      (L.map fun s => (⟨s.degree, s.value G x y⟩ : HomForm (ConfigurationVector n K m))) :=
  IsBulkLogForm.wedgeForm PointFactor.degree (fun s x y => s.value G x y) L
    (fun s hs => isBulkLogForm_value hincl heta s (hL s hs)) N

end QuantisationTheory.BVBFV

end
