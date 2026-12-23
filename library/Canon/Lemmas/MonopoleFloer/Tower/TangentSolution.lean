/-
Decaying solutions of the linearised equations along a reducible path over a flat connection.
-/
import Canon.Lemmas.MonopoleFloer.Tower.SpinorSolution

/-!
# The linearised equations along a path over a flat connection

Along a path of unit spinors over a flat connection the linearised flow equation has solutions for
all right hand sides with compact support in time, up to multiples of the spinors of the path and
infinitesimal gauge transformations.  They decay at both ends.

## Main result

* `MonopoleFloer.DiracBasis.exists_tangentSolution`
-/

open scoped ContDiff Quaternion Topology
open Manifold Module Filter
open FarTopology.InstantonClosed.Cylinder
open FurtherProofs FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}

/-- Decaying paths of sections tend smoothly to zero at both ends. -/
theorem tendsToField_zero_of_mem_weightedPaths {T : End ℝ (FrameFields e.isFrame SpinorPair)}
    {hT : SolvableOperator T} (hJ : IsJetScale hT) {r : ℝ} (hr : 0 < r)
    {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : v ∈ InstantonKnot.weightedPaths hT (-r) r)
    {l : Filter ℝ} (hl : l ≤ cocompact ℝ) :
    TendsToField e.toFun l (fun t => (extendedSection.symm ⇑(v t)).2) 0 := by
  have h1 (n : ℕ) : Tendsto (fun t => hT.embed n (v t)) l (𝓝 (hT.embed n 0)) := by
    obtain ⟨C, -, hC⟩ := exists_norm_embed_le_exp hr hv n
    rw [map_zero]
    refine squeeze_zero_norm hC ?_
    have h2 : Tendsto (fun t : ℝ => -r * |t|) l atBot :=
      ((tendsto_norm_cocompact_atTop (E := ℝ)).mono_left hl).const_mul_atTop_of_neg
        (neg_lt_zero.2 hr)
    simpa using (Real.tendsto_exp_atBot.comp h2).const_mul C
  have h2 := (tendsSmoothly_triple (hJ.tendsSmoothly h1)).2
  rwa [show (extendedSection.symm ⇑(0 : FrameFields e.isFrame SpinorPair)).2 = 0 from
    congrArg Prod.snd (map_zero extendedSection.symm)] at h2

variable {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ}
  (h : HasOneZero e.isFrame u q a) (F : DiracBasis e.isFrame u q a) {z : ℤ →₀ ℂ}
  (hz : z.support.Nonempty)

include h

omit [ConnectedSpace Y] in
/-- **The norm of a solution at its ends** for a weight with the rates of the solution. -/
theorem DiracBasis.exists_tendsto_weight_norm_flow {l : Filter ℝ}
    (hl : l ∈ ({atBot, atTop} : Set (Filter ℝ))) : ∃ c : ℝ, c ≠ 0 ∧ Tendsto (fun t =>
      Real.exp (weightExponent (F.value (z.support.max' hz)) (F.value (z.support.min' hz)) t) *
        √(∫ y, ‖F.flow z t y‖ ^ 2 ∂frameVolume e.toFun)) l (𝓝 c) := by
  have h0 (n : ℤ) (hn : n ∈ z.support) : ‖z n‖ ≠ 0 :=
    norm_ne_zero_iff.2 (Finsupp.mem_support_iff.1 hn)
  rcases hl with rfl | rfl
  · refine ⟨_, h0 _ (z.support.max'_mem hz), (F.tendsto_norm_flow h
      (F.tendsto_exp_atBot z.support.le_max')).congr' ?_⟩
    filter_upwards [eventually_lt_atBot (-1)] with t ht
    rw [(weightExponent_eventuallyEq_atBot _ _ t ht).eq_of_nhds]
  · refine ⟨_, h0 _ (z.support.min'_mem hz), (F.tendsto_norm_flow h
      (F.tendsto_exp_atTop fun k hk => z.support.min'_le k hk)).congr' ?_⟩
    filter_upwards [eventually_gt_atTop 1] with t ht
    rw [(weightExponent_eventuallyEq_atTop _ _ t ht).eq_of_nhds]

omit [ConnectedSpace Y] in
/-- The components of a solution of the linear equation at the flat connection. -/
theorem HasOneZero.hasDerivAt_components {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (direction e.isFrame u)} {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
    {f v : ℝ → FrameFields e.isFrame SpinorPair} (hJ : IsJetScale hT)
    (hv : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(v t))
    (hs : InstantonKnot.SolvesPath (freeOperator hn) (fun _ => h.term hn) f v) (t : ℝ) (y : Y) :
    HasDerivAt (fun s => (extendedSection.symm (v s)).2.1 y) (fun k =>
      (extendedSection.symm (f t)).2.1 y k -
        frameCurl e.isFrame (fun i z => (extendedSection.symm (v t)).2.1 z i) k y +
          2 * frameDeriv e.toFun k (extendedSection.symm (v t)).1 y) t ∧
    HasDerivAt (fun s => (extendedSection.symm (v s)).2.2 y) ((extendedSection.symm (f t)).2.2 y -
      reducibleDirac e.isFrame u q a (extendedSection.symm (v t)).2.2 y) t := by
  have h1 := (hasDerivAt_triple hJ h.isTame.isSmoothMap (fun _ => h.isSmoothField) hv hs).2 t
  have h2 := hasDerivAt_timeDeriv (isSmoothFamily_triple hv).2 t y
  obtain ⟨-, hb, hη⟩ := isSmoothExtended_symm (v t).contMDiff
  have h3 := fieldDerivative_reducible h.contMDiff_field h.field_ne_zero h.isTame h.contMDiff hb hη
  rw [h.fieldDerivative_form hb] at h3
  rw [h1] at h2
  refine ⟨h2.1.congr_deriv (funext fun k => ?_), h2.2.congr_deriv ?_⟩
  · have h4 : (fieldDerivative (gradient e.isFrame u q) ![(extendedSection.symm (v t)).2]
        (a, 0)).1 y k = _ := congrFun (congrFun (congrArg Prod.fst h3) y) k
    change (extendedSection.symm (f t)).2.1 y k - ((fieldDerivative (gradient e.isFrame u q)
      ![(extendedSection.symm (v t)).2] (a, 0)).1 y k +
        -2 * frameDeriv e.toFun k (extendedSection.symm (v t)).1 y) = _
    rw [h4]
    ring
  · have h4 : (fieldDerivative (gradient e.isFrame u q) ![(extendedSection.symm (v t)).2]
        (a, 0)).2 y = _ := congrFun (congrArg Prod.snd h3) y
    change (extendedSection.symm (f t)).2.2 y - ((fieldDerivative (gradient e.isFrame u q)
      ![(extendedSection.symm (v t)).2] (a, 0)).2 y + (extendedSection.symm (v t)).1 y •
        spinorSMul (direction e.isFrame u y) Complex.I 0) = _
    rw [h4]
    simp [spinorSMul]

include hz in
/-- **Decaying solutions** of the linearised equations for forms and spinors, up to multiples of the
spinor of the path and infinitesimal gauge transformations. -/
theorem DiracBasis.exists_tangentSolution {β : ℝ → Y → Fin 3 → ℝ} {σ : ℝ → Y → ℍ[ℝ]}
    (hβ : IsSmoothFunctionFamily β) (hσ : IsSmoothFunctionFamily σ) {R : ℝ}
    (hR : ∀ t, R ≤ |t| → β t = 0 ∧ σ t = 0) :
    ∃ (b : ℝ → Y → Fin 3 → ℝ) (η : ℝ → Y → ℍ[ℝ]) (f : ℝ → Y → ℝ) (x : ℝ → ℝ),
      IsSmoothFamily (fun t => (b t, η t)) ∧ IsSmoothFunctionFamily f ∧
      (∀ t y, HasDerivAt (fun s => b s y) (fun k => β t y k -
        frameCurl e.isFrame (fun i z => b t z i) k y +
          2 * frameDeriv e.toFun k (fun y => deriv (fun s => f s y) t) y) t) ∧
      (∀ t y, HasDerivAt (fun s => η s y) (σ t y -
        diracVariation e.isFrame u q a (b t) (F.path z t).spinor y - deriv (fun s => f s y) t •
          spinorSMul (direction e.isFrame u y) Complex.I ((F.path z t).spinor y) +
            x t • (F.path z t).spinor y - reducibleDirac e.isFrame u q a (η t) y +
              rate e.isFrame u q (F.path z t) • η t y) t) ∧
      ∀ l ∈ ({atBot, atTop} : Set (Filter ℝ)), TendsToField e.toFun l (fun t => (b t, η t)) 0 ∧
        ∃ g, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧ TendsSmoothly e.toFun l f g := by
  have hu := h.contMDiff_field
  have hu0 := h.field_ne_zero
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator hu hu0 hn
  have hJ := isJetScale_freeOperator hu hu0 hn hT
  have hc := hasSmoothCore_freeOperator hu hu0 hn hT
  have hz0 : z ≠ 0 := Finsupp.support_nonempty_iff.1 hz
  have hcs {c d : ℝ} {v : ℝ → FrameFields e.isFrame SpinorPair}
      (hv : v ∈ InstantonKnot.weightedPaths hT c d) :
      FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(v t) :=
    (hJ.isSmoothFamily_iff hc).2 (contDiff_embed_of_mem hv)
  set N : ℝ → ℝ := fun t => √(∫ y, ‖F.flow z t y‖ ^ 2 ∂frameVolume e.toFun) with hN
  have hN0 (t : ℝ) : N t ≠ 0 := (Real.sqrt_pos.2 (F.integral_norm_sq_flow_pos h hz0 t)).ne'
  -- the forms
  obtain ⟨r, hr, p, hp, hps⟩ := h.exists_formPath (hT := hT) hβ fun t ht => (hR t ht).1
  obtain ⟨g, hg, hgp⟩ := F.exists_mixedFlow h hz hp
  -- the spinors
  have hNσ : IsSmoothFunctionFamily fun t y => N t • σ t y :=
    ((F.contDiff_norm_flow h hz0).contMDiff.comp contMDiff_fst).smul hσ
  have hE : (fun t => spinorField e (hNσ.contMDiff t)) ∈ InstantonKnot.weightedPaths hT
      (F.value (z.support.max' hz) - r) (F.value (z.support.min' hz) + r) :=
    mem_weightedPaths_of_eq_zero (hJ.contDiff_embed (isSmoothFamily_pathSection
      ⟨fun t => (0, fun y => N t • σ t y), contMDiff_const, hNσ⟩)) (R := R) (fun t ht =>
        FrameFields.ext' ((congrArg (fun s => extendedSection (0, ((0, s) : Field Y)))
          (show (fun y => N t • σ t y) = 0 from funext fun y => by simp [(hR t ht).2])).trans
            (map_zero extendedSection))) _ _
  set b : ℝ → Y → Fin 3 → ℝ := fun t => (extendedSection.symm ⇑(p t)).2.1 with hb
  set c : ℝ → Y → ℝ := fun t => (extendedSection.symm ⇑(p t)).1 with hc'
  obtain ⟨x, y, ⟨k, hk, hky⟩, r', hr', ζ, hζ, E', hE', hEε⟩ := F.exists_spinorPath h hz hr
    (sub_mem hE hg) (ε := fun t m => N t • σ t m - (diracVariation e.isFrame u q a (b t)
      (F.flow z t) m + c t m • spinorSMul (direction e.isFrame u m) Complex.I (F.flow z t m)))
    fun t => (map_sub extendedSection.symm _ _).trans ((congrArg₂ (· - ·) (symm_spinorField _)
      (hgp t)).trans (Prod.ext (sub_zero _) (Prod.ext (sub_zero _) rfl)))
  -- the gauge transformations
  obtain ⟨G, X, hG, hG0, hG1⟩ := exists_pathPrimitive hc hr (add_mem hp hk)
  have hGs : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(G t) :=
    (hJ.isSmoothFamily_iff hc).2 fun n => contDiff_infty_iff_deriv.2
      ⟨fun t => (hG n t).differentiableAt, by
        rw [funext fun t => (hG n t).deriv]
        exact contDiff_embed_of_mem (add_mem hp hk) n⟩
  have hd (t : ℝ) (m : Y) : HasDerivAt (fun s => (extendedSection.symm (G s)).1 m)
      (c t m + y t) t := by
    refine (MonopoleKnot.hasDerivAt_components (hJ.hasDerivAt_of_coe hGs
      (by simpa only [SolvableOperator.embed_zero] using hG 0 t) m)).1.congr_deriv ?_
    have h1 := map_add extendedSection.symm ⇑(p t) ⇑(k t)
    rw [hky] at h1
    exact congrFun (congrArg Prod.fst h1) m
  have hd' (t : ℝ) : (fun m => deriv (fun s => (extendedSection.symm (G s)).1 m) t) =
      fun m => c t m + y t := funext fun m => (hd t m).deriv
  refine ⟨b, fun t m => (N t)⁻¹ • (extendedSection.symm (ζ t)).2.2 m,
    fun t => (extendedSection.symm (G t)).1, x, ⟨(isSmoothFamily_triple (hcs hp)).2.1, ?_⟩,
      (isSmoothFamily_triple hGs).1, fun t m => ?_, fun t m => ?_, fun l hl => ?_⟩
  · exact (((F.contDiff_norm_flow h hz0).inv hN0).contMDiff.comp contMDiff_fst).smul
      (isSmoothFamily_triple (hcs hζ)).2.2
  · refine (h.hasDerivAt_components hJ (hcs hp) hps t m).1.congr_deriv (funext fun k => ?_)
    have h1 : extendedSection.symm ⇑(pairSection e.isFrame (x := ((β t, 0) : Field Y))
      ⟨hβ.contMDiff t, contMDiff_const⟩) = (0, (β t, 0)) := extendedSection.symm_apply_apply _
    rw [hd', h1, frameDeriv_fun_add e.toFun k
      ((isSmoothExtended_symm (p t).contMDiff).1.mdifferentiableAt (by simp))
        mdifferentiableAt_const, FrameHodge.frameDeriv_constant, add_zero]
  · have h0 : HasDerivAt N (-(rate e.isFrame u q (F.path z t) * N t)) t :=
      F.hasDerivAt_norm_flow h hz0 t
    refine ((h0.fun_inv (hN0 t)).smul
      (h.hasDerivAt_components hJ (hcs hζ) hE' t m).2).congr_deriv ?_
    have h1 : diracVariation e.isFrame u q a (b t) (F.path z t).spinor =
        (N t)⁻¹ • diracVariation e.isFrame u q a (b t) (F.flow z t) :=
      h.diracVariation_smul (isSmoothExtended_symm (p t).contMDiff).2.1
        ((F.isSmoothFunctionFamily_flow h z).contMDiff t) _
    have h2 : reducibleDirac e.isFrame u q a
        (fun m => (N t)⁻¹ • (extendedSection.symm (ζ t)).2.2 m) =
          (N t)⁻¹ • reducibleDirac e.isFrame u q a (extendedSection.symm (ζ t)).2.2 :=
      reducibleDirac_smul hu hu0 h.isTame h.contMDiff (isSmoothExtended_symm (ζ t).contMDiff).2.2 _
    have h3 : (F.path z t).spinor m = (N t)⁻¹ • F.flow z t m := rfl
    rw [hEε, h1, h2, h3, (hd t m).deriv, SeibergWitten.spinorSMul_smul]
    have h4 := hN0 t
    simp only [Pi.smul_apply]
    match_scalars <;> field_simp
    ring
  · have hl' : l ≤ cocompact ℝ := by
      rcases hl with rfl | rfl
      exacts [atBot_le_cocompact, atTop_le_cocompact]
    refine ⟨⟨(tendsToField_zero_of_mem_weightedPaths hJ hr hp hl').1, ?_⟩, ?_⟩
    · obtain ⟨w, hw, hwt⟩ := F.exists_tendsto_weight_norm_flow h hz hl
      have h1 := (tendsToField_zero_of_mem_weightedPaths hJ hr' (exp_smul_mem_weightedPaths.2
        (by simpa only [sub_eq_add_neg] using hζ)) hl').2
      have h2 := tendsSmoothly_smul e.isFrame (fun t => (isSmoothExtended_symm
        (FrameFields.contMDiff _)).2.2) (g := 0) contMDiff_const (hwt.inv₀ hw) h1
      rw [smul_zero] at h2
      refine (funext fun t => funext fun m => ?_ :
        (fun t m => (N t)⁻¹ • (extendedSection.symm (ζ t)).2.2 m) = _) ▸ h2
      have h3 (c : ℝ) : extendedSection.symm ⇑(c • ζ t) = c • extendedSection.symm ⇑(ζ t) :=
        map_smul extendedSection.symm _ _
      rw [h3]
      simp only [Prod.smul_snd, Pi.smul_apply, smul_smul, mul_inv_rev]
      rw [inv_mul_cancel_right₀ (Real.exp_pos _).ne']
    · rcases hl with rfl | rfl
      · exact ⟨_, (isSmoothExtended_symm (0 : FrameFields e.isFrame SpinorPair).contMDiff).1,
          (tendsSmoothly_triple (hJ.tendsSmoothly fun n => by simpa only [map_zero] using hG0 n)).1⟩
      · exact ⟨_, (isSmoothExtended_symm X.contMDiff).1,
          (tendsSmoothly_triple (hJ.tendsSmoothly hG1)).1⟩

end MonopoleFloer
