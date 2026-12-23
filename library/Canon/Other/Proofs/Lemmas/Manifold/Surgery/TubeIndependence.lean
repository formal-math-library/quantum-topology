import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeGermGluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeStraightening
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Surgery depends only on cores and framing planes

Two oriented tubes about one knot, the real annulus of the second lying near the core in the real
annulus of the first, differ near the core by a symmetry of the solid torus and a diffeomorphism
supported in the first tube. Surgeries on two framed links related in this way give the same
manifolds.

## Main results

* `Canon.IsFramedLinkTubes.isFramedSurgery_iff`
-/

noncomputable section

open Topology Module Set Filter Function
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon

open UnknotTube (V)
open TubeStraightening

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace V N] [IsManifold (𝓡 3) ∞ N]
  {o : ManifoldOrientation (𝓡 3) M} {o₁ : ManifoldOrientation (𝓡 3) N}
  {K : Set M} {τ τ' : Circle × ℂ → M}

namespace TubeStraightening

/-- A lift to the covers of the transition, near the core, from the tube `τ'` to the tube `τ`. -/
structure IsCoreLift (τ τ' : Circle × ℂ → M) (G : V → V) : Prop where
  contDiff : ContDiff ℝ ∞ G
  periodic : ∃ m : ℤ, ∀ v, G (v + shiftVec) = G v + (m : ℝ) • shiftVec
  eq_near : ∃ δ : ℝ, 0 < δ ∧ ∀ v, ‖discPart v‖ ≤ δ →
    τ (solidTorusCoord (G v)) = τ' (solidTorusCoord v)

theorem isLocalDiffeomorph_coord (hτ : IsOrientedTube o K τ) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (τ ∘ solidTorusCoord) := fun v =>
  (TubeGluing.isLocalDiffeomorph_solidTorusCoord v).comp _ _ (hτ.isLocalDiffeomorph _)

/-- The transition between two tubes about one knot has a lift. -/
theorem exists_isCoreLift (hτ : IsOrientedTube o K τ) (hτ' : IsOrientedTube o K τ') :
    ∃ G, IsCoreLift τ τ' G := by
  have hcompact : IsCompact (univ : Set Circle) := isCompact_univ
  obtain ⟨u, w, -, hwo, hu, hw0, huw⟩ := generalized_tube_lemma hcompact
    (isCompact_singleton (x := (0 : ℂ))) (hτ.isOpenEmbedding.isOpen_range.preimage
      hτ'.isOpenEmbedding.continuous) fun p hp => by
      have h1 : τ' p ∈ K := hτ'.range_core.subset ⟨p.1, congrArg τ' (Prod.ext rfl hp.2.symm)⟩
      rw [← hτ.range_core] at h1
      obtain ⟨z, hz⟩ := h1
      exact ⟨(z, 0), hz⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hwo 0 (hw0 rfl)
  let f : ContDiffBump (0 : ℂ) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  let sq : Circle × ℂ → Circle × ℂ := fun q => (q.1, f q.2 • q.2)
  have hsq : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ sq :=
    contMDiff_fst.prodMk ((f.contDiff.smul contDiff_id).contMDiff.comp contMDiff_snd)
  have hmem : ∀ q, τ' (sq q) ∈ range τ := fun q => huw ⟨hu (mem_univ _), hball <| by
    rw [mem_ball_zero_iff]
    show ‖f q.2 • q.2‖ < ε
    by_cases h : f q.2 = 0
    · simpa [h] using hε
    · have : dist q.2 0 < f.rOut := lt_of_not_ge fun hge => h (f.zero_of_le_dist hge)
      rw [dist_zero_right] at this
      rw [norm_smul, Real.norm_of_nonneg f.nonneg]
      calc _ ≤ 1 * ‖q.2‖ := mul_le_mul_of_nonneg_right f.le_one (norm_nonneg _)
        _ < ε := by rw [one_mul]; linarith [show f.rOut = ε / 2 from rfl]⟩
  let e := hτ.isOpenEmbedding.isEmbedding.toHomeomorph
  let g : V → Circle × ℂ := fun v => e.symm ⟨_, hmem (solidTorusCoord v)⟩
  have hg : Continuous g := e.symm.continuous.comp
    ((hτ'.isOpenEmbedding.continuous.comp (hsq.continuous.comp
      TubeGluing.isLocalDiffeomorph_solidTorusCoord.contMDiff.continuous)).subtype_mk _)
  have hgτ : ∀ v, τ (g v) = τ' (sq (solidTorusCoord v)) := fun v =>
    congrArg Subtype.val (e.apply_symm_apply ⟨_, hmem (solidTorusCoord v)⟩)
  obtain ⟨a₀, ha₀⟩ := Circle.exp_surjective (g 0).1
  obtain ⟨A, ⟨-, hA⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun v => (g v).1, continuous_fst.comp hg⟩ : C(V, Circle)) 0 a₀ ha₀
  have hA' : ∀ v, Circle.exp (A v) = (g v).1 := congr_fun hA
  let G : V → V := fun v => UnknotTube.splitEquiv.symm (A v, (g v).2)
  have hG0 : ∀ v, G v 0 = A v := fun v => by simp [G, UnknotTube.splitEquiv]
  have hGd : ∀ v, discPart (G v) = (g v).2 := fun v => by
    apply Complex.ext <;> simp [G, discPart_apply, UnknotTube.splitEquiv]
  have hGc : ∀ v, solidTorusCoord (G v) = g v := fun v => by
    rw [solidTorusCoord_eq, hG0, hGd, hA']
  have hGcont : Continuous G :=
    UnknotTube.splitEquiv.symm.continuous.comp (A.continuous.prodMk (continuous_snd.comp hg))
  have hsmooth : ContDiff ℝ ∞ G := by
    refine ContMDiff.contDiff fun v => ?_
    refine (isLocalDiffeomorph_coord hτ (G v)).contMDiffAt_of_comp_o hGcont.continuousAt ?_
    rw [show (τ ∘ solidTorusCoord) ∘ G = τ' ∘ sq ∘ solidTorusCoord from
      funext fun v => (congrArg τ (hGc v)).trans (hgτ v)]
    exact ((hτ'.isLocalDiffeomorph.contMDiff.comp hsq).comp
      TubeGluing.isLocalDiffeomorph_solidTorusCoord.contMDiff) v
  have hgp : ∀ v, g (v + shiftVec) = g v := fun v => by
    have : solidTorusCoord (v + shiftVec) = solidTorusCoord v := by
      rw [solidTorusCoord_eq, solidTorusCoord_eq, discPart_add_shiftVec]
      simp [shiftVec, axisPoint]
    simp only [g, this]
  have hconst := Circle.isCoveringMap_exp.const_of_comp
    (g := fun v : V => A (v + shiftVec) - A v) (by fun_prop) fun v w => by
      simp only [Circle.exp_sub, hA', hgp, div_self']
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1
    (show Circle.exp (A (0 + shiftVec) - A 0) = 1 by rw [Circle.exp_sub, hA', hA', hgp, div_self'])
  refine ⟨G, hsmooth, ⟨m, fun v => ?_⟩, ε / 4, by positivity, fun v hv => ?_⟩
  · have h0 : A (v + shiftVec) - A v = (m : ℝ) * (2 * Real.pi) := (hconst v 0).trans hm
    apply UnknotTube.splitEquiv.injective
    refine Prod.ext ?_ ?_
    · show G (v + shiftVec) 0 = (G v + (m : ℝ) • shiftVec) 0
      have hs : (shiftVec : V) 0 = 2 * Real.pi := by simp [shiftVec, axisPoint]
      simp [hG0, hs]
      linarith
    · show discPart (G (v + shiftVec)) = discPart (G v + (m : ℝ) • shiftVec)
      rw [hGd, hgp, map_add, map_smul, hGd, shiftVec, discPart_axisPoint, smul_zero, add_zero]
  · rw [hGc, hgτ]
    congr 1
    refine Prod.ext rfl ?_
    show f (solidTorusCoord v).2 • (solidTorusCoord v).2 = _
    rw [f.one_of_mem_closedBall, one_smul]
    rw [mem_closedBall_zero_iff]
    exact hv

namespace IsCoreLift

variable {G : V → V}

omit [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M] in
theorem comp_tubeReversal (h : IsCoreLift τ τ' G) :
    ∃ L : V →L[ℝ] V, (∀ v, L v = !₂[-v 0, v 1, -v 2]) ∧
      IsCoreLift τ (τ' ∘ tubeReversal) (G ∘ L) := by
  let L : V →L[ℝ] V := LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[-v 0, v 1, -v 2]
      map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }
  refine ⟨L, fun v => rfl, h.contDiff.comp L.contDiff, ?_, ?_⟩
  · obtain ⟨m, hm⟩ := h.periodic
    refine ⟨-m, fun v => ?_⟩
    have : L (v + shiftVec) + shiftVec = L v := by
      ext i; fin_cases i <;> simp [L, shiftVec, axisPoint]
    show G (L (v + shiftVec)) = G (L v) + _
    rw [← this, hm]
    simp
  · obtain ⟨δ, hδ, hG⟩ := h.eq_near
    refine ⟨δ, hδ, fun v hv => ?_⟩
    have hL : discPart (L v) = (starRingEnd ℂ) (discPart v) := by
      apply Complex.ext <;> simp [L, discPart_apply]
    rw [comp_apply, comp_apply, hG (L v) (by rwa [hL, Complex.norm_conj]), tubeReversal_apply,
      solidTorusCoord_eq, solidTorusCoord_eq, hL]
    simp [L, Circle.exp_neg]

omit [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M] in
theorem comp_discHalfTurn (h : IsCoreLift τ τ' G) :
    ∃ L : V →L[ℝ] V, (∀ v, L v = !₂[v 0, -v 1, -v 2]) ∧
      IsCoreLift τ (τ' ∘ discHalfTurn) (G ∘ L) := by
  let L : V →L[ℝ] V := LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[v 0, -v 1, -v 2]
      map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }
  refine ⟨L, fun v => rfl, h.contDiff.comp L.contDiff, ?_, ?_⟩
  · obtain ⟨m, hm⟩ := h.periodic
    refine ⟨m, fun v => ?_⟩
    have : L (v + shiftVec) = L v + shiftVec := by
      ext i; fin_cases i <;> simp [L, shiftVec, axisPoint]
    show G (L (v + shiftVec)) = G (L v) + _
    rw [this, hm]
  · obtain ⟨δ, hδ, hG⟩ := h.eq_near
    refine ⟨δ, hδ, fun v hv => ?_⟩
    have hL : discPart (L v) = -discPart v := by
      apply Complex.ext <;> simp [L, discPart_apply]
    rw [comp_apply, comp_apply, hG (L v) (by rwa [hL, norm_neg]), discHalfTurn_apply,
      solidTorusCoord_eq, solidTorusCoord_eq, hL]
    simp [L]

/-- A lift keeps the axis. -/
theorem keeps_axis (hτ : IsOrientedTube o K τ) (hτ' : IsOrientedTube o K τ')
    (h : IsCoreLift τ τ' G) (s : ℝ) : discPart (G (axisPoint s)) = 0 := by
  obtain ⟨δ, hδ, hG⟩ := h.eq_near
  have h1 : τ (solidTorusCoord (G (axisPoint s))) ∈ K := by
    rw [hG _ (by simp [discPart_axisPoint, hδ.le]), solidTorusCoord_eq,
      discPart_axisPoint]
    exact hτ'.range_core.subset ⟨_, rfl⟩
  rw [← hτ.range_core] at h1
  obtain ⟨z, hz⟩ := h1
  exact (congrArg Prod.snd (hτ.isOpenEmbedding.injective hz)).symm

/-- Along the axis a lift keeps the direction of the axis. -/
theorem axis_velocity (hτ : IsOrientedTube o K τ) (hτ' : IsOrientedTube o K τ')
    (h : IsCoreLift τ τ' G) (t : ℝ) :
    discPart (fderiv ℝ G (axisPoint t) (axisPoint 1)) = 0 :=
  (discPart.hasFDerivAt.comp_hasDerivAt t (((h.contDiff.differentiable (by simp) _).hasFDerivAt
    ).comp_hasDerivAt t (hasDerivAt_axisPoint t))).unique
    ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq
      (.of_forall fun s => h.keeps_axis hτ hτ' s))

/-- Along the axis a lift has positive determinant. -/
theorem det_pos (hτ : IsOrientedTube o K τ) (hτ' : IsOrientedTube o K τ')
    (h : IsCoreLift τ τ' G) (t : ℝ) :
    0 < fderiv ℝ G (axisPoint t) (axisPoint 1) 0 *
      (fderiv ℝ G (axisPoint t) (EuclideanSpace.single 1 1) 1 *
          fderiv ℝ G (axisPoint t) (EuclideanSpace.single 2 1) 2 -
        fderiv ℝ G (axisPoint t) (EuclideanSpace.single 2 1) 1 *
          fderiv ℝ G (axisPoint t) (EuclideanSpace.single 1 1) 2) := by
  obtain ⟨δ, hδ, hG⟩ := h.eq_near
  have hGd : ∀ v, HasFDerivAt G (fderiv ℝ G v) v := fun v =>
    (h.contDiff.differentiable (by simp) v).hasFDerivAt
  have h0 := h.axis_velocity hτ hτ' t
  set D := fderiv ℝ G (axisPoint t) with hD
  have hdet : 0 < LinearMap.det D.toLinearMap := by
    refine (preservesOrientation_self_iff_det_pos _ (euclideanOrientation 3)).1 ?_
    have hev : (τ ∘ solidTorusCoord) ∘ G =ᶠ[𝓝 (axisPoint t)] τ' ∘ solidTorusCoord := by
      filter_upwards [(isOpen_lt discPart.continuous.norm continuous_const).mem_nhds
        (show ‖discPart (axisPoint t)‖ < δ by simpa [discPart_axisPoint] using hδ)] with v hv
        using hG v hv.le
    have hp := PreservesOrientationAt.of_comp_left
      (hτ.preservesOrientationAt_coord (G (axisPoint t)))
      ((hτ'.preservesOrientationAt_coord (axisPoint t)).congr hev)
      ((isLocalDiffeomorph_coord hτ _).mdifferentiableAt (by simp))
      (hGd _).differentiableAt.mdifferentiableAt
    unfold PreservesOrientationAt at hp
    rw [show differential (𝓡 3) (𝓡 3) G (axisPoint t) = D from (hGd _).hasMFDerivAt.mfderiv] at hp
    exact hp
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three] at hdet
  have e0 : axisPoint 1 = EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := rfl
  rw [discPart_apply, Complex.ext_iff, e0] at h0
  simp only [Complex.zero_re, Complex.zero_im] at h0
  simp [LinearMap.toMatrix_apply, h0.1, h0.2, e0] at hdet ⊢
  linarith

/-- Along the axis a lift is upper triangular with positive determinant. -/
theorem triangular (hτ : IsOrientedTube o K τ) (hτ' : IsOrientedTube o K τ')
    (hplane : ∀ z, ∀ᶠ t : ℝ in 𝓝 0, τ' (z, (t : ℂ)) ∈ τ '' {q | q.2.im = 0})
    (h : IsCoreLift τ τ' G) (t : ℝ) :
    discPart (G (axisPoint t)) = 0 ∧
      fderiv ℝ G (axisPoint t) (EuclideanSpace.single 1 1) 2 = 0 ∧
      0 < fderiv ℝ G (axisPoint t) (axisPoint 1) 0 *
        fderiv ℝ G (axisPoint t) (EuclideanSpace.single 1 1) 1 *
        fderiv ℝ G (axisPoint t) (EuclideanSpace.single 2 1) 2 := by
  have hdet := h.det_pos hτ hτ' t
  obtain ⟨δ, hδ, hG⟩ := h.eq_near
  have hGd : ∀ v, HasFDerivAt G (fderiv ℝ G v) v := fun v =>
    (h.contDiff.differentiable (by simp) v).hasFDerivAt
  refine ⟨h.keeps_axis hτ hτ' t, ?_⟩
  set D := fderiv ℝ G (axisPoint t) with hD
  have hline : HasDerivAt (fun s : ℝ => axisPoint t + s • EuclideanSpace.single 1 1)
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).const_add (axisPoint t)
  have h1 : D (EuclideanSpace.single 1 1) 2 = 0 := by
    refine ((UnknotTube.coord 2).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hGd _).comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp))).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [hplane (Circle.exp t), Metric.closedBall_mem_nhds (0 : ℝ) hδ] with s hs hsδ
    show G (axisPoint t + s • EuclideanSpace.single 1 1) 2 = 0
    set v := axisPoint t + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) with hv
    have hdv : discPart v = (s : ℂ) := by
      apply Complex.ext <;> simp [hv, discPart_apply, axisPoint]
    have hsd : ‖discPart v‖ ≤ δ := by simpa [hdv] using hsδ
    obtain ⟨q, hq, e⟩ := hs
    have e' : τ (solidTorusCoord (G v)) = τ q := by
      rw [hG v hsd, e, solidTorusCoord_eq, hdv, show v 0 = t by simp [hv, axisPoint]]
    have := congrArg (fun r : Circle × ℂ => r.2.im) (hτ.isOpenEmbedding.injective e')
    simpa [solidTorusCoord, show q.2.im = 0 from hq] using this
  refine ⟨h1, ?_⟩
  rw [h1] at hdet
  linarith

/-- A lift which keeps the direction of the axis commutes with the translation. -/
theorem shift_eq (hτ : IsOrientedTube o K τ) (hτ' : IsOrientedTube o K τ') (h : IsCoreLift τ τ' G)
    (h00 : ∀ t, 0 < fderiv ℝ G (axisPoint t) (axisPoint 1) 0) (v : V) :
    G (v + shiftVec) = G v + shiftVec := by
  obtain ⟨m, hm⟩ := h.periodic
  obtain ⟨δ, hδ, hG⟩ := h.eq_near
  let φ : ℝ → ℝ := fun t => G (axisPoint t) 0
  have hφd : ∀ t, HasDerivAt φ (fderiv ℝ G (axisPoint t) (axisPoint 1) 0) t := fun t =>
    (UnknotTube.coord 0).hasFDerivAt.comp_hasDerivAt t
      ((h.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_axisPoint t))
  have hmono : StrictMono φ := strictMono_of_deriv_pos fun t => (hφd t).deriv ▸ h00 t
  have hφ2 : φ (2 * Real.pi) = φ 0 + m * (2 * Real.pi) := by
    have := congrArg (fun v : V => v 0) (hm (axisPoint 0))
    simpa [φ, shiftVec, ← axisPoint_add, axisPoint_zero_apply] using this
  have h2π := Real.two_pi_pos
  have hm0 : 0 < m := by
    have := hmono h2π
    rw [hφ2] at this
    have h4 : (0 : ℝ) < m * (2 * Real.pi) := by linarith
    exact_mod_cast (mul_pos_iff_of_pos_right h2π).1 h4
  obtain rfl : m = 1 := by
    by_contra hne
    have h2 : (2 : ℝ) ≤ m := by exact_mod_cast (show (2 : ℤ) ≤ m by omega)
    obtain ⟨s, hs, hφs⟩ := intermediate_value_Ioo h2π.le
      (continuous_iff_continuousAt.2 fun t => (hφd t).continuousAt).continuousOn
      (show φ 0 + 2 * Real.pi ∈ Ioo (φ 0) (φ (2 * Real.pi)) from
        ⟨by linarith, by rw [hφ2]; nlinarith⟩)
    have key : ∀ r, τ (Circle.exp (φ r), 0) = τ' (Circle.exp r, 0) := fun r => by
      have := hG (axisPoint r) (by simp [discPart_axisPoint, hδ.le])
      rwa [solidTorusCoord_eq, solidTorusCoord_eq, h.keeps_axis hτ hτ' r, discPart_axisPoint,
        axisPoint_zero_apply] at this
    have he : τ' (Circle.exp s, 0) = τ' (Circle.exp 0, 0) := by
      rw [← key, ← key, hφs, Circle.exp_add_two_pi]
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst (hτ'.isOpenEmbedding.injective he))
    have h5 : (0 : ℝ) < n ∧ (n : ℝ) < 1 := by
      constructor <;> nlinarith [hs.1, hs.2, h2π]
    have h6 : (0 : ℤ) < n ∧ n < 1 := ⟨by exact_mod_cast h5.1, by exact_mod_cast h5.2⟩
    omega
  rw [hm]
  simp

/-- A normalised lift gives a diffeomorphism of the solid torus which agrees with the transition
near the core. -/
theorem exists_diffeomorph (hτ : IsOrientedTube o K τ) (hτ' : IsOrientedTube o K τ')
    (hside : ∀ t, fderiv ℝ G (axisPoint t) (EuclideanSpace.single 1 1) 2 = 0)
    (h : IsCoreLift τ τ' G) (h00 : ∀ t, 0 < fderiv ℝ G (axisPoint t) (axisPoint 1) 0)
    (h11 : ∀ t, 0 < fderiv ℝ G (axisPoint t) (EuclideanSpace.single 1 1) 1) :
    ∃ D : (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ),
      (∃ R : ℝ, ∀ q : Circle × ℂ, R ≤ ‖q.2‖ → D q = q) ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ q : Circle × ℂ, ‖q.2‖ < δ → τ (D q) = τ' q := by
  have htri : ∀ t, discPart (G (axisPoint t)) = 0 ∧
      fderiv ℝ G (axisPoint t) (EuclideanSpace.single 1 1) 2 = 0 ∧
      0 < fderiv ℝ G (axisPoint t) (axisPoint 1) 0 *
        fderiv ℝ G (axisPoint t) (EuclideanSpace.single 1 1) 1 *
        fderiv ℝ G (axisPoint t) (EuclideanSpace.single 2 1) 2 := fun t => by
    refine ⟨h.keeps_axis hτ hτ' t, hside t, ?_⟩
    have hdet := h.det_pos hτ hτ' t
    rw [hside t] at hdet
    linarith
  obtain ⟨δ, hδ, hG⟩ := h.eq_near
  obtain ⟨T, hT, δ', hδ', hTG⟩ := exists_move_of_triangular h.contDiff
    (h.shift_eq hτ hτ' h00) (fun t => (htri t).1) (fun t => (htri t).2.1) h00 h11 fun t =>
      (mul_pos_iff_of_pos_left (mul_pos (h00 t) (h11 t))).1 (htri t).2.2
  obtain ⟨D, hD, hR⟩ := hT.exists_diffeomorph
  refine ⟨D, hR, min δ δ', lt_min hδ hδ', fun q hq => ?_⟩
  set v : V := UnknotTube.splitEquiv.symm ((q.1 : ℂ).arg, q.2) with hv
  have hdv : discPart v = q.2 := by
    apply Complex.ext <;> simp [hv, discPart_apply, UnknotTube.splitEquiv]
  have hq' : solidTorusCoord v = q := by
    rw [solidTorusCoord_eq, hdv]
    exact Prod.ext (by simp [hv, UnknotTube.splitEquiv, Circle.exp_arg]) rfl
  rw [← hq', hD, hTG v (by rw [hdv]; exact (hq.trans_le (min_le_right _ _)).le),
    hG v (by rw [hdv]; exact (hq.trans_le (min_le_left _ _)).le)]

end IsCoreLift

end TubeStraightening

/-- A continuous function without zeros on the line is everywhere positive or everywhere
negative. -/
theorem forall_pos_or_forall_neg {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ t, f t ≠ 0) :
    (∀ t, 0 < f t) ∨ ∀ t, f t < 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨a, ha⟩, b, hb⟩ := hcon
  obtain ⟨t, ht⟩ := intermediate_value_univ a b hf
    (show (0 : ℝ) ∈ Icc (f a) (f b) from ⟨ha, hb⟩)
  exact h0 t ht

/-- An oriented tube whose real annulus lies, near the core, in that of another one about the
same knot becomes it, near the core, after a symmetry of the solid torus and a diffeomorphism
supported in that tube. -/
theorem IsOrientedTube.exists_straightening (hτ : IsOrientedTube o K τ)
    (hτ' : IsOrientedTube o K τ')
    (hplane : ∀ z, ∀ᶠ t : ℝ in 𝓝 0, τ' (z, (t : ℂ)) ∈ τ '' {q | q.2.im = 0}) :
    ∃ S R D : (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ),
      IsOrientedTube o K (τ' ∘ S) ∧ (∀ q, (S q).2 = 0 ↔ q.2 = 0) ∧
      (∀ q, (R q).2 = 0 ↔ q.2 = 0) ∧
      (∀ q, q.2 ≠ 0 → R (exchangeCircles q) = exchangeCircles (S q)) ∧
      (∃ c : ℝ, ∀ q : Circle × ℂ, c ≤ ‖q.2‖ → D q = q) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ q : Circle × ℂ, ‖q.2‖ < δ → τ (D q) = τ' (S q) := by
  obtain ⟨G, hG⟩ := exists_isCoreLift hτ hτ'
  have hcont : ∀ {G : V → V}, IsCoreLift τ τ' G → ∀ (u : V) (i : Fin 3),
      Continuous fun t => fderiv ℝ G (axisPoint t) u i := fun h u i =>
    (UnknotTube.contDiff_coord i).continuous.comp
      (((h.contDiff.continuous_fderiv (by simp)).comp (continuous_iff_continuousAt.2 fun t =>
        (hasDerivAt_axisPoint t).continuousAt)).clm_apply continuous_const)
  have hne := fun t => (IsCoreLift.triangular hτ hτ' hplane hG t).2.2
  have ha := forall_pos_or_forall_neg (hcont hG (axisPoint 1) 0)
    fun t h => by have := hne t; rw [h] at this; simp at this
  have hb := forall_pos_or_forall_neg (hcont hG (EuclideanSpace.single 1 1) 1)
    fun t h => by have := hne t; rw [h] at this; simp at this
  have hK : ∀ (σ : Circle × ℂ → M), IsOrientedTube o (coreCircle σ) σ → coreCircle σ = K →
      IsOrientedTube o K σ := fun σ h e => e ▸ h
  have hKJ : IsOrientedTube o K (τ' ∘ tubeReversal) := hK _ hτ'.comp_tubeReversal <|
    (coreCircle_comp_diffeomorph τ' tubeReversal fun q => by simp [tubeReversal_apply]).trans
      hτ'.range_core
  have hKN : ∀ {σ}, IsOrientedTube o K σ → IsOrientedTube o K (σ ∘ discHalfTurn) := fun {σ} h =>
    hK _ h.comp_discHalfTurn <|
      (coreCircle_comp_diffeomorph σ discHalfTurn fun q => by simp [discHalfTurn_apply]).trans
        h.range_core
  have hpJ : ∀ z, ∀ᶠ t : ℝ in 𝓝 0, (τ' ∘ tubeReversal) (z, (t : ℂ)) ∈
      τ '' {q | q.2.im = 0} := fun z => by
    simpa [tubeReversal_apply] using hplane z⁻¹
  have hpN : ∀ {σ : Circle × ℂ → M},
      (∀ z, ∀ᶠ t : ℝ in 𝓝 0, σ (z, (t : ℂ)) ∈ τ '' {q | q.2.im = 0}) →
      ∀ z, ∀ᶠ t : ℝ in 𝓝 0, (σ ∘ discHalfTurn) (z, (t : ℂ)) ∈ τ '' {q | q.2.im = 0} :=
    fun {σ} h z => by
      have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
        simpa using continuous_neg.tendsto (0 : ℝ)
      simpa [discHalfTurn_apply] using hneg.eventually (h z)
  have hNz : ∀ q : Circle × ℂ, (discHalfTurn q).2 = 0 ↔ q.2 = 0 := fun q => by
    simp [discHalfTurn_apply]
  have hJz : ∀ q : Circle × ℂ, (tubeReversal q).2 = 0 ↔ q.2 = 0 := fun q => by
    simp [tubeReversal_apply]
  have hCz : ∀ q : Circle × ℂ, (coreHalfTurn q).2 = 0 ↔ q.2 = 0 := fun q => by
    simp [coreHalfTurn_apply]
  have hL : ∀ {G : V → V} (_ : ContDiff ℝ ∞ G) (L : V →L[ℝ] V) (v u : V),
      fderiv ℝ (G ∘ L) v u = fderiv ℝ G (L v) (L u) := fun hd L v u => by
    rw [(((hd.differentiable (by simp) _).hasFDerivAt).comp v L.hasFDerivAt).fderiv]
    rfl
  rcases ha with ha | ha
  · rcases hb with hb | hb
    · obtain ⟨D, hc, hD⟩ := IsCoreLift.exists_diffeomorph hτ hτ'
        (fun t => (IsCoreLift.triangular hτ hτ' hplane hG t).2.1) hG ha hb
      exact ⟨Diffeomorph.refl _ _ _, Diffeomorph.refl _ _ _, D, hτ', fun _ => Iff.rfl,
        fun _ => Iff.rfl, fun _ _ => rfl, hc, hD⟩
    · obtain ⟨L, hLv, hG'⟩ := hG.comp_discHalfTurn
      have hLa : ∀ t, L (axisPoint t) = axisPoint t := fun t => by
        rw [hLv]; ext i; fin_cases i <;> simp [axisPoint]
      have hLe : L (EuclideanSpace.single 1 1) = -EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
        rw [hLv]; ext i; fin_cases i <;> simp
      obtain ⟨D, hc, hD⟩ := IsCoreLift.exists_diffeomorph hτ (hKN hτ')
        (fun t => (IsCoreLift.triangular hτ (hKN hτ') (hpN hplane) hG' t).2.1) hG'
        (fun t => by rw [hL hG.contDiff, hLa, hLa]; exact ha t)
        (fun t => by rw [hL hG.contDiff, hLa, hLe, map_neg]; simpa using hb t)
      exact ⟨discHalfTurn, coreHalfTurn, D, hKN hτ', hNz, hCz,
        fun q hq => coreHalfTurn_exchangeCircles hq, hc, hD⟩
  · obtain ⟨L, hLv, hG'⟩ := hG.comp_tubeReversal
    have hLa : ∀ t, L (axisPoint t) = axisPoint (-t) := fun t => by
      rw [hLv]; ext i; fin_cases i <;> simp [axisPoint]
    have hL1 : L (axisPoint 1) = -axisPoint 1 := by
      rw [hLv]; ext i; fin_cases i <;> simp [axisPoint]
    have hLe : L (EuclideanSpace.single 1 1) = EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
      rw [hLv]; ext i; fin_cases i <;> simp
    have ha' : ∀ t, 0 < fderiv ℝ (G ∘ L) (axisPoint t) (axisPoint 1) 0 := fun t => by
      rw [hL hG.contDiff, hLa, hL1, map_neg]; simpa using ha (-t)
    rcases hb with hb | hb
    · obtain ⟨D, hc, hD⟩ := IsCoreLift.exists_diffeomorph hτ hKJ
        (fun t => (IsCoreLift.triangular hτ hKJ hpJ hG' t).2.1) hG' ha'
        (fun t => by rw [hL hG.contDiff, hLa, hLe]; exact hb _)
      exact ⟨tubeReversal, tubeReversal, D, hKJ, hJz, hJz,
        fun q hq => tubeReversal_exchangeCircles hq, hc, hD⟩
    · obtain ⟨L', hLv', hG''⟩ := hG'.comp_discHalfTurn
      have hLa' : ∀ t, L' (axisPoint t) = axisPoint t := fun t => by
        rw [hLv']; ext i; fin_cases i <;> simp [axisPoint]
      have hLe' : L' (EuclideanSpace.single 1 1) = -EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
        rw [hLv']; ext i; fin_cases i <;> simp
      obtain ⟨D, hc, hD⟩ := IsCoreLift.exists_diffeomorph hτ (hKN hKJ)
        (fun t => (IsCoreLift.triangular hτ (hKN hKJ) (hpN hpJ) hG'' t).2.1) hG''
        (fun t => by rw [hL hG'.contDiff, hLa', hLa']; exact ha' t)
        (fun t => by
          rw [hL hG'.contDiff, hLa', hLe', map_neg, hL hG.contDiff, hLa, hLe]
          simpa using hb (-t))
      refine ⟨discHalfTurn.trans tubeReversal, coreHalfTurn.trans tubeReversal, D, hKN hKJ,
        fun q => (hJz _).trans (hNz q), fun q => (hJz _).trans (hCz q), fun q hq => ?_, hc, hD⟩
      show tubeReversal (coreHalfTurn (exchangeCircles q)) = _
      rw [coreHalfTurn_exchangeCircles hq,
        tubeReversal_exchangeCircles (fun e => hq ((hNz q).1 e))]
      rfl

variable [T2Space M] {ι : Type*} {τ τ' : ι → Circle × ℂ → M}

/-- Tubes whose real annuli lie near the cores in those of `τ` agree near the cores, after changes
of parameters which respect the exchange of the circles, with the tubes `τ` moved inside
themselves. -/
theorem IsFramedLinkTubes.exists_straightening_family (hl : IsFramedLinkTubes o τ)
    (hl' : IsFramedLinkTubes o τ') (hcore : ∀ i, coreCircle (τ' i) = coreCircle (τ i))
    (hplane : ∀ i z, ∀ᶠ t : ℝ in 𝓝 0, τ' i (z, (t : ℂ)) ∈ τ i '' {q | q.2.im = 0}) :
    ∃ (S R : ι → (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ))
      (δ : ι → ℝ) (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M),
      IsFramedLinkTubes o (fun i => τ' i ∘ S i) ∧ (∀ i q, (S i q).2 = 0 ↔ q.2 = 0) ∧
      (∀ i q, (R i q).2 = 0 ↔ q.2 = 0) ∧
      (∀ i q, q.2 ≠ 0 → R i (exchangeCircles q) = exchangeCircles (S i q)) ∧
      (∀ i, 0 < δ i) ∧ (∀ i q, ‖q.2‖ < δ i → (τ' i ∘ S i) q = (Φ ∘ τ i) q) ∧
      IsOrientationPreserving o o Φ ∧ ∀ x, (∀ i, x ∉ range (τ i)) → Φ x = x := by
  have hK : ∀ i, IsOrientedTube o (coreCircle (τ i)) (τ' i) := fun i => hcore i ▸ hl'.tube i
  choose S R D hS hS0 hR0 hSR hc δ hδ hD using fun i =>
    (hl.tube i).exists_straightening (hK i) (hplane i)
  obtain ⟨Φ, hΦ, hΦτ, hfix⟩ := hl.exists_diffeomorph_supported D hc
  have hrange : ∀ i, range (τ' i ∘ S i) = range (τ' i) := fun i =>
    (S i).surjective.range_comp (τ' i)
  have hlS : IsFramedLinkTubes o fun i => τ' i ∘ S i :=
    { tube := fun i => by
        have e : coreCircle (τ' i ∘ S i) = coreCircle (τ i) :=
          (coreCircle_comp_diffeomorph _ _ (hS0 i)).trans (hcore i)
        exact e.symm ▸ hS i
      disjoint := fun i j hij => by simpa only [hrange] using hl'.disjoint hij
      finite := hl'.finite }
  have heq : ∀ i q, ‖q.2‖ < δ i → (τ' i ∘ S i) q = (Φ ∘ τ i) q := fun i q hq => by
    simp only [comp_apply, hΦτ, hD i q hq]
  exact ⟨S, R, δ, Φ, hlS, hS0, hR0, hSR, hδ, heq, hΦ, hfix⟩

/-- A gluing on tubes whose real annuli lie near the cores in those of `τ` gives one on `τ`, with
the same map away from the tubes `τ`. -/
theorem IsFramedSurgeryGluing.exists_eqOn {σ : ι → Circle × ℂ → N} {ψ : M → N}
    (g : IsFramedSurgeryGluing o o₁ τ' σ ψ) (hl : IsFramedLinkTubes o τ)
    (hcore : ∀ i, coreCircle (τ' i) = coreCircle (τ i))
    (hplane : ∀ i z, ∀ᶠ t : ℝ in 𝓝 0, τ' i (z, (t : ℂ)) ∈ τ i '' {q | q.2.im = 0}) :
    ∃ σ' ψ', IsFramedSurgeryGluing o o₁ τ σ' ψ' ∧ ∀ x, (∀ i, x ∉ range (τ i)) → ψ' x = ψ x := by
  obtain ⟨S, R, δ, Φ, hlS, hS0, hR0, hSR, hδ, heq, hΦ, hfix⟩ :=
    hl.exists_straightening_family g.link hcore hplane
  have g₁ := g.precomp S R hlS hS0 hR0 hSR
  have hlΦ : IsFramedLinkTubes o fun i => Φ ∘ τ i :=
    { tube := fun i => (hl.tube i).comp_of_subset (subset_univ _) Φ.injective.injOn
        (fun p _ => Φ.isLocalDiffeomorph p) fun p _ => hΦ p
      disjoint := fun i j hij => by
        show Disjoint _ _
        simp only [range_comp]
        exact (disjoint_image_iff Φ.injective).2 (hl.disjoint hij)
      finite := hl.finite }
  obtain ⟨σ₂, g₂⟩ := g₁.of_germ hlΦ hδ fun i q hq => (heq i q hq).symm
  have hΦ' : IsOrientationPreserving o o Φ.symm := fun p => by
    have h' : PreservesOrientationAt o o Φ (Φ.symm p) := hΦ _
    refine h'.of_comp_left ?_ (Φ.contMDiff.mdifferentiableAt (by simp))
      (Φ.symm.contMDiff.mdifferentiableAt (by simp))
    exact (preservesOrientationAt_id p).congr (.of_forall Φ.apply_symm_apply)
  have e : (fun i => Φ.symm ∘ (Φ ∘ τ i)) = τ :=
    funext fun i => funext fun q => Φ.symm_apply_apply (τ i q)
  exact ⟨_, _, e ▸ g₂.comp_diffeomorph Φ.symm hΦ', fun x hx => congrArg ψ (hfix x hx)⟩

/-- Framed links with the same cores, the real annuli of one lying near the cores in those of the
other, give the same manifolds by surgery. -/
theorem IsFramedLinkTubes.isFramedSurgery_iff (hl : IsFramedLinkTubes o τ)
    (hl' : IsFramedLinkTubes o τ') (hcore : ∀ i, coreCircle (τ' i) = coreCircle (τ i))
    (hplane : ∀ i z, ∀ᶠ t : ℝ in 𝓝 0, τ' i (z, (t : ℂ)) ∈ τ i '' {q | q.2.im = 0}) :
    IsFramedSurgery o o₁ τ ↔ IsFramedSurgery o o₁ τ' := by
  obtain ⟨S, R, δ, Φ, hlS, hS0, hR0, hSR, hδ, heq, hΦ, -⟩ :=
    hl.exists_straightening_family hl' hcore hplane
  constructor
  · rintro ⟨σ, ψ, g⟩
    obtain ⟨σ₁, g₁⟩ := (g.comp_diffeomorph Φ hΦ).of_germ hlS hδ heq
    have e : (fun i => (τ' i ∘ S i) ∘ (S i).symm) = τ' :=
      funext fun i => funext fun q => congrArg (τ' i) ((S i).apply_symm_apply q)
    have hz : ∀ (P : (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ)),
        (∀ q, (P q).2 = 0 ↔ q.2 = 0) → ∀ q, (P.symm q).2 = 0 ↔ q.2 = 0 := fun P hP q => by
      rw [← hP (P.symm q), P.apply_symm_apply]
    have g₂ := g₁.precomp (fun i => (S i).symm) (fun i => (R i).symm) (e.symm ▸ hl')
      (fun i => hz _ (hS0 i)) (fun i => hz _ (hR0 i)) fun i q hq => by
        apply (R i).injective
        show R i ((R i).symm (exchangeCircles q)) = R i (exchangeCircles ((S i).symm q))
        rw [(R i).apply_symm_apply, hSR i _ (fun h => hq ((hz _ (hS0 i) q).1 h)),
          (S i).apply_symm_apply]
    exact ⟨_, _, e ▸ g₂⟩
  · rintro ⟨σ, ψ, g⟩
    obtain ⟨σ', ψ', g', -⟩ := g.exists_eqOn hl hcore hplane
    exact ⟨σ', ψ', g'⟩

end Canon
