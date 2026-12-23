/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Lead.SwapChartAux
import Canon.Lemmas.QuantumTrace.Lead.SwapChartDefs
import Canon.Lemmas.QuantumTrace.Lead.SwapChartFace
import Canon.Lemmas.QuantumTrace.Lead.SwapChartPlane
import Canon.Lemmas.QuantumTrace.Lead.RuledMapDeriv
import Canon.Lemmas.QuantumTrace.Reindex.CollarChart
import Canon.Lemmas.Skein.BigonWallArc.Chart
import Canon.Lemmas.Skein.EndNormal.Coords

/-!
# Swap charts from a chart at the boundary

Let two ends of a family of arcs of an oriented surface be the boundary points `(0, -1)` and
`(0, 1)` of an orientation-preserving chart at the boundary, and let the two arcs be transversal
to the boundary there.  Then the two ends have a swap chart (`Skein.IsSwapChart`): a thin
half-disc chart in which the two arcs are the lines `x₁ = -1` and `x₁ = 1`, and which no arc
enters elsewhere, except near an end on the boundary segment of the given chart.  No
triangulation of the surface is needed.

The two arcs are read in the given chart near their ends
(`Skein.IsOrientedHalfDisc.exists_coords`), where they leave the boundary line with positive
speeds (`Skein.IsTransverseEnd.deriv_pos_of_coords`).  The swap chart is the given chart after
the ruled map `Skein.ruledMap` between the two arcs, read with small speeds; it is a chart of
the half-plane (`Skein.exists_isOrientedHalfDisc_halfPlane_of_planeMap`) by the estimates
`Skein.IsRuledBound`, and so thin that an arc meets it only near an end on the boundary segment
(`Skein.IsOrientedHalfDisc.exists_pos_forall_near_end`).

## Main statements

* `Skein.IsTransverseEnd.deriv_pos_of_coords`: transversality in the coordinates of a chart.
* `Skein.exists_isOrientedHalfDisc_halfPlane_of_planeMap`: a chart of the half-plane from a
  planar map.
* `Skein.IsOrientedHalfDisc.exists_pos_forall_near_end`: arcs come near the boundary segment of
  a chart only near their ends.
* `Skein.exists_isSwapChart_of_isOrientedHalfDisc`: the swap chart.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

open KRel (fromEnd)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {ψ : EuclideanHalfSpace 2 → S}

/-! ### Transversality in the coordinates of a chart -/

/-- The point `(x, y)` of the plane, for `0 ≤ x`, is the point `(x, y)` of the half-plane read
through the model. -/
theorem model_symm_eq_halfPlanePt {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    (𝓡∂ 2).symm (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) = halfPlanePt x y := by
  have h : ((𝓡∂ 2) (halfPlanePt x y) : EuclideanSpace ℝ (Fin 2)) = !₂[x, y] := by
    ext i
    fin_cases i
    · exact (halfPlanePt_val_zero x y).trans (max_eq_left hx)
    · exact halfPlanePt_val_one x y
  rw [← h, (𝓡∂ 2).left_inv]

/-- **Transversality in the coordinates of a chart.**  Let the arc `γ`, read from its end `e`,
be the image under an oriented chart `ψ` at the boundary of the curve `(X, Y)` of the
half-plane, for the parameters of `[0, w]`, starting on the boundary line.  If the arc is
transversal to the boundary at this end, the depth `X` has a positive derivative at `0`. -/
theorem IsTransverseEnd.deriv_pos_of_coords (hψ : IsOrientedHalfDisc o ψ) {γ : ℝ → S}
    {e : Bool} (ht : IsTransverseEnd γ (endParam e)) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    {X Y : ℝ → ℝ} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) (hX0 : X 0 = 0)
    (hc : ∀ τ ∈ Icc (0 : ℝ) w, 0 ≤ X τ ∧ γ (fromEnd e τ) = ψ (halfPlanePt (X τ) (Y τ))) :
    0 < deriv X 0 := by
  obtain ⟨U, hU, φ, hφ, hbd, d, hd, hder⟩ := ht
  have h0w : (0 : ℝ) ∈ Icc (0 : ℝ) w := ⟨le_rfl, hw.le⟩
  set p₀ : EuclideanHalfSpace 2 := halfPlanePt 0 (Y 0) with hp₀
  have hγ0 : γ (endParam e) = ψ p₀ := by
    have := (hc 0 h0w).2
    rwa [KRel.fromEnd_zero, hX0] at this
  rw [hγ0] at hU
  -- the defining function of the boundary, read in the chart and through the model
  set F : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => φ (ψ ((𝓡∂ 2).symm z)) with hF
  set z₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, Y 0] with hz₀
  have hz₀p : (𝓡∂ 2) p₀ = z₀ := by
    ext i
    fin_cases i
    · exact (halfPlanePt_val_zero 0 (Y 0)).trans (max_self 0)
    · exact halfPlanePt_val_one 0 (Y 0)
  have hFd : DifferentiableWithinAt ℝ F (range (𝓡∂ 2)) z₀ := by
    have h1 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ) ∞ φ (ψ p₀) := (hφ _ (mem_of_mem_nhds hU)).contMDiffAt hU
    have h2 : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ) (φ ∘ ψ) p₀ :=
      (h1.comp p₀ (hψ.1 p₀)).mdifferentiableAt (by simp)
    have h3 := ((mdifferentiableAt_iff _ _).1 h2).2
    rw [extChartAt_self_apply ℝ, hz₀p] at h3
    exact h3.congr (fun z _ => by simp [F, writtenInExtChartAt, chartAt_self_eq])
      (by simp [F, writtenInExtChartAt, chartAt_self_eq])
  set L := fderivWithin ℝ F (range (𝓡∂ 2)) z₀ with hL
  have hLd : HasFDerivWithinAt F L (range (𝓡∂ 2)) z₀ := hFd.hasFDerivWithinAt
  -- the derivative along the boundary line vanishes
  have hside : L (EuclideanSpace.single 1 1) = 0 := by
    set c : ℝ → EuclideanSpace ℝ (Fin 2) := fun s => z₀ + s • EuclideanSpace.single 1 (1 : ℝ)
      with hcdef
    have hc0 : c 0 = z₀ := by simp [hcdef]
    have hcd : HasDerivAt c (EuclideanSpace.single 1 (1 : ℝ)) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))).const_add z₀
      rw [one_smul] at this
      exact this
    have hcs : ∀ s : ℝ, c s = !₂[0, Y 0 + s] := fun s => by
      ext i
      fin_cases i <;> simp [hcdef, hz₀]
    have hcR : MapsTo c univ (range (𝓡∂ 2)) := fun s _ => by
      rw [hcs, range_modelWithCornersEuclideanHalfSpace]
      simp
    have h1 : HasDerivAt (F ∘ c) (L (EuclideanSpace.single 1 1)) 0 := by
      have := (hc0 ▸ hLd : HasFDerivWithinAt F L (range (𝓡∂ 2)) (c 0))
      exact hasDerivWithinAt_univ.1 (this.comp_hasDerivWithinAt 0 hcd.hasDerivWithinAt hcR)
    have hzero : F ∘ c =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      have hcont : Filter.Tendsto (fun s : ℝ => ψ (halfPlanePt 0 (Y 0 + s))) (𝓝 0)
          (𝓝 (ψ p₀)) := by
        have h2 : Continuous fun s : ℝ => ψ (halfPlanePt 0 (Y 0 + s)) :=
          hψ.1.continuous.comp (continuous_halfPlanePt.comp
            (continuous_const.prodMk (continuous_const.add continuous_id)))
        have h3 := h2.tendsto 0
        rwa [add_zero] at h3
      filter_upwards [hcont hU] with s hsU
      have hmem : ψ (halfPlanePt 0 (Y 0 + s)) ∈ (𝓡∂ 2).boundary S :=
        (hψ.2.2.2 _).2 ((halfPlanePt_val_zero 0 _).trans (max_self 0))
      have h4 : ψ (halfPlanePt 0 (Y 0 + s)) ∈ {z ∈ U | φ z = 0} := hbd ▸ ⟨hmem, hsU⟩
      change φ (ψ ((𝓡∂ 2).symm (c s))) = 0
      rw [hcs, model_symm_eq_halfPlanePt le_rfl]
      exact h4.2
    exact h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero)
  -- the curve in the model
  set q : ℝ → EuclideanSpace ℝ (Fin 2) := fun s =>
    X s • EuclideanSpace.single 0 (1 : ℝ) + Y s • EuclideanSpace.single 1 (1 : ℝ) with hq
  have hqs : ∀ s : ℝ, q s = !₂[X s, Y s] := fun s => by
    ext i
    fin_cases i <;> simp [hq]
  have hq0 : q 0 = z₀ := by rw [hqs, hX0]
  have hXd : HasDerivAt X (deriv X 0) 0 :=
    (hX.differentiable (by simp)).differentiableAt.hasDerivAt
  have hYd : HasDerivAt Y (deriv Y 0) 0 :=
    (hY.differentiable (by simp)).differentiableAt.hasDerivAt
  have hqd : HasDerivAt q (deriv X 0 • EuclideanSpace.single 0 (1 : ℝ) +
      deriv Y 0 • EuclideanSpace.single 1 (1 : ℝ)) 0 :=
    (hXd.smul_const _).add (hYd.smul_const _)
  have hqR : MapsTo q (Icc (0 : ℝ) w) (range (𝓡∂ 2)) := fun s hs => by
    rw [hqs, range_modelWithCornersEuclideanHalfSpace]
    simpa using (hc s hs).1
  have hchain : HasDerivWithinAt (F ∘ q) (deriv X 0 * L (EuclideanSpace.single 0 1))
      (Icc (0 : ℝ) w) 0 := by
    have := (hq0 ▸ hLd : HasFDerivWithinAt F L (range (𝓡∂ 2)) (q 0))
    have h1 := this.comp_hasDerivWithinAt 0 hqd.hasDerivWithinAt hqR
    rwa [map_add, map_smul, map_smul, hside, smul_zero, add_zero, smul_eq_mul] at h1
  -- the arc read from its end
  obtain ⟨σ, hσ, hσd⟩ : ∃ σ : ℝ, σ ≠ 0 ∧ HasDerivAt (fromEnd e) σ 0 := by
    cases e
    · exact ⟨1, one_ne_zero, hasDerivAt_id 0⟩
    · exact ⟨-1, by norm_num, (hasDerivAt_id (0 : ℝ)).const_sub 1⟩
  have harc : HasDerivWithinAt (F ∘ q) (σ * d) (Icc (0 : ℝ) w) 0 := by
    have h1 : HasDerivWithinAt (φ ∘ γ) d (Icc 0 1) (fromEnd e 0) := by
      rw [KRel.fromEnd_zero]
      exact hder
    have h2 : HasDerivWithinAt ((φ ∘ γ) ∘ fromEnd e) (σ • d) (Icc 0 1) 0 :=
      h1.scomp 0 hσd.hasDerivWithinAt fun s hs => KRel.fromEnd_mem_Icc e hs
    refine (h2.mono (Icc_subset_Icc le_rfl hw1)).congr (fun s hs => ?_) ?_
    · change φ (ψ ((𝓡∂ 2).symm (q s))) = φ (γ (fromEnd e s))
      rw [hqs, model_symm_eq_halfPlanePt (hc s hs).1, (hc s hs).2]
    · change φ (ψ ((𝓡∂ 2).symm (q 0))) = φ (γ (fromEnd e 0))
      rw [hqs, model_symm_eq_halfPlanePt (hc 0 h0w).1, (hc 0 h0w).2]
  have heq : σ * d = deriv X 0 * L (EuclideanSpace.single 0 1) :=
    (uniqueDiffOn_Icc hw 0 h0w).eq_deriv _ harc hchain
  have hne : deriv X 0 ≠ 0 := by
    intro h
    rw [h, zero_mul] at heq
    exact mul_ne_zero hσ hd heq
  -- the depth is not negative and vanishes at the end
  refine lt_of_le_of_ne ?_ hne.symm
  have hslope := (hasDerivWithinAt_iff_tendsto_slope'
    (show (0 : ℝ) ∉ Ioc (0 : ℝ) w from fun h => lt_irrefl _ h.1)).1
    (hXd.hasDerivWithinAt (s := Ioc (0 : ℝ) w))
  rw [nhdsWithin_Ioc_eq_nhdsGT hw] at hslope
  refine ge_of_tendsto hslope ?_
  filter_upwards [Ioc_mem_nhdsGT hw] with s hs
  rw [slope_def_field, hX0, sub_zero, sub_zero]
  exact div_nonneg (hc s ⟨hs.1.le, hs.2⟩).1 hs.1.le

/-! ### A chart of the half-plane from a planar map -/

/-- **A chart of the half-plane from a planar map.**  Let `Ψ` be a map of the plane which on the
half-square `[0, 4] × [-4, 4]` is smooth and injective, has a derivative with positive
determinant at every point, has a first coordinate which is not negative, and sends exactly the
points of the side `x 0 = 0` to points with first coordinate `0`.  Then there is an
orientation-preserving half-disc chart of the half-plane which on the standard half-disc is
`Ψ`. -/
theorem exists_isOrientedHalfDisc_halfPlane_of_planeMap
    {Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hΨ : ContDiffOn ℝ ∞ Ψ swapSquare)
    (hdet : ∀ x ∈ swapSquare, ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      HasFDerivWithinAt Ψ D swapSquare x ∧
        0 < LinearMap.det (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))
    (hinj : InjOn Ψ swapSquare) (hnn : ∀ x ∈ swapSquare, 0 ≤ Ψ x 0)
    (hzero : ∀ x ∈ swapSquare, (Ψ x 0 = 0 ↔ x 0 = 0)) :
    ∃ φ : EuclideanHalfSpace 2 → EuclideanHalfSpace 2,
      IsOrientedHalfDisc halfPlaneOrientation φ ∧ ∀ x ∈ standardHalfDisc, (φ x).1 = Ψ x.1 := by
  have hcm : ∀ x : EuclideanHalfSpace 2, squareCompress 1 x.1 ∈ swapSquare :=
    fun x => squareCompress_one_mem_swapSquare x.2
  have hcr : MapsTo (squareCompress 1) (range (𝓡∂ 2)) swapSquare := by
    rintro _ ⟨x, rfl⟩
    exact hcm x
  have hstd : ∀ x ∈ standardHalfDisc, squareCompress 1 x.1 = x.1 :=
    fun x hx => squareCompress_one_of_abs_le hx
  set φ : EuclideanHalfSpace 2 → EuclideanHalfSpace 2 :=
    fun x => ⟨Ψ (squareCompress 1 x.1), hnn _ (hcm x)⟩ with hφ
  have hmodel : ∀ y ∈ range (𝓡∂ 2),
      ((𝓡∂ 2) (φ ((𝓡∂ 2).symm y)) : EuclideanSpace ℝ (Fin 2)) = Ψ (squareCompress 1 y) := by
    rintro _ ⟨x, rfl⟩
    rw [(𝓡∂ 2).left_inv]
    rfl
  have hcont : Continuous φ :=
    (hΨ.continuousOn.comp_continuous
      ((contDiff_squareCompress 1).continuous.comp continuous_subtype_val) hcm).subtype_mk _
  have hsm : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ φ := by
    rw [Manifold.contMDiff_modelSpace_iff]
    exact (hΨ.comp (contDiff_squareCompress 1).contDiffOn hcr).congr hmodel
  refine ⟨φ, ⟨hsm, ?_, ?_, fun x => ?_⟩, fun x hx => ?_⟩
  · refine (Manifold.Orientation.preserves_ofModel_iff_det_fderivWithin _
      (hsm.mdifferentiable (by simp))).2 fun x => ?_
    obtain ⟨D, hD, hDpos⟩ := hdet _ (hcm x)
    have hcd : HasFDerivAt (squareCompress 1) (fderiv ℝ (squareCompress 1) x.1) x.1 :=
      ((contDiff_squareCompress 1).differentiable (by simp) x.1).hasFDerivAt
    have h0 : HasFDerivWithinAt (Ψ ∘ squareCompress 1)
        (D.comp (fderiv ℝ (squareCompress 1) x.1)) (range (𝓡∂ 2)) x.1 :=
      hD.comp x.1 hcd.hasFDerivWithinAt hcr
    have h1 : HasFDerivWithinAt ((𝓡∂ 2) ∘ φ ∘ (𝓡∂ 2).symm)
        (D.comp (fderiv ℝ (squareCompress 1) x.1)) (range (𝓡∂ 2)) ((𝓡∂ 2) x) :=
      h0.congr hmodel (hmodel _ (mem_range_self x))
    rw [h1.fderivWithin ((𝓡∂ 2).uniqueDiffOn _ (mem_range_self x))]
    have e : ((D.comp (fderiv ℝ (squareCompress 1) x.1) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
        (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).comp
          (fderiv ℝ (squareCompress 1) x.1 :
            EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := rfl
    rw [e, LinearMap.det_comp]
    exact mul_pos hDpos (det_fderiv_squareCompress_pos one_pos x.1)
  · intro x hx y hy hxy
    have h1 := hinj (hcm x) (hcm y) (congrArg Subtype.val hxy)
    rw [hstd x hx, hstd y hy] at h1
    exact Subtype.ext h1
  · rw [Surface.HalfSpace.mem_boundary_iff]
    change Ψ (squareCompress 1 x.1) 0 = 0 ↔ _
    rw [hzero _ (hcm x)]
    constructor
    · intro h
      by_contra hx
      exact (squareCompress_one_apply_zero_pos (lt_of_le_of_ne x.2 (Ne.symm hx))).ne' h
    · exact squareCompress_one_apply_zero
  · change Ψ (squareCompress 1 x.1) = Ψ x.1
    rw [hstd x hx]

/-! ### Arcs come near the boundary segment of a chart only near their ends -/

/-- **Arcs come near the boundary segment of a chart only near their ends.**  Let `γ j`, for
finitely many `j`, be arcs of the surface, continuous on `[0, 1]`, which meet the boundary at
their ends only.  For every `δ > 0` there is a depth `μ > 0` such that, if the point `γ j t`
is the image under the chart `ψ` at the boundary of a point of the standard half-disc of depth
less than `μ`, then `t` lies within `δ` of an end of the arc which lies on the boundary segment
of the chart. -/
theorem IsOrientedHalfDisc.exists_pos_forall_near_end [T2Space S] (hψ : IsOrientedHalfDisc o ψ)
    {m : ℕ} {γ : Fin m → ℝ → S} (hγ : ∀ j, ContinuousOn (γ j) (Icc 0 1))
    (hbd : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, γ j t ∈ (𝓡∂ 2).boundary S → t = 0 ∨ t = 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ standardHalfDisc, y.1 0 < μ →
      γ j t = ψ y → ∃ e : Bool, |t - endParam e| < δ ∧
        ∃ y₀ ∈ standardHalfDisc, y₀.1 0 = 0 ∧ γ j (endParam e) = ψ y₀ := by
  classical
  -- the pairs of a parameter and a point of the half-disc over the same point of the surface,
  -- away from the ends on the boundary segment
  set Q : Fin m → Bool → Prop := fun j e =>
    ∃ y₀ ∈ standardHalfDisc, y₀.1 0 = 0 ∧ γ j (endParam e) = ψ y₀ with hQ
  set B : Fin m → Set (ℝ × EuclideanHalfSpace 2) := fun j =>
    ((Icc (0 : ℝ) 1 ×ˢ standardHalfDisc) ∩
        (fun p : ℝ × EuclideanHalfSpace 2 => (γ j p.1, ψ p.2)) ⁻¹' diagonal S) ∩
      ⋂ e : Bool, {p | Q j e → δ ≤ |p.1 - endParam e|} with hB
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ (standardHalfDisc : Set (EuclideanHalfSpace 2))) :=
    isCompact_Icc.prod TwoPunctures.isCompact_standardHalfDisc
  have hBc : ∀ j, IsCompact (B j) := by
    intro j
    have hf : ContinuousOn (fun p : ℝ × EuclideanHalfSpace 2 => (γ j p.1, ψ p.2))
        (Icc (0 : ℝ) 1 ×ˢ standardHalfDisc) :=
      ((hγ j).comp continuousOn_fst fun p hp => hp.1).prodMk
        (hψ.1.continuous.comp continuous_snd).continuousOn
    have hA := hK.of_isClosed_subset
      (hf.preimage_isClosed_of_isClosed hK.isClosed isClosed_diagonal) inter_subset_left
    refine hA.inter_right (isClosed_iInter fun e => ?_)
    by_cases he : Q j e
    · have : {p : ℝ × EuclideanHalfSpace 2 | Q j e → δ ≤ |p.1 - endParam e|} =
          {p | δ ≤ |p.1 - endParam e|} := by
        ext p
        simp [he]
      rw [this]
      exact isClosed_le continuous_const (continuous_abs.comp (continuous_fst.sub continuous_const))
    · have : {p : ℝ × EuclideanHalfSpace 2 | Q j e → δ ≤ |p.1 - endParam e|} = univ := by
        ext p
        simp [he]
      rw [this]
      exact isClosed_univ
  have hBpos : ∀ j, ∀ p ∈ B j, 0 < p.2.1 0 := by
    rintro j ⟨t, y⟩ ⟨⟨⟨ht, hy⟩, hty⟩, hte⟩
    have hty' : γ j t = ψ y := hty
    refine lt_of_le_of_ne y.2 fun h0 => ?_
    have hmem : γ j t ∈ (𝓡∂ 2).boundary S := hty' ▸ (hψ.2.2.2 y).2 h0.symm
    obtain ⟨e, rfl⟩ : ∃ e : Bool, t = endParam e := by
      rcases hbd j t ht hmem with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    have := mem_iInter.1 hte e ⟨y, hy, h0.symm, hty'⟩
    rw [sub_self, abs_zero] at this
    exact not_le.2 hδ this
  -- a positive lower bound of the depth on these pairs
  have hμ : ∀ j, ∃ μ : ℝ, 0 < μ ∧ ∀ p ∈ B j, μ ≤ p.2.1 0 := by
    intro j
    rcases (B j).eq_empty_or_nonempty with hne | hne
    · exact ⟨1, one_pos, fun p hp => by simp [hne] at hp⟩
    · have hd : ContinuousOn (fun p : ℝ × EuclideanHalfSpace 2 => p.2.1 0) (B j) :=
        ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
          (continuous_subtype_val.comp continuous_snd)).continuousOn
      obtain ⟨x, hx, hmin⟩ := (hBc j).exists_isMinOn hne hd
      exact ⟨x.2.1 0, hBpos j x hx, fun p hp => hmin hp⟩
  choose μ hμ0 hμle using hμ
  have hne : (insert 1 (Finset.univ.image μ)).Nonempty := Finset.insert_nonempty _ _
  refine ⟨(insert 1 (Finset.univ.image μ)).min' hne, ?_, fun j t ht y hy hlt hty => ?_⟩
  · rcases Finset.mem_insert.1 (Finset.min'_mem _ hne) with h | h
    · rw [h]
      exact one_pos
    · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
      rw [← hj]
      exact hμ0 j
  · have hle : (insert 1 (Finset.univ.image μ)).min' hne ≤ μ j :=
      Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem μ (Finset.mem_univ j)))
    have hnot : (t, y) ∉ B j := fun h => not_le.2 (hlt.trans_le hle) (hμle j (t, y) h)
    by_contra hcon
    exact hnot ⟨⟨⟨ht, hy⟩, hty⟩, mem_iInter.2 fun e he => not_lt.1 fun h => hcon ⟨e, h, he⟩⟩

/-! ### The ruled map as a chart of the half-plane -/

/-- **A thin ruled map is a chart of the half-plane.**  Let the ruled map between two arcs, over
a function `φ` with values in `[lo, hi] ⊆ (0, 1)`, satisfy the estimates `Skein.IsRuledBound`,
with `Λ` and `c` small.  Read with the depth as the first coordinate and `3 - 6 p₀` as the
second one, `p₀` being its first coordinate, it is on the standard half-disc an
orientation-preserving half-disc chart of the half-plane, with values in the standard
half-disc. -/
theorem IsRuledBound.exists_isOrientedHalfDisc_halfPlane {φ u₀ u₁ v₀ v₁ : ℝ → ℝ}
    {ca cb c Λ m lo hi : ℝ} (h : IsRuledBound φ u₀ u₁ v₀ v₁ ca cb c Λ m)
    (hφ : ContDiff ℝ ∞ φ)
    (hu₀ : ContDiffOn ℝ ∞ u₀ (Icc 0 1)) (hu₁ : ContDiffOn ℝ ∞ u₁ (Icc 0 1))
    (hv₀ : ContDiffOn ℝ ∞ v₀ (Icc 0 1)) (hv₁ : ContDiffOn ℝ ∞ v₁ (Icc 0 1))
    (hca : 0 ≤ ca) (hca' : 4 * ca ≤ 1) (hcb : 0 ≤ cb) (hcb' : 4 * cb ≤ 1) (hlo : 0 < lo)
    (hφr : ∀ t, lo ≤ φ t ∧ φ t ≤ hi) (hΛ : 40 * Λ ≤ lo) (hΛ' : 40 * Λ ≤ 1 - hi)
    (hc : 20 * c ≤ 1 - hi) :
    ∃ χ : EuclideanHalfSpace 2 → EuclideanHalfSpace 2,
      IsOrientedHalfDisc halfPlaneOrientation χ ∧ MapsTo χ standardHalfDisc standardHalfDisc ∧
      ∀ x ∈ standardHalfDisc, (χ x).1 = !₂[ruledMap φ u₀ u₁ v₀ v₁ ca cb x.1 1,
        3 - 6 * ruledMap φ u₀ u₁ v₀ v₁ ca cb x.1 0] := by
  set R : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    ruledMap φ u₀ u₁ v₀ v₁ ca cb with hRdef
  -- the values of the ruled map on the half-square
  have hval : ∀ x ∈ swapSquare,
      0 ≤ R x 1 ∧ R x 1 < 1 ∧ 0 < R x 0 ∧ R x 0 < 1 ∧ (R x 1 = 0 ↔ x 0 = 0) := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := h.planeToTriangle_mem hlo hφr hΛ hΛ' hc hx
    obtain ⟨hnn, -, hne⟩ := Surface.mem_idealTriangle_iff.1 h1
    have n0 : 0 ≤ 1 - R x 0 - R x 1 := hnn 0
    have n1 : 0 ≤ R x 0 := hnn 1
    have n2 : 0 ≤ R x 1 := hnn 2
    have ne0 : 1 - R x 0 - R x 1 ≠ 1 := hne 0
    have ne1 : R x 0 ≠ 1 := hne 1
    have ne2 : R x 1 ≠ 1 := hne 2
    have hpos0 : 0 < R x 0 := by
      rcases hx.1.eq_or_lt with h0 | h0
      · have h10 : R x 1 = 0 := h2 h0.symm
        refine lt_of_le_of_ne n1 fun h => ne0 ?_
        rw [← h, h10]
        ring
      · exact h3 h0 1
    refine ⟨n2, lt_of_le_of_ne (by linarith) ne2, hpos0, lt_of_le_of_ne (by linarith) ne1,
      fun h => ?_, h2⟩
    by_contra hne0
    have h4 : 0 < R x 1 := h3 (lt_of_le_of_ne hx.1 (Ne.symm hne0)) 2
    rw [h] at h4
    exact lt_irrefl _ h4
  -- the ruled map in the coordinates of the half-plane
  set Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x => planeAffine 0 3 0 1 (-6) 0 (R x) with hΨdef
  have hΨ0 : ∀ x, Ψ x 0 = R x 1 := fun x => by simp [hΨdef, planeAffine]
  have hΨ1 : ∀ x, Ψ x 1 = 3 - 6 * R x 0 := fun x => by
    simp [hΨdef, planeAffine]
    ring
  have hRs : ContDiffOn ℝ ∞ R swapSquare :=
    contDiffOn_ruledMap hφ hu₀ hu₁ hv₀ hv₁ hca hca' hcb hcb'
  have hΨinj : InjOn Ψ swapSquare := by
    intro x hx y hy hxy
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hxy
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hxy
    simp only [hΨ0, hΨ1] at h0 h1
    refine h.injOn hx hy ?_
    ext i
    fin_cases i
    · change R x 0 = R y 0
      linarith
    · exact h0
  obtain ⟨χ, hχ, hχΨ⟩ := exists_isOrientedHalfDisc_halfPlane_of_planeMap (Ψ := Ψ)
    ((contDiff_planeAffine 0 3 0 1 (-6) 0).comp_contDiffOn hRs)
    (fun x hx => by
      obtain ⟨D, hD, hdet⟩ :=
        exists_hasFDerivWithinAt_ruledMap hφ hu₀ hu₁ hv₀ hv₁ hca hca' hcb hcb' hx
      refine ⟨(planeLinear 0 1 (-6) 0).comp D,
        (hasFDerivAt_planeAffine 0 3 0 1 (-6) 0 (R x)).comp_hasFDerivWithinAt x hD, ?_⟩
      have e : (((planeLinear 0 1 (-6) 0).comp D :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
          (planeLinear 0 1 (-6) 0 :
            EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).comp
            (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := rfl
      rw [e, LinearMap.det_comp, det_planeLinear, hdet]
      have := h.jacobian_pos hx
      linarith)
    hΨinj (fun x hx => by rw [hΨ0]; exact (hval x hx).1)
    (fun x hx => by rw [hΨ0]; exact (hval x hx).2.2.2.2)
  have hsq : ∀ x ∈ standardHalfDisc, x.1 ∈ swapSquare := fun x hx =>
    ⟨x.2, (le_abs_self _).trans ((hx 0).trans (by norm_num)), (hx 1).trans (by norm_num)⟩
  refine ⟨χ, hχ, fun x hx k => ?_, fun x hx => ?_⟩
  · have hv := hval x.1 (hsq x hx)
    rw [hχΨ x hx]
    fin_cases k
    · change |Ψ x.1 0| ≤ 3
      rw [hΨ0, abs_of_nonneg hv.1]
      linarith [hv.2.1]
    · change |Ψ x.1 1| ≤ 3
      rw [hΨ1, abs_le]
      constructor <;> linarith [hv.2.2.1, hv.2.2.2.1]
  · rw [hχΨ x hx]
    ext i
    fin_cases i
    · exact hΨ0 x.1
    · exact hΨ1 x.1

/-- The depth of a thin ruled map on the square of half-side `3` is at most `18 / 5 * c`. -/
theorem IsRuledBound.apply_one_le {φ u₀ u₁ v₀ v₁ : ℝ → ℝ} {ca cb c Λ m : ℝ}
    (h : IsRuledBound φ u₀ u₁ v₀ v₁ ca cb c Λ m) {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : 0 ≤ x 0) (hx : ∀ k, |x k| ≤ 3) :
    ruledMap φ u₀ u₁ v₀ v₁ ca cb x 1 ≤ 18 / 5 * c := by
  have hcpos := h.c_pos
  have hx3 : x 0 ≤ 3 := (le_abs_self _).trans (hx 0)
  have hxQ : x ∈ swapSquare := ⟨hx0, by linarith, (hx 1).trans (by norm_num)⟩
  have h1 := (abs_le.1 (h.abs_apply_one_sub_le hxQ)).2
  have h2 : (1 + |x 1|) * (c / 20 * x 0) ≤ 4 * (c / 20 * 3) := by
    have := hx 1
    have hc3 : c / 20 * x 0 ≤ c / 20 * 3 := by nlinarith
    have hnn : 0 ≤ c / 20 * x 0 := by positivity
    nlinarith
  nlinarith

/-- A line `x₁ = y₁` of the chart of a ruled map, from the values of the ruled map on it. -/
theorem halfPlanePt_eq_of_ruledMap_eq {χ : EuclideanHalfSpace 2 → EuclideanHalfSpace 2}
    {R : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hχR : ∀ x ∈ standardHalfDisc, (χ x).1 = !₂[R x.1 1, 3 - 6 * R x.1 0]) {x y₁ : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 3) (hy₁ : |y₁| ≤ 3) {X Y : ℝ} (hX : 0 ≤ X)
    (hR : R !₂[x, y₁] = !₂[(3 - Y) / 6, X]) : χ (halfPlanePt x y₁) = halfPlanePt X Y := by
  have hpt : (halfPlanePt x y₁).1 = !₂[x, y₁] := by
    ext i
    fin_cases i
    · exact (halfPlanePt_val_zero x y₁).trans (max_eq_left hx.1)
    · exact halfPlanePt_val_one x y₁
  refine Subtype.ext ?_
  rw [hχR _ (halfPlanePt_mem_standardHalfDisc hx.2 hy₁), hpt, hR]
  ext i
  fin_cases i
  · exact ((halfPlanePt_val_zero X Y).trans (max_eq_left hX)).symm
  · change 3 - 6 * ((3 - Y) / 6) = (halfPlanePt X Y).1 1
    rw [halfPlanePt_val_one]
    ring

/-- **A point of an arc in a thin ruled chart lies on the line of the arc.**  Let the arc with
the coordinates `(X, Y)` be the line `x₁ = y₁` of the chart `χ` of a thin ruled map, read with
the speed `c / p'`, and let its depth at the parameter `τ` be at least `19 / 20 * (p' * τ)`.
If its point at `τ` is the image under `χ` of a point of the standard half-disc, then
`τ = c / p' * y` with `y` in `[0, 3]`. -/
theorem IsRuledBound.exists_eq_mul_of_eq_halfPlanePt {φ u₀ u₁ v₀ v₁ : ℝ → ℝ}
    {ca cb c Λ m : ℝ} (h : IsRuledBound φ u₀ u₁ v₀ v₁ ca cb c Λ m)
    {χ : EuclideanHalfSpace 2 → EuclideanHalfSpace 2}
    (hχR : ∀ x ∈ standardHalfDisc, (χ x).1 = !₂[ruledMap φ u₀ u₁ v₀ v₁ ca cb x.1 1,
      3 - 6 * ruledMap φ u₀ u₁ v₀ v₁ ca cb x.1 0])
    {X Y : ℝ → ℝ} {p' y₁ : ℝ} (hp' : 0 < p') (hy₁ : |y₁| ≤ 4)
    (hline : ∀ x : ℝ, ruledMap φ u₀ u₁ v₀ v₁ ca cb !₂[x, y₁] =
      !₂[(3 - Y (c / p' * x)) / 6, X (c / p' * x)])
    {x : EuclideanHalfSpace 2} (hx : x ∈ standardHalfDisc) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hXτ : 0 ≤ X τ) (hdepth : 19 / 20 * (p' * τ) ≤ X τ)
    (hχx : χ x = halfPlanePt (X τ) (Y τ)) : ∃ y ∈ Icc (0 : ℝ) 3, τ = c / p' * y := by
  have hcp : 0 < c / p' := div_pos h.c_pos hp'
  have hx3 : x.1 0 ≤ 3 := (le_abs_self _).trans (hx 0)
  have hxQ : x.1 ∈ swapSquare := ⟨x.2, by linarith, (hx 1).trans (by norm_num)⟩
  have hval := hχR x hx
  rw [hχx] at hval
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hval
  have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hval
  have e0 : X τ = ruledMap φ u₀ u₁ v₀ v₁ ca cb x.1 1 :=
    ((halfPlanePt_val_zero _ _).trans (max_eq_left hXτ)).symm.trans h0
  have e1 : Y τ = 3 - 6 * ruledMap φ u₀ u₁ v₀ v₁ ca cb x.1 0 :=
    (halfPlanePt_val_one _ _).symm.trans h1
  have hdep : X τ ≤ 18 / 5 * c := e0 ▸ h.apply_one_le x.2 hx
  have h4 : τ / (c / p') < 4 := by
    rw [div_lt_iff₀ hcp, ← mul_div_assoc, lt_div_iff₀ hp']
    nlinarith [h.c_pos]
  have hy : τ / (c / p') ∈ Icc (0 : ℝ) 4 := ⟨div_nonneg hτ0 hcp.le, h4.le⟩
  have e2 := hline (τ / (c / p'))
  rw [mul_div_cancel₀ _ hcp.ne'] at e2
  have hyQ : (!₂[τ / (c / p'), y₁] : EuclideanSpace ℝ (Fin 2)) ∈ swapSquare :=
    ⟨by simpa using hy.1, by simpa using hy.2, by simpa using hy₁⟩
  have e3 : (!₂[τ / (c / p'), y₁] : EuclideanSpace ℝ (Fin 2)) = x.1 := by
    refine h.injOn hyQ hxQ ?_
    rw [e2]
    ext i
    fin_cases i
    · change (3 - Y τ) / 6 = ruledMap φ u₀ u₁ v₀ v₁ ca cb x.1 0
      rw [e1]
      ring
    · exact e0
  have hx0 : x.1 0 = τ / (c / p') := by
    rw [← e3]
    simp
  exact ⟨τ / (c / p'), ⟨hy.1, by rw [← hx0]; exact hx3⟩, (mul_div_cancel₀ _ hcp.ne').symm⟩

/-! ### The swap chart -/

/-- Two smooth functions on the line stay, near `0`, within the bounds of the standard
half-disc which their values at `0` satisfy strictly. -/
theorem exists_pos_forall_le_three {X Y : ℝ → ℝ} (hX : Continuous X) (hY : Continuous Y)
    (hX0 : X 0 = 0) (hY0 : |Y 0| < 3) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ τ ∈ Icc (0 : ℝ) δ, X τ ≤ 3 ∧ |Y τ| ≤ 3 := by
  have h1 : ∀ᶠ τ in 𝓝 (0 : ℝ), X τ < 3 ∧ |Y τ| < 3 :=
    ((hX.tendsto 0).eventually_lt_const (by rw [hX0]; norm_num)).and
      (((continuous_abs.comp hY).tendsto 0).eventually_lt_const hY0)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨ε / 2, by positivity, fun τ hτ => ?_⟩
  have := hball (y := τ) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]; linarith [hτ.2])
  exact ⟨this.1.le, this.2.le⟩

/-- **Two ends at the boundary points `(0, -1)` and `(0, 1)` of a chart, transversal to the
boundary, have a swap chart.**  Let `γ` be arcs of an oriented surface, smooth on `[0, 1]`,
which meet the boundary at their ends only, and let the end `a` be the point `ψ₀ (0, -1)` and
the end `b` the point `ψ₀ (0, 1)` of an orientation-preserving chart `ψ₀` at the boundary, the
two arcs being transversal to the boundary there.  Then `a` and `b` have a swap chart, with `a`
at the point `(0, -1)` and `b` at the point `(0, 1)`. -/
theorem exists_isSwapChart_of_isOrientedHalfDisc [T2Space S] {ψ₀ : EuclideanHalfSpace 2 → S}
    (hψ₀ : IsOrientedHalfDisc o ψ₀) {m : ℕ} {γ : Fin m → ℝ → S}
    (hγ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ j) (Icc 0 1))
    (hbd : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, γ j t ∈ (𝓡∂ 2).boundary S → t = 0 ∨ t = 1)
    {a b : Fin m × Bool}
    (ha : γ a.1 (endParam a.2) = ψ₀ (halfPlanePt 0 (-1)))
    (hb : γ b.1 (endParam b.2) = ψ₀ (halfPlanePt 0 1))
    (hta : IsTransverseEnd (γ a.1) (endParam a.2))
    (htb : IsTransverseEnd (γ b.1) (endParam b.2)) :
    ∃ (ψ : EuclideanHalfSpace 2 → S) (ca cb : ℝ), IsSwapChart o γ a b ψ ca cb := by
  -- the two arcs read in the chart, from their ends
  have hfrom : ∀ e : Bool, ContDiff ℝ ∞ (fromEnd e) := fun e => by
    cases e
    · exact contDiff_id
    · exact contDiff_const.sub contDiff_id
  have harc : ∀ p : Fin m × Bool,
      ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (fun s => γ p.1 (fromEnd p.2 s)) (Icc 0 1) := fun p =>
    (hγ p.1).comp (hfrom p.2).contMDiff.contMDiffOn fun s hs => KRel.fromEnd_mem_Icc p.2 hs
  obtain ⟨wa, Xa, Ya, hwa, hwa1, hXa, hYa, hXa0, hYa0, hca⟩ :=
    hψ₀.exists_coords one_pos (harc a) (by rw [KRel.fromEnd_zero]; exact ha)
  obtain ⟨wb, Xb, Yb, hwb, hwb1, hXb, hYb, hXb0, hYb0, hcb⟩ :=
    hψ₀.exists_coords one_pos (harc b) (by rw [KRel.fromEnd_zero]; exact hb)
  have hca' : ∀ τ ∈ Icc (0 : ℝ) wa,
      0 ≤ Xa τ ∧ γ a.1 (fromEnd a.2 τ) = ψ₀ (halfPlanePt (Xa τ) (Ya τ)) := hca
  have hcb' : ∀ τ ∈ Icc (0 : ℝ) wb,
      0 ≤ Xb τ ∧ γ b.1 (fromEnd b.2 τ) = ψ₀ (halfPlanePt (Xb τ) (Yb τ)) := hcb
  have ha' : 0 < deriv Xa 0 := hta.deriv_pos_of_coords hψ₀ hwa hwa1 hXa hYa hXa0 hca'
  have hb' : 0 < deriv Xb 0 := htb.deriv_pos_of_coords hψ₀ hwb hwb1 hXb hYb hXb0 hcb'
  have hda : HasDerivWithinAt Xa (deriv Xa 0) (Icc 0 1) 0 :=
    (hXa.differentiable (by simp)).differentiableAt.hasDerivAt.hasDerivWithinAt
  have hdb : HasDerivWithinAt Xb (deriv Xb 0) (Icc 0 1) 0 :=
    (hXb.differentiable (by simp)).differentiableAt.hasDerivAt.hasDerivWithinAt
  generalize deriv Xa 0 = a' at ha' hda
  generalize deriv Xb 0 = b' at hb' hdb
  -- plane coordinates: the side coordinate `(3 - x₁) / 6` and the depth `x₀`
  have hu₀s : ContDiff ℝ ∞ fun s => (3 - Ya s) / 6 := (contDiff_const.sub hYa).div_const 6
  have hv₀s : ContDiff ℝ ∞ fun s => (3 - Yb s) / 6 := (contDiff_const.sub hYb).div_const 6
  obtain ⟨φ, hφ, hφ', hφa, hφb, lo, hi, hlo, hhi, hφr⟩ :=
    exists_contDiff_swapSide (pa := 2 / 3) (pb := 1 / 3) (by norm_num) (by norm_num)
      (by norm_num)
  have hφa' : φ (-1) = (3 - Ya 0) / 6 := by
    rw [hφa, hYa0]
    norm_num
  have hφb' : φ 1 = (3 - Yb 0) / 6 := by
    rw [hφb, hYb0]
    norm_num
  -- the estimates of the ruled map
  obtain ⟨s₀, hs₀, hs₀1, hsa, hsb, hsmall⟩ :=
    exists_isRuledBound hφ hφ' hu₀s.contDiffOn hXa.contDiffOn hv₀s.contDiffOn hXb.contDiffOn
      hXa0 hXb0 ha' hb' hda hdb
  -- near their ends the two arcs stay in the standard half-disc of the chart
  obtain ⟨δa, hδa0, hneara⟩ := exists_pos_forall_le_three hXa.continuous hYa.continuous hXa0
    (by rw [hYa0]; norm_num)
  obtain ⟨δb, hδb0, hnearb⟩ := exists_pos_forall_le_three hXb.continuous hYb.continuous hXb0
    (by rw [hYb0]; norm_num)
  obtain ⟨δ, hδ, hδs, hδ3, hδa1, hδb1, hδa, hδb⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ s₀ ∧ δ ≤ 1 / 3 ∧
      δ ≤ δa ∧ δ ≤ δb ∧ δ ≤ wa ∧ δ ≤ wb := by
    refine ⟨min s₀ (min (1 / 3) (min δa (min δb (min wa wb)))), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min hs₀ (lt_min (by norm_num) (lt_min hδa0 (lt_min hδb0 (lt_min hwa hwb))))
    all_goals simp only [min_le_iff, le_refl, true_or, or_true]
  -- an arc is near the boundary segment of the chart only near an end on it
  obtain ⟨μ, hμ, hμ'⟩ := hψ₀.exists_pos_forall_near_end (fun j => (hγ j).continuousOn) hbd hδ
  -- the size of the chart
  obtain ⟨c₀, hc₀, hc₀'⟩ := hsmall (min lo (1 - hi) / 2)
    (div_pos (lt_min hlo (sub_pos.2 hhi)) two_pos)
  obtain ⟨c, hc, hcc₀, hcμ, hca9, hcb9, hchi, hcaδ, hcbδ⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ c₀ ∧
      c ≤ μ / 4 ∧ c ≤ a' / 9 ∧ c ≤ b' / 9 ∧ c ≤ (1 - hi) / 20 ∧ c ≤ a' * δ / 4 ∧
      c ≤ b' * δ / 4 := by
    have h1 : 0 < (1 - hi) / 20 := div_pos (sub_pos.2 hhi) (by norm_num)
    refine ⟨min c₀ (min (μ / 4) (min (a' / 9) (min (b' / 9) (min ((1 - hi) / 20)
      (min (a' * δ / 4) (b' * δ / 4)))))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min hc₀ (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
        (lt_min h1 (lt_min (by positivity) (by positivity))))))
    all_goals simp only [min_le_iff, le_refl, true_or, or_true]
  obtain ⟨hca4, hcb4, Λ, m', hΛ, hR⟩ := hc₀' c hc hcc₀
  have hcap : 0 < c / a' := div_pos hc ha'
  have hcbp : 0 < c / b' := div_pos hc hb'
  have hcaδ' : 4 * (c / a') ≤ δ := by
    rw [← mul_div_assoc, div_le_iff₀ ha']
    linarith
  have hcbδ' : 4 * (c / b') ≤ δ := by
    rw [← mul_div_assoc, div_le_iff₀ hb']
    linarith
  have hΛlo : 40 * Λ ≤ lo := by
    have := min_le_left lo (1 - hi)
    linarith
  have hΛhi : 40 * Λ ≤ 1 - hi := by
    have := min_le_right lo (1 - hi)
    linarith
  -- the chart
  obtain ⟨χ, hχ, hmaps, hχR⟩ := hR.exists_isOrientedHalfDisc_halfPlane hφ hu₀s.contDiffOn
    hXa.contDiffOn hv₀s.contDiffOn hXb.contDiffOn hcap.le (hca4.trans hs₀1) hcbp.le
    (hcb4.trans hs₀1) hlo hφr hΛlo hΛhi (by linarith)
  have hψ : IsOrientedHalfDisc o (ψ₀ ∘ χ) := hψ₀.comp_of_mapsTo hχ hmaps
  -- the lines `x₁ = -1` and `x₁ = 1` of the chart are the two arcs
  have hlineA : ∀ x : ℝ, ruledMap φ (fun s => (3 - Ya s) / 6) Xa (fun s => (3 - Yb s) / 6) Xb
      (c / a') (c / b') !₂[x, -1] = !₂[(3 - Ya (c / a' * x)) / 6, Xa (c / a' * x)] := by
    intro x
    rw [ruledMap_of_apply_one_eq_neg_one (c / a') (c / b') hφa' (x := !₂[x, -1]) (by simp)]
    simp
  have hlineB : ∀ x : ℝ, ruledMap φ (fun s => (3 - Ya s) / 6) Xa (fun s => (3 - Yb s) / 6) Xb
      (c / a') (c / b') !₂[x, 1] = !₂[(3 - Yb (c / b' * x)) / 6, Xb (c / b' * x)] := by
    intro x
    rw [ruledMap_of_apply_one_eq_one (c / a') (c / b') hφb' (x := !₂[x, 1]) (by simp)]
    simp
  have hleft : ∀ x ∈ Icc (0 : ℝ) 3,
      (ψ₀ ∘ χ) (halfPlanePt x (-1)) = γ a.1 (fromEnd a.2 (c / a' * x)) := by
    intro x hx
    have hτ : c / a' * x ∈ Icc (0 : ℝ) wa :=
      ⟨mul_nonneg hcap.le hx.1,
        (mul_le_mul_of_nonneg_left hx.2 hcap.le).trans (by linarith)⟩
    rw [Function.comp_apply, halfPlanePt_eq_of_ruledMap_eq hχR hx (by norm_num)
      (hca' _ hτ).1 (hlineA x), (hca' _ hτ).2]
  have hright : ∀ x ∈ Icc (0 : ℝ) 3,
      (ψ₀ ∘ χ) (halfPlanePt x 1) = γ b.1 (fromEnd b.2 (c / b' * x)) := by
    intro x hx
    have hτ : c / b' * x ∈ Icc (0 : ℝ) wb :=
      ⟨mul_nonneg hcbp.le hx.1,
        (mul_le_mul_of_nonneg_left hx.2 hcbp.le).trans (by linarith)⟩
    rw [Function.comp_apply, halfPlanePt_eq_of_ruledMap_eq hχR hx (by norm_num)
      (hcb' _ hτ).1 (hlineB x), (hcb' _ hτ).2]
  refine ⟨ψ₀ ∘ χ, c / a', c / b', hψ, hcap, hcbp, ?_, ?_, hleft, hright, ?_⟩
  · rw [div_le_iff₀ ha']
    linarith
  · rw [div_le_iff₀ hb']
    linarith
  · rintro j t ht ⟨x, hx, hxe⟩
    -- the depth of the point
    have hdep : (χ x).1 0 ≤ 18 / 5 * c := by
      rw [hχR x hx]
      exact hR.apply_one_le x.2 hx
    obtain ⟨e, het, y₀, hy₀, hy₀0, hy₀e⟩ :=
      hμ' j t ht (χ x) (hmaps hx) (by linarith) hxe.symm
    -- near the end `a` or `b` the point lies on the line of the chart
    have hτt : t = fromEnd e (fromEnd e t) := (KRel.fromEnd_fromEnd e t).symm
    have hτ0 : 0 ≤ fromEnd e t := (KRel.fromEnd_mem_Icc e ht).1
    have hτδ : fromEnd e t < δ := by
      have h := abs_lt.1 het
      cases e
      · simp only [endParam, cond_false, sub_zero] at h
        simp only [KRel.fromEnd_false]
        exact h.2
      · simp only [endParam, cond_true] at h
        simp only [KRel.fromEnd_true]
        linarith [h.1]
    have hcase : ∀ (p : Fin m × Bool) (p' y₁ : ℝ) (X Y : ℝ → ℝ), (j, e) = p → 0 < p' →
        |y₁| ≤ 4 →
        (0 ≤ X (fromEnd e t) ∧
          γ p.1 (fromEnd p.2 (fromEnd e t)) =
            ψ₀ (halfPlanePt (X (fromEnd e t)) (Y (fromEnd e t)))) →
        (X (fromEnd e t) ≤ 3 ∧ |Y (fromEnd e t)| ≤ 3) →
        19 / 20 * (p' * fromEnd e t) ≤ X (fromEnd e t) →
        (∀ x : ℝ, ruledMap φ (fun s => (3 - Ya s) / 6) Xa (fun s => (3 - Yb s) / 6) Xb
          (c / a') (c / b') !₂[x, y₁] = !₂[(3 - Y (c / p' * x)) / 6, X (c / p' * x)]) →
        ∃ y ∈ Icc (0 : ℝ) 3, t = fromEnd p.2 (c / p' * y) := by
      intro p p' y₁ X Y hp hp' hy₁ hcoord hstd hs hl
      subst hp
      obtain ⟨hX0, hγτ⟩ := hcoord
      rw [← hτt] at hγτ
      have hχx : χ x = halfPlanePt (X (fromEnd e t)) (Y (fromEnd e t)) :=
        hψ₀.2.2.1 (hmaps hx) (halfPlanePt_mem_standardHalfDisc hstd.1 hstd.2) (hxe.trans hγτ)
      obtain ⟨y, hy, hyτ⟩ := hR.exists_eq_mul_of_eq_halfPlanePt hχR hp' hy₁ hl hx hτ0 hX0 hs hχx
      exact ⟨y, hy, by rw [← hyτ]; exact hτt⟩
    have hτa : fromEnd e t ∈ Icc (0 : ℝ) wa := ⟨hτ0, hτδ.le.trans hδa⟩
    have hτb : fromEnd e t ∈ Icc (0 : ℝ) wb := ⟨hτ0, hτδ.le.trans hδb⟩
    by_cases hea : (j, e) = a
    · exact Or.inl ⟨congrArg Prod.fst hea, hcase a a' (-1) Xa Ya hea ha' (by norm_num)
        (hca' _ hτa) (hneara _ ⟨hτ0, hτδ.le.trans hδa1⟩) (hsa _ ⟨hτ0, hτδ.le.trans hδs⟩)
        hlineA⟩
    by_cases heb : (j, e) = b
    · exact Or.inr (Or.inl ⟨congrArg Prod.fst heb, hcase b b' 1 Xb Yb heb hb' (by norm_num)
        (hcb' _ hτb) (hnearb _ ⟨hτ0, hτδ.le.trans hδb1⟩) (hsb _ ⟨hτ0, hτδ.le.trans hδs⟩)
        hlineB⟩)
    refine Or.inr (Or.inr ⟨e, hea, heb, het.le.trans hδ3, ?_⟩)
    rw [hy₀e, ha, eq_halfPlanePt_zero hy₀0 rfl, hψ₀.connectedComponentIn_eq,
      hψ₀.connectedComponentIn_eq]

end Skein
