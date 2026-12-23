/-
The shadow of the centre line of a rectangle of a relative band germ is a smooth proper arc.
-/
import Canon.Lemmas.Skein.RelFibred.CollarRegular
import Canon.Lemmas.Surface.HalfPlaneArcs

/-!
# The shadows of the arcs of a relative band germ

Let `p : W → F` be a smoothly fibred map with a section from an oriented three-manifold to a
surface with boundary, and let a relative band germ with ends in standard position have regular
shadows.  This file shows that the shadow of the centre line of each of its rectangles is a
smooth arc of the surface with nowhere vanishing velocity, which meets the boundary of the
surface exactly at its two ends and is transverse to the boundary there: the analytic clauses of
an arc of a smooth relative multicurve (`Surface.IsSmoothRelMulticurve`).

## Main results

* `Skein.SurfaceDiagram.IsSmoothChart.mfderiv_mem_boundaryTangentSpace`: smooth half-plane
  coordinates carry the vectors tangent to the boundary to vectors tangent to the boundary.
* `Skein.RelFibred.mfderivWithin_notMem_boundaryTangentSpace_of_chart`: a curve which near an
  end is a coordinate line of smooth half-plane coordinates leaving the boundary is transverse
  to the boundary at this end.
* `Skein.RelFibred.IsRelBandGerm.shadow_arc`: the shadow of the centre line of a rectangle.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred SurfaceDiagram Diagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-! ### Transversality in half-plane coordinates -/

/-- Smooth local coordinates with values in the closed half-plane carry the vectors tangent to
the boundary of the surface to vectors tangent to the boundary of the half-plane. -/
theorem _root_.Skein.SurfaceDiagram.IsSmoothChart.mfderiv_mem_boundaryTangentSpace
    {χ : OpenPartialHomeomorph F (EuclideanHalfSpace 2)} (hχ : IsSmoothChart (𝓡∂ 2) χ) {y : F}
    (hy : y ∈ χ.source) {v : TangentSpace (𝓡∂ 2) y}
    (hv : v ∈ Manifold.boundaryTangentSpace (𝓡∂ 2) y) :
    (mfderiv (𝓡∂ 2) (𝓡∂ 2) χ y v : EuclideanSpace ℝ (Fin 2)) ∈
      Manifold.boundaryTangentSpace (𝓡∂ 2) (χ y) := by
  have hle : Manifold.boundaryTangentSpace (𝓡∂ 2) y ≤
      (Manifold.boundaryTangentSpace (𝓡∂ 2) (χ y)).comap
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) χ y).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro w ⟨ε, hε, q, hq, hqb, hq0, rfl⟩
    subst hq0
    have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
    have hqm : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ q 0 := (hq 0 h0).contMDiffAt (Ioo_mem_nhds h0.1 h0.2)
    -- a smaller interval of times at which the path stays in the domain of the coordinates
    obtain ⟨η, hη, hηsub⟩ : ∃ η > 0, Ioo (-η) η ⊆ Ioo (-ε) ε ∩ q ⁻¹' χ.source := by
      have hmem : Ioo (-ε) ε ∩ q ⁻¹' χ.source ∈ 𝓝 (0 : ℝ) :=
        inter_mem (Ioo_mem_nhds h0.1 h0.2)
          (hqm.continuousAt.preimage_mem_nhds (χ.open_source.mem_nhds hy))
      obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 hmem
      refine ⟨η, hη, fun t ht => hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ht
    refine Submodule.subset_span ⟨η, hη, fun t => χ (q t), ?_, fun t ht => ?_, rfl, ?_⟩
    · exact hχ.1.comp (hq.mono fun t ht => (hηsub ht).1) fun t ht => (hηsub ht).2
    · exact (Manifold.mem_boundary_euclideanHalfSpace_iff _).2
        ((Brouwer.isBoundaryPoint_halfSpace_iff χ (hηsub ht).2).1 (hqb t (hηsub ht).1))
    · have hχd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) χ (q 0) :=
        (hχ.1.contMDiffAt (χ.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
      have hcomp : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => χ (q t)) 0 =
          (mfderiv (𝓡∂ 2) (𝓡∂ 2) χ (q 0)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) q 0) :=
        mfderiv_comp 0 hχd (hqm.mdifferentiableAt (by simp))
      rw [hcomp]
      rfl
  exact hle hv

/-- **Transversality at an end.**  Let a curve of the surface, near an end `e` of the interval
`[0, 1]` of its parameters, be the coordinate line `σ ↦ (θ σ, 0)` of smooth half-plane
coordinates, where `θ` vanishes at `e` with nonzero derivative.  Then its velocity at `e` is not
tangent to the boundary of the surface. -/
theorem mfderivWithin_notMem_boundaryTangentSpace_of_chart
    {χ : OpenPartialHomeomorph F (EuclideanHalfSpace 2)} (hχ : IsSmoothChart (𝓡∂ 2) χ)
    {γ : ℝ → F} {e : ℝ} {θ : ℝ → ℝ} {θ' : ℝ} (he : e ∈ Icc (0 : ℝ) 1)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) e) (hθ : HasDerivAt θ θ' e)
    (hθ' : θ' ≠ 0) (hθe : θ e = 0)
    (hcol : ∀ᶠ σ in 𝓝[Icc (0 : ℝ) 1] e, 0 ≤ θ σ ∧ halfPoint (θ σ) 0 ∈ χ.target ∧
      γ σ = χ.symm (halfPoint (θ σ) 0)) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) e (1 : ℝ) ∉
      Manifold.boundaryTangentSpace (𝓡∂ 2) (γ e) := by
  obtain ⟨-, htar, hγe⟩ := hcol.self_of_nhdsWithin he
  have hsrc : γ e ∈ χ.source := by
    rw [hγe]
    exact χ.map_target htar
  have hχd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) χ (γ e) :=
    (hχ.1.contMDiffAt (χ.open_source.mem_nhds hsrc)).mdifferentiableAt (by simp)
  have hU : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) e := uniqueDiffOn_Icc zero_lt_one e he
  have hcomp : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (χ ∘ γ) (Icc 0 1) e =
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) χ (γ e)).comp (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) e) :=
    mfderiv_comp_mfderivWithin e hχd hγ hU.uniqueMDiffWithinAt
  have h1 := Surface.HalfPlaneArcs.hasDerivWithinAt_val_apply
    (hχd.comp_mdifferentiableWithinAt e hγ) 0
  have h2 : HasDerivWithinAt (fun σ => ((χ ∘ γ) σ).val 0) θ' (Icc 0 1) e := by
    refine hθ.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hcol] with σ hσ
      change (χ (γ σ)).val 0 = θ σ
      rw [hσ.2.2, χ.right_inv hσ.2.1]
      exact max_eq_left hσ.1
    · change (χ (γ e)).val 0 = θ e
      rw [hγe, χ.right_inv htar]
      exact max_eq_left hθe.ge
  have h3 := hU.eq_deriv _ h1 h2
  intro hmem
  have hbd : χ (γ e) ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
    rw [Manifold.mem_boundary_euclideanHalfSpace_iff, hγe, χ.right_inv htar]
    change max (θ e) 0 = 0
    rw [hθe, max_self]
  have h4 := (Surface.HalfPlaneArcs.mem_boundaryTangentSpace_iff hbd _).1
    (hχ.mfderiv_mem_boundaryTangentSpace hsrc hmem)
  rw [hcomp] at h3
  exact hθ' (h3.symm.trans h4)

/-! ### The shadow of a rectangle -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {o : Manifold.Orientation I W} {p : W → F} {s : F → W}
  {k : ℕ} {ξ : Fin k → ℝ → W} {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
  {δ : ℝ} {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- **The shadow of the centre line of a rectangle is a smooth proper arc.**  Let `p : W → F` be
smoothly fibred with a section `s`, let the framed points be in standard position, and let a
relative band germ have regular shadows.  Then the shadow `σ ↦ p (a j (σ, 0))` of the centre
line of each rectangle is smooth on `[0, 1]` with nowhere vanishing velocity, meets the boundary
of the surface exactly at the parameters `0` and `1`, and is transverse to the boundary
there. -/
theorem IsRelBandGerm.shadow_arc (hba : IsRelBandGerm I s χ δ b a) (hp : IsSmoothlyFibred o p)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    (hreg : IsRegularOverOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) univ)
    (j : Fin m) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun σ => p (a j (σ, 0))) (Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1,
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun σ => p (a j (σ, 0))) (Icc 0 1) t ≠ 0) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, p (a j (t, 0)) ∈ (𝓡∂ 2).boundary F ↔ t = 0 ∨ t = 1) ∧
    ∀ e ∈ ({0, 1} : Set ℝ),
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun σ => p (a j (σ, 0))) (Icc 0 1) e (1 : ℝ) ∉
        Manifold.boundaryTangentSpace (𝓡∂ 2) (p (a j (e, 0))) := by
  have hδ := hba.isCollared.1
  have hδ' := hba.isCollared.2.1
  have hps' := hps.proj_section
  obtain ⟨i, i', hcol⟩ := hba.isCollared.2.2 j
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h00 : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.le⟩
  have h0' : |(0 : ℝ)| ≤ 1 := by simp
  -- the shadow is smooth
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun σ => p (a j (σ, 0))) (Icc 0 1) := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun σ : ℝ => ((σ, 0) : ℝ × ℝ) :=
      (contDiff_id.prodMk contDiff_const).contMDiff
    exact hps.contMDiff_proj.comp_contMDiffOn
      ((hba.contMDiffOn j).comp h1.contMDiffOn fun σ hσ => ⟨hσ, h0⟩)
  -- the two ends
  have hends : ∀ e ∈ ({0, 1} : Set ℝ),
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun σ => p (a j (σ, 0))) (Icc 0 1) e (1 : ℝ) ∉
        Manifold.boundaryTangentSpace (𝓡∂ 2) (p (a j (e, 0))) := by
    rintro e (rfl | rfl)
    · have he : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      refine mfderivWithin_notMem_boundaryTangentSpace_of_chart
        (γ := fun σ => p (a j (σ, 0))) (e := 0) (θ := fun σ => σ) (hst.isSmoothChart i) he
        ((hγ 0 he).mdifferentiableWithinAt (by simp)) (hasDerivAt_id (0 : ℝ)) one_ne_zero rfl ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)]
        with σ hσ1 hσ2
      have hσ : σ ∈ Icc 0 δ := ⟨hσ1.1, (mem_Iio.1 hσ2).le⟩
      refine ⟨hσ1.1, hst.halfPoint_mem_target i hσ1.2 h0', ?_⟩
      show p (a j (σ, 0)) = (χ i).symm (halfPoint σ 0)
      rw [(hcol σ hσ 0 h0).1, proj_collarBand hps', neg_zero]
    · have he : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      refine mfderivWithin_notMem_boundaryTangentSpace_of_chart
        (γ := fun σ => p (a j (σ, 0))) (e := 1) (θ := fun σ => 1 - σ)
        (hst.isSmoothChart i') he ((hγ 1 he).mdifferentiableWithinAt (by simp))
        ((hasDerivAt_id (1 : ℝ)).const_sub 1) (by norm_num) (sub_self 1) ?_
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show 1 - δ < 1 by linarith))] with σ hσ1 hσ2
      have hσ : 1 - σ ∈ Icc 0 δ := ⟨by linarith [hσ1.2], by linarith [mem_Ioi.1 hσ2]⟩
      refine ⟨hσ.1, hst.halfPoint_mem_target i' (by linarith [hσ1.1]) h0', ?_⟩
      show p (a j (σ, 0)) = (χ i').symm (halfPoint (1 - σ) 0)
      have h1 := (hcol (1 - σ) hσ 0 h0).2
      rw [sub_sub_cancel] at h1
      rw [h1, proj_collarBand hps']
  refine ⟨hγ, fun t ht => ?_, fun t ht => ?_, hends⟩
  · by_cases h01 : t = 0 ∨ t = 1
    · intro hzero
      refine hends t h01 ?_
      rw [hzero]
      exact zero_mem _
    · -- an interior parameter: the velocity read in a fibre chart does not vanish
      have ht' : t ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne ht.1 fun h => h01 (Or.inl h.symm),
          lt_of_le_of_ne ht.2 fun h => h01 (Or.inr h)⟩
      have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht'.1 ht'.2
      intro hzero
      rw [mfderivWithin_of_mem_nhds hnhds] at hzero
      obtain ⟨e, ψ, h, hsrc⟩ := hp.1 _ (hba.isInteriorPoint j t ht')
      have hed : MDifferentiableAt (𝓡∂ 2) (𝓡 2) e (p (a j (t, 0))) :=
        ((hp.2 e ψ h).1.contMDiffAt (e.open_source.mem_nhds hsrc)).mdifferentiableAt (by simp)
      have hcomp : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (e ∘ fun σ => p (a j (σ, 0))) t =
          (mfderiv (𝓡∂ 2) (𝓡 2) e (p (a j (t, 0)))).comp
            (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun σ => p (a j (σ, 0))) t) :=
        mfderiv_comp t hed (((hγ t ht).contMDiffAt hnhds).mdifferentiableAt (by simp))
      rw [hzero, ContinuousLinearMap.comp_zero, mfderiv_eq_fderiv] at hcomp
      have hwin : t ∈ window (relPer n m) (Fin.natAdd n j) := by
        rw [window_eq_Icc (relPer_natAdd j)]
        exact ht
      have hne := hreg.1 e ψ h (Fin.natAdd n j) t hwin (mem_univ _)
        (by simpa only [relGerm_natAdd] using hsrc)
      simp only [relGerm_natAdd] at hne
      apply hne
      change fderiv ℝ (e ∘ fun σ => p (a j (σ, 0))) t 1 = 0
      rw [hcomp]
      rfl
  · constructor
    · intro hb
      by_contra hne
      exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (hps.isInteriorPoint_proj (hba.isInteriorPoint j t
          ⟨lt_of_le_of_ne ht.1 fun h => hne (Or.inl h.symm),
            lt_of_le_of_ne ht.2 fun h => hne (Or.inr h)⟩)) hb
    · rintro (rfl | rfl)
      · change (𝓡∂ 2).IsBoundaryPoint (p (a j (0, 0)))
        rw [(hcol 0 h00 0 h0).1, proj_collarBand hps']
        exact (hst.isBoundaryPoint_symm_halfPoint_iff i zero_le_one (by simp)).2 le_rfl
      · change (𝓡∂ 2).IsBoundaryPoint (p (a j (1, 0)))
        have h1 := (hcol 0 h00 0 h0).2
        rw [sub_zero] at h1
        rw [h1, proj_collarBand hps']
        exact (hst.isBoundaryPoint_symm_halfPoint_iff i' zero_le_one (by simp)).2 le_rfl

end Skein.RelFibred
