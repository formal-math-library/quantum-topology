import Canon.Lemmas.SharedLemmasB.SurfaceIsotopy.Family
import Canon.Lemmas.Knot.SmoothAmbientIsotopic
import Canon.Surface.SmoothMulticurve

/-!
# Isotopy of subsets of a surface

`Surface.SmoothIsotopic` is the relation that `Knot.SmoothAmbientIsotopic` gives on the images of
maps, for surfaces (`smoothIsotopic_iff`).  It implies the topological relation
`Knot.AmbientIsotopic` (`ambientIsotopic_of_smoothIsotopic`), which is coarser: it straightens a
corner (`ambientIsotopic_bend`, `not_smoothIsotopic_bend`).
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace SharedLemmasB

section Surface

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F] {C D : Set F}

/-- Two subsets of a surface are smoothly isotopic exactly when the inclusion of the first one is
smoothly ambient isotopic to a map onto the second one. -/
theorem smoothIsotopic_iff : Surface.SmoothIsotopic C D ↔
    ∃ g : C → F, range g = D ∧ Knot.SmoothAmbientIsotopic (𝓡∂ 2) ((↑) : C → F) g := by
  constructor
  · rintro ⟨Φ, hΦ, h0, h1⟩
    have hs : ∀ q, (Φ.symm q).1 = q.1 := fun q => by rw [← hΦ, Φ.apply_symm_apply]
    let ψ : ℝ → F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F := fun t =>
      { toFun := fun x => (Φ (t, x)).2
        invFun := fun x => (Φ.symm (t, x)).2
        left_inv := fun x => by
          show (Φ.symm (t, (Φ (t, x)).2)).2 = x
          rw [show (t, (Φ (t, x)).2) = Φ (t, x) from Prod.ext (hΦ (t, x)).symm rfl,
            Φ.symm_apply_apply]
        right_inv := fun x => by
          show (Φ (t, (Φ.symm (t, x)).2)).2 = x
          rw [show (t, (Φ.symm (t, x)).2) = Φ.symm (t, x) from Prod.ext (hs (t, x)).symm rfl,
            Φ.apply_symm_apply]
        contMDiff_toFun :=
          contMDiff_snd.comp (Φ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
        contMDiff_invFun :=
          contMDiff_snd.comp (Φ.symm.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) }
    refine ⟨ψ 1 ∘ (↑), ?_, inferInstance, inferInstance, ψ, contMDiff_snd.comp Φ.contMDiff, ?_, rfl⟩
    · rw [range_comp, Subtype.range_coe, ← h1]
      rfl
    · exact Diffeomorph.ext fun x => congrArg Prod.snd (h0 x)
  · rintro ⟨g, rfl, -, -, ψ, hψ, h0, rfl⟩
    obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_track hψ
    refine ⟨Φ, fun q => by rw [hΦ], fun x => (hΦ (0, x)).trans ?_, ?_⟩
    · simp [h0]
    · simp [hΦ, range_comp]

/-- Smoothly isotopic subsets of a surface are ambient isotopic. -/
theorem ambientIsotopic_of_smoothIsotopic (h : Surface.SmoothIsotopic C D) :
    Knot.AmbientIsotopic C D := by
  obtain ⟨g, rfl, hg⟩ := smoothIsotopic_iff.1 h
  simpa using hg.ambientIsotopic_range

end Surface

/-- The point of the half-plane with the coordinates `exp s` and `0`. -/
def axisPoint (s : ℝ) : EuclideanHalfSpace 2 :=
  ⟨!₂[Real.exp s, 0], by simpa using (Real.exp_pos s).le⟩

/-- The shear of the half-plane that bends the axis by the slope `t` at the distance one from the
boundary. -/
def bend (t : ℝ) : EuclideanHalfSpace 2 ≃ₜ EuclideanHalfSpace 2 where
  toFun x := ⟨!₂[x.1 0, x.1 1 + t * |x.1 0 - 1|], by simpa using x.2⟩
  invFun x := ⟨!₂[x.1 0, x.1 1 - t * |x.1 0 - 1|], by simpa using x.2⟩
  left_inv x := Subtype.ext (by ext i; fin_cases i <;> simp)
  right_inv x := Subtype.ext (by ext i; fin_cases i <;> simp)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The axis of the half-plane is ambient isotopic to a line with a corner. -/
theorem ambientIsotopic_bend : Knot.AmbientIsotopic {x : EuclideanHalfSpace 2 | x.1 1 = 0}
    {x | x.1 1 = |x.1 0 - 1|} := by
  refine ⟨fun t => bend t, ?_, ?_, ?_⟩
  · change Continuous fun p : unitInterval × EuclideanHalfSpace 2 =>
      (⟨!₂[p.2.1 0, p.2.1 1 + (p.1 : ℝ) * |p.2.1 0 - 1|], _⟩ : EuclideanHalfSpace 2)
    fun_prop
  · refine Homeomorph.ext fun x => Subtype.ext ?_
    ext i
    fin_cases i <;> simp [bend]
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp [bend, show x.1 1 = 0 from hx]
    · intro hy
      refine ⟨(bend 1).symm y, ?_, (bend 1).apply_symm_apply y⟩
      simp [bend, show y.1 1 = |y.1 0 - 1| from hy]

local instance t2Space_halfPlane : T2Space (EuclideanHalfSpace 2) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

/-- A map of the line to the half-plane has the derivatives of its coordinates. -/
theorem hasMFDerivAt_iff {γ : ℝ → EuclideanHalfSpace 2} {s : ℝ} {v : EuclideanSpace ℝ (Fin 2)} :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ s (ContinuousLinearMap.toSpanSingleton ℝ v) ↔
      HasDerivAt (fun u => (γ u).1) v s := by
  have h : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℝ, ℝ) (𝓡∂ 2) s γ)
      (ContinuousLinearMap.toSpanSingleton ℝ v) (range 𝓘(ℝ, ℝ)) (extChartAt 𝓘(ℝ, ℝ) s s) ↔
      HasDerivAt (fun u => (γ u).1) v s := by
    simp only [writtenInExtChartAt, mfld_simps, hasFDerivWithinAt_univ]
    exact Iff.rfl
  exact ⟨fun h' => h.1 h'.2, fun h' =>
    ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.2 h'.continuousAt, h.2 h'⟩⟩

/-- The axis is a smooth curve. -/
theorem contMDiff_axisPoint : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ axisPoint := by
  rw [← contMDiffOn_univ]
  refine Manifold.contMDiffOn_of_model_eq (U := univ) (Φ := fun s : ℝ => !₂[Real.exp s, 0]) ?_ ?_
    (subset_univ _) fun x _ => rfl
  · refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
    fun_prop
  · refine ContDiff.contDiffOn (contDiff_piLp' 2 fun i => ?_)
    fin_cases i
    · exact Real.contDiff_exp
    · exact contDiff_const

/-- A smooth isotopy does not bend a line. -/
theorem not_smoothIsotopic_bend : ¬ Surface.SmoothIsotopic {x : EuclideanHalfSpace 2 | x.1 1 = 0}
    {x | x.1 1 = |x.1 0 - 1|} := by
  intro h
  obtain ⟨g, hg, -, -, ψ, -, -, rfl⟩ := smoothIsotopic_iff.1 h
  set e := ψ 1
  have hD : ∀ u, (e (axisPoint u)).1 1 = |(e (axisPoint u)).1 0 - 1| := fun u => by
    have : e (axisPoint u) ∈ range (e ∘ ((↑) : {x : EuclideanHalfSpace 2 | x.1 1 = 0} → _)) :=
      ⟨⟨axisPoint u, by simp [axisPoint]⟩, rfl⟩
    rwa [hg] at this
  -- the corner comes from a point of the axis
  obtain ⟨s, hs⟩ : ∃ s, e (axisPoint s) = axisPoint 0 := by
    have : axisPoint 0 ∈ range (e ∘ ((↑) : {x : EuclideanHalfSpace 2 | x.1 1 = 0} → _)) := by
      rw [hg]
      simp [axisPoint]
    obtain ⟨⟨q, hq⟩, hqe⟩ := this
    have hq0 : 0 < q.1 0 := by
      refine lt_of_le_of_ne q.2 fun h0 => ?_
      have h1 := mem_image_of_mem e ((Manifold.mem_boundary_euclideanHalfSpace_iff q).2 h0.symm)
      rw [e.image_boundary (by simp), show e q = axisPoint 0 from hqe,
        Manifold.mem_boundary_euclideanHalfSpace_iff] at h1
      simp [axisPoint] at h1
    refine ⟨Real.log (q.1 0), ?_⟩
    rw [← hqe]
    refine congrArg e (Subtype.ext ?_)
    ext i
    fin_cases i
    · simp [axisPoint, Real.exp_log hq0]
    · simpa [axisPoint] using hq.symm
  -- the velocity vanishes there
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (e ∘ axisPoint) s :=
    (e.contMDiff.comp contMDiff_axisPoint).mdifferentiable (by simp) s
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 2), mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (e ∘ axisPoint) s =
      ContinuousLinearMap.toSpanSingleton ℝ v :=
    ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (e ∘ axisPoint) s (1 : ℝ),
      ContinuousLinearMap.ext_ring (one_smul ℝ (_ : EuclideanSpace ℝ (Fin 2))).symm⟩
  have hd : HasDerivAt (fun u => (e (axisPoint u)).1) v s :=
    hasMFDerivAt_iff.1 (hv ▸ hγ.hasMFDerivAt)
  have hdi (i : Fin 2) : HasDerivAt (fun u => (e (axisPoint u)).1 i) (v i) s :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s hd
  have hs0 : (e (axisPoint s)).1 0 = 1 := by rw [hs]; simp [axisPoint]
  have hs1 : (e (axisPoint s)).1 1 = 0 := by rw [hs]; simp [axisPoint]
  have h1 : v 1 = 0 := by
    refine IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun u => ?_) (hdi 1)
    show (e (axisPoint s)).1 1 ≤ (e (axisPoint u)).1 1
    rw [hs1, hD]
    exact abs_nonneg _
  have h0 : v 0 = 0 := by
    refine (hdi 0).unique ?_
    have h := hdi 1
    rw [h1, hasDerivAt_iff_isLittleO] at h
    rw [hasDerivAt_iff_isLittleO]
    refine (h.congr_left fun u => ?_).of_norm_left
    simp [hs0, hs1, hD]
  obtain rfl : v = 0 := by
    ext i
    fin_cases i
    · exact h0
    · exact h1
  -- so that of the axis does
  have hx := (e.symm.contMDiff.mdifferentiable (by simp) (e (axisPoint s))).hasMFDerivAt.comp s
    (hv ▸ hγ.hasMFDerivAt)
  have h2 : e.symm ∘ e ∘ axisPoint = axisPoint := funext fun u => e.symm_apply_apply _
  have h3 (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
      L.comp (ContinuousLinearMap.toSpanSingleton ℝ 0) =
        ContinuousLinearMap.toSpanSingleton ℝ 0 := by simp
  rw [h2] at hx
  have hx' : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 2) axisPoint s (ContinuousLinearMap.toSpanSingleton ℝ 0) :=
    (h3 _) ▸ hx
  have hexp := (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.comp_hasDerivAt s
    (hasMFDerivAt_iff.1 hx')
  exact (Real.exp_pos s).ne' ((Real.hasDerivAt_exp s).unique hexp)

end SharedLemmasB
