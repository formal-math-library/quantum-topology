/-
Translated bumps along the normal spaces of an immersed manifold.
-/
import Canon.Lemmas.Manifold.AngularForm.ThomClosed
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.Integral.Basic
import Canon.Manifold.ChartFrame
import Canon.Manifold.Orientation.Prod

/-!
# An immersed manifold with a translation and a bump

An oriented manifold immersed in `ℝᴺ`, with a map `s` to `ℝᴺ` and a bump `g` of total integral one.
This file holds the readings in charts from which the Thom form and the angular form are made.

## Main results

* `AngularForm.Data.jetIn_eq_precomp`: a chart changes the data by the change of coordinates.
* `AngularForm.Data.signIn_eventuallyEq`: the sign of a chart is locally constant.
* `AngularForm.Data.contMDiff_proj`: the projections onto the tangent planes vary smoothly.
-/

open MeasureTheory Module Set Function Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace AngularForm

variable {n : ℕ} {H : Type*} [TopologicalSpace H]

/-- An immersion in `ℝᴺ` of an oriented manifold, a translation and a bump. -/
structure Data (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (N : ℕ) where
  /-- The immersion. -/
  e : M → EuclideanSpace ℝ (Fin N)
  /-- The translation. -/
  s : M → EuclideanSpace ℝ (Fin N)
  contMDiff_e : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e
  contMDiff_s : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ s
  injective_mfderiv : ∀ y, Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e y)
  /-- The orientation. -/
  orientation : Manifold.Orientation I M
  /-- The bump. -/
  g : EuclideanSpace ℝ (Fin N) → ℝ
  contDiff_g : ContDiff ℝ ∞ g
  /-- The radius of the bump. -/
  ε : ℝ
  support_g : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε
  integral_g : ∫ x, g x = 1

variable {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {N : ℕ}

/-- The differential of a map to `ℝᴺ`, as a linear map on coordinate space. -/
def derivAt (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H)
    (f : M → EuclideanSpace ℝ (Fin N)) (y : M) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) f y

/-- The change to the coordinates at `y` from the chart at `x₀`, at a point `y` of that chart. -/
def toCentre (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H) [IsManifold I ∞ M]
    (x₀ y : M) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  tangentCoordChange I x₀ y y

/-- A map to a vector space read in a chart has the derivative of the map after the change of
coordinates. -/
theorem hasFDerivWithinAt_comp_symm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : M → W} (x₀ : M) {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ (extChartAt I x₀).target)
    (hf : MDifferentiableAt I 𝓘(ℝ, W) f ((extChartAt I x₀).symm z)) :
    HasFDerivWithinAt (f ∘ (extChartAt I x₀).symm)
      ((show (EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ] W from mfderiv I 𝓘(ℝ, W) f
          ((extChartAt I x₀).symm z)) ∘L
        toCentre I x₀ ((extChartAt I x₀).symm z)) (range I) z := by
  set y := (extChartAt I x₀).symm z with hy
  have hy₀ : y ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hz
  have hyy : y ∈ (extChartAt I y).source := mem_extChartAt_source y
  have hzr : z ∈ range I := extChartAt_target_subset_range x₀ hz
  have hzy : extChartAt I x₀ y = z := (extChartAt I x₀).right_inv hz
  have h1 : HasFDerivWithinAt (f ∘ (extChartAt I y).symm)
      (show (EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ] W from mfderiv I 𝓘(ℝ, W) f y) (range I)
          (extChartAt I y y) := by
    have h := hf.hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp] at h
    exact h
  have h2 : HasFDerivWithinAt (extChartAt I y ∘ (extChartAt I x₀).symm) (toCentre I x₀ y)
      (range I) z := hzy ▸ hasFDerivWithinAt_tangentCoordChange (I := I) ⟨hy₀, hyy⟩
  have h3 : HasFDerivWithinAt
      ((f ∘ (extChartAt I y).symm) ∘ (extChartAt I y ∘ (extChartAt I x₀).symm))
      ((show (EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ] W from mfderiv I 𝓘(ℝ, W) f y) ∘L toCentre I x₀
          y) (range I) z :=
    h1.comp z h2 (fun w _ => ⟨chartAt H y ((extChartAt I x₀).symm w), rfl⟩ :
      MapsTo (extChartAt I y ∘ (extChartAt I x₀).symm) (range I) (range I))
  have hev : (extChartAt I x₀).symm ⁻¹' (extChartAt I y).source ∈ 𝓝[range I] z := by
    have hc : ContinuousWithinAt (extChartAt I x₀).symm (range I) z := by
      refine ((continuousOn_extChartAt_symm x₀) z hz).mono_of_mem_nhdsWithin ?_
      exact hzy ▸ extChartAt_target_mem_nhdsWithin' hy₀
    exact hc.preimage_mem_nhdsWithin ((isOpen_extChartAt_source y).mem_nhds hyy)
  refine h3.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hev] with w hw
    simp only [Function.comp_apply, (extChartAt I y).left_inv hw]
  · simp only [Function.comp_apply]
    rw [← hy, (extChartAt I y).left_inv hyy]

omit [IsManifold I ∞ M] in
/-- Near a point of the image of a chart the derivative within it is the one within the range. -/
theorem fderivWithin_target {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : EuclideanSpace ℝ (Fin (n + 1)) → W) (x₀ : M) {z : EuclideanSpace ℝ (Fin (n + 1))}
        (hz : z ∈ (extChartAt I x₀).target) :
    fderivWithin ℝ f (extChartAt I x₀).target z = fderivWithin ℝ f (range I) z := by
  refine fderivWithin_congr_set ?_
  have h := extChartAt_target_eventuallyEq' (I := I) ((extChartAt I x₀).map_target hz)
  rwa [(extChartAt I x₀).right_inv hz] at h

omit [IsManifold I ∞ M] in
theorem uniqueDiffOn_target (x₀ : M) : UniqueDiffOn ℝ (extChartAt I x₀).target := by
  intro z hz
  refine UniqueDiffWithinAt.mono_nhds (I.uniqueDiffOn z (extChartAt_target_subset_range x₀ hz)) ?_
  have h := extChartAt_target_mem_nhdsWithin' (I := I) ((extChartAt I x₀).map_target hz)
  rw [(extChartAt I x₀).right_inv hz] at h
  exact nhdsWithin_le_iff.2 h

omit [IsManifold I ∞ M] in
theorem target_subset_closure_interior (x₀ : M) :
    (extChartAt I x₀).target ⊆ closure (interior (extChartAt I x₀).target) := by
  intro z hz
  have h := extChartAt_target_mem_nhdsWithin' (I := I) ((extChartAt I x₀).map_target hz)
  rw [(extChartAt I x₀).right_inv hz] at h
  obtain ⟨V, hV, hzV, hsub⟩ := mem_nhdsWithin.1 h
  have h1 : z ∈ closure (V ∩ interior (range I)) :=
    hV.inter_closure ⟨hzV, I.range_subset_closure_interior (extChartAt_target_subset_range x₀ hz)⟩
  refine closure_mono (fun w hw => ?_) h1
  exact interior_maximal (fun a ha => hsub ⟨ha.1, interior_subset ha.2⟩)
    (hV.inter isOpen_interior) hw

namespace Data

variable (D : Data I M N)

theorem derivAt_mem_immersive (y : M) : derivAt I D.e y ∈ immersive :=
  mem_immersive_of_injective (D.injective_mfderiv y)

/-- The orthogonal projection onto the range of the differential of the immersion. -/
def proj (y : M) : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  rangeProj (derivAt I D.e y)

theorem proj_idem (y : M) (v : EuclideanSpace ℝ (Fin N)) : D.proj y (D.proj y v) = D.proj y v :=
  rangeProj_idem (D.derivAt_mem_immersive y) v

theorem proj_mfderiv (y : M) (w : EuclideanSpace ℝ (Fin (n + 1))) :
    D.proj y (derivAt I D.e y w) = derivAt I D.e y w :=
  rangeProj_apply_self (D.derivAt_mem_immersive y) w

theorem norm_proj_le (y : M) (v : EuclideanSpace ℝ (Fin N)) : ‖D.proj y v‖ ≤ ‖v‖ :=
  norm_rangeProj_le (D.derivAt_mem_immersive y) v

/-- The sign of the chart at `y`. -/
def chartSign (y : M) : ℝ :=
  Manifold.frameSign (D.orientation.toFun y) fun i =>
    (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ) :
        EuclideanSpace ℝ (Fin (n + 1)))

/-- The orientation at a point, as one of coordinate space. -/
def orient (y : M) : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin
    (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) :=
  D.orientation.toFun y

/-- The data at a point. -/
def jet (y : M) : Jet (n + 1) N :=
  (derivAt I D.e y,
    (show (EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ]
        (EuclideanSpace ℝ (Fin N)) from mfderiv I 𝓘(ℝ, (EuclideanSpace ℝ (Fin N)) →L[ℝ]
        EuclideanSpace ℝ (Fin N)) D.proj y),
    D.s y, derivAt I D.s y)

/-- The differential of the immersion, read in the chart at `x₀`. -/
def derivIn (x₀ : M) : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
    EuclideanSpace ℝ (Fin N) :=
  fderivWithin ℝ (D.e ∘ (extChartAt I x₀).symm) (extChartAt I x₀).target

/-- The translation, read in the chart at `x₀`. -/
def transIn (x₀ : M) : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin N) :=
  D.s ∘ (extChartAt I x₀).symm

/-- The data read in the chart at `x₀`. -/
def jetIn (x₀ : M) (z : EuclideanSpace ℝ (Fin (n + 1))) : Jet (n + 1) N :=
  jetField (extChartAt I x₀).target (D.derivIn x₀) (D.transIn x₀) z

theorem contDiffOn_comp_symm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : M → W}
    (hf : ContMDiff I 𝓘(ℝ, W) ∞ f) (x₀ : M) :
    ContDiffOn ℝ ∞ (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀).target :=
  contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))

theorem contDiffOn_derivIn (x₀ : M) :
    ContDiffOn ℝ ∞ (D.derivIn x₀) (extChartAt I x₀).target :=
  (contDiffOn_comp_symm D.contMDiff_e x₀).fderivWithin (uniqueDiffOn_target x₀) le_rfl

theorem contDiffOn_transIn (x₀ : M) :
    ContDiffOn ℝ ∞ (D.transIn x₀) (extChartAt I x₀).target :=
  contDiffOn_comp_symm D.contMDiff_s x₀

theorem derivIn_eq {x₀ : M} {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ (extChartAt I x₀).target)
    :
    D.derivIn x₀ z = derivAt I D.e ((extChartAt I x₀).symm z) ∘L
      toCentre I x₀ ((extChartAt I x₀).symm z) :=
  (fderivWithin_target _ x₀ hz).trans
    ((hasFDerivWithinAt_comp_symm x₀ hz (D.contMDiff_e.mdifferentiableAt (by simp))).fderivWithin
      (I.uniqueDiffOn z (extChartAt_target_subset_range x₀ hz)))

theorem exists_equiv_toCentre {x₀ y : M}
    (hy : y ∈ (extChartAt I x₀).source) :
    ∃ T : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
        (T : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) = toCentre I x₀ y
        :=
  ⟨ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero _
    (Manifold.det_tangentCoordChange_ne_zero' I hy (mem_extChartAt_source y)),
    ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _⟩

theorem derivIn_mem_immersive {x₀ : M} {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z ∈ (extChartAt I x₀).target) :
    D.derivIn x₀ z ∈ immersive := by
  obtain ⟨T, hT⟩ := exists_equiv_toCentre (I := I) ((extChartAt I x₀).map_target hz)
  rw [D.derivIn_eq hz, ← hT]
  exact mem_immersive_of_injective ((D.injective_mfderiv _).comp T.injective)

theorem rangeProj_derivIn {x₀ : M} {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z ∈ (extChartAt I x₀).target) :
    rangeProj (D.derivIn x₀ z) = D.proj ((extChartAt I x₀).symm z) := by
  obtain ⟨T, hT⟩ := exists_equiv_toCentre (I := I) ((extChartAt I x₀).map_target hz)
  rw [D.derivIn_eq hz, ← hT, rangeProj_comp (D.derivAt_mem_immersive _)]
  rfl

theorem contDiffOn_rangeProj_derivIn (x₀ : M) :
    ContDiffOn ℝ ∞ (fun z => rangeProj (D.derivIn x₀ z)) (extChartAt I x₀).target :=
  contDiffOn_rangeProj.comp (D.contDiffOn_derivIn x₀) fun _ hz => D.derivIn_mem_immersive hz

/-- **The projections vary smoothly.** -/
theorem contMDiff_proj : ContMDiff I 𝓘(ℝ, (EuclideanSpace ℝ (Fin N)) →L[ℝ] EuclideanSpace ℝ (Fin N))
    ∞ D.proj := by
  intro y
  have hsub : (extChartAt I y).source ∈ 𝓝 y := extChartAt_source_mem_nhds y
  refine ((ContMDiffOn.comp (t := (extChartAt I y).target)
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))))
    (contMDiffOn_iff_contDiffOn.2 (D.contDiffOn_rangeProj_derivIn y))
      (by rw [extChartAt_source]; exact contMDiffOn_extChartAt) fun w hw =>
        (extChartAt I y).map_source hw).contMDiffAt hsub).congr_of_eventuallyEq ?_
  filter_upwards [hsub] with w hw
  rw [Function.comp_apply, D.rangeProj_derivIn ((extChartAt I y).map_source hw),
    (extChartAt I y).left_inv hw]

/-- **A chart changes the data by the change of coordinates.** -/
theorem jetIn_eq_precomp {x₀ : M} {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z ∈ (extChartAt I x₀).target)
    {T : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (hT : (T : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) = toCentre I x₀
        ((extChartAt I x₀).symm z)) :
    D.jetIn x₀ z = (D.jet ((extChartAt I x₀).symm z)).precomp T := by
  have hu : UniqueDiffWithinAt ℝ (range I) z :=
    I.uniqueDiffOn z (extChartAt_target_subset_range x₀ hz)
  have h1 : D.derivIn x₀ z = derivAt I D.e ((extChartAt I x₀).symm z) ∘L T := by
    rw [D.derivIn_eq hz, hT]
  have h2 : fderivWithin ℝ (fun w => rangeProj (D.derivIn x₀ w)) (extChartAt I x₀).target z =
      (show (EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ]
          (EuclideanSpace ℝ (Fin N)) from
        mfderiv I 𝓘(ℝ, (EuclideanSpace ℝ (Fin N)) →L[ℝ] EuclideanSpace ℝ (Fin N)) D.proj
            ((extChartAt I x₀).symm z)) ∘L T := by
    rw [fderivWithin_congr' (f₁ := fun w => rangeProj (D.derivIn x₀ w))
      (f := D.proj ∘ (extChartAt I x₀).symm) (fun w hw => D.rangeProj_derivIn hw) hz,
      fderivWithin_target _ x₀ hz, hT]
    exact (hasFDerivWithinAt_comp_symm x₀ hz
      (D.contMDiff_proj.mdifferentiableAt (by simp))).fderivWithin hu
  have h3 : fderivWithin ℝ (D.transIn x₀) (extChartAt I x₀).target z =
      derivAt I D.s ((extChartAt I x₀).symm z) ∘L T := by
    rw [fderivWithin_target _ x₀ hz, hT]
    exact (hasFDerivWithinAt_comp_symm x₀ hz
      (D.contMDiff_s.mdifferentiableAt (by simp))).fderivWithin hu
  simp only [jetIn, jetField, h1, h2, h3]
  rfl

/-- The sign of the chart at `x₀` at the point of coordinates `z`. -/
def signIn (x₀ : M) (z : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  D.chartSign ((extChartAt I x₀).symm z) *
    (|LinearMap.det (toCentre I x₀ ((extChartAt I x₀).symm z)).toLinearMap| /
      LinearMap.det (toCentre I x₀ ((extChartAt I x₀).symm z)).toLinearMap)

theorem signIn_eq_frameSign {x₀ : M} {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z ∈ (extChartAt I x₀).target) :
    D.signIn x₀ z = Manifold.frameSign (D.orientation.toFun ((extChartAt I x₀).symm z))
      fun i => toCentre I x₀ ((extChartAt I x₀).symm z)
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ) :
            EuclideanSpace ℝ (Fin (n + 1))) := by
  set y := (extChartAt I x₀).symm z
  set L := toCentre I x₀ y
  have hL : LinearMap.det L.toLinearMap ≠ 0 :=
    Manifold.det_tangentCoordChange_ne_zero' I ((extChartAt I x₀).map_target hz)
      (mem_extChartAt_source y)
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) ℝ
      (EuclideanSpace ℝ (Fin (n + 1))) :=
    (stdBasis (n + 1)).reindex (finCongr finrank_euclideanSpace_fin.symm)
  have hb : (fun i => (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ) :
      EuclideanSpace ℝ (Fin (n + 1)))) = ⇑b := by
    funext i
    simp [b, stdBasis]
  rw [signIn, chartSign, hb]
  refine (Eq.trans ?_ (Manifold.frameSign_comp_basis (D.orient y) b L.toLinearMap hL).symm).trans ?_
  · rw [mul_comm]
    congr 1
    rcases lt_or_gt_of_ne hL with h | h
    · rw [sign_neg h, abs_of_neg h, neg_div, div_self hL]
      simp
    · rw [sign_pos h, abs_of_pos h, div_self hL]
      simp
  · refine congrArg (Manifold.frameSign _) (funext fun i => ?_)
    simp [b, stdBasis]

/-- **The sign of a chart is locally constant.** -/
theorem signIn_eventuallyEq {x₀ : M} {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z ∈ (extChartAt I x₀).target) :
    ∀ᶠ w in 𝓝[(extChartAt I x₀).target] z, D.signIn x₀ w = D.signIn x₀ z := by
  have hy : (extChartAt I x₀).symm z ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hz
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) ℝ
      (EuclideanSpace ℝ (Fin (n + 1))) :=
    (stdBasis (n + 1)).reindex (finCongr finrank_euclideanSpace_fin.symm)
  set c : ℝ := (finBasis ℝ (EuclideanSpace ℝ (Fin (n + 1)))).det b
  have hc : c ≠ 0 := ((finBasis ℝ (EuclideanSpace ℝ (Fin (n + 1)))).isUnit_det b).ne_zero
  -- the sign on the standard frame and on the frame of the chart differ by a constant
  have hconv : ∀ w ∈ (extChartAt I x₀).target, D.signIn x₀ w = SignType.sign c *
      Manifold.frameSign (D.orientation.toFun ((extChartAt I x₀).symm w))
        (Manifold.chartFrame I x₀ ((extChartAt I x₀).symm w)) := fun w hw => by
    set y := (extChartAt I x₀).symm w
    have hL : LinearMap.det (toCentre I x₀ y).toLinearMap ≠ 0 :=
      Manifold.det_tangentCoordChange_ne_zero' I ((extChartAt I x₀).map_target hw)
        (mem_extChartAt_source y)
    set K : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
        (finBasis ℝ (EuclideanSpace ℝ (Fin (n + 1)))).constr ℝ ⇑b
    have hK : LinearMap.det K = c := by
      have h := Basis.det_comp (finBasis ℝ (EuclideanSpace ℝ (Fin (n + 1)))) K
          (finBasis ℝ (EuclideanSpace ℝ (Fin (n + 1))))
      rw [Basis.det_self, mul_one] at h
      rw [← h]
      congr 1
      funext i
      simp [K]
    have e1 := Manifold.frameSign_comp_basis (D.orient y)
      (finBasis ℝ (EuclideanSpace ℝ (Fin (n + 1)))) ((toCentre I x₀ y).toLinearMap ∘ₗ K)
      (by rw [LinearMap.det_comp, hK]; exact mul_ne_zero hL hc)
    have e2 := Manifold.frameSign_comp_basis (D.orient y)
      (finBasis ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (toCentre I x₀ y).toLinearMap hL
    rw [LinearMap.det_comp, hK, sign_mul, SignType.coe_mul, mul_comm (SignType.sign _ : ℝ),
      mul_assoc, ← e2] at e1
    rw [D.signIn_eq_frameSign hw]
    refine Eq.trans (congrArg (Manifold.frameSign _) (funext fun i => ?_)) e1
    simp [K, b, stdBasis]
    rfl
  have hcont : ContinuousWithinAt (extChartAt I x₀).symm (extChartAt I x₀).target z :=
    continuousOn_extChartAt_symm x₀ z hz
  filter_upwards [hcont.tendsto.eventually
    (Manifold.frameSign_chartFrame_eventuallyEq I D.orientation hy), self_mem_nhdsWithin]
    with w hw hwt
  rw [hconv w hwt, hconv z hz, hw]

end Data

end AngularForm
