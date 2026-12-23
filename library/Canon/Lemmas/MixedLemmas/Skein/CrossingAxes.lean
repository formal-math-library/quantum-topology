/-
Coordinates in which the two strands at a crossing run along the axes.
-/
import Canon.Lemmas.Manifold.Orientation.EuclideanLinear
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold3.FlatCrossing
import Canon.Lemmas.Skein.Fibred.ChartShrink
import Canon.Lemmas.Skein.Fibred.GraphCorners
import Canon.Lemmas.Skein.Fibred.TurnedChart
import Canon.Lemmas.Skein.MulticurveBasis
import Canon.Lemmas.Skein.SurfaceChart
import Canon.Lemmas.Skein.VerticalBandFamily
import Canon.Skein.Algebra

/-!
# Axes at a crossing

Near a crossing of the diagram of a link there are smooth orientation-preserving coordinates of the
surface in which the upper strand runs along the first axis and the lower strand along the second.
The marked corners are then the first and the third quadrant.

## Main results

* `MixedLemmas.Skein.exists_isFibreChart`: oriented coordinates give fibre charts of the thickened
  surface.
* `MixedLemmas.Skein.exists_axes`: axes at a crossing, the upper strand on the first.
* `MixedLemmas.Skein.mark_eq_of_axes`: the mark of a crossing in such coordinates.
* `MixedLemmas.Skein.not_exchange_axes`: oriented coordinates with the same first and third quadrant
  do not exchange the two axes.
-/

open scoped Manifold ContDiff Topology
open Set _root_.Skein _root_.Skein.Fibred

noncomputable section

namespace MixedLemmas.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F}

/-- A map from the plane which is a smooth chart of an oriented surface and preserves orientation at
one point preserves it everywhere. -/
theorem preserves_of_preservesAt {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (he : SurfaceDiagram.IsSmoothChart (𝓡 2) e) (het : e.target = univ)
    {v : EuclideanSpace ℝ (Fin 2)} (h : (Manifold.Orientation.euclidean 2).PreservesAt o e.symm v) :
    (Manifold.Orientation.euclidean 2).Preserves o e.symm := by
  have hl : ∀ w, IsLocalDiffeomorphAt (𝓡 2) (𝓡∂ 2) ∞ e.symm w := fun w => by
    refine ⟨⟨e.symm.toPartialEquiv, e.open_target, e.open_source, he.2, he.1⟩, ?_, fun _ _ => rfl⟩
    show w ∈ e.target
    rw [het]
    exact mem_univ w
  have hopen : IsOpen {w | (Manifold.Orientation.euclidean 2).PreservesAt o e.symm w} :=
    isOpen_iff_eventually.2 fun w hw => hw.eventually ((hl w).contMDiffAt.of_le (by simp))
  have hclosed : IsClosed {w | (Manifold.Orientation.euclidean 2).PreservesAt o e.symm w} :=
    isClosed_of_closure_subset fun w hw =>
      Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (by simp) (hl w) hw
  exact fun w => (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨v, h⟩).ge (mem_univ w)

/-- **Fibre charts from oriented coordinates.**  Smooth orientation-preserving coordinates `e` of
the surface, centred at `x`, followed by a linear map `A` of positive determinant, give coordinates
onto the plane over which the thickened surface has the fibre chart with the heights as they are;
the two coordinates of a point differ by a positive factor. -/
theorem exists_isFibreChart {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (he : SurfaceDiagram.IsSmoothChart (𝓡 2) e) {x : F} (hx : x ∈ e.source) (h0 : e x = 0)
    (ho : o.PreservesAt (Manifold.Orientation.euclidean 2) e x)
    (A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hA : 0 < LinearMap.det (A.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) :
    ∃ e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)),
      IsFibreChart (thickenedOrientation o) Prod.fst e' (fun q => (e'.symm !₂[q 0, q 1], q 2)) ∧
        x ∈ e'.source ∧ e'.source ⊆ e.source ∧ ∀ q ∈ e'.source,
          ∃ c : ℝ, 0 < c ∧ e' q = c • A (e q) := by
  obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.1 e.open_target 0 (h0 ▸ e.map_source hx)
  set T := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 2)) r with hT
  have hTs : T.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hTt : T.target = Metric.ball 0 r := OpenPartialHomeomorph.univBall_target _ hr
  have hT0 : T 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
  let e' := (e ≫ₕ T.symm).transHomeomorph A.toHomeomorph
  have hsrc : ∀ q, q ∈ e'.source ↔ q ∈ e.source ∧ e q ∈ Metric.ball 0 r := fun q => by
    show q ∈ (e ≫ₕ T.symm).source ↔ _
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, hTt]
    rfl
  have hmem : ∀ v, T v ∈ Metric.ball 0 r := fun v => hTt ▸ T.map_source (hTs ▸ mem_univ v)
  have htgt : e'.target = univ := by
    refine eq_univ_of_forall fun v => ?_
    show A.symm v ∈ (e ≫ₕ T.symm).target
    rw [OpenPartialHomeomorph.trans_target]
    exact ⟨by rw [OpenPartialHomeomorph.symm_target, hTs]; exact mem_univ _, hrt (hmem _)⟩
  have hval : ∀ q, e' q = A (T.symm (e q)) := fun q => rfl
  have hx' : x ∈ e'.source := (hsrc x).2 ⟨hx, h0 ▸ Metric.mem_ball_self hr⟩
  have hT1 : ∀ v, ContMDiffAt (𝓡 2) (𝓡∂ 2) ∞ e.symm (T v) := fun v =>
    he.2.contMDiffAt (e.open_target.mem_nhds (hrt (hmem v)))
  have hT2 : ContDiff ℝ ∞ fun v => T (A.symm v) :=
    OpenPartialHomeomorph.contDiff_univBall.comp A.symm.contDiff
  have hs : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ e'.symm := fun v =>
    ContMDiffAt.comp (g := e.symm) (f := fun v => T (A.symm v)) v (hT1 (A.symm v))
      hT2.contMDiff.contMDiffAt
  have hsm : SurfaceDiagram.IsSmoothChart (𝓡 2) e' := by
    refine ⟨fun q hq => ?_, hs.contMDiffOn⟩
    obtain ⟨h1, h2⟩ := (hsrc q).1 hq
    have h3 : ContDiffAt ℝ ∞ (fun v => A (T.symm v)) (e q) := A.contDiff.contDiffAt.comp _
      (OpenPartialHomeomorph.contDiffOn_univBall_symm.contDiffAt (Metric.isOpen_ball.mem_nhds h2))
    exact (h3.contMDiffAt.comp q (he.1.contMDiffAt (e.open_source.mem_nhds h1))).contMDiffWithinAt
  have hp : (Manifold.Orientation.euclidean 2).Preserves o e'.symm := by
    refine preserves_of_preservesAt hsm htgt (v := 0) ?_
    have h1 : (Manifold.Orientation.euclidean 2).PreservesAt o e.symm (e x) :=
      ho.of_comp_right ((o.preservesAt_id x).congr_of_eventuallyEq
        (by filter_upwards [e.open_source.mem_nhds hx] with q hq using (e.left_inv hq).symm))
        ((he.2.contMDiffAt (e.open_target.mem_nhds (e.map_source hx))).mdifferentiableAt (by simp))
        ((he.1.contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp))
    have h2 : (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.Orientation.euclidean 2)
        (fun v => T (A.symm v)) 0 := by
      have h3 : HasFDerivAt (fun v => T (A.symm v)) (r • (A.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ]
          EuclideanSpace ℝ (Fin 2))) 0 := by
        have h4 : HasFDerivAt T (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
          (A.symm 0) := by
          rw [map_zero]
          exact hasFDerivAt_univBall_zero hr
        exact h4.comp 0 A.symm.hasFDerivAt
      refine Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl
        ((mfderiv_eq_fderiv).trans h3.fderiv) ?_
      have h5 : ((r • (A.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = r •
            (A.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := rfl
      rw [h5, LinearMap.det_smul]
      positivity
    have h6 : T (A.symm 0) = e x := by rw [map_zero, hT0, h0]
    exact Manifold.Orientation.PreservesAt.comp (g := e.symm) (f := fun v => T (A.symm v))
      (h6 ▸ h1) h2 ((hT1 _).mdifferentiableAt (by simp))
      (hT2.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
  have hinj : Function.Injective e'.symm := fun v w h => by
    rw [← e'.right_inv (x := v) (htgt ▸ mem_univ v), h, e'.right_inv (htgt ▸ mem_univ w)]
  refine ⟨e', ⟨htgt, ?_, preserves_surfaceChart (hs.mdifferentiable (by simp)) hp, ?_, ?_,
    fun _ => rfl, ?_⟩, hx', fun q hq => ((hsrc q).1 hq).1, ?_⟩
  · exact (hs.comp planeCoordinates.contDiff.contMDiff).prodMk
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contMDiff
  · intro p q hpq
    have h1 := hinj (congrArg Prod.fst hpq)
    ext k
    fin_cases k
    · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h1
    · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h1
    · exact congrArg Prod.snd hpq
  · exact fun q => isInteriorPoint_prod_real_iff.2
      (SurfaceDiagram.isInteriorPoint_of_isSmoothChart hsm (e'.map_target (htgt ▸ mem_univ _)))
  · rintro y - hy
    refine ⟨!₂[e' y.1 0, e' y.1 1, y.2], Prod.ext ?_ rfl⟩
    have h2 : (!₂[e' y.1 0, e' y.1 1] : EuclideanSpace ℝ (Fin 2)) = e' y.1 := by
      ext k
      fin_cases k <;> rfl
    show e'.symm !₂[e' y.1 0, e' y.1 1] = y.1
    rw [h2, e'.left_inv hy]
  · intro q hq
    obtain ⟨-, h2⟩ := (hsrc q).1 hq
    have h3 : T (T.symm (e q)) = e q := T.right_inv (hTt.symm ▸ h2)
    rw [univBall_zero_apply hr] at h3
    set w := T.symm (e q)
    have h4 : 0 < r * (√(1 + ‖w‖ ^ 2))⁻¹ := by positivity
    refine ⟨(r * (√(1 + ‖w‖ ^ 2))⁻¹)⁻¹, inv_pos.2 h4, ?_⟩
    show A w = _
    rw [← h3, map_smul, smul_smul, inv_mul_cancel₀ h4.ne', one_smul]

/-- Two systems of oriented coordinates at one point cannot have the same first and third quadrant
when each has the first axis where the other has the second. -/
theorem not_exchange_axes {e e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (he : SurfaceDiagram.IsSmoothChart (𝓡 2) e)
    (he' : SurfaceDiagram.IsSmoothChart (𝓡 2) e') {x : F}
    (hx : x ∈ e.source) (hx' : x ∈ e'.source) (h0 : e x = 0) (h0' : e' x = 0)
    (ho : o.PreservesAt (Manifold.Orientation.euclidean 2) e x)
    (ho' : o.PreservesAt (Manifold.Orientation.euclidean 2) e' x)
    (h01 : ∀ᶠ q in 𝓝 x, e q 0 = 0 → e' q 1 = 0) (h10 : ∀ᶠ q in 𝓝 x, e q 1 = 0 → e' q 0 = 0) :
    ¬ ∀ᶠ q in 𝓝 x, 0 < e q 0 * e q 1 → 0 < e' q 0 * e' q 1 := by
  intro hm
  have hs0 : e.symm 0 = x := by rw [← h0, e.left_inv hx]
  have h0t : (0 : EuclideanSpace ℝ (Fin 2)) ∈ e.target := h0 ▸ e.map_source hx
  have hsm : ContMDiffAt (𝓡 2) (𝓡∂ 2) ∞ e.symm 0 := he.2.contMDiffAt (e.open_target.mem_nhds h0t)
  have hsm' : ContMDiffAt (𝓡∂ 2) (𝓡 2) ∞ e' (e.symm 0) :=
    he'.1.contMDiffAt (e'.open_source.mem_nhds (hs0.symm ▸ hx'))
  have h1 : (Manifold.Orientation.euclidean 2).PreservesAt o e.symm (e x) :=
    ho.of_comp_right ((o.preservesAt_id x).congr_of_eventuallyEq
      (by filter_upwards [e.open_source.mem_nhds hx] with q hq using (e.left_inv hq).symm))
      ((he.2.contMDiffAt (e.open_target.mem_nhds (e.map_source hx))).mdifferentiableAt (by simp))
      ((he.1.contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp))
  rw [h0] at h1
  have hT : (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.Orientation.euclidean 2)
      (fun v => e' (e.symm v)) 0 :=
    Manifold.Orientation.PreservesAt.comp (g := e') (f := e.symm) (hs0.symm ▸ ho') h1
      (hsm'.mdifferentiableAt (by simp)) (hsm.mdifferentiableAt (by simp))
  have hd : HasFDerivAt (fun v => e' (e.symm v)) (fderiv ℝ (fun v => e' (e.symm v)) 0) 0 :=
    ((hsm'.comp (0 : EuclideanSpace ℝ (Fin 2)) hsm).contDiffAt.differentiableAt
      (by simp)).hasFDerivAt
  set T := fun v => e' (e.symm v)
  have hT0 : T 0 = 0 := (congrArg e' hs0).trans h0'
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos] at hT
  set D := fderiv ℝ T 0
  -- the coordinates along a line through the origin
  have hline : ∀ (v : EuclideanSpace ℝ (Fin 2)) (k : Fin 2),
      HasDerivAt (fun t : ℝ => T (t • v) k) (D v k) 0 := fun v k => by
    have h2 : HasDerivAt (fun t : ℝ => t • v) ((1 : ℝ) • v) 0 := (hasDerivAt_id 0).smul_const v
    have h3 : HasFDerivAt T D ((0 : ℝ) • v) := by rwa [zero_smul]
    have h4 := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt 0
      (h3.comp_hasDerivAt 0 h2)
    rwa [one_smul] at h4
  have hnear : ∀ (v : EuclideanSpace ℝ (Fin 2)) {P : F → Prop}, (∀ᶠ q in 𝓝 x, P q) →
      ∀ᶠ t : ℝ in 𝓝 0, P (e.symm (t • v)) ∧ e (e.symm (t • v)) = t • v := fun v P h => by
    have h2 : Filter.Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) 0 0 (zero_smul ℝ v)
    have h3 : Filter.Tendsto e.symm (𝓝 0) (𝓝 x) := by
      simpa only [hs0] using (e.continuousAt_symm h0t).tendsto
    filter_upwards [(h3.comp h2).eventually h, h2.eventually
      (e.open_target.mem_nhds h0t)] with t h h'
      using ⟨h, e.right_inv h'⟩
  have ha : D (EuclideanSpace.single 0 1) 0 = 0 := by
    refine (hline (EuclideanSpace.single 0 1) 0).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [hnear (EuclideanSpace.single 0 1) h10] with t ht
    exact ht.1 (by rw [ht.2]; simp)
  have hb : D (EuclideanSpace.single 1 1) 1 = 0 := by
    refine (hline (EuclideanSpace.single 1 1) 1).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [hnear (EuclideanSpace.single 1 1) h01] with t ht
    exact ht.1 (by rw [ht.2]; simp)
  have hdet : D (EuclideanSpace.single 1 1) 0 * D (EuclideanSpace.single 0 1) 1 < 0 := by
    rw [Module.Basis.det_apply, Matrix.det_fin_two] at hT
    simpa [Module.Basis.toMatrix_apply, ha, hb] using hT
  -- along the diagonal both coordinates have the same sign
  have hdiag : ∀ k, Filter.Tendsto
      (fun t : ℝ => t⁻¹ * T (t • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)) k)
      (𝓝[>] 0) (𝓝 (D (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1) k)) := fun k => by
    have h2 := (hline (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)
      k).tendsto_slope_zero_right
    simpa only [zero_add, zero_smul, hT0, PiLp.zero_apply, sub_zero, smul_eq_mul] using h2
  have hpos := ge_of_tendsto (b := 0) ((hdiag 0).mul (hdiag 1)) (by
    filter_upwards [(hnear (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1) hm).filter_mono
      nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
    have h2 := ht.1 (by
      rw [ht.2]
      have : (0 : ℝ) < t * t := mul_pos ht0 ht0
      simpa using this)
    have h3 : (0 : ℝ) < t⁻¹ := inv_pos.2 ht0
    calc (0 : ℝ) ≤ t⁻¹ * t⁻¹ *
          (e' (e.symm (t • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1))) 0 *
            e' (e.symm (t • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1))) 1) := by
          positivity
      _ = _ := by ring)
  rw [map_add, PiLp.add_apply, PiLp.add_apply, ha, hb, zero_add, add_zero] at hpos
  exact hdet.not_ge hpos

/-- The reflection `(x, y) ↦ (-x, y)` of the plane. -/
def reflectAxis : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => !₂[-v 0, v 1]
      invFun := fun v => !₂[-v 0, v 1]
      map_add' := fun v w => by
        ext k
        fin_cases k
        · exact neg_add (v 0) (w 0)
        · rfl
      map_smul' := fun c v => by
        ext k
        fin_cases k <;> simp
      left_inv := fun v => by
        ext k
        fin_cases k <;> simp
      right_inv := fun v => by
        ext k
        fin_cases k <;> simp }

/-- The reflection `(x, y) ↦ (-x, y)` reverses orientation. -/
theorem reverses_reflectAxis :
    (Manifold.Orientation.euclidean 2).Reverses (Manifold.Orientation.euclidean 2) reflectAxis := by
  intro v
  have hd : HasFDerivAt reflectAxis (reflectAxis : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) v :=
    reflectAxis.hasFDerivAt
  refine (Manifold.Orientation.preservesAt_or_neg _ _ ?_).resolve_left ?_
  · rw [mfderiv_eq_fderiv, hd.fderiv]
    exact reflectAxis.bijective
  · rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, hd.fderiv, Module.Basis.det_apply,
      Matrix.det_fin_two]
    have h : ∀ v : EuclideanSpace ℝ (Fin 2), reflectAxis v = !₂[-v 0, v 1] := fun _ => rfl
    simp [Module.Basis.toMatrix_apply, h]

/-- Smooth coordinates preserve orientation at a given point, or they do so after the reflection of
the plane. -/
theorem preservesAt_or_reflect {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (he : SurfaceDiagram.IsSmoothChart (𝓡 2) e) {x : F} (hx : x ∈ e.source) :
    o.PreservesAt (Manifold.Orientation.euclidean 2) e x ∨
      o.PreservesAt (Manifold.Orientation.euclidean 2)
        (e.transHomeomorph reflectAxis.toHomeomorph) x := by
  have hl := he.isLocalDiffeomorphAt hx
  refine (Manifold.Orientation.preservesAt_or_neg o (Manifold.Orientation.euclidean 2)
    (hl.mfderivToContinuousLinearEquiv (n := ∞) (by simp)).bijective).imp id fun h => ?_
  exact Manifold.Orientation.PreservesAt.comp (g := reflectAxis)
    (Manifold.Orientation.neg_preserves_iff.2 reverses_reflectAxis (e x)) h
    (reflectAxis.contDiff.contMDiff.mdifferentiable one_ne_zero _)
    (hl.contMDiffAt.mdifferentiableAt (by simp))

/-- The linear map `(x, y) ↦ (x - y, x + y)` of the plane, which turns the axes to the lines of
slope `1` and `-1`. -/
def turnAxes : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => !₂[v 0 - v 1, v 0 + v 1]
      invFun := fun v => !₂[(v 0 + v 1) / 2, (v 1 - v 0) / 2]
      map_add' := fun v w => by
        ext k
        fin_cases k <;> simp <;> ring
      map_smul' := fun c v => by
        ext k
        fin_cases k <;> simp <;> ring
      left_inv := fun v => by
        ext k
        fin_cases k <;> simp
      right_inv := fun v => by
        ext k
        fin_cases k <;> simp <;> ring }

/-- The linear map `turnAxes` has positive determinant, and so has its inverse. -/
theorem det_turnAxes_symm : 0 < LinearMap.det
    (turnAxes.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  have h : ∀ v : EuclideanSpace ℝ (Fin 2), turnAxes.symm v = !₂[(v 0 + v 1) / 2, (v 1 - v 0) / 2] :=
    fun _ => rfl
  simp [LinearMap.toMatrix_apply, h]
  norm_num

variable {n : ℕ} {c : Fin n → ℝ → F × ℝ} {D : SurfaceDiagram (∅ : Set F)}

/-- **The mark of a crossing.**  If near a crossing the upper strand runs along the first axis of
oriented coordinates and the lower strand along the second, then the first and the third quadrant
are marked. -/
theorem mark_eq_of_axes (hc : IsCoreSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c)
    (hreg : IsRegularOver (thickenedOrientation o) Prod.fst c univ)
    (hD : IsShadowDiagram (thickenedOrientation o) Prod.fst c D)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (he : SurfaceDiagram.IsSmoothChart (𝓡 2) e) {i j : Fin n} {s s' : ℝ} {x : F}
    (hi : (c i s).1 = x) (hj : (c j s').1 = x) (hlt : (c j s').2 < (c i s).2)
    (hx : x ∈ e.source) (h0 : e x = 0)
    (ho : o.PreservesAt (Manifold.Orientation.euclidean 2) e x)
    (h1 : ∀ᶠ t in 𝓝 s, e (c i t).1 1 = 0) (h2 : ∀ᶠ t in 𝓝 s', e (c j t).1 0 = 0) :
    D.mark x = ((fun q => 0 < e q 0 * e q 1 : F → Prop) : Filter.Germ (𝓝 x) Prop) := by
  obtain ⟨e', h, hx', hss, hval⟩ := exists_isFibreChart he hx h0 ho turnAxes det_turnAxes_symm
  have hturn : ∀ v : EuclideanSpace ℝ (Fin 2),
      turnAxes v 0 = v 0 - v 1 ∧ turnAxes v 1 = v 0 + v 1 :=
    fun v => ⟨rfl, rfl⟩
  have hne : ¬ (i = j ∧ ∃ k : ℤ, s' = s + k) := by
    rintro ⟨rfl, k, rfl⟩
    have hp : Function.Periodic (c i) 1 := hc.2.1 i
    have hk : c i (s + k) = c i s := by simpa using (hp.int_mul k) s
    exact hlt.ne (by rw [hk])
  have hheight : ∀ y : F × ℝ, y.1 ∈ e'.source →
      chartHeight (fun q => (e'.symm !₂[q 0, q 1], q 2)) y = y.2 := fun y hy => by
    have hy' : (fun q : EuclideanSpace ℝ (Fin 3) => (e'.symm !₂[q 0, q 1], q 2))
        !₂[e' y.1 0, e' y.1 1, y.2] = y := by
      have h3 : (!₂[e' y.1 0, e' y.1 1] : EuclideanSpace ℝ (Fin 2)) = e' y.1 := by
        ext k
        fin_cases k <;> rfl
      refine Prod.ext ?_ rfl
      show e'.symm !₂[e' y.1 0, e' y.1 1] = y.1
      rw [h3, e'.left_inv hy]
    conv_lhs => rw [← hy']
    rw [chartHeight, Function.leftInverse_invFun h.injective]
    rfl
  have key := hD.mark_eq_of_graphs_of_lt (f₁ := fun t => t) (f₂ := fun t => -t) (δ := 1)
    (isFibred_fst (by simp) o) hc hreg h hi hj hx' hne
    (by rwa [hheight _ (hj.symm ▸ hx'), hheight _ (hi.symm ▸ hx')]) contDiffAt_id contDiffAt_id.neg
    ?_ ?_ one_ne_zero ?_
  · rw [key]
    refine Filter.Germ.coe_eq.2 ?_
    filter_upwards [e'.open_source.mem_nhds hx'] with q hq
    obtain ⟨r, hr, hq⟩ := hval q hq
    refine propext ?_
    rw [hq]
    show 0 < 1 * ((r * (e q 0 + e q 1) - r * (e q 0 - e q 1)) *
      (r * (e q 0 + e q 1) - -(r * (e q 0 - e q 1)))) ↔ _
    rw [show 1 * ((r * (e q 0 + e q 1) - r * (e q 0 - e q 1)) *
      (r * (e q 0 + e q 1) - -(r * (e q 0 - e q 1)))) = 4 * r ^ 2 * (e q 0 * e q 1) by ring]
    exact mul_pos_iff_of_pos_left (by positivity)
  · have hs : ∀ᶠ t in 𝓝 s, (c i t).1 ∈ e'.source :=
      (continuous_fst.comp (hc.1 i).continuous).continuousAt.eventually_mem
        (e'.open_source.mem_nhds (by rw [Function.comp_apply, hi]; exact hx'))
    filter_upwards [h1, hs] with t h1 hs
    obtain ⟨r, -, hq⟩ := hval _ hs
    rw [hq]
    show r * (e (c i t).1 0 + e (c i t).1 1) = r * (e (c i t).1 0 - e (c i t).1 1)
    rw [h1, add_zero, sub_zero]
  · have hs : ∀ᶠ t in 𝓝 s', (c j t).1 ∈ e'.source :=
      (continuous_fst.comp (hc.1 j).continuous).continuousAt.eventually_mem
        (e'.open_source.mem_nhds (by rw [Function.comp_apply, hj]; exact hx'))
    filter_upwards [h2, hs] with t h2 hs
    obtain ⟨r, -, hq⟩ := hval _ hs
    rw [hq]
    show r * (e (c j t).1 0 + e (c j t).1 1) = -(r * (e (c j t).1 0 - e (c j t).1 1))
    rw [h2, zero_add, zero_sub, mul_neg, neg_neg]
  · rw [deriv_neg'', deriv_id'']
    norm_num

/-- The turn of the plane by a quarter preserves orientation. -/
theorem preserves_quarterRot : (Manifold.Orientation.euclidean 2).Preserves
    (Manifold.Orientation.euclidean 2) quarterRot := fun v => by
  have hd : HasFDerivAt quarterRot
      (quarterRot.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) v :=
    quarterRot.toContinuousLinearEquiv.hasFDerivAt
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, hd.fderiv, Module.Basis.det_apply,
    Matrix.det_fin_two]
  simp [Module.Basis.toMatrix_apply, quarterRot_apply]

/-- A plane curve through the origin which stays on the two axes and whose velocity there has a
nonzero `k`-th coordinate stays on the `k`-th axis near this point. -/
theorem eventually_eq_zero_of_axes {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {v : EuclideanSpace ℝ (Fin 2)}
    {s : ℝ} (hγ : HasDerivAt γ v s) (h0 : γ s = 0)
    (hax : ∀ᶠ t in 𝓝 s, γ t 0 = 0 ∨ γ t 1 = 0) :
    (v 0 ≠ 0 → ∀ᶠ t in 𝓝 s, γ t 1 = 0) ∧ (v 1 ≠ 0 → ∀ᶠ t in 𝓝 s, γ t 0 = 0) := by
  have hk : ∀ k, HasDerivAt (fun t => γ t k) (v k) s := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt s hγ
  have key : ∀ k l, (∀ᶠ t in 𝓝 s, γ t k = 0 ∨ γ t l = 0) → v k ≠ 0 → ∀ᶠ t in 𝓝 s, γ t l = 0 := by
    intro k l h hv
    have h1 := eventually_nhdsWithin_iff.1 ((hk k).eventually_ne hv (c := 0))
    filter_upwards [h, h1] with t h h1
    by_cases ht : t = s
    · rw [ht, h0]
      rfl
    · exact h.resolve_left (h1 ht)
  exact ⟨key 0 1 hax, key 1 0 (hax.mono fun _ => Or.symm)⟩

/-- **Axes at a crossing.**  Near a crossing of its diagram a system of curves with regular
projection runs along the axes of some oriented coordinates of the surface, the upper strand along
the first axis. -/
theorem exists_axes [T2Space F] (hc : IsCoreSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c)
    (hreg : IsRegularOver (thickenedOrientation o) Prod.fst c univ)
    (hD : IsShadowDiagram (thickenedOrientation o) Prod.fst c D) {i j : Fin n} {s s' : ℝ} {x : F}
    (hi : (c i s).1 = x) (hj : (c j s').1 = x) (hlt : (c j s').2 < (c i s).2) :
    ∃ e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)), SurfaceDiagram.IsSmoothChart (𝓡 2) e ∧
      x ∈ e.source ∧ e x = 0 ∧ o.PreservesAt (Manifold.Orientation.euclidean 2) e x ∧
      (∀ q ∈ e.source, (q ∈ D.carrier ↔ e q 0 = 0 ∨ e q 1 = 0)) ∧
      D.mark x = ((fun q => 0 < e q 0 * e q 1 : F → Prop) : Filter.Germ (𝓝 x) Prop) ∧
      (∀ᶠ t in 𝓝 s, e (c i t).1 1 = 0) ∧ ∀ᶠ t in 𝓝 s', e (c j t).1 0 = 0 := by
  have hne : ¬ (i = j ∧ ∃ k : ℤ, s' = s + k) := by
    rintro ⟨rfl, k, rfl⟩
    have hp : Function.Periodic (c i) 1 := hc.2.1 i
    have hk : c i (s + k) = c i s := by simpa using (hp.int_mul k) s
    exact hlt.ne (by rw [hk])
  have hfib := isFibred_fst (I := 𝓡∂ 2) (by simp) o
  have hcont : ∀ i, Continuous fun t => (c i t).1 := fun i => continuous_fst.comp
    (hc.1 i).continuous
  obtain ⟨m, hm, -⟩ := hreg.exists_mark (isSmoothlyFibred_of_isSectioned hfib isSectioned_fst) hc
    (y := x) ⟨i, j, s, s', hi, hj, hne⟩
  obtain ⟨e₀, he₀, hx₀, h0₀, hax₀, -⟩ := SurfaceDiagram.isCrossingAt_iff.1 hm
  rw [← hD.1] at hax₀
  -- oriented coordinates in which the curves are the two axes
  obtain ⟨e, he, hx, h0, ho, hax⟩ : ∃ e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)),
      SurfaceDiagram.IsSmoothChart (𝓡 2) e ∧ x ∈ e.source ∧ e x = 0 ∧
      o.PreservesAt (Manifold.Orientation.euclidean 2) e x ∧
      ∀ q ∈ e.source, (q ∈ D.carrier ↔ e q 0 = 0 ∨ e q 1 = 0) := by
    rcases preservesAt_or_reflect (o := o) he₀ hx₀ with ho | ho
    · exact ⟨e₀, he₀, hx₀, h0₀, ho, hax₀⟩
    · refine ⟨_, he₀.transLinear reflectAxis, hx₀, ?_, ho, fun q hq => ?_⟩
      · show reflectAxis (e₀ x) = 0
        rw [h0₀, map_zero]
      · rw [hax₀ q hq]
        exact or_congr_left neg_eq_zero.symm
  -- it is enough to have the upper curve on the first axis
  suffices H : ∃ e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)),
      SurfaceDiagram.IsSmoothChart (𝓡 2) e ∧ x ∈ e.source ∧ e x = 0 ∧
      o.PreservesAt (Manifold.Orientation.euclidean 2) e x ∧
      (∀ q ∈ e.source, (q ∈ D.carrier ↔ e q 0 = 0 ∨ e q 1 = 0)) ∧
      (∀ᶠ t in 𝓝 s, e (c i t).1 1 = 0) ∧ ∀ᶠ t in 𝓝 s', e (c j t).1 0 = 0 by
    obtain ⟨e, he, hx, h0, ho, hax, h1, h2⟩ := H
    exact ⟨e, he, hx, h0, ho, hax, mark_eq_of_axes hc hreg hD he hi hj hlt hx h0 ho h1 h2, h1, h2⟩
  obtain ⟨e', h, hx', hss, hval⟩ := exists_isFibreChart he hx h0 ho
    (ContinuousLinearEquiv.refl ℝ _) (zero_lt_one.trans_eq LinearMap.det_id.symm)
  have hval' : ∀ q ∈ e'.source, ∀ k, e' q k = 0 ↔ e q k = 0 := fun q hq k => by
    obtain ⟨r, hr, hq⟩ := hval q hq
    rw [hq]
    exact mul_eq_zero_iff_left hr.ne'
  have hsrc : ∀ {i s}, (c i s).1 = x → ∀ᶠ t in 𝓝 s, (c i t).1 ∈ e'.source := fun {i s} hi =>
    (hcont i).continuousAt.eventually_mem (e'.open_source.mem_nhds (hi.symm ▸ hx'))
  have hcurve : ∀ {i s}, (c i s).1 = x →
      HasDerivAt (fun t => e' (c i t).1) (deriv (fun t => e' (c i t).1) s) s ∧
      e' (c i s).1 = 0 ∧ ∀ᶠ t in 𝓝 s, e' (c i t).1 0 = 0 ∨ e' (c i t).1 1 = 0 := fun {i s} hi => by
    refine ⟨((h.contDiffAt_comp (hc.1 i) (hc.2.2.2.2 i s)
      (hi.symm ▸ hx')).differentiableAt (by simp)).hasDerivAt, ?_, ?_⟩
    · ext k
      rw [hi]
      exact (hval' x hx' k).2 (by rw [h0]; rfl)
    · filter_upwards [hsrc hi] with t ht
      rw [hval' _ ht, hval' _ ht, ← hax _ (hss ht), hD.1]
      exact ⟨i, t, rfl⟩
  have hli := hreg.2.1 e' _ h i j s s' (mem_univ _) (hi.symm ▸ hx') (hi.trans hj.symm) hne
  obtain ⟨hdi, hzi, hai⟩ := hcurve hi
  obtain ⟨hdj, hzj, haj⟩ := hcurve hj
  have hei := eventually_eq_zero_of_axes hdi hzi hai
  have hej := eventually_eq_zero_of_axes hdj hzj haj
  set v := deriv (fun t => e' (c i t).1) s
  set w := deriv (fun t => e' (c j t).1) s'
  have hdet : v 0 * w 1 - v 1 * w 0 ≠ 0 := Diagram.planeDet_ne_zero_of_linearIndependent hli
  have hback : ∀ {i s k}, (c i s).1 = x → (∀ᶠ t in 𝓝 s, e' (c i t).1 k = 0) →
      ∀ᶠ t in 𝓝 s, e (c i t).1 k = 0 := fun hi h => by
    filter_upwards [h, hsrc hi] with t h ht using (hval' _ ht _).1 h
  have hzero : ∀ {i s k}, HasDerivAt (fun t => e' (c i t).1) (deriv (fun t => e' (c i t).1) s) s →
      (∀ᶠ t in 𝓝 s, e' (c i t).1 k = 0) → deriv (fun t => e' (c i t).1) s k = 0 :=
        fun {i s k} h h' =>
    ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt s h).unique
      ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq h')
  by_cases hv : v 0 = 0
  · -- the upper curve runs along the second axis: turn the coordinates by a quarter
    have hv1 : v 1 ≠ 0 := fun h => hdet (by rw [hv, h]; ring)
    have hw0 : w 0 ≠ 0 := fun h => hdet (by rw [hv, h]; ring)
    refine ⟨_, he.transLinear quarterRot.toContinuousLinearEquiv, hx, ?_, ?_,
      fun q hq => ?_, ?_, ?_⟩
    · show quarterRot (e x) = 0
      rw [h0, map_zero]
    · exact Manifold.Orientation.PreservesAt.comp (g := quarterRot) (preserves_quarterRot (e x)) ho
        (quarterRot.contDiff.contMDiff.mdifferentiable one_ne_zero _)
        ((he.isLocalDiffeomorphAt hx).contMDiffAt.mdifferentiableAt (by simp))
    · rw [hax q hq, or_comm]
      exact or_congr_right neg_eq_zero.symm
    · filter_upwards [hback hi (hei.2 hv1)] with t ht
      show -(e (c i t).1 0) = 0
      rw [ht, neg_zero]
    · exact hback hj (hej.1 hw0)
  · have hv1 : v 1 = 0 := hzero hdi (hei.1 hv)
    have hw1 : w 1 ≠ 0 := fun h => hdet (by rw [hv1, h]; ring)
    exact ⟨e, he, hx, h0, ho, hax, hback hi (hei.1 hv), hback hj (hej.2 hw1)⟩

end MixedLemmas.Skein
