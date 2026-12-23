/-
The trajectories of monopole Floer theory with a single reducible zero lie in the boundary.
-/
import Canon.Lemmas.MonopoleFloer.Tower.Classes
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.FunctionalLimit

/-!
# Trajectories without energy

If all zeros of the gradient are flat connections without spinor, the functional has one value on
them: the segment between two flat connections consists of zeros.  So the pairs below a trajectory
do not move: the trajectory lies in the boundary of the blow-up, over one flat connection.

## Main results

* `MonopoleFloer.HasOneZero.exists_form_eq`: the trajectories lie in the boundary.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot
open SeibergWitten (contMDiff_direction direction im_quadratic_eq_cliffordCLM quadratic)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ}
  (h : HasOneZero he u q a)

include h

variable [ConnectedSpace Y]

/-- **The trajectories lie in the boundary** of the blow-up, over one flat connection. -/
theorem HasOneZero.exists_form_eq {A B : CriticalClass he u q} {γ : ℝ → BlownUp Y}
    (hγ : IsTrajectory he u q A B γ) :
    ∃ b, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b ∧ starCurvature he u b = 0 ∧
      ∀ t, (γ t).form = b ∧ (γ t).radius = 0 := by
  borelize Y
  let D : SliceDatum :=
    ⟨Y, e, he, u, h.contMDiff_field, h.field_ne_zero, q, h.isTame, univ, fun _ _ _ _ => trivial⟩
  have hg : IsSmoothMap (gradient he u q) := isSmoothMap_gradient
    (contMDiff_direction he u h.contMDiff_field h.field_ne_zero) h.isTame.smooth
  -- a zero of the gradient is a flat connection without spinor
  have hzero {x : Field Y} (hx : IsSmoothField x) (h0 : gradient he u q x = 0) :
      x = (x.1, 0) ∧ starCurvature he u x.1 = 0 := by
    have h1 : x = (x.1, 0) := Prod.ext rfl (h.spinor_eq_zero x hx h0)
    rw [h1, h.gradient_reducible hx.1] at h0
    exact ⟨h1, congrArg Prod.fst h0⟩
  -- the functional has one value on the zeros
  have hvalue {x y : Field Y} (hx : IsSmoothField x) (hy : IsSmoothField y)
      (hx0 : gradient he u q x = 0) (hy0 : gradient he u q y = 0) :
      D.functional x = D.functional y := by
    obtain ⟨h1, h2⟩ := hzero hx hx0
    obtain ⟨h3, h4⟩ := hzero hy hy0
    have hyx : IsSmoothField (y - x) := ⟨hy.1.sub hx.1, hy.2.sub hx.2⟩
    have h5 (s : ℝ) : HasDerivAt (fun s : ℝ => D.functional (x + s • (y - x))) 0 s := by
      refine (D.isGradientOf_functional.hasDerivAt_line hx hyx s).congr_deriv ?_
      have h6 : x + s • (y - x) = ((x + s • (y - x)).1, 0) := by
        rw [h1, h3]
        simp
      have h7 : starCurvature he u (x + s • (y - x)).1 = 0 := funext fun p => funext fun k => by
        refine (starCurvature_add_smul hx.1 hyx.1 s p k).trans ?_
        have h8 := frameCurl_sub (he := he) (u := u) hy.1 hx.1 p k
        rw [h2, h4, sub_self] at h8
        rw [h2]
        exact (congrArg (0 + s * ·) h8).trans (by simp)
      have h8 : gradient he u q (x + s • (y - x)) = 0 := by
        rw [h6, h.gradient_reducible (isSmoothField_add_smul hx hyx s).1, h7]
        rfl
      exact (congrArg (fieldInner e · (y - x)) h8).trans (by simp [fieldInner])
    have h6 := is_const_of_deriv_eq_zero (fun s => (h5 s).differentiableAt) (fun s => (h5 s).deriv)
    simpa using h6 0 1
  obtain ⟨c, ⟨hc, -⟩, h1⟩ := hγ.2.2.2.1
  obtain ⟨c', ⟨hc', -⟩, h2⟩ := hγ.2.2.2.2
  have hcrit {c : BlownUp Y} (hc : IsCriticalPoint he u q c) : gradient he u q c.blowDown = 0 := by
    rw [← pushTangent_blownGradient_of_isTame h.contMDiff_field h.field_ne_zero h.isTame hc.1.1,
      hc.2]
    simp [pushTangent]
  have hsmooth {c : BlownUp Y} (hc : IsConfiguration e c) : IsSmoothField c.blowDown :=
    ⟨hc.1.1, (c.radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.1.2⟩
  -- so it is constant on the pairs below the trajectory
  have hz := isFlowLine_blowDown h.contMDiff_field h.field_ne_zero h.isTame hγ hc.1 hc'.1 h1 h2
  set z : ℝ → Field Y := fun t => (γ t).blowDown
  have hs := isSmoothField_slice hz.smooth
  have hlim {l : Filter ℝ} {x : Field Y} (hx : IsSmoothField x) (h : TendsToField e l z x) :
      Tendsto (fun t => D.functional (z t)) l (𝓝 (D.functional x)) :=
    D.tendsto_functional hs hx ((tendsToField_iff he hs hx).1 h)
  have hanti : Antitone fun t => D.functional (z t) := fun s t hst =>
    SliceDatum.functional_le_of_isFlowOn (D := D) hst ⟨hz.smooth, fun s _ => hz.flow s⟩
  have hL (t : ℝ) : D.functional (z t) = D.functional c.blowDown := by
    refine (hanti.ge_of_tendsto (hlim (hsmooth hc.1) hz.tendsto_atBot) t).antisymm ?_
    rw [hvalue (hsmooth hc.1) (hsmooth hc'.1) (hcrit hc) (hcrit hc')]
    exact hanti.le_of_tendsto (hlim (hsmooth hc'.1) hz.tendsto_atTop) t
  -- and the pairs are zeros
  have hz0 (t : ℝ) : gradient he u q (z t) = 0 := by
    have h3 : HasDerivAt (fun t => D.functional (z t))
        (fieldInner e (gradient he u q (z t)) (-gradient he u q (z t))) t :=
      hz.flow t ▸ D.isGradientOf_functional.hasDerivAt_comp he hg hz.smooth t
    rw [funext hL] at h3
    refine eq_zero_of_fieldInner_self he (isSmoothField_apply hg (hs t)) (neg_eq_zero.1 ?_)
    rw [← h3.unique (hasDerivAt_const t _), fieldInner, fieldInner, ← integral_neg]
    simp [add_comm]
  refine ⟨(γ 0).form, (hγ.2.1 0).1.1, (hzero (hs 0) (hz0 0)).2, fun t => ⟨funext fun y => ?_, ?_⟩⟩
  · have h3 (s : ℝ) : HasDerivAt (fun s => (z s).1 y) 0 s := by
      have h4 := ((contDiff_of_isSmoothFamily hz.smooth y).1.differentiable (by simp) s).hasDerivAt
      have h5 := congrFun (congrArg Prod.fst (hz.flow s)) y
      rw [timeDeriv_one, hz0, neg_zero] at h5
      exact h4.congr_deriv h5
    exact is_const_of_deriv_eq_zero (fun s => (h3 s).differentiableAt) (fun s => (h3 s).deriv) t 0
  · exact (smul_eq_zero.1 (congrArg Prod.snd (hzero (hs t) (hz0 t)).1)).resolve_right
      (FurtherProofs.MonopoleKnot.spinor_ne_zero (hγ.2.1 t))

end MonopoleFloer
