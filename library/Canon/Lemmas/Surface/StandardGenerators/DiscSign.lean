/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.BoundaryLevelSet
import Canon.Lemmas.Manifold.Orientation.Sign
import Canon.Lemmas.Manifold.Orientation.SurfaceInjection
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.Manifold.PlanarChart
import Canon.Lemmas.MarkedSurface.Parallel.AxisSide
import Canon.Lemmas.Topology.PlanarChartSign
import Canon.Surface.StandardGenerators
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# A disc in an oriented surface sees its boundary arcs with one sign

Let a closed disc be embedded in an oriented surface with boundary so that short arcs of its
unit circle run along the boundary of the surface.  The local sign of the embedding against the
orientation is constant inside the disc.  It decides whether an arc, run counterclockwise, runs
along a positively parametrised boundary circle forwards or backwards, so all the arcs do the
same.

## Main statements

* `Surface.isInteriorPoint_of_injOn_disc`: the open disc lands in the interior.
* `Surface.mul_pos_of_disc_boundaryArcs`: any two boundary arcs have the same direction.
-/

open Set Function Metric Topology Filter Module
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace Surface

open Manifold (planarChart planeToComplex)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- An injective continuous map of the closed disc sends the open disc to interior points of the
surface: invariance of domain. -/
theorem isInteriorPoint_of_injOn_disc {j : ℂ → S} (hc : ContinuousOn j (closedBall 0 1))
    (hi : InjOn j (closedBall 0 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (𝓡∂ 2).IsInteriorPoint (j z) := by
  set e := extChartAt (𝓡∂ 2) (j z)
  set V := ball (0 : ℂ) 1 ∩ j ⁻¹' e.source
  have hV : IsOpen V := (hc.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball
    (isOpen_extChartAt_source (j z))
  set G : ℂ → ℂ := fun w => planeToComplex (e (j w))
  have hG : ContinuousOn G V := planeToComplex.continuous.comp_continuousOn
    ((continuousOn_extChartAt (j z)).comp
      (hc.mono (inter_subset_left.trans ball_subset_closedBall)) fun w hw => hw.2)
  have hGi : InjOn G V := fun a ha b hb h =>
    hi (ball_subset_closedBall ha.1) (ball_subset_closedBall hb.1)
      (e.injOn ha.2 hb.2 (planeToComplex.injective h))
  have hopen : IsOpen (planeToComplex ⁻¹' (G '' V)) :=
    (Complex.isOpen_image_of_continuousOn_of_injOn hV hG hGi).preimage planeToComplex.continuous
  have hmem : e (j z) ∈ planeToComplex ⁻¹' (G '' V) :=
    ⟨z, ⟨hz, mem_extChartAt_source _⟩, rfl⟩
  have hsub : planeToComplex ⁻¹' (G '' V) ⊆ range (𝓡∂ 2) := by
    rintro v ⟨w, hw, hwv⟩
    rw [← planeToComplex.injective hwv]
    exact extChartAt_target_subset_range (j z) (e.map_source hw.2)
  exact interior_maximal hsub hopen hmem

variable [IsManifold (𝓡∂ 2) ∞ S]

/-- The sign of a map of the plane into an oriented surface against the orientation: read in the
planar chart at a nearby point with the coherence of the orientation, it is the same. -/
theorem localSign_planarChart_mul_sign {j : ℂ → S} {U : Set ℂ} (hU : IsOpen U)
    (hc : ContinuousOn j U) (hi : InjOn j U) (o : Manifold.Orientation (𝓡∂ 2) S)
    (ν : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) {y₀ : S} {z : ℂ} (hz : z ∈ U)
    (hint : (𝓡∂ 2).IsInteriorPoint (j z))
    (hy₀ : j z ∈ (chartAt (EuclideanHalfSpace 2) y₀).source)
    (hcoh : 0 < o.sign ν (j z) * o.sign ν y₀ *
      (tangentCoordChange (𝓡∂ 2) (j z) y₀ (j z)).det) :
    Complex.localSign (planarChart (𝓡∂ 2) (j z) ∘ j) z * o.sign ν (j z) =
      Complex.localSign (planarChart (𝓡∂ 2) y₀ ∘ j) z * o.sign ν y₀ := by
  set P := planarChart (𝓡∂ 2) (j z)
  set Q := planarChart (𝓡∂ 2) y₀
  have hP : j z ∈ P.source := Manifold.mem_planarChart_source.2 ⟨mem_chart_source _ _, hint⟩
  have hQ : j z ∈ Q.source := Manifold.mem_planarChart_source.2 ⟨hy₀, hint⟩
  set W := U ∩ j ⁻¹' (P.source ∩ Q.source)
  have hW : IsOpen W := hc.isOpen_inter_preimage hU (P.open_source.inter Q.open_source)
  have hPc : ContinuousOn (P ∘ j) W :=
    P.continuousOn.comp (hc.mono inter_subset_left) fun w hw => hw.2.1
  have hPi : InjOn (P ∘ j) W := fun a ha b hb h => hi ha.1 hb.1 (P.injOn ha.2.1 hb.2.1 h)
  have hev : (Q ∘ j) =ᶠ[𝓝 z] (Q ∘ P.symm) ∘ (P ∘ j) := by
    filter_upwards [hW.mem_nhds ⟨hz, hP, hQ⟩] with w hw
    show Q (j w) = Q (P.symm (P (j w)))
    rw [P.left_inv hw.2.1]
  have hmem : (P ∘ j) z ∈ (P.symm.trans Q).source :=
    ⟨P.map_source hP, by show P.symm (P (j z)) ∈ Q.source; rwa [P.left_inv hP]⟩
  have hcomp : Complex.localSign (Q ∘ j) z =
      Complex.localSign (Q ∘ P.symm) (P (j z)) * Complex.localSign (P ∘ j) z := by
    rw [Complex.localSign_congr hev]
    exact Complex.localSign_comp hW hPc hPi (P.symm.trans Q).open_source
      (P.symm.trans Q).continuousOn (P.symm.trans Q).injOn ⟨hz, hP, hQ⟩ hmem
  have hdet := Manifold.localSign_planarChart_mul_det_pos hP hQ
  have hL := Manifold.mul_pos_of_mul_pos_of_mul_pos hdet
    (show 0 < (tangentCoordChange (𝓡∂ 2) (j z) y₀ (j z)).det *
      (o.sign ν (j z) * o.sign ν y₀) by rw [mul_comm]; exact hcoh)
  have hs : ∀ y : S, o.sign ν y = 1 ∨ o.sign ν y = -1 := fun y => by
    unfold Manifold.Orientation.sign; split_ifs <;> simp
  change Complex.localSign (P ∘ j) z * o.sign ν (j z) = Complex.localSign (Q ∘ j) z * o.sign ν y₀
  rw [hcomp]
  rcases hs (j z) with h1 | h1 <;> rcases hs y₀ with h2 | h2 <;>
    rcases Complex.localSign_eq_one_or (Q ∘ P.symm) (P (j z)) with h3 | h3 <;>
    rw [h1, h2, h3] at hL <;> rw [h1, h2, h3] <;> linarith

/-- The sign of an embedded disc against the orientation is the same at all its inner points. -/
theorem localSign_planarChart_mul_sign_eq {j : ℂ → S} (hc : ContinuousOn j (closedBall 0 1))
    (hi : InjOn j (closedBall 0 1)) (o : Manifold.Orientation (𝓡∂ 2) S)
    (ν : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) :
    Complex.localSign (planarChart (𝓡∂ 2) (j z) ∘ j) z * o.sign ν (j z) =
      Complex.localSign (planarChart (𝓡∂ 2) (j w) ∘ j) w * o.sign ν (j w) := by
  set σ : ℂ → ℝ := fun v =>
    Complex.localSign (planarChart (𝓡∂ 2) (j v) ∘ j) v * o.sign ν (j v)
  have hcb : ContinuousOn j (ball (0 : ℂ) 1) := hc.mono ball_subset_closedBall
  have hib : InjOn j (ball (0 : ℂ) 1) := hi.mono ball_subset_closedBall
  have hloc : ∀ v ∈ ball (0 : ℂ) 1, ∀ᶠ u in 𝓝 v, σ u = σ v := by
    intro v hv
    set Q := planarChart (𝓡∂ 2) (j v)
    have hQ : j v ∈ Q.source := Manifold.mem_planarChart_source.2
      ⟨mem_chart_source _ _, isInteriorPoint_of_injOn_disc hc hi hv⟩
    set W := ball (0 : ℂ) 1 ∩ j ⁻¹' Q.source
    have hW : IsOpen W := hcb.isOpen_inter_preimage isOpen_ball Q.open_source
    have hev := Complex.eventually_localSign_eq hW
      (g := Q ∘ j) (Q.continuousOn.comp (hcb.mono inter_subset_left) fun u hu => hu.2)
      (fun a ha b hb h => hib ha.1 hb.1 (Q.injOn ha.2 hb.2 h)) (x := v) ⟨hv, hQ⟩
    filter_upwards [hW.mem_nhds ⟨hv, hQ⟩, hev,
      (hcb.continuousAt (isOpen_ball.mem_nhds hv)).eventually
        (o.eventually_sign_mul_det_pos ν (j v))] with u hu huv hcoh
    show Complex.localSign (planarChart (𝓡∂ 2) (j u) ∘ j) u * o.sign ν (j u) = _
    rw [localSign_planarChart_mul_sign isOpen_ball hcb hib o ν hu.1
      (isInteriorPoint_of_injOn_disc hc hi hu.1) (Manifold.mem_planarChart_source.1 hu.2).1 hcoh,
      huv]
  refine (convex_ball (0 : ℂ) 1).isPreconnected.induction₂ (fun a b => σ a = σ b)
    (fun a ha => ?_) (fun a b c _ _ _ h1 h2 => h1.trans h2) (fun a b _ _ h => h.symm) hz hw
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hloc a ha)] with b hb
  exact hb.symm

/-- At a boundary point of an oriented surface, the velocity of a positive boundary circle has
second coordinate of the sign opposite to that of the orientation in the chart at the point. -/
theorem exists_hasDerivAt_positiveBoundaryCircle {o : Manifold.Orientation (𝓡∂ 2) S} {γ : ℝ → S}
    (hγ : IsPositiveBoundaryCircle o γ) :
    ∃ v : EuclideanSpace ℝ (Fin 2),
      HasDerivAt (fun t => extChartAt (𝓡∂ 2) (γ 0) (γ t)) v 0 ∧
      0 < -v 1 * o.sign (((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation) (γ 0) := by
  obtain ⟨hs, -, -, h0, hrange, hframe⟩ := hγ
  set y₀ := γ 0
  set v : EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ) (𝓡∂ 2) γ 0 (1 : ℝ)
  have hd : HasDerivAt (fun t => extChartAt (𝓡∂ 2) y₀ (γ t)) v 0 := by
    have h1 := (hs.contMDiffAt.mdifferentiableAt (x := (0 : ℝ)) (by simp)).hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, comp_id, id_eq, modelWithCornersSelf_coe, range_id] at h1
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ) (𝓡∂ 2) γ 0
    have h2 : HasFDerivAt (fun t => extChartAt (𝓡∂ 2) y₀ (γ t)) L 0 :=
      hasFDerivWithinAt_univ.1 h1
    exact h2.hasDerivAt
  have hb : ∀ t, (𝓡∂ 2).IsBoundaryPoint (γ t) := fun t => by
    have h1 : γ t ∈ connectedComponentIn ((𝓡∂ 2).boundary S) y₀ := hrange ▸ mem_range_self t
    exact connectedComponentIn_subset ((𝓡∂ 2).boundary S) y₀ h1
  have hv0 : v 0 = 0 := by
    have h1 : HasDerivAt (fun t => (extChartAt (𝓡∂ 2) y₀ (γ t)) 0) (v 0) 0 :=
      (EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)).hasFDerivAt.comp_hasDerivAt 0 hd
    have h2 : (fun t => (extChartAt (𝓡∂ 2) y₀ (γ t)) 0) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      filter_upwards [hs.continuous.continuousAt.preimage_mem_nhds
        ((chartAt (EuclideanHalfSpace 2) y₀).open_source.mem_nhds (mem_chart_source _ y₀))]
        with t ht
      exact (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero ht).1 (hb t)
    exact h1.unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq h2)
  refine ⟨v, hd, ?_⟩
  obtain ⟨e, he0, he1, heo⟩ := hframe 0
  set hn : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  set b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex (finCongr hn.symm) with hb'
  let e' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)) := e
  have hneg : (e' ⟨0, by simp⟩) 0 < 0 :=
    ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 he0).2
  have he1' : e' ⟨1, by simp⟩ = v := he1
  have hdet : b.det e' = (e' ⟨0, by simp⟩) 0 * v 1 := by
    rw [hb', Basis.det_reindex, Basis.det_apply, Matrix.det_fin_two]
    have hi0 : finCongr hn.symm (0 : Fin 2) = ⟨0, by simp⟩ := rfl
    have hi1 : finCongr hn.symm (1 : Fin 2) = ⟨1, by simp⟩ := rfl
    simp only [Basis.toMatrix_apply, comp_apply, hi0, hi1, he1',
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, hv0]
    ring
  have hne : b.det e' ≠ 0 := (Basis.isUnit_det b e').ne_zero
  by_cases hτ : @Eq (_root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) (o.toFun y₀) b.orientation
  · rw [Manifold.Orientation.sign_of_eq hτ, mul_one]
    have h1 : 0 < b.det e' :=
      (Basis.orientation_eq_iff_det_pos b e').1 (hτ.symm.trans heo.symm)
    rw [hdet] at h1
    nlinarith
  · rw [Manifold.Orientation.sign_of_ne hτ]
    have h1 : b.det e' < 0 := lt_of_le_of_ne (not_lt.1 fun h =>
      hτ (heo.symm.trans ((Basis.orientation_eq_iff_det_pos b e').2 h).symm)) hne
    rw [hdet] at h1
    nlinarith

/-- The conjugation followed by the negation has local sign `-1`. -/
theorem localSign_neg_conj (z : ℂ) : Complex.localSign (fun w => -conj w) z = -1 := by
  refine Complex.localSign_eq_neg_one_of_hasFDerivAt
    (L := -(Complex.conjCLE : ℂ →L[ℝ] ℂ)) (Complex.conjCLE.hasFDerivAt.neg) ?_
  rw [Complex.det_continuousLinearMap]
  simp

/-- Multiplication by `i` has local sign `1`. -/
theorem localSign_I_mul' (z : ℂ) : Complex.localSign (fun w => Complex.I * w) z = 1 := by
  refine Complex.localSign_eq_one_of_hasFDerivAt
    (L := Complex.I • ContinuousLinearMap.id ℝ ℂ) ((hasFDerivAt_id z).const_mul Complex.I)
    (Eventually.of_forall fun w => (continuous_const.mul continuous_id).continuousAt) ?_
  rw [Complex.det_continuousLinearMap]
  simp

/-- The map `w ↦ exp (i (θ + w))` has local sign `1`. -/
theorem localSign_exp_add_mul_I (θ : ℝ) (z : ℂ) :
    Complex.localSign (fun w => Complex.exp ((θ + w) * Complex.I)) z = 1 := by
  set c := Complex.exp ((θ + z) * Complex.I) * Complex.I with hc
  have h : HasDerivAt (fun w => Complex.exp ((θ + w) * Complex.I)) c z := by
    have h1 : HasDerivAt (fun w : ℂ => ((θ : ℂ) + w) * Complex.I) Complex.I z := by
      simpa using ((hasDerivAt_id z).const_add (θ : ℂ)).mul_const Complex.I
    exact h1.cexp
  refine Complex.localSign_eq_one_of_hasFDerivAt
    (h.hasFDerivAt.restrictScalars ℝ)
    (Eventually.of_forall fun w => (by fun_prop : Continuous fun w : ℂ =>
      Complex.exp ((θ + w) * Complex.I)).continuousAt) ?_
  rw [Complex.det_continuousLinearMap]
  have h0 : c ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero
  have h2 : 0 < Complex.normSq c := Complex.normSq_pos.2 h0
  rw [Complex.normSq_apply] at h2
  simpa [mul_comm] using h2

/-- **The boundary arcs of an embedded disc have one direction.**  Let `j` embed the closed disc
in an oriented surface and run, near the angle `θ`, along the positive boundary circle `γ` with
speed `a`.  Then `a` has the sign of the disc against the orientation. -/
theorem localSign_mul_pos_of_disc_boundaryArc {j : ℂ → S}
    (hc : ContinuousOn j (closedBall 0 1)) (hi : InjOn j (closedBall 0 1))
    {o : Manifold.Orientation (𝓡∂ 2) S} {γ : ℝ → S} (hγ : IsPositiveBoundaryCircle o γ)
    {θ a r : ℝ} (ha : a ≠ 0) (hr : 0 < r)
    (harc : ∀ t : ℝ, |t| < r → j (Circle.exp (θ + t)) = γ (a * t)) :
    0 < Complex.localSign (planarChart (𝓡∂ 2) (j 0) ∘ j) 0 *
      o.sign (((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation) (j 0) * a := by
  obtain ⟨v, hv, hv1⟩ := exists_hasDerivAt_positiveBoundaryCircle hγ
  obtain ⟨-, -, -, -, hrange, -⟩ := hγ
  set ν := ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation
  set y₀ := γ 0
  set e := extChartAt (𝓡∂ 2) y₀ with he
  set Q := planarChart (𝓡∂ 2) y₀
  set u : ℂ → ℂ := fun w => Complex.exp ((θ + w) * Complex.I) with hu
  have huc : Continuous u := by fun_prop
  have hun : ∀ w, ‖u w‖ = Real.exp (-w.im) := fun w => by
    simp [hu, Complex.norm_exp]
  have hut : ∀ t : ℝ, u t = Circle.exp (θ + t) := fun t => by
    simp [hu, Circle.coe_exp, add_mul, Complex.exp_add]
  have hmaps : MapsTo u {w | 0 ≤ w.im} (closedBall 0 1) := fun w hw => by
    rw [mem_closedBall_zero_iff, hun]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 hw)
  have hball : ∀ w : ℂ, 0 < w.im → u w ∈ ball (0 : ℂ) 1 := fun w hw => by
    rw [mem_ball_zero_iff, hun]
    exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 hw)
  have hju0 : j (u 0) = y₀ := by
    have := harc 0 (by simpa using hr)
    simpa [hu, Circle.coe_exp, y₀] using this
  -- a small half disc
  obtain ⟨r₁, hr₁, hr₁r, hr₁1, hnear⟩ : ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ r ∧ r₁ ≤ 1 ∧
      ∀ w ∈ ball (0 : ℂ) r₁, 0 ≤ w.im → j (u w) ∈ (chartAt (EuclideanHalfSpace 2) y₀).source ∧
        0 < o.sign ν (j (u w)) * o.sign ν y₀ *
          (tangentCoordChange (𝓡∂ 2) (j (u w)) y₀ (j (u w))).det := by
    have hN : (chartAt (EuclideanHalfSpace 2) y₀).source ∩
        {y | 0 < o.sign ν y * o.sign ν y₀ * (tangentCoordChange (𝓡∂ 2) y y₀ y).det} ∈ 𝓝 y₀ :=
      inter_mem ((chartAt (EuclideanHalfSpace 2) y₀).open_source.mem_nhds (mem_chart_source _ _))
        (o.eventually_sign_mul_det_pos ν y₀)
    have hcw : ContinuousWithinAt (j ∘ u) {w | 0 ≤ w.im} 0 :=
      (hc.comp huc.continuousOn hmaps) 0 (by simp)
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (hcw.preimage_mem_nhdsWithin
      (by rw [comp_apply, hju0]; exact hN))
    exact ⟨min ε (min r 1), lt_min hε (lt_min hr one_pos),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
      fun w hw hwi => hsub ⟨ball_subset_ball (min_le_left _ _) hw, hwi⟩⟩
  have hui : InjOn u (ball (0 : ℂ) r₁) := fun w hw w' hw' h => by
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    have hre := congrArg Complex.im hk
    simp at hre
    have h1 := (Complex.abs_re_le_norm w).trans_lt (mem_ball_zero_iff.1 hw)
    have h2 := (Complex.abs_re_le_norm w').trans_lt (mem_ball_zero_iff.1 hw')
    rw [abs_lt] at h1 h2
    have hk0 : k = 0 := by
      by_contra hk0
      have h3 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have h4 : |(k : ℝ)| * (2 * Real.pi) = |w.re - w'.re| := by
        rw [show w.re - w'.re = (k : ℝ) * (2 * Real.pi) by linarith, abs_mul,
          abs_of_pos Real.two_pi_pos]
      have h5 : |w.re - w'.re| < 2 := abs_lt.2 ⟨by linarith, by linarith⟩
      nlinarith [Real.pi_gt_three]
    subst hk0
    refine add_left_cancel (mul_right_cancel₀ Complex.I_ne_zero (hk.trans ?_))
    simp
  -- the half disc read in the chart
  set h : ℂ → ℂ := fun w => Complex.I * planeToComplex (e (j (u w))) with hh
  set Vp := ball (0 : ℂ) r₁ ∩ {w | 0 ≤ w.im} with hVp
  have hsrc : ∀ w ∈ Vp, j (u w) ∈ e.source := fun w hw => by
    rw [he, extChartAt_source]
    exact (hnear w hw.1 hw.2).1
  have hhc : ContinuousOn h Vp := continuousOn_const.mul
    (planeToComplex.continuous.comp_continuousOn ((continuousOn_extChartAt y₀).comp
      ((hc.comp huc.continuousOn hmaps).mono inter_subset_right) hsrc))
  have hhi : InjOn h Vp := fun w hw w' hw' heq =>
    hui hw.1 hw'.1 (hi (hmaps hw.2) (hmaps hw'.2) (e.injOn (hsrc w hw) (hsrc w' hw')
      (planeToComplex.injective (mul_left_cancel₀ Complex.I_ne_zero heq))))
  have hplane : ∀ x : EuclideanSpace ℝ (Fin 2),
      (planeToComplex x).re = x 0 ∧ (planeToComplex x).im = x 1 := fun x => by
    simp [Manifold.planeToComplex]
  have hhre : ∀ w, (h w).re = -(e (j (u w))) 1 := fun w => by simp [hh, (hplane _).2]
  have hhim : ∀ w, (h w).im = (e (j (u w))) 0 := fun w => by simp [hh, (hplane _).1]
  have hint : ∀ w : ℂ, 0 < w.im → (𝓡∂ 2).IsInteriorPoint (j (u w)) := fun w hw =>
    isInteriorPoint_of_injOn_disc hc hi (hball w hw)
  have hreal : ∀ t : ℝ, |t| < r₁ → j (u t) = γ (a * t) := fun t ht => by
    rw [hut]
    exact harc t (ht.trans_le hr₁r)
  have hbdry : ∀ w ∈ Vp, (𝓡∂ 2).IsBoundaryPoint (j (u w)) ↔ w.im = 0 := fun w hw => by
    refine ⟨fun hb => ?_, fun h0 => ?_⟩
    · refine le_antisymm (not_lt.1 fun hpos => ?_) hw.2
      exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint w hpos) hb
    · rw [show w = ((w.re : ℝ) : ℂ) from Complex.ext rfl (by simp [h0]), hreal _
        ((Complex.abs_re_le_norm w).trans_lt (mem_ball_zero_iff.1 hw.1))]
      have h1 : γ (a * w.re) ∈ connectedComponentIn ((𝓡∂ 2).boundary S) y₀ :=
        hrange ▸ mem_range_self (a * w.re)
      exact connectedComponentIn_subset ((𝓡∂ 2).boundary S) y₀ h1
  have hnn : ∀ w ∈ Vp, 0 ≤ (h w).im := fun w hw => by
    rw [hhim]
    have hm : e (j (u w)) ∈ range (𝓡∂ 2) :=
      extChartAt_target_subset_range y₀ (e.map_source (hsrc w hw))
    rwa [range_modelWithCornersEuclideanHalfSpace] at hm
  have hzero : ∀ w ∈ Vp, (h w).im = 0 ↔ w.im = 0 := fun w hw => by
    rw [hhim, ← hbdry w hw]
    exact (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero
      (hnear w hw.1 hw.2).1).symm
  -- its double
  set g : ℂ → ℂ := fun w => if 0 ≤ w.im then h w else conj (h (conj w)) with hg
  have hflip : ∀ w ∈ ball (0 : ℂ) r₁, w.im ≤ 0 → conj w ∈ Vp := fun w hw hwi =>
    ⟨by rw [mem_ball_zero_iff, RCLike.norm_conj]; exact mem_ball_zero_iff.1 hw,
      by show (0 : ℝ) ≤ (conj w).im; rw [Complex.conj_im]; linarith⟩
  have hgc : ContinuousOn g (ball 0 r₁) := by
    refine ContinuousOn.if (fun w hw => ?_) ?_ ?_
    · have h0 : w.im = 0 :=
        (frontier_le_subset_eq continuous_const Complex.continuous_im hw.2).symm
      rw [Complex.conj_eq_iff_im.2 h0, Complex.conj_eq_iff_im.2
        ((hzero w ⟨hw.1, h0.ge⟩).2 h0)]
    · rw [(isClosed_le continuous_const Complex.continuous_im).closure_eq]
      exact hhc
    · refine Complex.continuous_conj.comp_continuousOn
        (hhc.comp Complex.continuous_conj.continuousOn fun w hw => hflip w hw.1 ?_)
      exact (closure_minimal (fun x (hx : x ∈ {x : ℂ | ¬ (0 : ℝ) ≤ x.im}) =>
        (not_le.1 hx).le : {x : ℂ | ¬ (0 : ℝ) ≤ x.im} ⊆ {x : ℂ | x.im ≤ 0})
        (isClosed_le Complex.continuous_im continuous_const)) hw.2
  have hlow : ∀ w ∈ ball (0 : ℂ) r₁, w.im < 0 → (g w).im < 0 := fun w hw hwi => by
    have hp := hflip w hw hwi.le
    rw [show g w = conj (h (conj w)) from if_neg (not_le.2 hwi), Complex.conj_im, neg_lt_zero]
    refine lt_of_le_of_ne (hnn _ hp) fun h0 => ?_
    have := (hzero _ hp).1 h0.symm
    rw [Complex.conj_im] at this
    linarith
  have hgup : ∀ w : ℂ, 0 ≤ w.im → g w = h w := fun w hw => if_pos hw
  have hgi : InjOn g (ball 0 r₁) := fun w hw w' hw' heq => by
    rcases lt_or_ge w.im 0 with h1 | h1 <;> rcases lt_or_ge w'.im 0 with h2 | h2
    · rw [show g w = conj (h (conj w)) from if_neg (not_le.2 h1),
        show g w' = conj (h (conj w')) from if_neg (not_le.2 h2)] at heq
      exact (starRingEnd ℂ).injective
        (hhi (hflip w hw h1.le) (hflip w' hw' h2.le) ((starRingEnd ℂ).injective heq))
    · have := hlow w hw h1
      rw [heq, hgup w' h2] at this
      exact absurd (hnn w' ⟨hw', h2⟩) (not_le.2 this)
    · have := hlow w' hw' h2
      rw [← heq, hgup w h1] at this
      exact absurd (hnn w ⟨hw, h1⟩) (not_le.2 this)
    · rw [hgup w h1, hgup w' h2] at heq
      exact hhi ⟨hw, h1⟩ ⟨hw', h2⟩ heq
  have haxis : ∀ w ∈ ball (0 : ℂ) r₁, (g w).im = 0 ↔ w.im = 0 := fun w hw => by
    rcases lt_or_ge w.im 0 with h1 | h1
    · exact iff_of_false (hlow w hw h1).ne h1.ne
    · rw [hgup w h1]
      exact hzero w ⟨hw, h1⟩
  -- the axis
  set f : ℝ → ℝ := fun t => (g t).re with hf
  have hmemt : ∀ t ∈ Ioo (-r₁) r₁, ((t : ℝ) : ℂ) ∈ ball (0 : ℂ) r₁ := fun t ht => by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ht
  have hfc : ContinuousOn f (Ioo (-r₁) r₁) := Complex.continuous_re.comp_continuousOn
    (hgc.comp Complex.continuous_ofReal.continuousOn hmemt)
  have hfi : InjOn f (Ioo (-r₁) r₁) := fun t ht t' ht' heq =>
    Complex.ofReal_injective (hgi (hmemt t ht) (hmemt t' ht') (Complex.ext heq
      (((haxis _ (hmemt t ht)).2 (Complex.ofReal_im t)).trans
        ((haxis _ (hmemt t' ht')).2 (Complex.ofReal_im t')).symm)))
  have hfd : HasDerivAt f (-(a * v 1)) 0 := by
    have h1 : HasDerivAt (fun t => e (γ (a * t))) (a • v) 0 := by
      have h2 : HasDerivAt (fun t => e (γ t)) v (a * 0) := by rw [mul_zero]; exact hv
      exact h2.scomp (0 : ℝ) (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul a)
    have h2 : HasDerivAt (fun t => -(e (γ (a * t))) 1) (-(a * v 1)) 0 := by
      have := ((EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)).hasFDerivAt.comp_hasDerivAt 0 h1).neg
      simp [Function.comp_def] at this
      exact this
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hr₁) hr₁] with t ht
    show (g (t : ℂ)).re = _
    rw [hgup _ (Complex.ofReal_im t).ge, hhre, hreal t (abs_lt.2 ht)]
  have hacc : AccPt (0 : ℝ) (𝓟 (Ioo (-r₁) r₁)) := by
    rw [accPt_iff_nhds]
    intro U hU
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨min ε r₁ / 2, ⟨hεU ?_, ?_, ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith [min_le_left ε r₁]
    · linarith [lt_min hε hr₁]
    · linarith [min_le_right ε r₁]
    · positivity
  -- the sign at an inner point
  set z : ℂ := ((r₁ / 2 : ℝ) : ℂ) * Complex.I with hzdef
  have hzim : z.im = r₁ / 2 := by simp [hzdef]
  have hz : z ∈ ball (0 : ℂ) r₁ := by
    rw [mem_ball_zero_iff, hzdef, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hr₁), mul_one]
    linarith
  have hzpos : 0 < z.im := hzim ▸ half_pos hr₁
  have hmain : Complex.localSign g z * o.sign ν y₀ =
      Complex.localSign (planarChart (𝓡∂ 2) (j 0) ∘ j) 0 * o.sign ν (j 0) := by
    set W := ball (0 : ℂ) 1 ∩ j ⁻¹' Q.source
    have hW : IsOpen W := (hc.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball
      Q.open_source
    have hsz := hnear z hz hzpos.le
    have huzW : u z ∈ W :=
      ⟨hball z hzpos, Manifold.mem_planarChart_source.2 ⟨hsz.1, hint z hzpos⟩⟩
    have hQc : ContinuousOn (Q ∘ j) W := Q.continuousOn.comp
      (hc.mono (inter_subset_left.trans ball_subset_closedBall)) fun w hw => hw.2
    have hQi : InjOn (Q ∘ j) W := fun p hp q hq heq => hi (ball_subset_closedBall hp.1)
      (ball_subset_closedBall hq.1) (Q.injOn hp.2 hq.2 heq)
    have hMc : ContinuousOn (fun w => Complex.I * w) (univ : Set ℂ) :=
      (continuous_const.mul continuous_id).continuousOn
    have hMi : InjOn (fun w => Complex.I * w) (univ : Set ℂ) := fun p _ q _ heq =>
      mul_left_cancel₀ Complex.I_ne_zero heq
    have hev : g =ᶠ[𝓝 z] ((fun w => Complex.I * w) ∘ (Q ∘ j)) ∘ u := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hzpos] with w hw
      rw [hgup w (le_of_lt hw)]
      rfl
    rw [Complex.localSign_congr hev,
      Complex.localSign_comp isOpen_ball huc.continuousOn hui hW (hMc.comp hQc (mapsTo_univ _ _))
        (hMi.comp hQi (mapsTo_univ _ _)) hz huzW,
      Complex.localSign_comp hW hQc hQi isOpen_univ hMc hMi huzW (mem_univ _),
      localSign_I_mul', localSign_exp_add_mul_I, one_mul, mul_one,
      ← localSign_planarChart_mul_sign isOpen_ball (hc.mono ball_subset_closedBall)
        (hi.mono ball_subset_closedBall) o ν (hball z hzpos) (hint z hzpos) hsz.1 hsz.2]
    exact localSign_planarChart_mul_sign_eq hc hi o ν (hball z hzpos)
      (mem_ball_self one_pos)
  rw [← hmain]
  have hsame : ∀ q : ℂ → ℂ, ContinuousOn q (ball 0 r₁) → InjOn q (ball 0 r₁) →
      Complex.localSign q z = Complex.localSign q 0 := fun q hqc hqi =>
    Complex.localSign_eq_of_isPreconnected isOpen_ball hqc hqi
      (convex_ball (0 : ℂ) r₁).isPreconnected Subset.rfl hz (mem_ball_self hr₁)
  have hmemre : ∀ w ∈ ball (0 : ℂ) r₁, w.re ∈ Ioo (-r₁) r₁ := fun w hw =>
    abs_lt.1 ((Complex.abs_re_le_norm w).trans_lt (mem_ball_zero_iff.1 hw))
  have hreal' : ∀ w : ℂ, w.im = 0 → (g w).re = f w.re := fun w hw =>
    congrArg (fun q => (g q).re) (Complex.ext rfl (by simp [hw]) : w = ((w.re : ℝ) : ℂ))
  have hup : ∀ w ∈ ball (0 : ℂ) r₁, 0 < w.im → 0 < (g w).im := fun w hw hwi => by
    rw [hgup w hwi.le]
    exact lt_of_le_of_ne (hnn w ⟨hw, hwi.le⟩) fun h0 =>
      hwi.ne' ((hzero w ⟨hw, hwi.le⟩).1 h0.symm)
  have hv1' : v 1 ≠ 0 := fun h0 => by simp [h0] at hv1
  rcases hfc.strictMonoOn_of_injOn_Ioo (by linarith) hfi with hm | hm
  · have hd := (hfd.hasDerivWithinAt).nonneg_of_monotoneOn hacc hm.monotoneOn
    have h1 : Complex.localSign g 0 = 1 :=
      (MarkedSurface.localSign_eq_one_iff_of_axis isOpen_ball hgc hgi (mem_ball_self hr₁) rfl
        haxis fun p hp q hq hp0 hq0 hpq => by
          rw [hreal' p hp0, hreal' q hq0]
          exact hm (hmemre p hp) (hmemre q hq) hpq).2
        ⟨r₁, hr₁, fun w hw _ hwi => hup w hw hwi⟩
    rw [hsame g hgc hgi, h1, one_mul]
    have h2 : 0 < -(a * v 1) := lt_of_le_of_ne hd (neg_ne_zero.2 (mul_ne_zero ha hv1')).symm
    nlinarith [mul_pos h2 hv1, mul_self_nonneg (v 1)]
  · have hd := (hfd.hasDerivWithinAt).nonpos_of_antitoneOn hacc hm.antitoneOn
    set N : ℂ → ℂ := fun w => -conj w with hN
    have hNc : ContinuousOn N (univ : Set ℂ) := Complex.continuous_conj.neg.continuousOn
    have hNi : InjOn N (univ : Set ℂ) := fun p _ q _ heq =>
      (starRingEnd ℂ).injective (neg_injective heq)
    have hcc : ContinuousOn (N ∘ g) (ball 0 r₁) := hNc.comp hgc (mapsTo_univ _ _)
    have hci : InjOn (N ∘ g) (ball 0 r₁) := hNi.comp hgi (mapsTo_univ _ _)
    have h1 : Complex.localSign (N ∘ g) 0 = 1 :=
      (MarkedSurface.localSign_eq_one_iff_of_axis isOpen_ball hcc hci (mem_ball_self hr₁) rfl
        (fun p hp => by simpa [hN] using haxis p hp) fun p hp q hq hp0 hq0 hpq => by
          have := hm (hmemre p hp) (hmemre q hq) hpq
          rw [← hreal' p hp0, ← hreal' q hq0] at this
          simpa [hN] using this).2
        ⟨r₁, hr₁, fun w hw _ hwi => by simpa [hN] using hup w hw hwi⟩
    rw [Complex.localSign_comp isOpen_ball hgc hgi isOpen_univ hNc hNi (mem_ball_self hr₁)
      (mem_univ _), hN, localSign_neg_conj, neg_one_mul] at h1
    rw [hsame g hgc hgi, neg_eq_iff_eq_neg.1 h1, neg_one_mul]
    have h2 : -(a * v 1) < 0 := lt_of_le_of_ne hd (neg_ne_zero.2 (mul_ne_zero ha hv1'))
    nlinarith [mul_pos (neg_pos.2 h2) hv1, mul_self_nonneg (v 1)]

/-- **Any two boundary arcs of an embedded disc have the same direction**, measured on
positively parametrised boundary circles. -/
theorem mul_pos_of_disc_boundaryArcs {j : ℂ → S} (hc : ContinuousOn j (closedBall 0 1))
    (hi : InjOn j (closedBall 0 1)) {o : Manifold.Orientation (𝓡∂ 2) S} {γ γ' : ℝ → S}
    (hγ : IsPositiveBoundaryCircle o γ) (hγ' : IsPositiveBoundaryCircle o γ')
    {θ a r θ' a' r' : ℝ} (ha : a ≠ 0) (hr : 0 < r)
    (harc : ∀ t : ℝ, |t| < r → j (Circle.exp (θ + t)) = γ (a * t))
    (ha' : a' ≠ 0) (hr' : 0 < r')
    (harc' : ∀ t : ℝ, |t| < r' → j (Circle.exp (θ' + t)) = γ' (a' * t)) : 0 < a * a' := by
  have h1 := localSign_mul_pos_of_disc_boundaryArc hc hi hγ ha hr harc
  have h2 := localSign_mul_pos_of_disc_boundaryArc hc hi hγ' ha' hr' harc'
  rw [mul_comm] at h1
  exact Manifold.mul_pos_of_mul_pos_of_mul_pos h1 h2

end Surface
