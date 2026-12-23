/-
De Rham cohomology relative to a part of the boundary is finite-dimensional.
-/
import Canon.Lemmas.Analysis.ConvexPrimitive
import Canon.Lemmas.CircleFibration.ForwardCone
import Canon.Lemmas.Manifold.BoundaryLine
import Canon.Lemmas.Manifold.BoundaryTangentFlow
import Canon.Lemmas.Manifold.LocalCohomology.MayerVietoris
import Canon.Manifold.DeRham
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Finite-dimensionality of relative de Rham cohomology

Let `M` be a manifold with boundary and `R` a part of the boundary which is closed and open in
it, such as a union of boundary components.  The forms which vanish on the vectors tangent to
`R` form a subcomplex of the de Rham complex; for a compact `M` its cohomology is
finite-dimensional in every degree.  With `R` empty this is the de Rham cohomology of `M`.

## Main results

* `Manifold.LocalCohomology.finiteDimensional_relative`: the relative cohomology is
  finite-dimensional.
* `Manifold.LocalCohomology.finiteDimensional_deRhamCohomology`: de Rham cohomology is.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.LocalCohomology

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

/-- At the points of `R`, the forms which vanish on the vectors tangent to the boundary. -/
def tangentialZero (R : Set M) (q : ℕ) (x : M) :
    Submodule ℝ (TangentSpace (𝓡∂ n) x [⋀^Fin q]→L[ℝ] ℝ) where
  carrier := {a | x ∈ R → ∀ v : Fin q → EuclideanSpace ℝ (Fin n), (∀ i, v i 0 = 0) → a v = 0}
  zero_mem' _ _ _ := rfl
  add_mem' {a b} ha hb hx v hv := show a v + b v = 0 by rw [ha hx v hv, hb hx v hv, add_zero]
  smul_mem' c a ha hx v hv := show c • a v = 0 by rw [ha hx v hv, smul_zero]

variable {R : Set M}

/-- Read in a chart, a form which vanishes on the vectors tangent to `R` vanishes at the
coordinates of a point of `R` on the vectors with coordinate `0` zero. -/
theorem formInChartB_eq_zero {U : Set M} {q : ℕ}
    {η : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin q]→L[ℝ] ℝ}
    (hη : η ∈ smoothFormsOn (tangentialZero R) U q) (hRb : R ⊆ (𝓡∂ n).boundary M) {c : M}
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ (extChartAt (𝓡∂ n) c).target)
    (hzU : (extChartAt (𝓡∂ n) c).symm z ∈ U) (hzR : (extChartAt (𝓡∂ n) c).symm z ∈ R)
    {w : Fin q → EuclideanSpace ℝ (Fin n)} (hw : ∀ i, w i 0 = 0) :
    formInChartB (𝓡∂ n) c η z w = 0 := by
  rw [formInChart_apply]
  exact (hη _ hzU).2 hzR _ fun i =>
    Circle.tangentCoordChange_symm_apply_zero ((extChartAt (𝓡∂ n) c).map_target hz) (hRb hzR)
      (hw i)

/-- If `R` is open in the boundary, the exterior derivative keeps the condition. -/
theorem isStableUnderExtDeriv_tangentialZero (hRb : R ⊆ (𝓡∂ n).boundary M)
    (hRo : ∀ x ∈ R, ∀ᶠ y in 𝓝 x, y ∈ (𝓡∂ n).boundary M → y ∈ R) :
    IsStableUnderExtDeriv (I := 𝓡∂ n) (tangentialZero R) := by
  intro q U hU η hη x hxU hxR v hv
  set e := extChartAt (𝓡∂ n) x
  set β := formInChartB (𝓡∂ n) x η
  have hd : DifferentiableWithinAt ℝ β (range (𝓡∂ n)) (e x) := differentiableWithinAt_of_mem hη hxU
  have hbd : (𝓡∂ n).IsBoundaryPoint x := hRb hxR
  have hz0 : (e x) 0 = 0 :=
    (isBoundaryPoint_iff_extChartAt_apply_zero (mem_extChartAt_source x)).1 hbd
  show extDerivWithin β (range (𝓡∂ n)) (e x) v = 0
  rw [extDerivWithin_apply hd ((𝓡∂ n).uniqueDiffOn _ (mem_range_self _))]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hrange : ∀ t : ℝ, e x + t • v i ∈ range (𝓡∂ n) := fun t => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    show (0 : ℝ) ≤ (e x + t • v i) 0
    simp [hz0, hv i]
  have hev : ∀ᶠ t : ℝ in 𝓝 0, β (e x + t • v i) (i.removeNth v) = 0 := by
    have htend : Tendsto (fun t : ℝ => e x + t • v i) (𝓝 0) (𝓝[range (𝓡∂ n)] (e x)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hrange⟩
      simpa using ((continuous_id.smul continuous_const).const_add (e x)).tendsto
        (f := fun t : ℝ => e x + t • v i) 0
    have hsymm : Tendsto e.symm (𝓝[range (𝓡∂ n)] (e x)) (𝓝 x) := by
      have := (continuousAt_extChartAt_symm (I := 𝓡∂ n) x).tendsto
      rw [extChartAt_to_inv] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [htend.eventually (extChartAt_target_mem_nhdsWithin x),
      (hsymm.comp htend).eventually (hU.mem_nhds hxU), (hsymm.comp htend).eventually (hRo x hxR)]
      with t htt htU htR
    have hb : (𝓡∂ n).IsBoundaryPoint (e.symm (e x + t • v i)) := by
      rw [isBoundaryPoint_iff_extChartAt_apply_zero (e.map_target htt), e.right_inv htt]
      simp [hz0, hv i]
    exact formInChartB_eq_zero hη hRb htt htU (htR hb) fun l => hv _
  have hg : DifferentiableWithinAt ℝ (fun z => β z (i.removeNth v)) (range (𝓡∂ n)) (e x) :=
    (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin n)) ℝ
      (i.removeNth v)).differentiableAt.comp_differentiableWithinAt _ hd
  rw [fderivWithin_apply_eq_zero_of_eventually_const hg (Eventually.of_forall hrange) hev,
    smul_zero]

variable (hRc : IsClosed R) (hRb : R ⊆ (𝓡∂ n).boundary M)
  (hRo : ∀ x ∈ R, ∀ᶠ y in 𝓝 x, y ∈ (𝓡∂ n).boundary M → y ∈ R)

include hRc hRo in
/-- The points of a convex set of the wall of a chart all lie in `R`, or none does. -/
theorem symm_mem_of_convex {c : M} {S : Set (EuclideanSpace ℝ (Fin n))} (hS : Convex ℝ S)
    (hSt : S ⊆ (extChartAt (𝓡∂ n) c).target) {p z : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ S) (hp0 : p 0 = 0) (hz : z ∈ S) (hz0 : z 0 = 0)
    (hpR : (extChartAt (𝓡∂ n) c).symm p ∈ R) : (extChartAt (𝓡∂ n) c).symm z ∈ R := by
  classical
  set e := extChartAt (𝓡∂ n) c
  set T := S ∩ {y : EuclideanSpace ℝ (Fin n) | y 0 = 0}
  have hT : IsPreconnected T :=
    (hS.inter ((convex_singleton (0 : ℝ)).linear_preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).toLinearMap)).isPreconnected
  have hcont : ContinuousOn (fun y => decide (e.symm y ∈ R)) T := fun y hy => by
    have hsymm : Tendsto e.symm (𝓝[T] y) (𝓝 (e.symm y)) :=
      ((continuousOn_extChartAt_symm c) y (hSt hy.1)).mono (inter_subset_left.trans hSt)
    have hbd : ∀ᶠ y' in 𝓝[T] y, (𝓡∂ n).IsBoundaryPoint (e.symm y') :=
      eventually_of_mem self_mem_nhdsWithin fun y' hy' => by
        rw [isBoundaryPoint_iff_extChartAt_apply_zero (e.map_target (hSt hy'.1)),
          e.right_inv (hSt hy'.1)]
        exact hy'.2
    refine tendsto_nhds_of_eventually_eq ?_
    by_cases hy' : e.symm y ∈ R
    · filter_upwards [hsymm.eventually (hRo _ hy'), hbd] with y' h h'
      simp [h h', hy']
    · filter_upwards [hsymm.eventually (hRc.isOpen_compl.mem_nhds hy')] with y' h
      simp [show e.symm y' ∉ R from h, hy']
  have h : decide (e.symm p ∈ R) = decide (e.symm z ∈ R) :=
    hT.constant hcont ⟨hp, hp0⟩ ⟨hz, hz0⟩
  rwa [decide_eq_true hpR, eq_comm, decide_eq_true_eq] at h

/-- A closed form on the preimage of an open piece of the image of a chart, read in the chart, is
smooth and closed. -/
theorem formInChartB_of_mem_cocyclesOn {c : M} {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O)
    (hOt : O ∩ range (𝓡∂ n) ⊆ (extChartAt (𝓡∂ n) c).target) {m : ℕ}
    {η : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin m]→L[ℝ] ℝ}
    (hη : η ∈ cocyclesOn (I := 𝓡∂ n) (tangentialZero R)
      ((extChartAt (𝓡∂ n) c).source ∩ extChartAt (𝓡∂ n) c ⁻¹' O) m) :
    ContDiffOn ℝ ∞ (formInChartB (𝓡∂ n) c η) (O ∩ range (𝓡∂ n)) ∧
      ∀ z ∈ O ∩ range (𝓡∂ n),
        extDerivWithin (formInChartB (𝓡∂ n) c η) (O ∩ range (𝓡∂ n)) z = 0 := by
  set e := extChartAt (𝓡∂ n) c with he
  set S := O ∩ range (𝓡∂ n)
  set V := e.source ∩ e ⁻¹' O
  have hu : UniqueDiffOn ℝ S := by
    rw [show S = range (𝓡∂ n) ∩ O from inter_comm _ _]
    exact (𝓡∂ n).uniqueDiffOn.inter hO
  have hSV : ∀ z ∈ S, e.symm z ∈ V := fun z hz => ⟨e.map_target (hOt hz), by
    show e (e.symm z) ∈ O
    rw [e.right_inv (hOt hz)]
    exact hz.1⟩
  have hSn : ∀ z ∈ S, 𝓝[S] z = 𝓝[range (𝓡∂ n)] z := fun z hz =>
    nhdsWithin_eq_nhdsWithin hz.1 hO (by simp [S, inter_comm])
  have hsm : ∀ z ∈ S, ContDiffWithinAt ℝ ∞ (formInChartB (𝓡∂ n) c η) (range (𝓡∂ n)) z :=
    fun z hz => contDiffWithinAt_formInChart c (hOt hz) (hη.1 _ (hSV z hz)).1
  refine ⟨fun z hz => (hsm z hz).mono inter_subset_right, fun z hz => ?_⟩
  have h1 := formInChart_extDeriv_of_differentiableWithinAt c (hOt hz)
    ((hη.1 _ (hSV z hz)).1.differentiableWithinAt (by simp))
  have h2 : fderivWithin ℝ (formInChartB (𝓡∂ n) c η) S z =
      fderivWithin ℝ (formInChartB (𝓡∂ n) c η) (range (𝓡∂ n)) z :=
    fderivWithin_of_mem_nhdsWithin (hSn z hz ▸ self_mem_nhdsWithin) (hu z hz)
      ((hsm z hz).differentiableWithinAt (by simp))
  rw [extDerivWithin, h2]
  refine h1.symm.trans ?_
  show ((Manifold.extDeriv (𝓡∂ n) η (e.symm z)).compContinuousLinearMap _) = 0
  rw [hη.2 _ (hSV z hz)]
  rfl

/-- A closed form of degree zero on the preimage of a convex open piece of the image of a chart
is constant there. -/
theorem apply_eq_apply_of_convex
    {c : M} {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O) (hOc : Convex ℝ O)
    (hOt : O ∩ range (𝓡∂ n) ⊆ (extChartAt (𝓡∂ n) c).target)
    {η : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin 0]→L[ℝ] ℝ}
    (hη : η ∈ cocyclesOn (I := 𝓡∂ n) (tangentialZero R)
      ((extChartAt (𝓡∂ n) c).source ∩ extChartAt (𝓡∂ n) c ⁻¹' O) 0)
    {x x₀ : M} (hx : x ∈ (extChartAt (𝓡∂ n) c).source ∩ extChartAt (𝓡∂ n) c ⁻¹' O)
    (hx₀ : x₀ ∈ (extChartAt (𝓡∂ n) c).source ∩ extChartAt (𝓡∂ n) c ⁻¹' O)
    (v : Fin 0 → EuclideanSpace ℝ (Fin n)) : η x v = η x₀ ![] := by
  set e := extChartAt (𝓡∂ n) c with he
  set S := O ∩ range (𝓡∂ n)
  set V := e.source ∩ e ⁻¹' O
  have hS : Convex ℝ S := hOc.inter (𝓡∂ n).convex_range
  have hu : UniqueDiffOn ℝ S := by
    rw [show S = range (𝓡∂ n) ∩ O from inter_comm _ _]
    exact (𝓡∂ n).uniqueDiffOn.inter hO
  have hVS : ∀ x ∈ V, e x ∈ S := fun x hx =>
    ⟨hx.2, extChartAt_target_subset_range c (e.map_source hx.1)⟩
  obtain ⟨hβ, hβd⟩ := formInChartB_of_mem_cocyclesOn hO hOt hη
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun z => formInChartB (𝓡∂ n) c η z ![]
  have hg : DifferentiableOn ℝ g S := fun z hz =>
    (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin n)) ℝ
      ![]).differentiableAt.comp_differentiableWithinAt z
        (hβ.differentiableOn (by simp) z hz)
  have hg0 : ∀ z ∈ S, fderivWithin ℝ g S z = 0 := fun z hz => by
    refine ContinuousLinearMap.ext fun u => ?_
    have h := congrArg (fun a => a ![u]) (hβd z hz)
    rw [extDerivWithin_apply (hβ.differentiableOn (by simp) z hz) (hu z hz)] at h
    have hrem : ∀ i : Fin 1, i.removeNth ![u] = (![] : Fin 0 → EuclideanSpace ℝ (Fin n)) :=
      fun i => Subsingleton.elim _ _
    simpa [g, S, hrem] using h
  have h := hS.is_const_of_fderivWithin_eq_zero hg hg0 (hVS x hx) (hVS x₀ hx₀)
  simp only [g, formInChart_apply] at h
  rw [e.left_inv hx.1, e.left_inv hx₀.1] at h
  exact ((congrArg (η x) (Subsingleton.elim _ _)).trans h).trans
    (congrArg (η x₀) (Subsingleton.elim _ _))

include hRc hRb hRo in
open Classical in
/-- A closed form of positive degree on the preimage of a convex open piece of the image of a
chart which vanishes on the vectors tangent to `R` is exact there. -/
theorem cocyclesOn_le_coboundariesOn_of_convex
    {c : M} {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O) (hOc : Convex ℝ O)
    (hOt : O ∩ range (𝓡∂ n) ⊆ (extChartAt (𝓡∂ n) c).target) (l : ℕ) :
    cocyclesOn (I := 𝓡∂ n) (tangentialZero R)
        ((extChartAt (𝓡∂ n) c).source ∩ extChartAt (𝓡∂ n) c ⁻¹' O) (l + 1) ≤
      coboundariesOn (I := 𝓡∂ n) (tangentialZero R)
        ((extChartAt (𝓡∂ n) c).source ∩ extChartAt (𝓡∂ n) c ⁻¹' O) (l + 1) := by
  set e := extChartAt (𝓡∂ n) c with he
  set S := O ∩ range (𝓡∂ n)
  set V := e.source ∩ e ⁻¹' O
  have hS : Convex ℝ S := hOc.inter (𝓡∂ n).convex_range
  have hu : UniqueDiffOn ℝ S := by
    rw [show S = range (𝓡∂ n) ∩ O from inter_comm _ _]
    exact (𝓡∂ n).uniqueDiffOn.inter hO
  have hSV : ∀ z ∈ S, e.symm z ∈ V := fun z hz => ⟨e.map_target (hOt hz), by
    show e (e.symm z) ∈ O
    rw [e.right_inv (hOt hz)]
    exact hz.1⟩
  have hVS : ∀ x ∈ V, e x ∈ S := fun x hx =>
    ⟨hx.2, extChartAt_target_subset_range c (e.map_source hx.1)⟩
  have hSn : ∀ z ∈ S, 𝓝[S] z = 𝓝[range (𝓡∂ n)] z := fun z hz =>
    nhdsWithin_eq_nhdsWithin hz.1 hO (by simp [S, inter_comm])
  intro η hη
  obtain ⟨hβ, hβd⟩ := formInChartB_of_mem_cocyclesOn hO hOt hη
  set β := formInChartB (𝓡∂ n) c η with hβdef
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · exact ⟨0, Submodule.zero_mem _, fun x hx => absurd (hVS x hx) (by simp [hSe])⟩
  obtain ⟨p, hp, hpR⟩ : ∃ p ∈ S, ∀ z ∈ S, z 0 = 0 → e.symm z ∈ R →
      p 0 = 0 ∧ e.symm p ∈ R := by
    by_cases h : ∃ p ∈ S, p 0 = 0 ∧ e.symm p ∈ R
    · obtain ⟨p, hp, hp'⟩ := h
      exact ⟨p, hp, fun _ _ _ _ => hp'⟩
    · exact ⟨hSne.some, hSne.some_mem, fun z hz hz0 hzR => absurd ⟨z, hz, hz0, hzR⟩ h⟩
  set θ := ConvexPrimitive.conePrimitive p β
  have hθ : ContDiffOn ℝ ∞ θ S := ConvexPrimitive.contDiffOn_conePrimitive hS hu hp hβ
  set ch := chartAt (EuclideanHalfSpace n) c
  set θH : (h : EuclideanHalfSpace n) → TangentSpace (𝓡∂ n) h [⋀^Fin l]→L[ℝ] ℝ :=
    fun h => θ ((𝓡∂ n) h)
  have hform : ∀ h : EuclideanHalfSpace n, EqOn (formInChartB (𝓡∂ n) h θH) θ (range (𝓡∂ n)) := by
    rintro h _ ⟨h', rfl⟩
    rw [formInChart_modelSpace]
    show θ ((𝓡∂ n) ((𝓡∂ n).symm ((𝓡∂ n) h'))) = θ ((𝓡∂ n) h')
    rw [(𝓡∂ n).left_inv]
  have hθH : ∀ x ∈ V, ContDiffWithinAt ℝ ∞ (formInChartB (𝓡∂ n) (ch x) θH) (range (𝓡∂ n))
      (extChartAt (𝓡∂ n) (ch x) (ch x)) := fun x hx => by
    rw [show extChartAt (𝓡∂ n) (ch x) (ch x) = e x by simp [he, ch, chartAt_self_eq]]
    exact ((hθ _ (hVS x hx)).mono_of_mem_nhdsWithin (hSn _ (hVS x hx) ▸ self_mem_nhdsWithin)
      ).congr (fun z hz => hform _ hz) (hform _ (hVS x hx).2)
  have hch : ∀ x ∈ V, ∀ᶠ x' in 𝓝 x, ContMDiffAt (𝓡∂ n) (𝓡∂ n) ∞ ch x' := fun x hx => by
    have hs : ch.source ∈ 𝓝 x := ch.open_source.mem_nhds (by
      rw [← extChartAt_source (𝓡∂ n)]; exact hx.1)
    filter_upwards [ch.open_source.mem_nhds (mem_of_mem_nhds hs)] with x' hx'
    exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas c) hx'
  -- the differential of the chart
  have hdch : ∀ x ∈ V, mfderiv (𝓡∂ n) (𝓡∂ n) ch x = tangentCoordChange (𝓡∂ n) x c x := by
    intro x hx
    rw [((hch x hx).self_of_nhds.mdifferentiableAt (by simp)).mfderiv, tangentCoordChange_def]
    simp only [writtenInExtChartAt, ch, chartAt_self_eq, extChartAt, OpenPartialHomeomorph.extend,
      PartialEquiv.coe_trans, PartialEquiv.coe_trans_symm, OpenPartialHomeomorph.refl_partialEquiv,
      PartialEquiv.refl_trans, ModelWithCorners.toPartialEquiv_coe,
      OpenPartialHomeomorph.toFun_eq_coe]
    rfl
  refine ⟨pullback (𝓡∂ n) (𝓡∂ n) ch θH, fun x hx =>
    ⟨contDiffWithinAt_formInChart_pullback (hch x hx) (hθH x hx), fun hxR v hv => ?_⟩,
    fun x hx => ?_⟩
  · refine (pullback_apply (I := 𝓡∂ n) (I' := 𝓡∂ n) ch θH x v).trans ?_
    rw [hdch x hx]
    have hbd : (𝓡∂ n).IsBoundaryPoint x := hRb hxR
    have hx0 : (e x) 0 = 0 := (isBoundaryPoint_iff_extChartAt_apply_zero hx.1).1 hbd
    obtain ⟨hp0, hpR'⟩ := hpR _ (hVS x hx) hx0 (by rwa [e.left_inv hx.1])
    refine ConvexPrimitive.conePrimitive_eq_zero (p := p) (β := β) hS hp hβ
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).toLinearMap hp0 (fun y hy hy0 w hw => ?_)
      (hVS x hx) hx0 fun i => tangentCoordChange_apply_zero hx.1 hbd (hv i)
    exact formInChartB_eq_zero hη.1 hRb (hOt hy) (hSV y hy)
      (symm_mem_of_convex hRc hRo hS hOt hp hp0 hy hy0 hpR') hw
  · rw [Manifold.extDeriv_pullback_apply (hch x hx) ((hθH x hx).differentiableWithinAt (by simp))]
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [pullback_apply, extDeriv_modelSpace, hdch x hx]
    have hz := hVS x hx
    have heq : extDerivWithin (fun z => θH ((𝓡∂ n).symm z)) (range (𝓡∂ n)) (e x) = β (e x) := by
      have h1 : EqOn (fun z => θH ((𝓡∂ n).symm z)) θ (range (𝓡∂ n)) := by
        rintro _ ⟨h', rfl⟩
        show θ ((𝓡∂ n) ((𝓡∂ n).symm ((𝓡∂ n) h'))) = _
        rw [(𝓡∂ n).left_inv]
      rw [extDerivWithin_congr' h1 hz.2, extDerivWithin,
        ← fderivWithin_of_mem_nhdsWithin (hSn _ hz ▸ self_mem_nhdsWithin) (hu _ hz)
          (((hθ _ hz).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
            (hSn _ hz ▸ self_mem_nhdsWithin))]
      exact ConvexPrimitive.extDerivWithin_conePrimitive hS hu hp hβ hβd hz
    rw [show (𝓡∂ n) (ch x) = e x from rfl, heq, hβdef]
    refine (formInChart_apply (I := 𝓡∂ n) c η (e x) _).trans ?_
    rw [e.left_inv hx.1]
    refine congrArg (η x) (funext fun i => ?_)
    show tangentCoordChange (𝓡∂ n) c x x (tangentCoordChange (𝓡∂ n) x c x (v i)) = v i
    exact (tangentCoordChange_comp ⟨⟨mem_extChartAt_source x, hx.1⟩,
      mem_extChartAt_source x⟩).trans (tangentCoordChange_self (mem_extChartAt_source x))

include hRc hRb hRo in
open Classical in
/-- A closed form on the preimage of a convex open piece of the image of a chart which vanishes
on the vectors tangent to `R` is exact there, and in degree zero constant. -/
theorem hasFiniteImage_of_convex {c : M} {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O)
    (hOc : Convex ℝ O) (hOt : O ∩ range (𝓡∂ n) ⊆ (extChartAt (𝓡∂ n) c).target) (q : ℕ) :
    HasFiniteImage (I := 𝓡∂ n) (tangentialZero R)
      ((extChartAt (𝓡∂ n) c).source ∩ extChartAt (𝓡∂ n) c ⁻¹' O)
      ((extChartAt (𝓡∂ n) c).source ∩ extChartAt (𝓡∂ n) c ⁻¹' O) q := by
  cases q with
  | zero =>
    set one : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin 0]→L[ℝ] ℝ :=
      fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡∂ n) x) (Fin 0) 1
    refine hasFiniteImage_of_le_sup (Submodule.span ℝ {one}) fun η hη => ?_
    rcases eq_empty_or_nonempty
      ((extChartAt (𝓡∂ n) c).source ∩ extChartAt (𝓡∂ n) c ⁻¹' O) with hV | ⟨x₀, hx₀⟩
    · exact Submodule.mem_sup_right fun x hx => absurd (hV ▸ hx) (notMem_empty x)
    refine Submodule.mem_sup.2 ⟨η x₀ ![] • one,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      η - η x₀ ![] • one, fun x hx => ?_, by abel⟩
    refine ContinuousAlternatingMap.ext fun v => ?_
    show η x v - η x₀ ![] • (one x v) = 0
    simp [one, apply_eq_apply_of_convex hO hOc hOt hη hx hx₀ v]
  | succ l =>
    exact hasFiniteImage_of_le_sup ⊥
      ((cocyclesOn_le_coboundariesOn_of_convex hRc hRb hRo hO hOc hOt l).trans le_sup_right)

omit [IsManifold (𝓡∂ n) ∞ M] in
/-- An open set of the manifold, read in a chart, is the trace on the image of the chart of an open
set whose trace on the half-space lies in the image. -/
theorem exists_isOpen_inter_range (c : M) {U : Set M} (hU : IsOpen U) :
    ∃ G : Set (EuclideanSpace ℝ (Fin n)), IsOpen G ∧
      G ∩ range (𝓡∂ n) ⊆ (extChartAt (𝓡∂ n) c).target ∩ (extChartAt (𝓡∂ n) c).symm ⁻¹' U ∧
      (extChartAt (𝓡∂ n) c).target ∩ (extChartAt (𝓡∂ n) c).symm ⁻¹' U ⊆ G := by
  set e := extChartAt (𝓡∂ n) c
  obtain ⟨A, hA, hAeq⟩ := (_root_.continuousOn_iff'.1
    (continuousOn_extChartAt_symm (I := 𝓡∂ n) c)) U hU
  refine ⟨A ∩ (𝓡∂ n).symm ⁻¹' (chartAt (EuclideanHalfSpace n) c).target,
    hA.inter ((chartAt (EuclideanHalfSpace n) c).open_target.preimage
      (𝓡∂ n).continuous_symm), fun z hz => ?_, fun z hz => ?_⟩
  · have hzt : z ∈ e.target := by
      rw [extChartAt_target]
      exact ⟨hz.1.2, hz.2⟩
    exact ⟨hzt, (hAeq.symm ▸ ⟨hz.1.1, hzt⟩ : z ∈ e.symm ⁻¹' U ∩ e.target).1⟩
  · have hzA : z ∈ A ∩ e.target := hAeq ▸ ⟨hz.2, hz.1⟩
    rw [extChartAt_target] at hzA
    exact ⟨hzA.1, hzA.2.1⟩

include hRc hRb hRo in
/-- A compact set inside the domain of a chart is finitely determined. -/
theorem isFinitelyDetermined_of_subset_source [T2Space M] [SigmaCompactSpace M] {c : M}
    {K : Set M} (hK : IsCompact K) (hKc : K ⊆ (extChartAt (𝓡∂ n) c).source) :
    IsFinitelyDetermined (I := 𝓡∂ n) (tangentialZero R) K := by
  set e := extChartAt (𝓡∂ n) c
  have hopen := fun U hU => exists_isOpen_inter_range (n := n) c (U := U) hU
  set 𝒞 : Set (Set M) := (fun C => e.symm '' C) '' {C | IsCompact C ∧ Convex ℝ C ∧ C ⊆ e.target}
  have hcomp : ∀ D ∈ 𝒞, IsCompact D := by
    rintro _ ⟨C, ⟨hC, -, hCt⟩, rfl⟩
    exact hC.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hCt)
  have hinter : ∀ D ∈ 𝒞, ∀ D' ∈ 𝒞, D ∩ D' ∈ 𝒞 := by
    rintro _ ⟨C, ⟨hC, hCc, hCt⟩, rfl⟩ _ ⟨C', ⟨hC', hC'c, hC't⟩, rfl⟩
    exact ⟨C ∩ C', ⟨hC.inter hC', hCc.inter hC'c, inter_subset_left.trans hCt⟩,
      e.symm.injOn.image_inter (s := C) (t := C') hCt hC't⟩
  have hfin : ∀ D ∈ 𝒞, IsFinitelyDetermined (I := 𝓡∂ n) (tangentialZero R) D := by
    rintro _ ⟨C, ⟨hC, hCc, hCt⟩, rfl⟩ q U hU hCU
    obtain ⟨G, hG, hGsub, hGsup⟩ := hopen U hU
    obtain ⟨δ, hδ, hδG⟩ := hC.exists_thickening_subset_open hG fun z hz =>
      hGsup ⟨hCt hz, hCU (mem_image_of_mem _ hz)⟩
    have hOt : thickening δ C ∩ range (𝓡∂ n) ⊆ e.target ∩ e.symm ⁻¹' U := fun z hz =>
      hGsub ⟨hδG hz.1, hz.2⟩
    have hVU : e.source ∩ e ⁻¹' thickening δ C ⊆ U := fun x hx => by
      have := (hOt ⟨hx.2, extChartAt_target_subset_range c (e.map_source hx.1)⟩).2
      rwa [mem_preimage, e.left_inv hx.1] at this
    refine ⟨e.source ∩ e ⁻¹' thickening δ C,
      (continuousOn_extChartAt c).isOpen_inter_preimage (isOpen_extChartAt_source c)
        isOpen_thickening, ?_, hVU, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨e.map_target (hCt hz), ?_⟩
      rw [mem_preimage, e.right_inv (hCt hz)]
      exact self_subset_thickening hδ C hz
    · have := hasFiniteImage_of_convex hRc hRb hRo (c := c) isOpen_thickening (hCc.thickening δ)
        (fun z hz => (hOt hz).1) q
      have : FiniteDimensional ℝ _ := this
      exact Submodule.finiteDimensional_of_le (Submodule.map_mono (cocyclesOn_anti hVU q))
  refine isFinitelyDetermined_of_forall_exists_between fun U hU hKU => ?_
  obtain ⟨G, hG, hGsub, hGsup⟩ := hopen U hU
  have hsmall : ∀ x ∈ K, ∃ r > 0, closedBall (e x) r ⊆ G := fun x hx => by
    have hxG : e x ∈ G := hGsup ⟨e.map_source (hKc hx), by
      rw [mem_preimage, e.left_inv (hKc hx)]; exact hKU hx⟩
    exact nhds_basis_closedBall.mem_iff.1 (hG.mem_nhds hxG)
  choose r hr hrG using hsmall
  obtain ⟨s, hs⟩ := hK.elim_nhds_subcover'
    (fun x hx => e.source ∩ e ⁻¹' ball (e x) (r x hx)) fun x hx =>
      inter_mem ((isOpen_extChartAt_source c).mem_nhds (hKc hx))
        ((continuousAt_extChartAt' (hKc hx)).preimage_mem_nhds (ball_mem_nhds _ (hr x hx)))
  refine ⟨⋃ a ∈ s, e.symm '' (closedBall (e a.1) (r a.1 a.2) ∩ range (𝓡∂ n)), fun x hx => ?_,
    iUnion₂_subset fun a _ => ?_, isFinitelyDetermined_biUnion
      (isStableUnderExtDeriv_tangentialZero hRb hRo) 𝒞 hcomp hinter hfin s _ fun a _ =>
        mem_image_of_mem _ ⟨(isCompact_closedBall _ _).inter_right (𝓡∂ n).isClosed_range,
          (convex_closedBall _ _).inter (𝓡∂ n).convex_range,
          fun z hz => (hGsub ⟨hrG a.1 a.2 hz.1, hz.2⟩).1⟩⟩
  · obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hs hx)
    exact mem_iUnion₂.2 ⟨a, ha, e x, ⟨ball_subset_closedBall hxa.2,
      extChartAt_target_subset_range c (e.map_source hxa.1)⟩, e.left_inv hxa.1⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hGsub ⟨hrG a.1 a.2 hz.1, hz.2⟩).2

variable [T2Space M] [CompactSpace M]

include hRc hRb hRo in
/-- **The de Rham cohomology of a compact manifold relative to a part of its boundary, closed
and open in it, is finite-dimensional.** -/
theorem finiteDimensional_relative (q : ℕ) :
    FiniteDimensional ℝ (cocyclesOn (I := 𝓡∂ n) (tangentialZero R) univ q ⧸
      (coboundariesOn (I := 𝓡∂ n) (tangentialZero R) univ q).comap
        (cocyclesOn (I := 𝓡∂ n) (tangentialZero R) univ q).subtype) := by
  refine finiteDimensional_cohomology ?_ q
  have : LocallyCompactSpace M := inferInstance
  have hnhds : ∀ x : M, ∃ L, IsCompact L ∧ L ∈ 𝓝 x ∧ L ⊆ (extChartAt (𝓡∂ n) x).source := fun x => by
    obtain ⟨L, hL, hxL, hLs⟩ := exists_compact_subset (isOpen_extChartAt_source (I := 𝓡∂ n) x)
      (mem_extChartAt_source x)
    exact ⟨L, hL, mem_interior_iff_mem_nhds.1 hxL, hLs⟩
  choose L hLc hLn hLs using hnhds
  obtain ⟨s, -, hs⟩ := isCompact_univ.elim_nhds_subcover L fun x _ => hLn x
  rw [← univ_subset_iff.1 hs]
  exact isFinitelyDetermined_biUnion (isStableUnderExtDeriv_tangentialZero hRb hRo)
    {D | IsCompact D ∧ ∃ c, D ⊆ (extChartAt (𝓡∂ n) c).source} (fun D hD => hD.1)
    (fun D hD D' hD' => ⟨hD.1.inter hD'.1, hD.2.imp fun _ h => inter_subset_left.trans h⟩)
    (fun D hD => hD.2.elim fun _ h => isFinitelyDetermined_of_subset_source hRc hRb hRo hD.1 h)
    s L fun x _ => ⟨hLc x, x, hLs x⟩

/-- **The de Rham cohomology of a compact manifold with boundary is finite-dimensional.** -/
theorem finiteDimensional_deRhamCohomology (q : ℕ) :
    FiniteDimensional ℝ (Manifold.deRhamCohomology (𝓡∂ n) M q) := by
  set Z := cocyclesOn (I := 𝓡∂ n) (tangentialZero (∅ : Set M)) univ q
  set B := coboundariesOn (I := 𝓡∂ n) (tangentialZero (∅ : Set M)) univ q
  have hP : ∀ {m : ℕ} {x : M} (a : TangentSpace (𝓡∂ n) x [⋀^Fin m]→L[ℝ] ℝ),
      a ∈ tangentialZero (∅ : Set M) m x := fun a hx => hx.elim
  have : FiniteDimensional ℝ (Z ⧸ B.comap Z.subtype) :=
    finiteDimensional_relative isClosed_empty (empty_subset _) (fun x hx => hx.elim) q
  let L : Z →ₗ[ℝ] LinearMap.ker (extDerivLinear (𝓡∂ n) M q) :=
    { toFun := fun η => ⟨⟨η.1, isSmoothForm_of_forall_contDiffWithinAt fun x =>
        (η.2.1 x (mem_univ x)).1⟩, funext fun x => η.2.2 x (mem_univ x)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : Function.Surjective L := fun η =>
    ⟨⟨η.1.1, fun x _ => ⟨η.1.2.contDiffWithinAt x, hP _⟩, fun x _ => congrFun η.2 x⟩, rfl⟩
  set N := (exactForms (𝓡∂ n) M q).comap ((smoothForms (𝓡∂ n) M q).subtype ∘ₗ
    (LinearMap.ker (extDerivLinear (𝓡∂ n) M q)).subtype)
  have hle : B.comap Z.subtype ≤ LinearMap.ker (N.mkQ ∘ₗ L) := fun η hη => by
    rw [LinearMap.ker_comp, Submodule.mem_comap, Submodule.ker_mkQ]
    show η.1 ∈ exactForms (𝓡∂ n) M q
    cases q with
    | zero => exact funext fun x => hη x (mem_univ x)
    | succ l =>
      obtain ⟨α, hα, hαd⟩ := hη
      exact ⟨⟨α, isSmoothForm_of_forall_contDiffWithinAt fun x => (hα x (mem_univ x)).1⟩,
        funext fun x => hαd x (mem_univ x)⟩
  exact Module.Finite.of_surjective ((B.comap Z.subtype).liftQ (N.mkQ ∘ₗ L) hle) fun y => by
    obtain ⟨z, rfl⟩ := N.mkQ_surjective y
    obtain ⟨η, rfl⟩ := hL z
    exact ⟨Submodule.Quotient.mk η, rfl⟩

end Manifold.LocalCohomology
