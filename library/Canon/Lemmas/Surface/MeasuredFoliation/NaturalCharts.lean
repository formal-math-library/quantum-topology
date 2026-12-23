/-
Two transverse measured foliations of an oriented surface have natural charts.
-/
import Canon.Lemmas.Manifold.Orientation.LocalSign
import Canon.Lemmas.Manifold.PlanarChart
import Canon.Lemmas.Surface.MeasuredFoliation.Heights

/-!
# Natural charts of a transverse pair

Heights of two transverse measured foliations are the coordinates of natural charts. On an oriented
surface the charts with the right orientation differ by a sign and a translation.

## Main results

* `Surface.IsNaturalChart.exists_eq`: two natural charts.
* `Surface.exists_isNaturalChart`: natural charts exist at the points that are not singular.
-/

open Set Filter Manifold
open scoped Topology

noncomputable section

namespace Surface

variable {S : Type*} [TopologicalSpace S]

/-- The inverse of a chart as a map of the plane. -/
theorem chart_symm_plane (N : OpenPartialHomeomorph S ℂ) :
    IsOpen (planeToComplex ⁻¹' N.target) ∧
      ContinuousOn (fun v => N.symm (planeToComplex v)) (planeToComplex ⁻¹' N.target) ∧
      InjOn (fun v => N.symm (planeToComplex v)) (planeToComplex ⁻¹' N.target) :=
  ⟨N.open_target.preimage planeToComplex.continuous,
    N.continuousOn_symm.comp planeToComplex.continuous.continuousOn fun _ h => h,
    fun _ hv _ hw h => planeToComplex.injective (N.symm.injOn hv hw h)⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] {o : Manifold.Orientation (𝓡 2) S} {P : Set S}
  {F G : MeasuredFoliation P} {N N' : OpenPartialHomeomorph S ℂ} {x : S}

/-- A natural chart of the pair of measured foliations `F` and `G`: the imaginary part is a height
of `F`, the real part one of `G`, and the chart has the orientation of the surface. -/
structure IsNaturalChart (o : Manifold.Orientation (𝓡 2) S) (F G : MeasuredFoliation P)
    (N : OpenPartialHomeomorph S ℂ) : Prop where
  isHeight_im : ∀ y ∈ N.source, F.IsHeight (fun w => (N w).im) y
  isHeight_re : ∀ y ∈ N.source, G.IsHeight (fun w => (N w).re) y
  hasLocalSign : ∀ y ∈ N.source, o.HasLocalSign (fun v => N.symm (planeToComplex v))
    (planeToComplex.symm (N y)) 1

/-- The reflections `z ↦ ± conj z` as automorphisms of the plane. -/
theorem exists_reflection (ε : ℤˣ) : ∃ L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
    LinearMap.det L.toLinearEquiv.toLinearMap < 0 ∧ ∀ v, planeToComplex (L v) =
      ((ε : ℤ) : ℂ) * (starRingEnd ℂ) (planeToComplex v) := by
  have hε : ((ε : ℤ) : ℝ) ≠ 0 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  let K : ℂ ≃ₗ[ℝ] ℂ := Complex.conjLIE.toLinearEquiv.trans (LinearEquiv.smulOfNeZero ℝ ℂ _ hε)
  let P : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] ℂ := planeToComplex.toLinearEquiv
  refine ⟨(P.trans (K.trans P.symm)).toContinuousLinearEquiv, ?_, fun v => ?_⟩
  · have h1 : (P.trans (K.trans P.symm)).toLinearMap =
        P.symm.toLinearMap ∘ₗ K.toLinearMap ∘ₗ P.symm.symm.toLinearMap := rfl
    have h2 : K.toLinearMap = ((ε : ℤ) : ℝ) • Complex.conjLIE.toLinearEquiv.toLinearMap := rfl
    show LinearMap.det (P.trans (K.trans P.symm)).toLinearMap < 0
    rw [h1, LinearMap.det_conj, h2, LinearMap.det_smul, Complex.finrank_real_complex,
      Complex.det_conjLIE]
    nlinarith [sq_pos_of_ne_zero hε]
  · show planeToComplex (planeToComplex.symm (((ε : ℤ) : ℝ) • (starRingEnd ℂ) _)) = _
    rw [planeToComplex.apply_symm_apply, Complex.real_smul, Complex.ofReal_intCast]
    rfl

/-- **Two natural charts** differ by a sign and a translation. -/
theorem IsNaturalChart.exists_eq (h : IsNaturalChart o F G N) (h' : IsNaturalChart o F G N')
    (hx : x ∈ N.source) (hx' : x ∈ N'.source) :
    ∃ (ε : ℤˣ) (c : ℂ), ∀ᶠ w in 𝓝 x, N' w = ((ε : ℤ) : ℂ) * N w + c := by
  obtain ⟨ε, d, hε⟩ := (h.isHeight_im x hx).exists_eq (h'.isHeight_im x hx')
  obtain ⟨δ, d', hδ⟩ := (h.isHeight_re x hx).exists_eq (h'.isHeight_re x hx')
  rcases eq_or_ne δ ε with rfl | hne
  · refine ⟨δ, ⟨d', d⟩, ?_⟩
    filter_upwards [hε, hδ] with w h1 h2
    apply Complex.ext <;> simp [h1, h2]
  -- otherwise the change of charts would reverse the orientation
  have hδε : ((δ : ℤ) : ℝ) = -((ε : ℤ) : ℝ) := by
    rcases Int.units_eq_one_or δ with rfl | rfl <;> rcases Int.units_eq_one_or ε with rfl | rfl <;>
      simp at hne ⊢
  obtain ⟨L, hL, hLv⟩ := exists_reflection δ
  let c : ℂ := ⟨d', d⟩
  have hN : ∀ᶠ w in 𝓝 x, N' w = ((δ : ℤ) : ℂ) * (starRingEnd ℂ) (N w) + c := by
    filter_upwards [hε, hδ] with w h1 h2
    apply Complex.ext
    · simp [h2, c]
    · simp [h1, c, hδε]
  let v := planeToComplex.symm (N x)
  have hv : planeToComplex v = N x := planeToComplex.apply_symm_apply _
  have hLx : L v + planeToComplex.symm c = planeToComplex.symm (N' x) := by
    apply planeToComplex.injective
    rw [map_add, hLv, hv, hN.self_of_nhds]
    simp
  have h1 := h'.hasLocalSign x hx'
  rw [← hLx] at h1
  have h2 := Manifold.Orientation.HasLocalSign.comp_linear_add L (planeToComplex.symm c)
    (Or.inr ⟨rfl, hL⟩) h1
  have ht : Tendsto (fun u => N.symm (planeToComplex u)) (𝓝 v) (𝓝 x) := by
    have := (N.tendsto_symm hx).comp (planeToComplex.continuous.tendsto' v (N x) hv)
    exact this
  have h3 : (fun u => N'.symm (planeToComplex (L u + planeToComplex.symm c))) =ᶠ[𝓝 v]
      fun u => N.symm (planeToComplex u) := by
    filter_upwards [ht.eventually hN, ht.eventually (N'.open_source.mem_nhds hx'),
      planeToComplex.continuous.continuousAt.preimage_mem_nhds
        (N.open_target.mem_nhds (hv ▸ N.map_source hx))] with u h4 h5 h6
    rw [map_add, hLv, planeToComplex.apply_symm_apply]
    rw [N.right_inv h6] at h4
    rw [← h4, N'.left_inv h5]
  obtain ⟨ho, hc, hi⟩ := chart_symm_plane N
  have h4 := (h2.congr h3).unique ho hc hi (by
    show planeToComplex v ∈ N.target
    rw [hv]
    exact N.map_source hx) (h.hasLocalSign x hx)
  norm_num at h4

/-- A chart whose coordinates are heights near `x` and which has the right orientation there is a
natural chart near `x`. -/
theorem exists_isNaturalChart_of_isHeight (hx : x ∈ N.source)
    (him : F.IsHeight (fun w => (N w).im) x) (hre : G.IsHeight (fun w => (N w).re) x)
    (hs : o.HasLocalSign (fun v => N.symm (planeToComplex v)) (planeToComplex.symm (N x)) 1) :
    ∃ N, IsNaturalChart o F G N ∧ x ∈ N.source := by
  obtain ⟨ho, hc, hi⟩ := chart_symm_plane N
  have hs' : ∀ᶠ y in 𝓝 x, o.HasLocalSign (fun v => N.symm (planeToComplex v))
      (planeToComplex.symm (N y)) 1 :=
    (planeToComplex.symm.continuous.continuousAt.comp (N.continuousAt hx)).eventually
      (hs.eventually ho hc hi (by simpa using N.map_source hx))
  obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 (him.eventually.and (hre.eventually.and hs'))
  exact ⟨N.restrOpen W hWo, ⟨fun y hy => (hW y hy.2).1, fun y hy => (hW y hy.2).2.1,
    fun y hy => (hW y hy.2).2.2⟩, hx, hxW⟩

/-- **Natural charts exist** at the points that are not singular. -/
theorem exists_isNaturalChart (o : Manifold.Orientation (𝓡 2) S)
    (h : F.IsTransverseTo G.toSingularFoliation) (hx : x ∉ F.singular) :
    ∃ N, IsNaturalChart o F G N ∧ x ∈ N.source := by
  obtain ⟨c, hc, hcF, hcG⟩ := h.exists_chart x hx
  obtain ⟨a, ha⟩ := F.exists_isHeight hc hcF
  let c' := c.transHomeomorph (Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero)
  have hc' : ∀ w, (c' w).im = (c w).re := fun w => by
    show (Complex.I * c w).im = _
    simp
  obtain ⟨b, hb⟩ := G.exists_isHeight (c := c') hc (by simpa only [hc'] using hcG)
  simp only [hc'] at hb
  let K : ℂ ≃ₜ ℂ := Complex.equivRealProdCLM.toHomeomorph.trans
    ((b.toHomeomorph.prodCongr a.toHomeomorph).trans Complex.equivRealProdCLM.symm.toHomeomorph)
  let N := c.transHomeomorph K
  obtain ⟨ho, hNc, hi⟩ := chart_symm_plane N
  obtain ⟨s, hs⟩ := Manifold.Orientation.exists_hasLocalSign le_rfl o ho hNc hi
    (y := planeToComplex.symm (N x)) (by simpa using N.map_source (x := x) hc)
  rcases hs.eq_one_or_neg_one with rfl | rfl
  · exact exists_isNaturalChart_of_isHeight (N := N) hc ha hb hs
  -- a chart with the wrong orientation is reflected
  obtain ⟨L, hL, hLv⟩ := exists_reflection (-1)
  let R : ℂ ≃ₜ ℂ := Complex.conjLIE.toHomeomorph.trans (Homeomorph.neg ℂ)
  have hR : ∀ z, R.symm z = -(starRingEnd ℂ) z := fun z => map_neg (starRingEnd ℂ) z
  have h1 : (fun w => (N.transHomeomorph R w).im) = fun w => a (c w).im := funext fun w => by
    show (-(starRingEnd ℂ) (K (c w))).im = _
    simp [K]
  have h2 : (fun w => (N.transHomeomorph R w).re) = fun w => -b (c w).re := funext fun w => by
    show (-(starRingEnd ℂ) (K (c w))).re = _
    simp [K]
  refine exists_isNaturalChart_of_isHeight (N := N.transHomeomorph R) hc (h1 ▸ ha)
    (hb.congr (ε := -1) (d := 0) (.of_forall fun w => (congrFun h2 w).trans (by simp))) ?_
  have h3 : L (planeToComplex.symm (R (N x))) + 0 = planeToComplex.symm (N x) := by
    apply planeToComplex.injective
    rw [add_zero, hLv, planeToComplex.apply_symm_apply, planeToComplex.apply_symm_apply]
    have h3 := hR (R (N x))
    rw [R.symm_apply_apply] at h3
    exact (by simp : _ = -(starRingEnd ℂ) (R (N x))).trans h3.symm
  have h4 := Manifold.Orientation.HasLocalSign.comp_linear_add L 0 (Or.inr ⟨rfl, hL⟩) (h3 ▸ hs)
  refine h4.congr (Eventually.of_forall fun v => ?_)
  show N.symm (planeToComplex (L v + 0)) = N.symm (R.symm (planeToComplex v))
  rw [add_zero, hLv, hR]
  simp

end Surface
