import Canon.Other.Proofs.Lemmas.Analysis.HalfPlaneInverse
import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.Coordinates

/-!
# Coordinates along a boundary ideal arc

Near the open part of a boundary ideal arc there are smooth functions `(σ, τ)`, `σ` being the logit
of the parameter along the arc and `τ ≥ 0` vanishing only on the boundary, with bijective
differentials on the arc. About each of its points they have a smooth inverse on a half disc.

## Main results

* `Canon.IdealArc.exists_coordinates_boundary`
* `Canon.MarkedSurface.exists_localInverse_boundary`
-/

noncomputable section

open Set Filter Topology Metric Module Function
open scoped Manifold ContDiff

namespace Canon

namespace MarkedSurface

variable {S : MarkedSurface}

/-- In every chart a point with vanishing first coordinate lies on the boundary. -/
lemma mem_boundary_of_extChartAt_zero {p y : S.carrier} (hy : y ∈ (extChartAt (𝓡∂ 2) p).source)
    (h : extChartAt (𝓡∂ 2) p y 0 = 0) : y ∈ S.boundary := by
  have hsrc : y ∈ (chartAt (EuclideanHalfSpace 2) p).source := by simpa using hy
  refine (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint y).2 fun hi => ?_
  rw [(𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas _ p) hsrc] at hi
  have hmem := interior_mono (show ((chartAt (EuclideanHalfSpace 2) p).extend (𝓡∂ 2)).target ⊆
    range (𝓡∂ 2) by rw [OpenPartialHomeomorph.extend_target]; exact inter_subset_right) hi
  rw [interior_range_modelWithCornersEuclideanHalfSpace] at hmem
  exact (show 0 < extChartAt (𝓡∂ 2) p y 0 from hmem).ne' h

/-- At a boundary point, changes of charts keep vectors pointing inwards. -/
lemma tangentCoordChange_inward {x y : S.carrier} (hb : x ∈ S.boundary)
    (hy : x ∈ (extChartAt (𝓡∂ 2) y).source) {w : EuclideanSpace ℝ (Fin 2)} (hw : 0 < w 0) :
    0 < tangentCoordChange (𝓡∂ 2) x y x w 0 := by
  set A := tangentCoordChange (𝓡∂ 2) x y x
  have hx := mem_extChartAt_source (I := 𝓡∂ 2) x
  set e := extChartAt (𝓡∂ 2) x
  set e' := extChartAt (𝓡∂ 2) y
  set z₀ := e x
  have hz₀ : z₀ 0 = 0 := extChartAt_boundary_zero hx hb
  have hd : HasFDerivWithinAt (fun z => e' (e.symm z) 0)
      ((EuclideanSpace.proj (0 : Fin 2)).comp A) (range (𝓡∂ 2)) z₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasFDerivWithinAt z₀
      (hasFDerivWithinAt_tangentCoordChange ⟨hx, hy⟩)
  have hmin : IsLocalMinOn (fun z => e' (e.symm z) 0) (range (𝓡∂ 2)) z₀ := by
    refine Eventually.of_forall fun z => ?_
    show e' (e.symm z₀) 0 ≤ e' (e.symm z) 0
    rw [e.left_inv hx, extChartAt_boundary_zero hy hb]
    have hz : e' (e.symm z) ∈ range (𝓡∂ 2) := ⟨chartAt (EuclideanHalfSpace 2) y (e.symm z), rfl⟩
    rwa [range_modelWithCornersEuclideanHalfSpace] at hz
  have hnn : ∀ v : EuclideanSpace ℝ (Fin 2), 0 ≤ v 0 → 0 ≤ A v 0 := fun v hv => by
    refine hmin.hasFDerivWithinAt_nonneg hd (mem_posTangentConeAt_of_segment_subset ?_)
    intro z hz
    obtain ⟨a, b, ha, hb', hab, rfl⟩ := hz
    rw [range_modelWithCornersEuclideanHalfSpace]
    show 0 ≤ (a • z₀ + b • (z₀ + v)) 0
    simp [hz₀]
    positivity
  refine (hnn w hw.le).lt_of_ne fun h => ?_
  have hall : ∀ v, A v 0 = 0 := fun v => by
    set u := v - (v 0 / w 0) • w
    have hu : u 0 = 0 := by simp [u]; field_simp; ring
    have h1 := hnn u hu.ge
    have h2 := hnn (-u) (by simp [hu])
    have h3 : A u 0 = 0 := le_antisymm (by simpa using h2) h1
    simpa [u, ← h] using h3
  have hyc : x ∈ (chartAt (EuclideanHalfSpace 2) y).source := by simpa [e'] using hy
  have := hall (tangentCoordChange (𝓡∂ 2) y x x (EuclideanSpace.single 0 1))
  rw [show A _ = _ from tangentCoordChange_symm (mem_chart_source _ _) hyc _] at this
  simp at this

/-- A smooth map to the closed upper half plane that carries only the boundary to the axis has,
at a boundary point with bijective differential, a smooth inverse on a half disc. -/
theorem exists_localInverse_boundary {Φ : S.carrier → ℝ × ℝ} {W : Set S.carrier} (hW : IsOpen W)
    (hΦ : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ Φ W)
    (hedge : ∀ y ∈ W, 0 ≤ (Φ y).2 ∧ ((Φ y).2 = 0 ↔ y ∈ S.boundary)) {x : S.carrier} (hx : x ∈ W)
    (hb : x ∈ S.boundary) (hd : Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) Φ x)) :
    ∃ (U : Set S.carrier) (O : Set (ℝ × ℝ)) (g : ℝ × ℝ → S.carrier),
      IsOpen U ∧ x ∈ U ∧ U ⊆ W ∧ IsOpen O ∧ MapsTo Φ U O ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ g (O ∩ {p | 0 ≤ p.2}) ∧ (∀ u ∈ U, g (Φ u) = u) ∧
      ∀ p ∈ O ∩ {p | 0 ≤ p.2}, g p ∈ W ∧ Φ (g p) = p := by
  set e := extChartAt (𝓡∂ 2) x
  have hxe : x ∈ e.source := mem_extChartAt_source x
  set H : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 ≤ z 0}
  have hR : range (𝓡∂ 2) = H := range_modelWithCornersEuclideanHalfSpace 2
  have hpre : e.target ∩ e.symm ⁻¹' W ∈ 𝓝[H] (e x) := by
    rw [← hR]
    refine inter_mem (extChartAt_target_mem_nhdsWithin x) ?_
    exact mem_nhdsWithin_of_mem_nhds (extChartAt_preimage_mem_nhds (hW.mem_nhds hx))
  obtain ⟨N, hN, hxN, hNs⟩ := mem_nhdsWithin.1 hpre
  have hcW : ContinuousOn Φ W := hΦ.continuousOn
  set h : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := Φ ∘ e.symm
  have hs : ContDiffOn ℝ ∞ h (N ∩ H) :=
    ((hΦ.comp (contMDiffOn_extChartAt_symm x |>.mono inter_subset_left)
      inter_subset_right).mono hNs).contDiffOn
  have hedge' : ∀ z ∈ N, 0 ≤ z 0 → 0 ≤ (h z).2 ∧ ((h z).2 = 0 ↔ z 0 = 0) := fun z hz hz0 => by
    obtain ⟨hzt, hzW⟩ := hNs ⟨hz, hz0⟩
    obtain ⟨h1, h2⟩ := hedge _ hzW
    refine ⟨h1, h2.trans ⟨fun hb' => ?_, fun h0 => ?_⟩⟩
    · rw [← e.right_inv hzt]
      exact extChartAt_boundary_zero (e.map_target hzt) hb'
    · exact mem_boundary_of_extChartAt_zero (e.map_target hzt) (by rw [e.right_inv hzt]; exact h0)
  have hmd : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) Φ x = fderivWithin ℝ h H (e x) := by
    rw [((hΦ.contMDiffAt (hW.mem_nhds hx)).mdifferentiableAt (by simp)).mfderiv, ← hR]
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp]
    rfl
  obtain ⟨r, hr, δ, hδ, u, hrN, hus, hu, hinj⟩ := exists_halfPlane_inverse hN hxN
    (extChartAt_boundary_zero hxe hb) hs hedge' (hmd ▸ hd)
  set q := h (e x)
  refine ⟨(e.source ∩ e ⁻¹' ball (e x) r) ∩ (W ∩ Φ ⁻¹' ball q δ), ball q δ, e.symm ∘ u,
    ((continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
      isOpen_ball).inter (hcW.isOpen_inter_preimage hW isOpen_ball),
    ⟨⟨hxe, mem_ball_self hr⟩, hx, ?_⟩, fun y hy => hy.2.1, isOpen_ball, fun y hy => hy.2.2,
    ?_, ?_, fun p hp => ?_⟩
  · show Φ x ∈ ball q δ
    simp only [q, h, comp_apply, e.left_inv hxe]
    exact mem_ball_self hδ
  · exact ((contMDiffOn_extChartAt_symm x).mono subset_rfl).comp hus.contMDiffOn
      fun p hp => (hNs ⟨hrN (hu p hp).1.1, (hu p hp).1.2⟩).1
  · rintro y ⟨⟨hye, hyr⟩, hyW, hyq⟩
    have hyH : e y ∈ H := hR ▸ ⟨chartAt (EuclideanHalfSpace 2) x y, rfl⟩
    obtain ⟨hup, hue⟩ := hu (Φ y) ⟨hyq, (hedge y hyW).1⟩
    have he : u (Φ y) = e y := hinj hup ⟨hyr, hyH⟩ (hue.trans (by simp [h, e.left_inv hye]))
    simp only [comp_apply, he, e.left_inv hye]
  · exact ⟨(hNs ⟨hrN (hu p hp).1.1, (hu p hp).1.2⟩).2, (hu p hp).2⟩

end MarkedSurface

namespace IdealArc

variable {S : MarkedSurface} (a : IdealArc S)

/-- Along a boundary arc there are coordinates whose transversal one is non-negative, vanishes
only on the boundary and has bijective differential on the arc. -/
theorem exists_coordinates_boundary (ha : a.IsBoundary) :
    ∃ (W : Set S.carrier) (Φ : S.carrier → ℝ × ℝ), IsOpen W ∧ a.inner ⊆ W ∧
      Disjoint W S.marked ∧ ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ Φ W ∧
      (∀ y ∈ W, 0 ≤ (Φ y).2 ∧ ((Φ y).2 = 0 ↔ y ∈ S.boundary)) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, Φ (a u) = (arcLogit u, 0)) ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) Φ (a u)) := by
  obtain ⟨W, Φ, hW, haW, -, hWm, hΦ, hC, hval, hpos⟩ := a.exists_glued_coordinates
    (C := fun y => {τ | 0 ≤ τ ∧ (τ = 0 ↔ y ∈ S.boundary)})
    (fun y b hb c hc => ⟨add_nonneg hb.1 hc.1,
      (add_eq_zero_iff_of_nonneg hb.1 hc.1).trans ⟨fun h => hb.2.1 h.1,
        fun h => ⟨hb.2.2 h, hc.2.2 h⟩⟩⟩)
    (fun y r hr b hb => ⟨mul_nonneg hr.le hb.1,
      (mul_eq_zero.trans (or_iff_right hr.ne')).trans hb.2⟩)
    (D := fun _ => {w | 0 < w 0}) (V := univ) fun t ht => by
      obtain ⟨η, U, c, hU, htU, hUs, -, -, -, hlog, -, -, -, harc⟩ := a.exists_local_coordinates ht
      set e := extChartAt (𝓡∂ 2) (a t)
      let proj := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
      refine ⟨U, fun y => (arcLogit (η (Inner.inner ℝ c (e y))), proj (e y)), hU, htU,
        subset_univ _, fun y hy => (hlog y hy).prodMk_space ?_, fun y hy => ?_,
        fun u hu hux => ?_, fun u hu hux w hw => ?_⟩
      · exact (proj.contDiff.contMDiff.contMDiffAt.comp y
          (contMDiffAt_extChartAt' (by simpa [e] using hUs hy))).contMDiffWithinAt
      · have hy' : e y ∈ range (𝓡∂ 2) := ⟨chartAt (EuclideanHalfSpace 2) (a t) y, rfl⟩
        rw [range_modelWithCornersEuclideanHalfSpace] at hy'
        exact ⟨hy', fun h => MarkedSurface.mem_boundary_of_extChartAt_zero (hUs hy) h,
          fun h => MarkedSurface.extChartAt_boundary_zero (hUs hy) h⟩
      · exact Prod.ext (congrArg arcLogit (harc u hu hux).1)
          (MarkedSurface.extChartAt_boundary_zero (hUs hux) (ha ⟨u, hu, rfl⟩))
      · set Φ₀ : S.carrier → ℝ × ℝ := fun y => (arcLogit (η (Inner.inner ℝ c (e y))), proj (e y))
        have hd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) Φ₀ (a u) :=
          (((hlog _ hux).contMDiffAt (hU.mem_nhds hux)).prodMk_space
            (proj.contDiff.contMDiff.contMDiffAt.comp (a u)
              (contMDiffAt_extChartAt' (by simpa [e] using hUs hux)))).mdifferentiableAt (by simp)
        set A := tangentCoordChange (𝓡∂ 2) (a u) (a t) (a u)
        have hA : 0 < A w 0 :=
          MarkedSurface.tangentCoordChange_inward (ha ⟨u, hu, rfl⟩) (hUs hux) hw
        have h1 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e (a u) A := by
          have hxc : a u ∈ (chartAt (EuclideanHalfSpace 2) (a t)).source := by
            simpa [e] using hUs hux
          have h₁ := (mdifferentiableAt_extChartAt (I := 𝓡∂ 2) hxc).hasMFDerivAt
          rw [← TangentBundle.continuousLinearMapAt_trivializationAt hxc,
            TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hxc] at h₁
          exact h₁
        have h2 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun y => proj (e y)) (a u) (proj.comp A) :=
          proj.hasFDerivAt.hasMFDerivAt.comp (a u) h1
        set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) Φ₀ (a u)
        have h3 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun y => (Φ₀ y).2) (a u)
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp L) :=
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.hasMFDerivAt.comp (a u) hd.hasMFDerivAt
        change 0 < (L w).2
        rw [show (L w).2 = A w 0 from DFunLike.congr_fun (hasMFDerivAt_unique h3 h2) w]
        exact hA
  refine ⟨W, Φ, hW, haW, hWm, hΦ, hC, hval, fun u hu => ?_⟩
  set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) Φ (a u)
  have hv : L (a.velocity u) = (deriv arcLogit u, 0) :=
    a.mfderiv_velocity hu ((hΦ.contMDiffAt (hW.mem_nhds (haW ⟨u, hu, rfl⟩))).mdifferentiableAt
      (by simp)) (Eventually.mono (isOpen_Ioo.eventually_mem hu) fun v hv => hval v hv)
  have hdv := deriv_arcLogit_pos hu
  set w : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hw : 0 < (L w).2 := hpos u hu w (show (0 : ℝ) < w 0 by simp [w])
  have hsurj : Surjective L := fun p => by
    refine ⟨((p.1 - p.2 / (L w).2 * (L w).1) / deriv arcLogit u) • a.velocity u +
      (p.2 / (L w).2) • w, ?_⟩
    rw [map_add, map_smul, map_smul, hv]
    ext <;> simp <;> field_simp; ring
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap)
    (by simp)).2 hsurj, hsurj⟩

end IdealArc

end Canon

end
