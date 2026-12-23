/-
Charts along the strands of immersed loops, and their crossings.
-/
import Canon.Lemmas.SharedLemmasB.CurveDiagramPoints
import Canon.Lemmas.MarkedSurface.Moves.TransverseFamily
import Canon.Lemmas.MarkedSurface.ResolutionCharts
import Canon.QuantumTrace.SLn.Monodromy

/-!
# Crossings of loops

An immersed loop runs along a line of a chart near each of its points, and along two axes near a
transverse double point.

* `MarkedSurface.exists_pair_chart_of_contMDiff`, `MarkedSurface.exists_chart_of_contDiff`: these
  charts for a smooth loop of a surface, and for a closed curve of the plane.
* `MarkedSurface.exists_chart_of_val`: the charts in an open part of a surface.
* `MarkedSurface.eq_or_eq_of_exists_chart`: no point is passed three times.
* `MarkedSurface.isCrossing_of_exists_chart`: the double points are crossings.
* `MarkedSurface.planarAt_line_of_exists_chart`: at the other points the image is a line.
-/

open Set Topology Filter
open scoped Manifold ContDiff

namespace MarkedSurface

/-- Being near a point of the circle is being a short real number away from it. -/
theorem eventually_nhds_circle {p : AddCircle (1 : ℝ) → Prop} {s : AddCircle (1 : ℝ)} :
    (∀ᶠ θ in 𝓝 s, p θ) ↔ ∀ᶠ r : ℝ in 𝓝 0, p (s + r) := by
  have h := ((Homeomorph.addLeft s).isOpenMap.comp
    (QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples (1 : ℝ)))).map_nhds_eq
    (x := (0 : ℝ)) (by fun_prop)
  rw [show ((Homeomorph.addLeft s) ∘ QuotientAddGroup.mk) (0 : ℝ) = s from add_zero s] at h
  rw [← h, eventually_map]
  rfl

section Image

variable {X : Type*} [TopologicalSpace X] {α : C(AddCircle (1 : ℝ), X)}

/-- The charts along the strands of a loop that passes no point three times, from a chart for every
two strands through a point. -/
theorem exists_chart_of_pairs (h : ∀ r s t, α r = α s → α s = α t → r = s ∨ s = t ∨ r = t)
    (h' : ∀ s t, α s = α t → ∃ e : OpenPartialHomeomorph X ℂ,
      (∀ᶠ r : ℝ in 𝓝 0, α (s + r) ∈ e.source ∧ e (α (s + r)) = r) ∧
        (s ≠ t → ∀ᶠ r : ℝ in 𝓝 0, e (α (t + r)) = r * Complex.I)) (s : AddCircle (1 : ℝ)) :
    ∃ e : OpenPartialHomeomorph X ℂ, (∀ᶠ r : ℝ in 𝓝 0, α (s + r) ∈ e.source ∧ e (α (s + r)) = r) ∧
      ∀ t ≠ s, α t = α s → ∀ᶠ r : ℝ in 𝓝 0, e (α (t + r)) = r * Complex.I := by
  by_cases hs : ∃ t ≠ s, α t = α s
  · obtain ⟨t, hts, ht⟩ := hs
    obtain ⟨e, h1, h2⟩ := h' s t ht.symm
    refine ⟨e, h1, fun t' hts' ht' => ?_⟩
    rcases h t' s t ht' ht.symm with h3 | h3 | h3
    exacts [absurd h3 hts', absurd h3.symm hts, h3 ▸ h2 hts.symm]
  · push Not at hs
    obtain ⟨e, h1, -⟩ := h' s s rfl
    exact ⟨e, h1, fun t hts ht => absurd ht (hs t hts)⟩

variable (h : ∀ s, ∃ e : OpenPartialHomeomorph X ℂ,
  (∀ᶠ r : ℝ in 𝓝 0, α (s + r) ∈ e.source ∧ e (α (s + r)) = r) ∧
    ∀ t ≠ s, α t = α s → ∀ᶠ r : ℝ in 𝓝 0, e (α (t + r)) = r * Complex.I)

/-- The charts along the strands of a loop in an open part of a surface. -/
theorem exists_chart_of_val {U : Set X} (hU : IsOpen U) {α : C(AddCircle (1 : ℝ), U)}
    (h : ∀ s, ∃ e : OpenPartialHomeomorph X ℂ,
      (∀ᶠ r : ℝ in 𝓝 0, (α (s + r) : X) ∈ e.source ∧ e (α (s + r)) = r) ∧
        ∀ t ≠ s, (α t : X) = α s → ∀ᶠ r : ℝ in 𝓝 0, e (α (t + r)) = r * Complex.I)
    (s : AddCircle (1 : ℝ)) : ∃ e : OpenPartialHomeomorph U ℂ,
      (∀ᶠ r : ℝ in 𝓝 0, α (s + r) ∈ e.source ∧ e (α (s + r)) = r) ∧
        ∀ t ≠ s, α t = α s → ∀ᶠ r : ℝ in 𝓝 0, e (α (t + r)) = r * Complex.I := by
  obtain ⟨e, h1, h2⟩ := h s
  exact ⟨(TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe ⟨U, hU⟩ ⟨α s⟩).trans e,
    h1.mono fun r hr => ⟨⟨mem_univ _, hr.1⟩, hr.2⟩, fun t hts ht => h2 t hts (congrArg _ ht)⟩

include h in
/-- An immersed loop with simple transverse crossings passes no point three times. -/
theorem eq_or_eq_of_exists_chart {r s t : AddCircle (1 : ℝ)} (hrs : α r = α s) (hst : α s = α t) :
    r = s ∨ s = t ∨ r = t := by
  by_contra! hne
  -- two strands along the imaginary axis of a chart agree
  obtain ⟨e, h1, h2⟩ := h s
  obtain ⟨e', h3, h4⟩ := h r
  have hmem : ∀ t, α t = α s → ∀ᶠ u : ℝ in 𝓝 0, α (t + u) ∈ e.source := fun t ht => by
    have h0 := h1.self_of_nhds.1
    rw [AddCircle.coe_zero, add_zero] at h0
    exact eventually_nhds_circle.1 (α.continuous.continuousAt.eventually
      (e.open_source.mem_nhds (ht ▸ h0)))
  obtain ⟨u, hu, hu0⟩ := (((((h2 r hne.1 hrs).and (h2 t hne.2.1.symm hst.symm)).and
    ((hmem r hrs).and (hmem t hst.symm))).and (h3.and (h4 t hne.2.2.symm (hst.symm.trans
      hrs.symm)))).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin : {0}ᶜ ∈ 𝓝[≠] (0 : ℝ))).exists
  obtain ⟨⟨⟨h5, h6⟩, h7, h8⟩, ⟨-, h9⟩, h10⟩ := hu
  have h11 := e.injOn h7 h8 (h5.trans h6.symm)
  rw [h11, h10] at h9
  exact hu0 (by simpa using congrArg Complex.re h9.symm)

variable [T2Space X]

/-- The image of a loop has near a point the shape `A`, if each of the strands through the point
lies in `A` and the strands cover `A`. -/
theorem planarAt_range {A : Set ℂ} {s : AddCircle (1 : ℝ)} {e : OpenPartialHomeomorph X ℂ}
    (hs : α s ∈ e.source) (h0 : e (α s) = 0)
    (hA : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ A → ∃ r, α r ∈ e.source ∧ e (α r) = z)
    (hα : ∀ t, α t = α s → ∀ᶠ r in 𝓝 t, e (α r) ∈ A) : PlanarAt (range α) (α s) A := by
  have h1 : PlanarAt (e.source ∩ e ⁻¹' A) (α s) A :=
    ⟨e, hs, h0, (image_inter_source_eq_iff e).2 fun q hq => and_iff_right hq⟩
  have h2 := e.continuousAt hs
  rw [ContinuousAt, h0] at h2
  refine h1.congr_of_eventually ?_
  filter_upwards [e.open_source.mem_nhds hs, h2.eventually hA,
    α.continuous.isClosedMap.eventually_nhds_fiber (α s) hα] with q hq h3 h4
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨r, hr, hrq⟩ := h3 h.2
    exact ⟨r, e.injOn hr hq hrq⟩
  · rintro ⟨r, rfl⟩
    exact ⟨hq, h4 r rfl⟩

include h

/-- A point that an immersed loop passes twice is a crossing. -/
theorem isCrossing_of_exists_chart {s t : AddCircle (1 : ℝ)} (hts : t ≠ s) (ht : α t = α s) :
    IsCrossing ∅ (range α) (α s) := by
  obtain ⟨e, h1, h2⟩ := h s
  replace h2 := h2 t hts ht
  have h0 := h1.self_of_nhds
  rw [AddCircle.coe_zero, add_zero] at h0
  have h3 : ∀ᶠ r : ℝ in 𝓝 0, α (t + r) ∈ e.source :=
    eventually_nhds_circle.1 (α.continuous.continuousAt.eventually
      (e.open_source.mem_nhds (ht ▸ h0.1)))
  refine ⟨mem_range_self s, notMem_empty _, planarAt_range h0.1 (by simpa using h0.2) ?_ ?_⟩
  · filter_upwards [(Complex.continuous_re.tendsto 0).eventually h1,
      (Complex.continuous_im.tendsto 0).eventually (h3.and h2)] with z hz1 hz2 hz
    rcases hz with hz | hz
    · exact ⟨_, hz2.1, hz2.2.trans (Complex.ext (by simp [hz]) (by simp))⟩
    · exact ⟨_, hz1.1, hz1.2.trans (Complex.ext (by simp) (by simp [hz]))⟩
  · intro r hr
    rcases eq_or_eq_of_exists_chart h hr ht.symm with rfl | h4 | rfl
    · exact eventually_nhds_circle.2 (h1.mono fun r hr => Or.inr (by rw [hr.2, Complex.ofReal_im]))
    · exact absurd h4.symm hts
    · exact eventually_nhds_circle.2 (h2.mono fun r hr => Or.inl (by simp [hr]))

/-- Near a point that an immersed loop passes once its image is a line. -/
theorem planarAt_line_of_exists_chart {s : AddCircle (1 : ℝ)} (hs : ∀ t, α t = α s → t = s) :
    PlanarAt (range α) (α s) {z : ℂ | z.im = 0} := by
  obtain ⟨e, h1, -⟩ := h s
  have h0 := h1.self_of_nhds
  rw [AddCircle.coe_zero, add_zero] at h0
  refine planarAt_range h0.1 (by simpa using h0.2) ?_ fun t ht => ?_
  · filter_upwards [(Complex.continuous_re.tendsto 0).eventually h1] with z hz1 hz
    exact ⟨_, hz1.1, hz1.2.trans (Complex.ext (by simp) (by simpa using hz.symm))⟩
  · rw [hs t ht]
    exact eventually_nhds_circle.2 (h1.mono fun r hr => by simp [hr.2])

end Image

section Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- A smooth curve inside a surface runs, at a time with velocity, along the first axis of a
chart. -/
theorem exists_axis {γ : ℝ → S} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ) {s : ℝ}
    (hp : (𝓡∂ 2).IsInteriorPoint (γ s))
    (hv : (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ s (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ≠ 0) :
    ∃ e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)),
      ∀ᶠ τ in 𝓝 (0 : ℝ), γ (s + τ) ∈ e.source ∧ e (γ (s + τ)) = !₂[τ, 0] := by
  obtain ⟨ε, hε, h1, h2, h3⟩ := SharedLemmasB.CurveDiagramPoints.exists_contDiffOn_extChartAt
    isOpen_univ hγ.contMDiffOn (mem_univ s)
  set v : EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ s (1 : ℝ)
  have h4 : deriv (fun τ : ℝ => τ • (!₂[-v 1, v 0] : EuclideanSpace ℝ (Fin 2))) 0 =
      !₂[-v 1, v 0] := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const (!₂[-v 1, v 0] : EuclideanSpace ℝ (Fin 2))).deriv
    rwa [one_smul] at this
  obtain ⟨e, δ, hδ, hδε, -, he⟩ := Skein.SurfaceDiagram.exists_isSmoothChart_of_transversal hp hε h1
    (β := fun τ : ℝ => τ • (!₂[-v 1, v 0] : EuclideanSpace ℝ (Fin 2)))
    (contDiff_id.smul contDiff_const).contDiffOn (by rw [add_zero]) (zero_smul ℝ _)
    (by rw [h3, h4]; exact Diagram.MarkedDiagram.linearIndependent_rotate hv)
  refine ⟨e, Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun τ hτ => ?_⟩⟩
  rw [dist_zero_right, Real.norm_eq_abs] at hτ
  exact he _ (h2 τ ⟨by linarith [(abs_lt.1 hτ).1], (abs_lt.1 hτ).2.trans_le hδε⟩) τ 0 hτ
    (by simpa using hδ) (by simp)

/-- A chart along two strands of a smooth loop through a point inside a surface, if it has a
velocity there, and independent velocities if the strands are different. -/
theorem exists_pair_chart_of_contMDiff {α : C(AddCircle (1 : ℝ), S)}
    (hα : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun t : ℝ => α t) {s t : ℝ} (hi : α s ∈ (𝓡∂ 2).interior S)
    (h0 : Surface.loopVelocity (𝓡∂ 2) α s ≠ 0) (h : (s : AddCircle (1 : ℝ)) ≠ t →
      LinearIndependent ℝ ![Surface.loopVelocity (𝓡∂ 2) α s, Surface.loopVelocity (𝓡∂ 2) α t])
    (hst : α s = α t) : ∃ e : OpenPartialHomeomorph S ℂ,
      (∀ᶠ r : ℝ in 𝓝 0, α (s + r) ∈ e.source ∧ e (α (s + r)) = r) ∧
        ((s : AddCircle (1 : ℝ)) ≠ t → ∀ᶠ r : ℝ in 𝓝 0, e (α (t + r)) = r * Complex.I) := by
  have h1 : ∀ τ : ℝ, Checks.ImmersedDiagram.toComplex !₂[τ, 0] = τ := fun τ => Complex.ext
    (by simp [Checks.ImmersedDiagram.re_toComplex]) (by simp [Checks.ImmersedDiagram.im_toComplex])
  by_cases hne : (s : AddCircle (1 : ℝ)) = t
  · obtain ⟨e, he⟩ := exists_axis hα hi h0
    exact ⟨e.transHomeomorph Checks.ImmersedDiagram.toComplex, he.mono fun τ hτ => ⟨hτ.1,
      (congrArg Checks.ImmersedDiagram.toComplex hτ.2).trans (h1 τ)⟩, fun h' => absurd hne h'⟩
  · obtain ⟨e, -, h2, h3⟩ := SharedLemmasB.CurveDiagramPoints.exists_axes isOpen_univ isOpen_univ
      hα.contMDiffOn hα.contMDiffOn (mem_univ s) (mem_univ t) hst.symm hi (h hne)
    exact ⟨e.transHomeomorph Checks.ImmersedDiagram.toComplex, h2.mono fun τ hτ =>
      ⟨hτ.1, (congrArg Checks.ImmersedDiagram.toComplex hτ.2).trans (h1 τ)⟩, fun _ =>
      h3.mono fun τ hτ => (congrArg Checks.ImmersedDiagram.toComplex hτ.2).trans (Complex.ext
        (by simp [Checks.ImmersedDiagram.re_toComplex])
        (by simp [Checks.ImmersedDiagram.im_toComplex]))⟩

end Surface

/-- The charts along the strands of a smooth closed curve of the plane that has a velocity at each
time, independent velocities at each double point, and no triple points. -/
theorem exists_chart_of_contDiff {α : C(AddCircle (1 : ℝ), ℂ)} {v : ℝ → ℂ}
    (hα : ContDiff ℝ 1 fun t : ℝ => α t) (hv : ∀ t : ℝ, HasDerivAt (fun t : ℝ => α t) (v t) t)
    (h0 : ∀ t, v t ≠ 0) (h1 : ∀ r s t, α r = α s → α s = α t → r = s ∨ s = t ∨ r = t)
    (h : ∀ s t : ℝ, (s : AddCircle (1 : ℝ)) ≠ t → α s = α t →
      (v s * (starRingEnd ℂ) (v t)).im ≠ 0) (s : AddCircle (1 : ℝ)) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, (∀ᶠ r : ℝ in 𝓝 0, α (s + r) ∈ e.source ∧ e (α (s + r)) = r) ∧
      ∀ t ≠ s, α t = α s → ∀ᶠ r : ℝ in 𝓝 0, e (α (t + r)) = r * Complex.I := by
  refine exists_chart_of_pairs h1 (fun s t hst => ?_) s
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective s
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
  have hd : ∀ s : ℝ, HasStrictDerivAt (fun τ : ℝ => α ((s : AddCircle (1 : ℝ)) + τ)) (v s) 0 :=
    fun s => by
      have h3 := (hα.contDiffAt (x := s + 0)).hasStrictDerivAt' (by rw [add_zero]; exact hv s)
        one_ne_zero
      have h4 := h3.scomp (0 : ℝ) ((hasStrictDerivAt_id (0 : ℝ)).const_add s)
      rw [one_smul] at h4
      exact h4
  -- the chart in which the curve and a second curve through the point are the axes
  have key : ∀ {β : ℝ → ℂ} {b : ℂ}, HasStrictDerivAt β b 0 → β 0 = α s →
      (v s * (starRingEnd ℂ) b).im ≠ 0 → ∃ e : OpenPartialHomeomorph ℂ ℂ,
        (∀ᶠ r : ℝ in 𝓝 0, α (s + r) ∈ e.source ∧ e (α (s + r)) = r) ∧
          ∀ᶠ r : ℝ in 𝓝 0, e (β r) = r * Complex.I := fun {β b} hβ hβ0 hb => by
    obtain ⟨e, he0, he⟩ := exists_parametrisation_of_transverse (α s) (hd s) hβ hb
    have h3 := e.open_source.mem_nhds he0
    have h4 : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝 0) (𝓝 0) :=
      Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero
    have h5 : Tendsto (fun r : ℝ => (r : ℂ) * Complex.I) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) 0 0 (by simp)
    refine ⟨e.symm, (h4.eventually h3).mono fun r hr => ?_, (h5.eventually h3).mono fun r hr => ?_⟩
    · have h6 : e r = α (s + r) := by simp [he, hβ0]
      rw [← h6]
      exact ⟨e.map_source hr, e.left_inv hr⟩
    · have h6 : e (r * Complex.I) = β r := by simp [he]
      rw [← h6]
      exact e.left_inv hr
  by_cases hne : (s : AddCircle (1 : ℝ)) = t
  · obtain ⟨e, he, -⟩ := key (β := fun r => α s + r * (Complex.I * v s)) (b := Complex.I * v s)
      (by simpa using (Complex.ofRealCLM.hasStrictDerivAt.mul_const
        (Complex.I * v s)).const_add (α s)) (by simp) (by
        rw [map_mul, Complex.conj_I, mul_left_comm, Complex.mul_conj]
        simp [h0])
    exact ⟨e, he, fun h' => absurd hne h'⟩
  · obtain ⟨e, he, he'⟩ := key (hd t) (by simpa using hst.symm) (h s t hne hst)
    exact ⟨e, he, fun _ => he'⟩

end MarkedSurface
