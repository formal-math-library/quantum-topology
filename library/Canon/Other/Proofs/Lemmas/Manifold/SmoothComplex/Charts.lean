import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Perturb
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Piecewise-linear charts of a smooth complex

Where the image of a smooth complex is a neighbourhood, the space of the complex is a
piecewise-linear 3-manifold: the secant map of a smooth chart is a piecewise-linear chart.
-/

open Set Filter Geometry Topology
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {K : SimplicialComplex ℝ E} {h : E → M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A chart, read in the coordinate space. -/
noncomputable def coordChart (p : M) : OpenPartialHomeomorph M (Fin 3 → ℝ) :=
  (chartAt (EuclideanSpace ℝ (Fin 3)) p).transHomeomorph
    (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph

/-- The chart read in the coordinate space is smooth. -/
theorem contMDiffOn_coordChart (p : M) :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (coordChart p) (coordChart p).source :=
  (EuclideanSpace.equiv (Fin 3) ℝ).contDiff.contMDiff.comp_contMDiffOn contMDiffOn_chart

/-- The inverse of the chart read in the coordinate space is smooth. -/
theorem contMDiffOn_coordChart_symm (p : M) :
    ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) ∞ (coordChart p).symm (coordChart p).target := by
  refine contMDiffOn_chart_symm.comp
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contMDiff.contMDiffOn fun y hy ↦ ?_
  simpa [coordChart] using hy

omit [IsManifold (𝓡 3) ∞ M] in
/-- A point lies in the domain of its chart. -/
theorem mem_coordChart_source (p : M) : p ∈ (coordChart p).source := by
  simp [coordChart]

/-- A point of a smooth complex whose image is interior to the image has a piecewise-linear chart
in the space. -/
theorem IsSmoothComplex.exists_plChart [T2Space M] (hh : IsSmoothComplex K h) {x : E}
    (hxK : x ∈ K.space) (hx : h x ∈ interior (h '' K.space)) :
    ∃ U f, IsPLChartOn 3 K.space U f ∧ x ∈ U := by
  classical
  set φ := coordChart (h x)
  have hxs : h x ∈ φ.source := mem_coordChart_source _
  set Q := φ '' (φ.source ∩ interior (h '' K.space))
  have hQ : IsOpen Q :=
    φ.isOpen_image_of_subset_source (φ.open_source.inter isOpen_interior) inter_subset_left
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hQ.mem_nhds (mem_image_of_mem φ ⟨hxs, hx⟩))
  let β : ContDiffBump (φ (h x)) := ⟨r / 2, r, by positivity, by linarith⟩
  have hβQ : tsupport β ⊆ Q := β.tsupport_eq ▸ hball
  obtain ⟨N, e, he⟩ := exists_isVertexNumbering hh.finite
  obtain ⟨n, Ψ, -, hΨ, -⟩ := (hh.eventually_exists_perturbation (contMDiffOn_coordChart _)
    (contMDiffOn_coordChart_symm _) he β.contDiff β.hasCompactSupport hβQ zero_lt_one).exists
  -- the part where the cut-off is one
  set P := φ.source ∩ φ ⁻¹' Metric.ball (φ (h x)) (r / 2) ∩ interior (h '' K.space)
  have hP : IsOpen P :=
    (φ.continuousOn.isOpen_inter_preimage φ.open_source Metric.isOpen_ball).inter isOpen_interior
  obtain ⟨U, hU, hUeq⟩ := continuousOn_iff'.1 hh.continuousOn P hP
  have hmemU : ∀ y, y ∈ K.space ∩ U ↔ y ∈ K.space ∧ h y ∈ P := fun y ↦
    ⟨fun hy ↦ ⟨hy.1, (hUeq.superset ⟨hy.2, hy.1⟩).1⟩,
      fun hy ↦ ⟨hy.1, (hUeq.subset ⟨hy.2, hy.1⟩).1⟩⟩
  let c : Fin 3 → ℝ := fun _ ↦ r / 2 + 2 - φ (h x) 0
  let τ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) := Homeomorph.addRight c
  set su := secantMap K e n (φ ∘ h)
  have hval : ∀ y ∈ K.space, h y ∈ P → φ (Ψ (h y)) = su y := fun y hy hyP ↦ by
    have h1 : β (φ (h y)) = 1 := β.one_of_mem_closedBall (Metric.ball_subset_closedBall hyP.1.2)
    rw [(hΨ _ hyP.1.1).2.1, h1, hh.injOn.leftInvOn_invFunOn hy, one_smul, add_sub_cancel]
  let f : E → Fin 3 → ℝ := fun y ↦ τ (su y)
  have hf : ∀ y ∈ K.space ∩ U, f y = τ (φ (Ψ (h y))) := fun y hy ↦ by
    rw [hval y hy.1 ((hmemU y).1 hy).2]
  refine ⟨U, f, ⟨hU, ?_, ?_, ?_⟩, ((hmemU x).2 ⟨hxK, ⟨hxs, Metric.mem_ball_self
    (by positivity)⟩, hx⟩).2⟩
  · have hsu := ((isPiecewiseAffineOn_continuousAffineMap
      (ContinuousAffineMap.id ℝ (Fin 3 → ℝ) + ContinuousAffineMap.const ℝ (Fin 3 → ℝ) c) univ).comp
      (isPiecewiseAffineOn_secantMap (n := n) he hh.finite (φ ∘ h)) (mapsTo_univ _ _)).mono
        (inter_subset_left (t := U))
    exact hsu.congr fun y _ ↦ by simp [f, τ, su]
  · -- the inverse is continuous
    let g : (Fin 3 → ℝ) → E := fun q ↦ Function.invFunOn h K.space (Ψ.symm (φ.symm (τ.symm q)))
    have hcodc : Continuous fun v : (K.space ∩ U : Set E) ↦
        (⟨f v, mem_image_of_mem f v.2⟩ : f '' (K.space ∩ U)) :=
      (continuousOn_iff_continuous_domRestrict.1 (((τ.continuous.comp_continuousOn
        (isPiecewiseAffineOn_secantMap (n := n) he hh.finite (φ ∘ h)).1)).mono
          inter_subset_left)).subtype_mk _
    have hmem : ∀ q : f '' (K.space ∩ U),
        τ.symm q.1 ∈ φ.target ∧ Ψ.symm (φ.symm (τ.symm q.1)) ∈ h '' K.space := by
      rintro ⟨_, y, hy, rfl⟩
      have hy' := (hΨ _ ((hmemU y).1 hy).2.1.1).1
      refine ⟨?_, y, hy.1, ?_⟩
      · change τ.symm (f y) ∈ φ.target
        rw [hf y hy, Homeomorph.symm_apply_apply]
        exact φ.map_source hy'
      · change h y = Ψ.symm (φ.symm (τ.symm (f y)))
        rw [hf y hy, Homeomorph.symm_apply_apply, φ.left_inv hy', Homeomorph.symm_apply_apply]
    have hg : Continuous fun q : f '' (K.space ∩ U) ↦ g q.1 :=
      (continuousOn_invFunOn hh.isCompact_space hh.continuousOn hh.injOn).comp_continuous
        (Ψ.symm.continuous.comp (φ.continuousOn_symm.comp_continuous
          (τ.symm.continuous.comp continuous_subtype_val) fun q ↦ (hmem q).1))
        fun q ↦ (hmem q).2
    refine IsEmbedding.subtypeVal.comp (IsEmbedding.of_comp hcodc hg ?_)
    convert (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : (K.space ∩ U : Set E) → E))
    funext v
    have hv := ((hmemU v.1).1 v.2).2
    change Function.invFunOn h K.space (Ψ.symm (φ.symm (τ.symm (f v)))) = v
    rw [hf _ v.2, Homeomorph.symm_apply_apply, φ.left_inv (hΨ _ hv.1.1).1,
      Homeomorph.symm_apply_apply, hh.injOn.leftInvOn_invFunOn v.2.1]
  · refine ⟨τ '' (φ '' (Ψ '' P)), τ.isOpenMap _ (φ.isOpen_image_of_subset_source
      (Ψ.isOpenMap _ hP) ?_), ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact (hΨ p hp.1.1).1
    ext q
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hyP := ((hmemU y).1 hy).2
      refine ⟨⟨_, ⟨_, ⟨h y, hyP, rfl⟩, rfl⟩, (hf y hy).symm⟩, ?_⟩
      have h1 : ‖φ (Ψ (h y)) - φ (h x)‖ ≤ 1 + r / 2 := by
        have h2 := (hΨ _ hyP.1.1).2.2
        have h3 : ‖φ (h y) - φ (h x)‖ ≤ r / 2 := by
          rw [← dist_eq_norm]; exact le_of_lt (Metric.mem_ball.1 hyP.1.2)
        linarith [norm_sub_le_norm_sub_add_norm_sub (φ (Ψ (h y))) (φ (h y)) (φ (h x))]
      have h4 := (abs_le.1 ((norm_le_pi_norm (φ (Ψ (h y)) - φ (h x)) 0).trans h1)).1
      rw [Pi.sub_apply] at h4
      show 0 ≤ f y 0
      rw [hf y hy]
      show 0 ≤ φ (Ψ (h y)) 0 + (r / 2 + 2 - φ (h x) 0)
      linarith
    · rintro ⟨⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩, -⟩
      obtain ⟨y, hy, rfl⟩ := interior_subset hp.2
      exact ⟨y, (hmemU y).2 ⟨hy, hp⟩, hf y ((hmemU y).2 ⟨hy, hp⟩)⟩

end Canon
