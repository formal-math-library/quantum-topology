import Canon.Other.Proofs.Lemmas.Analysis.RisingSimplex
import Canon.Other.Proofs.Lemmas.Manifold.RisingField
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Basic
import Canon.Other.Proofs.Lemmas.Topology.InverseOn

/-!
# Rising on the image of a smooth complex

A function carried to a manifold by a smooth complex rises along a tangent vector when it does on
the image of each face. So a function close enough on each face, in the Lipschitz norm, to a smooth
one rises along the fields along which that one increases; and a function affine on a face rises,
on each piece lifting to the face through a smooth map, along the lifts of the directions of the
face which increase it.

## Main results

* `IsSmoothComplex.exists_eventually_risesAlong`: perturbations of a smooth function;
* `risesWithinAt_lift_face`: affine functions on a face.
-/

open Set Filter Geometry Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon

section Manifold

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {M M' : Type*} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace M']
  [ChartedSpace E' M']

/-- The differential of a smooth map is strict in the charts at the point and its image. -/
theorem hasStrictFDerivAt_extChartAt {f : M → M'} {x : M}
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f x) :
    HasStrictFDerivAt (extChartAt 𝓘(ℝ, E') (f x) ∘ f ∘ (extChartAt 𝓘(ℝ, E) x).symm)
      (show E →L[ℝ] E' from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x) (extChartAt 𝓘(ℝ, E) x x) := by
  have h := (contMDiffAt_iff.1 hf).2
  rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at h
  refine h.hasStrictFDerivAt' ?_ (by simp)
  rw [(hf.mdifferentiableAt (by simp)).mfderiv, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  exact (h.differentiableAt (by simp)).hasFDerivAt

/-- A continuous function rises along a vector if it does in each of finitely many closed sets
which cover a neighbourhood of the point and contain it. -/
theorem RisesAlong.of_closed_cover [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] {g : M → ℝ}
    {ι : Type*} [Finite ι] {x : M} {A : ι → Set M} {O : Set M} (hO : O ∈ 𝓝 x)
    (hg : ContinuousOn g O) (hA : ∀ i, IsClosed (A i)) (hcov : O ⊆ ⋃ i, A i) {w : E}
    (h : ∀ i, x ∈ A i → RisesWithinAt (g ∘ (extChartAt 𝓘(ℝ, E) x).symm) w
      ((extChartAt 𝓘(ℝ, E) x).target ∩ (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' A i)
      (extChartAt 𝓘(ℝ, E) x x)) : RisesAlong g x w := by
  set φ := extChartAt 𝓘(ℝ, E) x
  have hxs : x ∈ φ.source := mem_extChartAt_source x
  have hφO : φ.symm ⁻¹' O ∈ 𝓝 (φ x) :=
    (continuousAt_extChartAt_symm'' (φ.map_source hxs)).preimage_mem_nhds
      (by rwa [φ.left_inv hxs])
  obtain ⟨ρ, hρ, hball⟩ := nhds_basis_closedBall.mem_iff.1
    (inter_mem ((isOpen_extChartAt_target x).mem_nhds (φ.map_source hxs)) hφO)
  have hc : ContinuousOn φ.symm (closedBall (φ x) ρ) :=
    (continuousOn_extChartAt_symm x).mono fun z hz ↦ (hball hz).1
  refine RisesWithinAt.of_cover (A := fun i ↦ closedBall (φ x) ρ ∩ φ.symm ⁻¹' A i)
    (ball_mem_nhds _ hρ)
    ((hg.comp hc fun z hz ↦ (hball hz).2).mono ball_subset_closedBall)
    (fun i ↦ hc.preimage_isClosed_of_isClosed isClosed_closedBall (hA i)) ?_ fun i hi ↦ ?_
  · intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (hball (ball_subset_closedBall hz)).2)
    exact mem_iUnion.2 ⟨i, ball_subset_closedBall hz, hi⟩
  · refine (h i ?_).mono fun z hz ↦ ⟨(hball hz.1).1, hz.2⟩
    have := hi.2
    rwa [mem_preimage, φ.left_inv hxs] at this

end Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {K : SimplicialComplex ℝ E} {h : E → M}

/-- Near a point interior to the image of a smooth complex where a field increases a smooth
function, functions close enough to it in the Lipschitz norm on each face rise along the field. -/
theorem IsSmoothComplex.exists_eventually_risesAlong [T2Space M] (hh : IsSmoothComplex K h)
    {x₀ : M} (hx₀ : x₀ ∈ interior (h '' K.space)) {u : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hxU : x₀ ∈ U) (hu : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ u U) {X : M → EuclideanSpace ℝ (Fin 3)}
    (hX : ContinuousAt (fun y ↦ tangentCoordChange (𝓡 3) y x₀ y (X y)) x₀)
    (hpos : (0 : ℝ) < mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x₀ (X x₀)) :
    ∃ ε > 0, ∀ᶠ y in 𝓝 x₀, ∀ P : E → ℝ, ContinuousOn P K.space →
      (∀ s ∈ K.faces, ∀ a ∈ convexHull ℝ (s : Set E), ∀ b ∈ convexHull ℝ (s : Set E),
        |(P a - u (h a)) - (P b - u (h b))| ≤ ε * ‖a - b‖) →
      RisesAlong (P ∘ Function.invFunOn h K.space) y (X y) := by
  classical
  set φ := extChartAt (𝓡 3) x₀
  set hinv := Function.invFunOn h K.space
  have hxs : x₀ ∈ φ.source := mem_extChartAt_source x₀
  set z₀ := φ x₀
  -- the slope of the smooth function in the chart
  have hmd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) u x₀ :=
    (hu.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp)
  set L := fderiv ℝ (u ∘ φ.symm) z₀
  set w₀ := tangentCoordChange (𝓡 3) x₀ x₀ x₀ (X x₀)
  set m := L w₀
  have hm : 0 < m := hpos.trans_eq (mfderiv_eq_fderiv_chart hxs hmd (X x₀))
  have hstrict : HasStrictFDerivAt (u ∘ φ.symm) L z₀ := by
    refine ContDiffAt.hasStrictFDerivAt (n := ∞) (contMDiffAt_iff_contDiffAt.1 ?_) (by simp)
    refine ContMDiffAt.comp z₀ ?_ ((contMDiffOn_extChartAt_symm x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds (φ.map_source hxs)))
    rw [φ.left_inv hxs]
    exact hu.contMDiffAt (hU.mem_nhds hxU)
  set R := ‖w₀‖ + 1
  have hR : 1 ≤ R := by simp [R]
  obtain ⟨δ, hδ, hδu⟩ := Metric.eventually_nhds_iff.1
    (show ∀ᶠ q in 𝓝 (z₀, z₀),
        ‖(u ∘ φ.symm) q.1 - (u ∘ φ.symm) q.2 - L (q.1 - q.2)‖ ≤ m / (8 * R) * ‖q.1 - q.2‖ from
      hstrict.isLittleO.def (by positivity))
  -- the preimage and the bound on each face through it
  obtain ⟨p, hpK, hpx⟩ := interior_subset hx₀
  set C := chartAt (EuclideanSpace ℝ (Fin 3)) x₀
  have hφC : ∀ z, φ z = C z := fun z ↦ rfl
  have hev : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ s ∈ K.faces, p ∈ convexHull ℝ (s : Set E) →
      ∀ᶠ q in 𝓝 (p, p), q.1 ∈ convexHull ℝ (s : Set E) → q.2 ∈ convexHull ℝ (s : Set E) →
        c * ‖q.1 - q.2‖ ≤ ‖φ (h q.1) - φ (h q.2)‖ := by
    rw [eventually_all_finite hh.finite]
    intro s hs
    by_cases hps : p ∈ convexHull ℝ (s : Set E)
    swap
    · exact Eventually.of_forall fun _ hc ↦ absurd hc hps
    obtain ⟨c₀, hc₀, r, hr, hb⟩ := hh.exists_antilipschitz_chart (φ := C) contMDiffOn_chart
      contMDiffOn_chart_symm hs hps (by rw [hpx]; exact mem_chart_source _ x₀)
    filter_upwards [Ioc_mem_nhdsGT hc₀] with c hc _
    filter_upwards [prod_mem_nhds (ball_mem_nhds p hr) (ball_mem_nhds p hr)] with q hq h1 h2
    calc c * ‖q.1 - q.2‖ ≤ c₀ * ‖q.1 - q.2‖ := by gcongr; exact hc.2
      _ ≤ ‖φ (h q.1) - φ (h q.2)‖ := by
          simpa only [hφC] using hb q.1 ⟨h1, hq.1⟩ q.2 ⟨h2, hq.2⟩
  obtain ⟨c, hbd, hc⟩ := (hev.and eventually_mem_nhdsWithin).exists
  replace hc : 0 < c := hc
  have hbd' : ∀ᶠ q in 𝓝 (p, p), ∀ s ∈ K.faces, p ∈ convexHull ℝ (s : Set E) →
      q.1 ∈ convexHull ℝ (s : Set E) → q.2 ∈ convexHull ℝ (s : Set E) →
        c * ‖q.1 - q.2‖ ≤ ‖φ (h q.1) - φ (h q.2)‖ := by
    rw [eventually_all_finite hh.finite]
    intro s hs
    by_cases hps : p ∈ convexHull ℝ (s : Set E)
    · filter_upwards [hbd s hs hps] with q hq _ using hq
    · exact Eventually.of_forall fun _ hc ↦ absurd hc hps
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff.1 hbd'
  -- a ball in the chart all whose points come from faces at the preimage
  have : Nonempty M := ⟨x₀⟩
  have hinvc : ContinuousOn hinv (h '' K.space) :=
    continuousOn_invFunOn hh.isCompact_space hh.continuousOn hh.injOn
  have hinvp : hinv x₀ = p := by rw [← hpx]; exact hh.injOn.leftInvOn_invFunOn hpK
  have hfar : ∀ᶠ y in 𝓝 x₀, (y ∈ U ∧ y ∈ interior (h '' K.space) ∧ dist (hinv y) p < r) ∧
      ∀ s ∈ K.faces, p ∉ convexHull ℝ (s : Set E) → y ∉ h '' convexHull ℝ (s : Set E) := by
    refine Eventually.and ?_ ((eventually_all_finite hh.finite).2 fun s hs ↦ ?_)
    · have hpre := (hinvc x₀ ⟨p, hpK, hpx⟩).continuousAt (mem_interior_iff_mem_nhds.1 hx₀)
      filter_upwards [hU.mem_nhds hxU, isOpen_interior.mem_nhds hx₀,
        hpre.preimage_mem_nhds (ball_mem_nhds (hinv x₀) hr)] with y h1 h2 h3
      exact ⟨h1, h2, by rwa [mem_preimage, mem_ball, hinvp] at h3⟩
    · by_cases hps : p ∈ convexHull ℝ (s : Set E)
      · exact Eventually.of_forall fun _ hc ↦ absurd hps hc
      · have hcl : IsClosed (h '' convexHull ℝ (s : Set E)) :=
          ((s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).image_of_continuousOn
            (hh.continuousOn.mono (K.convexHull_subset_space hs))).isClosed
        filter_upwards [hcl.isOpen_compl.mem_nhds fun ⟨q, hq, hqx⟩ ↦ hps (by
          rwa [← hh.injOn (K.convexHull_subset_space hs hq) hpK (hqx.trans hpx.symm)])]
          with y hy _ using hy
  obtain ⟨ρ, hρ, hball⟩ := nhds_basis_closedBall.mem_iff.1
    (inter_mem ((isOpen_extChartAt_target x₀).mem_nhds (φ.map_source hxs))
      (inter_mem ((continuousAt_extChartAt_symm'' (φ.map_source hxs)).preimage_mem_nhds
          (by rwa [φ.left_inv hxs] : _ ∈ 𝓝 (φ.symm z₀))) (ball_mem_nhds z₀ hδ)))
  have hc' : ContinuousOn φ.symm (closedBall z₀ ρ) :=
    (continuousOn_extChartAt_symm x₀).mono fun z hz ↦ (hball hz).1
  obtain ⟨ν, hν, hν1, hνL⟩ : ∃ ν > 0, ν ≤ 1 / 2 ∧ ‖L‖ * (2 * ν) ≤ m / 8 := by
    refine ⟨min (1 / 2) (m / (16 * (‖L‖ + 1))), by positivity, min_le_left _ _, ?_⟩
    calc ‖L‖ * (2 * min (1 / 2) (m / (16 * (‖L‖ + 1))))
        ≤ ‖L‖ * (2 * (m / (16 * (‖L‖ + 1)))) := by gcongr; exact min_le_right _ _
      _ ≤ m / 8 := by
          rw [← mul_assoc, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [norm_nonneg L]
  refine ⟨c * (m / (8 * R)), by positivity, ?_⟩
  filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hxs,
    (continuousAt_extChartAt x₀).preimage_mem_nhds (ball_mem_nhds z₀ hρ),
    hX.preimage_mem_nhds (ball_mem_nhds w₀ hν)] with y hys hyρ hyw P hP hdiff
  set w := tangentCoordChange (𝓡 3) y x₀ y (X y)
  replace hyw : dist w w₀ < ν := hyw
  replace hyρ : dist (φ y) z₀ < ρ := hyρ
  rw [risesAlong_iff (x₀ := x₀) hys]
  have : Finite {s : Finset E // s ∈ K.faces ∧ p ∈ convexHull ℝ (s : Set E)} :=
    (hh.finite.subset fun s hs ↦ hs.1 : {s : Finset E | s ∈ K.faces ∧ _}.Finite).to_subtype
  refine RisesWithinAt.of_cover (ι := {s // s ∈ K.faces ∧ p ∈ convexHull ℝ (s : Set E)})
    (A := fun s ↦ closedBall z₀ ρ ∩ φ.symm ⁻¹' (h '' convexHull ℝ (s.1 : Set E)))
    (O := ball z₀ ρ) (isOpen_ball.mem_nhds hyρ) ?_ (fun s ↦ ?_) ?_ fun s hys' ↦ ?_
  · exact hP.comp (hinvc.comp (hc'.mono ball_subset_closedBall)
      fun z hz ↦ interior_subset (hball (ball_subset_closedBall hz)).2.1.1.2.1)
      fun z hz ↦ Function.invFunOn_mem
        (show φ.symm z ∈ h '' K.space from
          interior_subset (hball (ball_subset_closedBall hz)).2.1.1.2.1)
  · exact hc'.preimage_isClosed_of_isClosed isClosed_closedBall
      (((s.1.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).image_of_continuousOn
        (hh.continuousOn.mono (K.convexHull_subset_space s.2.1))).isClosed)
  · intro z hz
    obtain ⟨⟨-, hzI, -⟩, hzfar⟩ := (hball (ball_subset_closedBall hz)).2.1
    obtain ⟨q, hq, hqz⟩ := interior_subset hzI
    obtain ⟨s, hs, hqs⟩ := SimplicialComplex.mem_space_iff.1 hq
    have hps : p ∈ convexHull ℝ (s : Set E) := by_contra fun hps ↦ hzfar s hs hps ⟨q, hqs, hqz⟩
    exact mem_iUnion.2 ⟨⟨s, hs, hps⟩, ball_subset_closedBall hz, q, hqs, hqz⟩
  -- on one face
  refine ⟨ν, hν, m / 2, half_pos hm, fun a z u' ha hz hz' _ _ hu' ↦ ?_⟩
  obtain ⟨⟨hzb, q, hq, hqz⟩, hz'b, q', hq', hq'z⟩ := hz, hz'
  obtain ⟨-, ⟨⟨hzU, hzI, hzr⟩, -⟩, hzδ⟩ := hball hzb
  obtain ⟨-, ⟨⟨hz'U, hz'I, hz'r⟩, -⟩, hz'δ⟩ := hball hz'b
  have hval : ∀ {x' : E} {z' : EuclideanSpace ℝ (Fin 3)}, x' ∈ convexHull ℝ (s.1 : Set E) →
      h x' = φ.symm z' → hinv (φ.symm z') = x' := fun hx' he ↦
    he ▸ hh.injOn.leftInvOn_invFunOn (K.convexHull_subset_space s.2.1 hx')
  rw [hval hq hqz] at hzr
  rw [hval hq' hq'z] at hz'r
  have hφq : ∀ {x' : E} {z' : EuclideanSpace ℝ (Fin 3)}, z' ∈ closedBall z₀ ρ →
      h x' = φ.symm z' → φ (h x') = z' := fun hz he ↦ by rw [he, φ.right_inv (hball hz).1]
  have hu'R : ‖u'‖ ≤ R := by
    have := norm_sub_norm_le u' w₀
    rw [← dist_eq_norm] at this
    simp only [R]
    linarith [dist_triangle u' w w₀]
  have hnq : c * ‖q' - q‖ ≤ a * R := by
    have := hrb (y := (q', q)) (by simpa [Prod.dist_eq] using ⟨hz'r, hzr⟩) s.1 s.2.1 s.2.2 hq' hq
    rw [hφq hz'b hq'z, hφq hzb hqz, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ha] at this
    exact this.trans (by gcongr)
  have hsm : |u (h q') - u (h q) - a * L u'| ≤ m / (8 * R) * (a * R) := by
    have := hδu (y := (z + a • u', z)) (by simpa [Prod.dist_eq] using ⟨hz'δ, hzδ⟩)
    simp only [Function.comp_apply, ← hq'z, ← hqz, add_sub_cancel_left, map_smul, smul_eq_mul,
      norm_smul, Real.norm_of_nonneg ha] at this
    rw [← Real.norm_eq_abs]
    exact this.trans (by gcongr)
  have hLu : m - m / 8 ≤ L u' := by
    have h1 := (Real.norm_eq_abs _).symm.trans_le (L.le_opNorm (u' - w₀))
    rw [map_sub, ← dist_eq_norm] at h1
    nlinarith [(abs_le.1 h1).1, dist_triangle u' w w₀, norm_nonneg L]
  have hP' : |(P q' - u (h q')) - (P q - u (h q))| ≤ m / (8 * R) * (a * R) := by
    refine (hdiff s.1 s.2.1 q' hq' q hq).trans ?_
    rw [mul_comm c, mul_assoc]
    gcongr
  simp only [Function.comp_apply]
  rw [show hinv ((extChartAt (𝓡 3) x₀).symm z) = q from hval hq hqz,
    show hinv ((extChartAt (𝓡 3) x₀).symm (z + a • u')) = q' from hval hq' hq'z]
  have h8 : m / (8 * R) * (a * R) = m / 8 * a := by field_simp
  rw [h8] at hsm hP'
  nlinarith [(abs_le.1 hsm).1, (abs_le.1 hP').1]

omit [IsManifold (𝓡 3) ∞ M] in
/-- On a piece which lifts to a face through a smooth map, a function affine on the face rises
along every vector over the image of a direction of the face that increases it. -/
theorem risesWithinAt_lift_face {s : Finset E}
    {g : E → M} {O : Set E} (hO : IsOpen O) (hsO : convexHull ℝ (s : Set E) ⊆ O)
    (hg : ContMDiffOn 𝓘(ℝ, E) (𝓡 3) ∞ g O) {p : E} (hp : p ∈ convexHull ℝ (s : Set E))
    {ρ : M → M} {U : Set M} (hU : IsOpen U) (hρ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ρ U) {x : M}
    (hxU : x ∈ U) (hgU : g p ∈ U) (hρx : ρ (g p) = ρ x) {B : Set M} {Λ : M → E}
    (hΛ : MapsTo Λ B (convexHull ℝ (s : Set E))) (hlift : ∀ y ∈ B, ρ (g (Λ y)) = ρ y)
    (hΛx : Tendsto Λ (𝓝[B] x) (𝓝 p))
    (hinj : ∀ z ∈ vectorSpan ℝ (s : Set E), mfderiv 𝓘(ℝ, E) (𝓡 3) (ρ ∘ g) p z = 0 → z = 0)
    {G : E → ℝ} {ℓ : E →L[ℝ] ℝ} (hG : ∀ a ∈ convexHull ℝ (s : Set E),
      ∀ b ∈ convexHull ℝ (s : Set E), G a - G b = ℓ (a - b))
    {v : E} (hv : v ∈ vectorSpan ℝ (s : Set E)) (hℓ : 0 < ℓ v) {w : EuclideanSpace ℝ (Fin 3)}
    (hvw : mfderiv 𝓘(ℝ, E) (𝓡 3) (ρ ∘ g) p v = mfderiv (𝓡 3) (𝓡 3) ρ x w) :
    RisesWithinAt (G ∘ Λ ∘ (extChartAt (𝓡 3) x).symm) w
      ((extChartAt (𝓡 3) x).target ∩ (extChartAt (𝓡 3) x).symm ⁻¹' B)
      (extChartAt (𝓡 3) x x) := by
  set φ := extChartAt (𝓡 3) x
  set ψ := extChartAt (𝓡 3) (ρ x)
  have hxs : x ∈ φ.source := mem_extChartAt_source x
  have hρg : ContMDiffAt 𝓘(ℝ, E) (𝓡 3) ∞ (ρ ∘ g) p :=
    (hρ.contMDiffAt (hU.mem_nhds hgU)).comp p (hg.contMDiffAt (hO.mem_nhds (hsO hp)))
  have hQ := hasStrictFDerivAt_extChartAt hρg
  have hπ := hasStrictFDerivAt_extChartAt (hρ.contMDiffAt (hU.mem_nhds hxU))
  simp only [Function.comp_apply, hρx, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_id, id_eq] at hQ
  refine RisesWithinAt.of_lift (V := vectorSpan ℝ (s : Set E)) (Q := ψ ∘ ρ ∘ g) (ℓ := ℓ)
    (C := convexHull ℝ (s : Set E)) hQ hinj hπ ?_ (fun z hz ↦ hΛ hz.2)
    (fun a ha b hb ↦ ⟨sub_mem_vectorSpan_of_mem_convexHull ha hb, hG a ha b hb⟩)
    (fun z hz ↦ congrArg ψ (hlift _ hz.2)) hv hvw hℓ
  refine hΛx.comp (tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz ↦ hz.2⟩)
  have := (continuousAt_extChartAt_symm'' (φ.map_source hxs)).tendsto
  rw [φ.left_inv hxs] at this
  exact this.mono_left nhdsWithin_le_nhds

end Canon
