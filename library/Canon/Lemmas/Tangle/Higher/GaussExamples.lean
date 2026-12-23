import Canon.Topology.Grassmannian
import Canon.Lemmas.Analysis.StarProjection
import Canon.Lemmas.Tangle.Higher.LinearSlice
import Canon.Lemmas.Topology.CircleDegree
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Tangent spaces and Gauss maps of some subsets of Euclidean spaces

Material for the examples of framed submanifolds: linear subspaces (the tangent space is the
subspace), the closed half-line (not a submanifold at its end point), and the unit circle of the
complex plane, whose Gauss map to the circle of lines of the plane is the squaring map, of degree
two, hence not homotopic to a constant map.
-/

open scoped ContDiff Topology

namespace HigherTangle

open HigherBord Module

section Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The orthogonal projection onto the orthogonal complement of `K`, as a surjective map. -/
theorem orthogonalProjection_orthogonal_surjective (K : Submodule ℝ E) :
    Function.Surjective (Kᗮ.orthogonalProjectionOnto : E →L[ℝ] Kᗮ) := fun y =>
  ⟨y, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self y⟩

/-- A linear subspace is the kernel of the orthogonal projection onto its orthogonal
complement. -/
theorem submodule_inter_univ (K : Submodule ℝ E) :
    (K : Set E) ∩ Set.univ = {z | (Kᗮ.orthogonalProjectionOnto : E →L[ℝ] Kᗮ) z = 0} ∩ Set.univ := by
  ext z
  simp only [Set.inter_univ, SetLike.mem_coe, Set.mem_ofPred_eq]
  rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal]

/-- A linear subspace has, at each of its points, a local equation with as many components as its
codimension. -/
theorem exists_isLocalEquation_submodule (K : Submodule ℝ E) {c : ℕ} (hc : finrank ℝ Kᗮ = c)
    (x : E) : ∃ F : E → Fin c → ℝ, IsLocalEquation (K : Set E) x F := by
  obtain ⟨F, hF, -⟩ := exists_isLocalEquation_of_linear hc
    (Kᗮ.orthogonalProjectionOnto : E →L[ℝ] Kᗮ) (orthogonalProjection_orthogonal_surjective K) 0
    isOpen_univ (submodule_inter_univ K) (x := x) (Set.mem_univ x)
  exact ⟨F, hF⟩

/-- The tangent space of a linear subspace at each of its points is the subspace. -/
theorem tangentSpace_submodule (K : Submodule ℝ E) {x : E} (hx : x ∈ K) :
    tangentSpace (K : Set E) x = K := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  rw [tangentSpace_eq_ker_of_linear (Kᗮ.orthogonalProjectionOnto : E →L[ℝ] Kᗮ)
    (orthogonalProjection_orthogonal_surjective K) 0 isOpen_univ (submodule_inter_univ K)
    (Set.mem_univ x) hx]
  ext z
  rw [LinearMap.mem_ker]
  change (Kᗮ.orthogonalProjectionOnto : E →L[ℝ] Kᗮ) z = 0 ↔ z ∈ K
  rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal]

end Submodule

section HalfLine

/-- The closed half-line has no local equation without components at its end point: it is not
open there. -/
theorem not_exists_isLocalEquation_Ici :
    ¬ ∃ F : ℝ → Fin 0 → ℝ, IsLocalEquation (Set.Ici (0 : ℝ)) 0 F := by
  rintro ⟨F, -, -, U, hU, h0U, hMU⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU 0 h0U
  have hmem : (-(ε / 2)) ∈ F ⁻¹' {0} ∩ U := by
    refine ⟨Subsingleton.elim _ _, hball ?_⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    linarith
  rw [← hMU] at hmem
  have : (0 : ℝ) ≤ -(ε / 2) := hmem.1
  linarith

/-- With the convention that the tangent space is the whole space where there is no local
equation, the tangent space of the closed half-line is the whole line at each of its points. -/
theorem tangentSpace_Ici {x : ℝ} (hx : 0 ≤ x) : tangentSpace (Set.Ici (0 : ℝ)) x = ⊤ := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [eq_top_iff]
    intro v _
    rw [mem_tangentSpace_iff]
    intro c F hF
    have hd : HasFDerivWithinAt F (fderiv ℝ F 0) (Set.Ici 0) 0 :=
      ((hF.1.differentiable (by simp) 0).hasFDerivAt).hasFDerivWithinAt
    have hev : ∀ᶠ y in 𝓝[Set.Ici 0] (0 : ℝ), F y = 0 := by
      obtain ⟨-, -, U, hU, h0U, hMU⟩ := hF
      filter_upwards [inter_mem_nhdsWithin _ (hU.mem_nhds h0U)] with y hy
      have : y ∈ F ⁻¹' {0} ∩ U := hMU ▸ hy
      exact this.1
    have h0 : F 0 = 0 := hF.apply_eq_zero Set.self_mem_Ici
    have hz : HasFDerivWithinAt F (0 : ℝ →L[ℝ] Fin c → ℝ) (Set.Ici 0) 0 :=
      (hasFDerivWithinAt_const (0 : Fin c → ℝ) (0 : ℝ) (Set.Ici 0)).congr_of_eventuallyEq hev h0
    have := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq hd hz
    rw [this]
    rfl
  · exact tangentSpace_eq_top_of_mem_nhds (Ici_mem_nhds hx)

end HalfLine

section Circle

open StarProjection

/-- The equation `‖z‖² - 1 = 0` of the unit circle of the complex plane. -/
noncomputable def circleEq (z : ℂ) : Fin 1 → ℝ := fun _ => ‖z‖ ^ 2 - 1

/-- The derivative of the equation of the unit circle at `z` is `v ↦ 2 ⟨z, v⟩`. -/
theorem hasFDerivAt_circleEq (z : ℂ) :
    HasFDerivAt circleEq
      ((2 • innerSL ℝ z : ℂ →L[ℝ] ℝ).smulRight (fun _ : Fin 1 => (1 : ℝ))) z := by
  have h : HasFDerivAt (fun w : ℂ => ‖w‖ ^ 2 - 1) (2 • innerSL ℝ z : ℂ →L[ℝ] ℝ) z :=
    ((hasStrictFDerivAt_norm_sq z).hasFDerivAt).sub_const 1
  have h2 := h.smul_const (fun _ : Fin 1 => (1 : ℝ))
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
  funext i
  simp [circleEq]

/-- The derivative of the equation of the unit circle at `z` is `v ↦ 2 ⟨z, v⟩`. -/
theorem fderiv_circleEq_apply (z v : ℂ) :
    fderiv ℝ circleEq z v = fun _ => 2 * inner ℝ z v := by
  rw [(hasFDerivAt_circleEq z).fderiv]
  funext i
  simp
  ring

/-- The equation of the unit circle is smooth. -/
theorem contDiff_circleEq : ContDiff ℝ ∞ circleEq := by
  rw [contDiff_pi]
  intro i
  exact (contDiff_norm_sq ℝ).sub contDiff_const

/-- The unit circle is cut out by its equation. -/
theorem isLocalEquation_circle {z : ℂ} (hz : ‖z‖ = 1) :
    IsLocalEquation (Metric.sphere (0 : ℂ) 1) z circleEq := by
  refine ⟨contDiff_circleEq, fun y => ⟨(y 0 / 2) • z, ?_⟩, Set.univ, isOpen_univ, Set.mem_univ z,
    ?_⟩
  · rw [fderiv_circleEq_apply]
    funext i
    rw [inner_smul_right, real_inner_self_eq_norm_sq, hz, Subsingleton.elim i 0]
    ring
  · ext w
    simp only [Set.inter_univ, mem_sphere_iff_norm, sub_zero, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · intro h
      funext i
      simp [circleEq, h]
    · intro h
      have h1 : ‖w‖ ^ 2 - 1 = 0 := congrFun h 0
      have h2 : ‖w‖ ^ 2 = 1 := by linarith
      have h3 : 0 ≤ ‖w‖ := norm_nonneg w
      nlinarith

/-- The tangent space of the unit circle at `z` is the line orthogonal to `z`. -/
theorem tangentSpace_circle {z : ℂ} (hz : ‖z‖ = 1) :
    tangentSpace (Metric.sphere (0 : ℂ) 1) z = (ℝ ∙ z)ᗮ := by
  rw [tangentSpace_eq_ker (isLocalEquation_circle hz) (by simp [hz])]
  ext v
  rw [LinearMap.mem_ker, Submodule.mem_orthogonal_singleton_iff_inner_right]
  change fderiv ℝ circleEq z v = 0 ↔ _
  rw [fderiv_circleEq_apply]
  constructor
  · intro h
    have := congrFun h 0
    simpa using this
  · intro h
    funext i
    simp [h]

/-- For `z` on the unit circle, `lineProj (z ^ 2)` is the projection onto the line through `z`. -/
theorem range_lineProj_sq {z : ℂ} (hz : ‖z‖ = 1) : (lineProj (z ^ 2)).range = ℝ ∙ z := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  have hzz : z * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    simp
  have hmem : z ∈ (lineProj (z ^ 2)).range := by
    refine ⟨z, ?_⟩
    change lineProj (z ^ 2) z = z
    rw [lineProj_apply]
    linear_combination (1 / 2 : ℂ) * z * hzz
  have hc : ‖z ^ 2‖ = 1 := by simp [hz]
  symm
  refine Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 hmem) ?_
  rw [finrank_span_singleton hz0, finrank_range_lineProj hc]

/-- The normal line of the unit circle at `z` is the range of `lineProj (z ^ 2)`. -/
theorem orthogonal_tangentSpace_circle {z : ℂ} (hz : ‖z‖ = 1) :
    (tangentSpace (Metric.sphere (0 : ℂ) 1) z)ᗮ = (lineProj (z ^ 2)).range := by
  rw [tangentSpace_circle hz, Submodule.orthogonal_orthogonal, range_lineProj_sq hz]

/-- The Gauss map `z ↦ lineProj (z ^ 2)` of the unit circle is not homotopic, through orthogonal
projections of rank one, to a constant map: as a map to the circle of lines it is the squaring
map, of degree two. -/
theorem not_exists_homotopy_lineProj_sq :
    ¬ ∃ (H : Metric.sphere (0 : ℂ) 1 × unitInterval → ℂ →L[ℝ] ℂ) (Q : ℂ →L[ℝ] ℂ),
      Continuous H ∧ (∀ p, IsStarProjection (H p)) ∧
        (∀ z, H (z, 0) = lineProj ((z : ℂ) ^ 2)) ∧ ∀ z, H (z, 1) = Q := by
  rintro ⟨H, Q, hH, hP, h0, h1⟩
  let toS : Circle → Metric.sphere (0 : ℂ) 1 := fun z =>
    ⟨(z : ℂ), mem_sphere_zero_iff_norm.2 z.norm_coe⟩
  have htoS : Continuous toS := continuous_subtype_val.subtype_mk _
  let c : unitInterval × Circle → Circle := fun p =>
    ⟨2 * H (toS p.2, p.1) 1 - 1, mem_sphere_zero_iff_norm.2 (norm_two_mul_sub_one (hP _))⟩
  have hc : Continuous c := by
    refine Continuous.subtype_mk ?_ _
    have hH' : Continuous fun p : unitInterval × Circle => H (toS p.2, p.1) :=
      hH.comp ((htoS.comp continuous_snd).prodMk continuous_fst)
    exact (continuous_const.mul (hH'.clm_apply continuous_const)).sub continuous_const
  let F : ContinuousMap.Homotopy (⟨fun z : Circle => z ^ (2 : ℤ), continuous_zpow 2⟩ :
      C(Circle, Circle)) (ContinuousMap.const Circle (c (1, 1))) :=
    { toFun := c
      continuous_toFun := hc
      map_zero_left := fun z => Circle.ext (by
        change 2 * H (toS z, 0) 1 - 1 = ((z ^ (2 : ℤ) : Circle) : ℂ)
        rw [h0, lineProj_apply]
        change 2 * (2⁻¹ * (1 + (z : ℂ) ^ 2 * (starRingEnd ℂ) 1)) - 1 = _
        simp)
      map_one_left := fun z => Circle.ext (by
        change 2 * H (toS z, 1) 1 - 1 = 2 * H (toS 1, 1) 1 - 1
        rw [h1, h1]) }
  have hdeg := Circle.degree_eq_of_homotopic ⟨F⟩
  rw [Circle.degree_zpow, Circle.degree_const] at hdeg
  norm_num at hdeg

end Circle

end HigherTangle
