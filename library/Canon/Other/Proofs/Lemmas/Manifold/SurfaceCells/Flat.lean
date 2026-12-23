import Canon.Other.Proofs.Lemmas.Manifold.SurfaceCells.Net
import Canon.Other.Proofs.Manifold.Orientation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.MetricSpace.Thickening

/-!
# An embedded surface is uniformly flat at small scale

Near a compact set of interior points a surface embedded in an inner product space is, at one
common small scale, a nearly flat graph over each of its tangent planes. With an orientation the
positively parametrised tangent planes at nearby points project to one another positively.
-/

noncomputable section

open Set Filter Topology Metric Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace Canon.SurfaceCells

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The projection to a parametrised plane as a linear map. -/
def planeCLM (ι : ℂ →ₗᵢ[ℝ] V) : V →L[ℝ] ℂ where
  toFun := plane ι
  map_add' x y := by apply Complex.ext <;> simp [plane, inner_add_right]
  map_smul' r x := by apply Complex.ext <;> simp [plane, real_inner_smul_right]
  cont := continuous_plane ι

/-- The projection to a plane is nearest among its points. -/
lemma norm_sub_map_plane_le (ι : ℂ →ₗᵢ[ℝ] V) (x : V) (w : ℂ) :
    ‖x - ι (plane ι x)‖ ≤ ‖x - ι w‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_sq_eq ι (x - ι w)]
  have h : x - ι w - ι (plane ι (x - ι w)) = x - ι (plane ι x) := by
    rw [plane_sub, plane_map, map_sub]; abel
  rw [h]
  nlinarith [sq_nonneg ‖plane ι (x - ι w)‖]

@[simp]
lemma planeCLM_apply (ι : ℂ →ₗᵢ[ℝ] V) (x : V) : planeCLM ι x = plane ι x := rfl

lemma map_plane_of_mem_range {ι : ℂ →ₗᵢ[ℝ] V} {x : V} (hx : x ∈ LinearMap.range ι.toLinearMap) :
    ι (plane ι x) = x := by
  obtain ⟨u, rfl⟩ := hx
  exact congrArg ι (plane_map ι u)

/-- The Gram determinant of two pairs of vectors. -/
def gramDet (u v u' v' : V) : ℝ := ⟪u, u'⟫ * ⟪v, v'⟫ - ⟪u, v'⟫ * ⟪v, u'⟫

lemma gramDet_map (ι ι' : ℂ →ₗᵢ[ℝ] V) (u v u' v' : ℂ) :
    gramDet (ι u) (ι v) (ι' u') (ι' v') =
      cross u v * cross u' v' * cross (plane ι (ι' 1)) (plane ι (ι' Complex.I)) := by
  have h : ∀ w : ℂ, plane ι (ι' w) = w.re • plane ι (ι' 1) + w.im • plane ι (ι' Complex.I) := by
    intro w
    change planeCLM ι (ι' w) = w.re • planeCLM ι (ι' 1) + w.im • planeCLM ι (ι' Complex.I)
    rw [← map_smul, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 2
    simp
  simp only [gramDet, inner_map_left, h u', h v', dot, cross, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma cross_map_eq_det_mul (L : E →ₗ[ℝ] ℂ) (b : Basis (Fin 2) ℝ E) (v : Fin 2 → E) :
    cross (L (v 0)) (L (v 1)) = b.det v * cross (L (b 0)) (L (b 1)) := by
  have h : ∀ i, L (v i) = b.repr (v i) 0 • L (b 0) + b.repr (v i) 1 • L (b 1) := fun i => by
    conv_lhs => rw [← b.sum_repr (v i), Fin.sum_univ_two, map_add, map_smul, map_smul]
  rw [Basis.det_apply, Matrix.det_fin_two, h 0, h 1]
  simp [Basis.toMatrix_apply, cross]
  ring

/-- Signs agree on positive frames. -/
lemma cross_map_pos_of_isPositiveFrame [FiniteDimensional ℝ E] (hE : finrank ℝ E = 2)
    {o : Orientation ℝ E (Fin (finrank ℝ E))} {v w : Fin 2 → E}
    (hv : IsPositiveFrame o (v ∘ Fin.cast hE)) (hw : IsPositiveFrame o (w ∘ Fin.cast hE))
    (L : E →ₗ[ℝ] ℂ) (h : 0 < cross (L (v 0)) (L (v 1))) :
    0 < cross (L (w 0)) (L (w 1)) := by
  let b : Basis (Fin 2) ℝ E := (finBasis ℝ E).reindex (finCongr hE)
  induction o using Module.Ray.ind with | h f hf =>
  rw [isPositiveFrame_rayOfNeZero] at hv hw
  have hdet : ∀ u : Fin 2 → E, f (u ∘ Fin.cast hE) = f (finBasis ℝ E) * b.det u := fun u => by
    conv_lhs => rw [AlternatingMap.eq_smul_basis_det (finBasis ℝ E) f]
    simp only [AlternatingMap.smul_apply, smul_eq_mul, b, Basis.det_reindex]
    rfl
  rw [hdet] at hv hw
  rw [cross_map_eq_det_mul L b] at h ⊢
  rcases lt_trichotomy (f (finBasis ℝ E)) 0 with hf0 | hf0 | hf0
  · have hdv := neg_of_mul_pos_right hv hf0.le
    have hdw := neg_of_mul_pos_right hw hf0.le
    nlinarith [mul_pos_of_neg_of_neg hdv hdw]
  · simp [hf0] at hv
  · have hdv := pos_of_mul_pos_right hv hf0.le
    have hdw := pos_of_mul_pos_right hw hf0.le
    exact mul_pos hdw (pos_of_mul_pos_right h hdv.le)

variable [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (Φ : M → V)

/-- A parametrised plane is tangent to the image of a surface at an interior point. -/
def IsTangentPlane (a : V) (ι : ℂ →ₗᵢ[ℝ] V) : Prop :=
  ∃ x ∈ I.interior M, Φ x = a ∧
    LinearMap.range ι.toLinearMap =
      LinearMap.range (differential I 𝓘(ℝ, V) Φ x).toLinearMap

variable {I} in
/-- A parametrised tangent plane is positive for an orientation of the surface. -/
def IsPositivePlane (o : ManifoldOrientation I M) (a : V) (ι : ℂ →ₗᵢ[ℝ] V) : Prop :=
  ∃ x ∈ I.interior M, Φ x = a ∧
    LinearMap.range ι.toLinearMap =
      LinearMap.range (differential I 𝓘(ℝ, V) Φ x).toLinearMap ∧
    ∀ (hE : finrank ℝ E = 2) (v : Fin 2 → E), IsPositiveFrame (o.orient x) (v ∘ Fin.cast hE) →
      0 < cross (plane ι (differential I 𝓘(ℝ, V) Φ x (v 0)))
        (plane ι (differential I 𝓘(ℝ, V) Φ x (v 1)))

variable {I Φ} in
lemma IsPositivePlane.isTangentPlane {o : ManifoldOrientation I M} {a : V} {ι : ℂ →ₗᵢ[ℝ] V}
    (h : IsPositivePlane Φ o a ι) : IsTangentPlane I Φ a ι :=
  let ⟨x, hx, ha, hr, _⟩ := h
  ⟨x, hx, ha, hr⟩

variable {I Φ}

omit [IsManifold I ∞ M] in
/-- The image of an injective differential of a surface is a parametrised plane. -/
lemma exists_range_eq (hE : finrank ℝ E = 2) {x : M}
    (hinj : Function.Injective (differential I 𝓘(ℝ, V) Φ x)) :
    ∃ ι : ℂ →ₗᵢ[ℝ] V, LinearMap.range ι.toLinearMap =
      LinearMap.range (differential I 𝓘(ℝ, V) Φ x).toLinearMap := by
  let P := LinearMap.range (differential I 𝓘(ℝ, V) Φ x).toLinearMap
  have hP : finrank ℝ P = 2 := (LinearMap.finrank_range_of_inj hinj).trans hE
  let e : ℂ ≃ₗᵢ[ℝ] P := Complex.orthonormalBasisOneI.equiv
    ((stdOrthonormalBasis ℝ P).reindex (finCongr hP)) (Equiv.refl _)
  refine ⟨P.subtypeₗᵢ.comp e.toLinearIsometry, le_antisymm ?_ fun y hy => ?_⟩
  · rintro _ ⟨u, rfl⟩
    exact (e u).2
  · exact ⟨e.symm ⟨y, hy⟩, by simp⟩

/-- Every oriented tangent plane has a positive parametrisation. -/
lemma exists_isPositivePlane (hE : finrank ℝ E = 2) (o : ManifoldOrientation I M) {x : M}
    (hx : x ∈ I.interior M) (hinj : Function.Injective (differential I 𝓘(ℝ, V) Φ x)) :
    ∃ ι, IsPositivePlane Φ o (Φ x) ι := by
  obtain ⟨ι, hr⟩ := exists_range_eq (Φ := Φ) hE hinj
  set D := differential I 𝓘(ℝ, V) Φ x
  let L : E →ₗ[ℝ] ℂ := (planeCLM ι).toLinearMap ∘ₗ D.toLinearMap
  by_cases hall : ∀ (hE : finrank ℝ E = 2) (v : Fin 2 → E),
      IsPositiveFrame (o.orient x) (v ∘ Fin.cast hE) → 0 < cross (L (v 0)) (L (v 1))
  · exact ⟨ι, x, hx, rfl, hr, hall⟩
  push Not at hall
  obtain ⟨hE₀, v, hv, hle⟩ := hall
  let b : Basis (Fin 2) ℝ E := (finBasis ℝ E).reindex (finCongr hE)
  have hne : cross (L (v 0)) (L (v 1)) ≠ 0 := by
    rw [cross_map_eq_det_mul L b]
    refine mul_ne_zero (fun h0 => ?_) fun h0 => ?_
    · obtain ⟨f, hf, -, hfv⟩ := hv
      rw [AlternatingMap.eq_smul_basis_det (finBasis ℝ E) f] at hfv
      simp only [b, Basis.det_reindex] at h0
      simp only [AlternatingMap.smul_apply, smul_eq_mul] at hfv
      simp [h0, show (v ∘ Fin.cast hE) = v ∘ (finCongr hE) from rfl] at hfv
    · have hsurj : ∀ u : ℂ, ∃ z, L z = u := fun u => by
        obtain ⟨z, hz⟩ : ι u ∈ LinearMap.range D.toLinearMap := hr ▸ ⟨u, rfl⟩
        exact ⟨z, (congrArg (plane ι) hz).trans (plane_map ι u)⟩
      obtain ⟨p, hp⟩ := hsurj 1
      obtain ⟨q, hq⟩ := hsurj Complex.I
      have := cross_map_eq_det_mul L b ![p, q]
      rw [h0, mul_zero] at this
      simp [hp, hq, cross] at this
  let ι' : ℂ →ₗᵢ[ℝ] V := ι.comp Complex.conjLIE.toLinearIsometry
  have hconj : ∀ y, plane ι' y = (starRingEnd ℂ) (plane ι y) := fun y => by
    apply Complex.ext <;> simp [plane, ι']
  refine ⟨ι', x, hx, rfl, ?_, fun hE' w hw => cross_map_pos_of_isPositiveFrame hE' hv hw
    ((planeCLM ι').toLinearMap ∘ₗ D.toLinearMap) ?_⟩
  · rw [← hr]
    refine le_antisymm ?_ ?_ <;> rintro _ ⟨u, rfl⟩ <;>
      exact ⟨(starRingEnd ℂ) u, by simp [ι']⟩
  · have hlt := lt_of_le_of_ne hle hne
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, planeCLM_apply, hconj, cross,
      Complex.conj_re,
      Complex.conj_im, L] at hlt ⊢
    linarith

section Chart

omit [FiniteDimensional ℝ E] in
/-- In a chart the differential of a map is the derivative of its reading in the chart, after the
change of chart at the point. -/
lemma differential_eq_fderiv_comp (hΦ : ContMDiff I 𝓘(ℝ, V) ∞ Φ) {p x : M}
    (hxs : x ∈ (extChartAt I p).source) (hx : x ∈ I.interior M) :
    differential I 𝓘(ℝ, V) Φ x =
      (fderiv ℝ (Φ ∘ (extChartAt I p).symm) (extChartAt I p x)).comp
        (tangentCoordChange I x p x) := by
  have hsrc : x ∈ (chartAt H p).source := by rwa [← extChartAt_source I]
  have hint : extChartAt I p x ∈ interior (extChartAt I p).target :=
    (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H p) hsrc).1 hx
  have hd : DifferentiableAt ℝ (Φ ∘ (extChartAt I p).symm) (extChartAt I p x) := by
    have h := hΦ.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := I) (n := ∞) p)
    refine ((contMDiffOn_iff_contDiffOn.1 h).differentiableOn (by simp)).differentiableAt ?_
    exact mem_interior_iff_mem_nhds.1 hint
  have hcomp := hd.hasFDerivAt.hasMFDerivAt.comp x (hasMFDerivAt_extChartAt (I := I) hsrc)
  rw [mfderiv_chartAt_eq_tangentCoordChange hsrc] at hcomp
  refine (hcomp.congr_of_eventuallyEq ?_).mfderiv
  filter_upwards [(isOpen_extChartAt_source p).mem_nhds hxs] with y hy
  exact (congrArg Φ ((extChartAt I p).left_inv hy)).symm

end Chart

variable (I Φ) in
/-- At the scale `r` the surface is a nearly flat graph over its tangent plane at `a`, and for the
orientations in `O` the positive planes at nearby points agree in sign. -/
structure IsFlatAt (O : Set (ManifoldOrientation I M)) (η r : ℝ) (a : V) : Prop where
  /-- Differences of nearby points of the surface are nearly in the plane. -/
  near : ∀ ι, IsTangentPlane I Φ a ι → ∀ x ∈ range Φ ∩ ball a r, ∀ y ∈ range Φ ∩ ball a r,
    ‖x - y - ι (plane ι (x - y))‖ ≤ η * ‖x - y‖
  /-- The surface covers a disc of the plane. -/
  onto : ∀ ι, IsTangentPlane I Φ a ι → ∀ u : ℂ, ‖u‖ < r / 2 →
    ∃ x ∈ range Φ, plane ι (x - a) = u ∧ ‖x - a‖ ≤ 2 * ‖u‖
  /-- Positive planes at nearby points project to one another positively. -/
  sign : ∀ o ∈ O, ∀ (b : V) (ι κ : ℂ →ₗᵢ[ℝ] V), b ∈ ball a r →
    IsPositivePlane Φ o a ι → IsPositivePlane Φ o b κ →
      0 < cross (plane κ (ι 1)) (plane κ (ι Complex.I))

lemma IsFlatAt.mono {O : Set (ManifoldOrientation I M)} {η r r' : ℝ} {a : V}
    (h : IsFlatAt I Φ O η r a) (hr : r' ≤ r) : IsFlatAt I Φ O η r' a where
  near ι hι x hx y hy := h.near ι hι x ⟨hx.1, ball_subset_ball hr hx.2⟩ y
    ⟨hy.1, ball_subset_ball hr hy.2⟩
  onto ι hι u hu := h.onto ι hι u (by linarith)
  sign o ho b ι κ hb := h.sign o ho b ι κ (ball_subset_ball hr hb)

omit [FiniteDimensional ℝ E] in
/-- A basis in one of its two orders makes a positive frame. -/
lemma exists_positive_swap (hE : finrank ℝ E = 2) (o : Orientation ℝ E (Fin (finrank ℝ E)))
    (b : Basis (Fin 2) ℝ E) :
    IsPositiveFrame o (![b 0, b 1] ∘ Fin.cast hE) ∨
      IsPositiveFrame o (![b 1, b 0] ∘ Fin.cast hE) := by
  induction o using Module.Ray.ind with | h f hf =>
  simp only [isPositiveFrame_rayOfNeZero]
  have hswap : f (![b 1, b 0] ∘ Fin.cast hE) = -f (![b 0, b 1] ∘ Fin.cast hE) := by
    rw [show ![b 1, b 0] ∘ Fin.cast hE =
      (![b 0, b 1] ∘ Fin.cast hE) ∘ Equiv.swap (Fin.cast hE.symm 0) (Fin.cast hE.symm 1) from ?_]
    · exact f.map_swap _ (by simp [Fin.ext_iff])
    · funext i
      obtain ⟨j, rfl⟩ : ∃ j, Fin.cast hE.symm j = i := ⟨Fin.cast hE i, Fin.ext rfl⟩
      fin_cases j <;> simp
  have hne : f (![b 0, b 1] ∘ Fin.cast hE) ≠ 0 := fun h0 => hf <| by
    refine Basis.ext_alternating (b.reindex (finCongr hE).symm) fun v hv => ?_
    have hv' : ∃ σ : Equiv.Perm _, (fun i => b.reindex (finCongr hE).symm (v i)) =
        (![b 0, b 1] ∘ Fin.cast hE) ∘ σ := by
      refine ⟨Equiv.ofBijective v ((Finite.injective_iff_bijective).1 hv), funext fun i => ?_⟩
      simp only [Basis.reindex_apply, Function.comp_apply, Equiv.ofBijective_apply]
      obtain ⟨j, hj⟩ : ∃ j, Fin.cast hE.symm j = v i := ⟨Fin.cast hE (v i), Fin.ext rfl⟩
      rw [← hj]
      fin_cases j <;> rfl
    obtain ⟨σ, hσ⟩ := hv'
    rw [hσ, f.map_perm, h0]
    simp
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inr (by rw [hswap]; linarith)
  · exact Or.inl h

omit [FiniteDimensional ℝ E] in
/-- The positive planes at two points of a chart in which the Gram determinant of the coordinate
frames is positive project to one another positively. -/
lemma cross_plane_pos {ι κ : ℂ →ₗᵢ[ℝ] V} {D D' : E →L[ℝ] V}
    (hι : LinearMap.range ι.toLinearMap = LinearMap.range D.toLinearMap)
    (hκ : LinearMap.range κ.toLinearMap = LinearMap.range D'.toLinearMap) {w w' : Fin 2 → E}
    (hw : 0 < cross (plane ι (D (w 0))) (plane ι (D (w 1))))
    (hw' : 0 < cross (plane κ (D' (w' 0))) (plane κ (D' (w' 1))))
    (hG : 0 < gramDet (D' (w' 0)) (D' (w' 1)) (D (w 0)) (D (w 1))) :
    0 < cross (plane κ (ι 1)) (plane κ (ι Complex.I)) := by
  have hm : ∀ z, ι (plane ι (D z)) = D z := fun z => map_plane_of_mem_range (hι ▸ ⟨z, rfl⟩)
  have hm' : ∀ z, κ (plane κ (D' z)) = D' z := fun z => map_plane_of_mem_range (hκ ▸ ⟨z, rfl⟩)
  rw [← hm (w 0), ← hm (w 1), ← hm' (w' 0), ← hm' (w' 1), gramDet_map] at hG
  exact pos_of_mul_pos_right hG (mul_pos hw' hw).le

/-- Near each interior point the surface is flat at a scale that does not depend on the point. -/
lemma exists_isFlatAt_nhds [CompactSpace M] (hE : finrank ℝ E = 2)
    (hΦ : ContMDiff I 𝓘(ℝ, V) ∞ Φ) (hinj : Function.Injective Φ)
    (himm : ∀ x, Function.Injective (differential I 𝓘(ℝ, V) Φ x)) {η : ℝ} (hη : 0 < η)
    {p : M} (hp : p ∈ I.interior M)
    {O : Set (ManifoldOrientation I M)} (hO : O.Finite) :
    ∃ ρ > 0, ∃ r > 0, ∀ a ∈ range Φ ∩ ball (Φ p) ρ, IsFlatAt I Φ O η r a := by
  set φ := extChartAt I p
  set f : E → V := Φ ∘ φ.symm
  let b : Basis (Fin 2) ℝ E := (finBasis ℝ E).reindex (finCongr hE)
  set U : Set E := interior φ.target
  have hpU : φ p ∈ U :=
    (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H p)
      (mem_chart_source H p)).1 hp
  have hf : ContDiffOn ℝ ∞ f U := by
    refine (contMDiffOn_iff_contDiffOn.1 (hΦ.comp_contMDiffOn
      (contMDiffOn_extChartAt_symm (I := I) (n := ∞) p))).mono ?_
    exact interior_subset
  have hdiff : ∀ s ∈ U, DifferentiableAt ℝ f s := fun s hs =>
    (hf.differentiableOn (by simp)).differentiableAt (isOpen_interior.mem_nhds hs)
  have hcont : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen isOpen_interior
    (by simp)
  have hpD : Function.Injective (fderiv ℝ f (φ p)) := fun v w hvw => by
    have hsrc := mem_extChartAt_source (I := I) p
    refine himm p ?_
    rw [differential_eq_fderiv_comp hΦ hsrc hp]
    simp only [ContinuousLinearMap.comp_apply, tangentCoordChange_self hsrc]
    exact hvw
  obtain ⟨K₀, hK₀, hlow⟩ := LinearMap.exists_antilipschitzWith
    (fderiv ℝ f (φ p)).toLinearMap (LinearMap.ker_eq_bot.2 hpD)
  set c : ℝ := (K₀ : ℝ)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 (NNReal.coe_pos.2 hK₀)
  have hlow₀ : ∀ v, c * ‖v‖ ≤ ‖fderiv ℝ f (φ p) v‖ := fun v => by
    have := hlow.le_mul_norm_sub v 0
    rw [hc, inv_mul_le_iff₀ (NNReal.coe_pos.2 hK₀)]
    simpa using this
  set η' : ℝ := min η (1 / 2)
  have hη' : 0 < η' ∧ η' ≤ η ∧ η' ≤ 1 / 2 :=
    ⟨lt_min hη (by norm_num), min_le_left _ _, min_le_right _ _⟩
  set e : ℝ := c * η' / 8
  have he : 0 < e ∧ e ≤ c / 16 := ⟨by positivity, by simp only [e]; nlinarith⟩
  let G : E × E → ℝ := fun st => gramDet (fderiv ℝ f st.1 (b 0)) (fderiv ℝ f st.1 (b 1))
    (fderiv ℝ f st.2 (b 0)) (fderiv ℝ f st.2 (b 1))
  have hG0 : 0 < G (φ p, φ p) := by
    have h : differential I 𝓘(ℝ, V) Φ p = fderiv ℝ f (φ p) := ContinuousLinearMap.ext fun v => by
      rw [differential_eq_fderiv_comp hΦ (mem_extChartAt_source p) hp,
        ContinuousLinearMap.comp_apply, tangentCoordChange_self (mem_extChartAt_source p)]
    obtain ⟨ι, hι⟩ := exists_range_eq (Φ := Φ) hE (himm p)
    rw [h] at hι
    have hm : ∀ z, ι (plane ι (fderiv ℝ f (φ p) z)) = fderiv ℝ f (φ p) z :=
      fun z => map_plane_of_mem_range (hι ▸ ⟨z, rfl⟩)
    have hsurj : ∀ u : ℂ, ∃ z, plane ι (fderiv ℝ f (φ p) z) = u := fun u => by
      obtain ⟨z, hz⟩ : ι u ∈ LinearMap.range (fderiv ℝ f (φ p)).toLinearMap := hι ▸ ⟨u, rfl⟩
      exact ⟨z, (congrArg (plane ι) hz).trans (plane_map ι u)⟩
    obtain ⟨z₁, h₁⟩ := hsurj 1
    obtain ⟨z₂, h₂⟩ := hsurj Complex.I
    have hC : cross (plane ι (fderiv ℝ f (φ p) (b 0))) (plane ι (fderiv ℝ f (φ p) (b 1))) ≠ 0 := by
      intro h0
      have := cross_map_eq_det_mul ((planeCLM ι).toLinearMap ∘ₗ (fderiv ℝ f (φ p)).toLinearMap) b
        ![z₁, z₂]
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, planeCLM_apply, h0,
        mul_zero] at this
      simp [h₁, h₂, cross] at this
    change 0 < gramDet (fderiv ℝ f (φ p) (b 0)) _ _ _
    rw [← hm (b 0), ← hm (b 1), gramDet_map, plane_map, plane_map]
    simpa [cross] using mul_self_pos.2 hC
  have hGc : ContinuousAt G (φ p, φ p) := by
    have h := (hcont.continuousAt (isOpen_interior.mem_nhds hpU))
    have h' : ∀ i, ContinuousAt (fun s => fderiv ℝ f s (b i)) (φ p) := fun i =>
      h.clm_apply continuousAt_const
    have h₁ : ∀ i, ContinuousAt (fun st : E × E => fderiv ℝ f st.1 (b i)) (φ p, φ p) :=
      fun i => (h' i).comp_of_eq continuousAt_fst rfl
    have h₂ : ∀ i, ContinuousAt (fun st : E × E => fderiv ℝ f st.2 (b i)) (φ p, φ p) :=
      fun i => (h' i).comp_of_eq continuousAt_snd rfl
    exact (((h₁ 0).inner (h₂ 0)).mul ((h₁ 1).inner (h₂ 1))).sub
      (((h₁ 0).inner (h₂ 1)).mul ((h₁ 1).inner (h₂ 0)))
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
    (isOpen_interior.mem_nhds hpU)
    ((hcont.continuousAt (isOpen_interior.mem_nhds hpU)).preimage_mem_nhds
      (Metric.closedBall_mem_nhds _ he.1)))
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.1 (hGc.preimage_mem_nhds (Ioi_mem_nhds hG0))
  set δ : ℝ := min δ₀ δ₁ / 3
  have hδ : 0 < δ := by positivity
  have hB : ∀ s ∈ ball (φ p) (3 * δ), s ∈ U ∧ ‖fderiv ℝ f s - fderiv ℝ f (φ p)‖ ≤ e := by
    intro s hs
    have h := hball (ball_subset_ball (by simp only [δ]; linarith [min_le_left δ₀ δ₁]) hs)
    exact ⟨h.1, by simpa [dist_eq_norm] using h.2⟩
  have hlows : ∀ s ∈ ball (φ p) (3 * δ), ∀ v, (c - e) * ‖v‖ ≤ ‖fderiv ℝ f s v‖ := fun s hs v => by
    have h1 := (fderiv ℝ f s - fderiv ℝ f (φ p)).le_of_opNorm_le (hB s hs).2 v
    rw [sub_apply] at h1
    have h2 := norm_le_norm_add_norm_sub' (fderiv ℝ f (φ p) v) (fderiv ℝ f s v)
    rw [norm_sub_rev] at h2
    nlinarith [hlow₀ v]
  have hlin : ∀ s ∈ ball (φ p) (3 * δ), ∀ t ∈ ball (φ p) (3 * δ), ∀ u ∈ ball (φ p) (3 * δ),
      ‖f t - f u - fderiv ℝ f s (t - u)‖ ≤ 2 * e * ‖t - u‖ := fun s hs t ht u hu =>
    (convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le' (fun z hz => hdiff z (hB z hz).1)
      (fun z hz => by
        have := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ f z) (fderiv ℝ f (φ p))
          (fderiv ℝ f s)
        rw [norm_sub_rev (fderiv ℝ f (φ p))] at this
        linarith [(hB z hz).2, (hB s hs).2]) hu ht
  obtain ⟨ρ₀, hρ₀, hW⟩ : ∃ ρ₀ > 0, ∀ x, Φ x ∈ ball (Φ p) (2 * ρ₀) →
      (x ∈ φ.source ∧ φ x ∈ ball (φ p) δ) ∧ x ∈ I.interior M ∧
        ∀ o ∈ O, PreservesOrientation (tangentCoordChange I x p x).toLinearMap (o.orient x)
          (o.orient p) := by
    have hemb : IsInducing Φ := (hΦ.continuous.isClosedEmbedding hinj).isInducing
    have hmem : (φ.source ∩ φ ⁻¹' ball (φ p) δ) ∩ (I.interior M ∩ {x | ∀ o ∈ O,
        PreservesOrientation (tangentCoordChange I x p x).toLinearMap (o.orient x)
          (o.orient p)}) ∈ 𝓝 p :=
      Filter.inter_mem (Filter.inter_mem (extChartAt_source_mem_nhds p)
        ((continuousAt_extChartAt p).preimage_mem_nhds (Metric.ball_mem_nhds _ hδ)))
        (Filter.inter_mem ((I.isOpen_interior (n := ∞) (by simp)).mem_nhds hp)
          ((hO.eventually_all).2 fun o _ => o.eventually_preserves p))
    rw [hemb.nhds_eq_comap, Metric.nhds_basis_ball.comap Φ |>.mem_iff] at hmem
    obtain ⟨ρ₁, hρ₁, hsub⟩ := hmem
    exact ⟨ρ₁ / 2, by positivity, fun x hx =>
      hsub (by rwa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at hx)⟩
  refine ⟨ρ₀, hρ₀, min ρ₀ (c * δ / 2), lt_min hρ₀ (by positivity), ?_⟩
  rintro _ ⟨⟨x, rfl⟩, hxρ⟩
  have hball' : ∀ y, y ∈ range Φ ∩ ball (Φ x) (min ρ₀ (c * δ / 2)) →
      ∃ t ∈ ball (φ p) δ, f t = y := by
    rintro _ ⟨⟨y, rfl⟩, hy⟩
    obtain ⟨⟨hys, hyb⟩, -, -⟩ := hW y (mem_ball.2 ((dist_triangle _ (Φ x) _).trans_lt (by
      rw [mem_ball] at hy hxρ; linarith [min_le_left ρ₀ (c * δ / 2)])))
    exact ⟨φ y, hyb, congrArg Φ (φ.left_inv hys)⟩
  have hδ3 : ball (φ p) δ ⊆ ball (φ p) (3 * δ) := ball_subset_ball (by linarith)
  obtain ⟨⟨hxs, hxb⟩, -, hxo⟩ := hW x (ball_subset_ball (by linarith) hxρ)
  have hfx : f (φ x) = Φ x := congrArg Φ (φ.left_inv hxs)
  have hrange : ∀ y ∈ φ.source, y ∈ I.interior M →
      LinearMap.range (differential I 𝓘(ℝ, V) Φ y).toLinearMap =
        LinearMap.range (fderiv ℝ f (φ y)).toLinearMap := by
    intro y hys hy
    rw [differential_eq_fderiv_comp hΦ hys hy, ContinuousLinearMap.toLinearMap_comp]
    refine LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 fun v => ?_)
    have hys' : y ∈ (chartAt H p).source := by rwa [← extChartAt_source I]
    exact ⟨tangentCoordChange I p y y v, tangentCoordChange_symm (mem_chart_source H y) hys' v⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ι ⟨x', hx', hxx, hr⟩ y hy z hz
    obtain rfl := hinj hxx
    rw [hrange x' hxs hx'] at hr
    obtain ⟨t, ht, rfl⟩ := hball' y hy
    obtain ⟨u, hu, rfl⟩ := hball' z hz
    have h1 := hlin _ (hδ3 hxb) _ (hδ3 ht) _ (hδ3 hu)
    have hD : ι (plane ι (fderiv ℝ f (φ x') (t - u))) = fderiv ℝ f (φ x') (t - u) :=
      map_plane_of_mem_range (hr ▸ ⟨t - u, rfl⟩)
    have h2 := norm_sub_map_plane_le ι (f t - f u) (plane ι (fderiv ℝ f (φ x') (t - u)))
    rw [hD] at h2
    have h3 := norm_le_norm_add_norm_sub' (fderiv ℝ f (φ x') (t - u)) (f t - f u)
    rw [norm_sub_rev (fderiv ℝ f (φ x') (t - u))] at h3
    have h4 := hlows _ (hδ3 hxb) (t - u)
    have h5 : c / 2 * ‖t - u‖ ≤ ‖f t - f u‖ := by
      nlinarith [mul_le_mul_of_nonneg_right he.2 (norm_nonneg (t - u)),
        mul_nonneg hc0.le (norm_nonneg (t - u))]
    have h6 : 2 * e * ‖t - u‖ ≤ η' * ‖f t - f u‖ := by
      simp only [e]
      nlinarith [mul_le_mul_of_nonneg_left h5 hη'.1.le,
        mul_nonneg (mul_nonneg hc0.le hη'.1.le) (norm_nonneg (t - u))]
    calc _ ≤ 2 * e * ‖t - u‖ := h2.trans h1
      _ ≤ η' * ‖f t - f u‖ := h6
      _ ≤ _ := by gcongr; exact hη'.2.1
  · rintro ι ⟨x', hx', hxx, hr⟩ u hu
    obtain rfl := hinj hxx
    rw [hrange x' hxs hx'] at hr
    set s₀ := φ x'
    set L : E →L[ℝ] ℂ := (planeCLM ι).comp (fderiv ℝ f s₀) with hL
    have hD : ∀ v, ι (L v) = fderiv ℝ f s₀ v := fun v =>
      map_plane_of_mem_range (hr ▸ ⟨v, rfl⟩)
    have hLsurj : ∀ w, ∃ v, L v = w := fun w => by
      obtain ⟨v, hv⟩ : ι w ∈ LinearMap.range (fderiv ℝ f s₀).toLinearMap := hr ▸ ⟨w, rfl⟩
      exact ⟨v, (congrArg (plane ι) hv).trans (plane_map ι w)⟩
    choose inv hinv using hLsurj
    have hLn : ∀ v, (c - e) * ‖v‖ ≤ ‖L v‖ := fun v => by
      rw [← ι.norm_map (L v), hD]
      exact hlows _ (hδ3 hxb) v
    let rinv : L.NonlinearRightInverse :=
      { toFun := inv
        nnnorm := (c / 2)⁻¹.toNNReal
        bound' := fun w => by
          rw [Real.coe_toNNReal _ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
          have := hLn (inv w)
          rw [hinv] at this
          nlinarith [norm_nonneg (inv w)]
        right_inv' := hinv }
    set g : E → ℂ := fun s => plane ι (f s - Φ x')
    have hsub : closedBall s₀ δ ⊆ ball (φ p) (3 * δ) := fun s hs => mem_ball.2
      ((dist_triangle _ s₀ _).trans_lt (by
        rw [mem_closedBall] at hs; rw [mem_ball] at hxb; linarith))
    have happ : ApproximatesLinearOn g L (closedBall s₀ δ) (2 * e).toNNReal := fun s hs t ht => by
      rw [Real.coe_toNNReal _ (by linarith [he.1])]
      change ‖plane ι (f s - Φ x') - plane ι (f t - Φ x') - plane ι (fderiv ℝ f s₀ (s - t))‖ ≤ _
      rw [← plane_sub, ← plane_sub, show f s - Φ x' - (f t - Φ x') = f s - f t by abel]
      exact (norm_plane_le ι _).trans (hlin _ (hδ3 hxb) _ (hsub hs) _ (hsub ht))
    have hg0 : g s₀ = 0 := by simp [g, s₀, hfx, plane_zero]
    obtain ⟨s, hs, hgs⟩ := happ.surjOn_closedBall_of_nonlinearRightInverse rinv hδ.le Subset.rfl
      (show u ∈ closedBall (g s₀) _ by
        rw [hg0, mem_closedBall_zero_iff]
        change ‖u‖ ≤ ((((c / 2)⁻¹.toNNReal : ℝ))⁻¹ - ((2 * e).toNNReal : ℝ)) * δ
        rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by linarith [he.1]),
          inv_inv]
        nlinarith [min_le_right ρ₀ (c * δ / 2), hu, he.2])
    refine ⟨f s, ⟨φ.symm s, rfl⟩, hgs, ?_⟩
    have h1 := hlin _ (hδ3 hxb) _ (hsub hs) _ (hsub (mem_closedBall_self hδ.le))
    rw [hfx] at h1
    have h2 := norm_sub_map_plane_le ι (f s - Φ x') (plane ι (fderiv ℝ f s₀ (s - s₀)))
    rw [show ι (plane ι (fderiv ℝ f s₀ (s - s₀))) = _ from hD (s - s₀),
      show plane ι (f s - Φ x') = u from hgs] at h2
    have h3 := norm_le_norm_add_norm_sub' (f s - Φ x') (ι u)
    have h4 := norm_le_norm_add_norm_sub' (fderiv ℝ f s₀ (s - s₀)) (f s - Φ x')
    rw [norm_sub_rev (fderiv ℝ f s₀ (s - s₀))] at h4
    rw [ι.norm_map] at h3
    nlinarith [hlows _ (hδ3 hxb) (s - s₀), mul_le_mul_of_nonneg_right he.2 (norm_nonneg (s - s₀)),
      mul_nonneg hc0.le (norm_nonneg (s - s₀))]
  · rintro o ho b' ι κ hb ⟨x', hx', hxx, hr, hpos⟩ ⟨y, hy, rfl, hr', hpos'⟩
    obtain rfl := hinj hxx
    obtain ⟨⟨hys, hyb⟩, -, hyo⟩ := hW y (mem_ball.2 ((dist_triangle _ (Φ x') _).trans_lt (by
      rw [mem_ball] at hb hxρ; linarith [min_le_left ρ₀ (c * δ / 2)])))
    have hpair : (φ y, φ x') ∈ ball (φ p, φ p) δ₁ := by
      rw [← ball_prod_same]
      exact ⟨ball_subset_ball (by simp only [δ]; linarith [min_le_right δ₀ δ₁]) hyb,
        ball_subset_ball (by simp only [δ]; linarith [min_le_right δ₀ δ₁]) hxb⟩
    have hG : 0 < G (φ y, φ x') := hball₁ hpair
    obtain ⟨u, hu, hGu⟩ : ∃ u : Fin 2 → E, IsPositiveFrame (o.orient p) (u ∘ Fin.cast hE) ∧
        0 < gramDet (fderiv ℝ f (φ y) (u 0)) (fderiv ℝ f (φ y) (u 1))
          (fderiv ℝ f (φ x') (u 0)) (fderiv ℝ f (φ x') (u 1)) := by
      rcases exists_positive_swap hE (o.orient p) b with h | h
      · exact ⟨_, h, hG⟩
      · refine ⟨_, h, hG.trans_eq ?_⟩
        simp only [G, gramDet, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
    have hfr : ∀ z, z ∈ φ.source → z ∈ I.interior M →
        PreservesOrientation (tangentCoordChange I z p z).toLinearMap (o.orient z) (o.orient p) →
        ∃ w : Fin 2 → E, IsPositiveFrame (o.orient z) (w ∘ Fin.cast hE) ∧
          ∀ i, differential I 𝓘(ℝ, V) Φ z (w i) = fderiv ℝ f (φ z) (u i) := by
      intro z hzs hz hzo
      have hz' : z ∈ (chartAt H p).source := by rwa [← extChartAt_source I]
      have hback : ∀ i, tangentCoordChange I z p z (tangentCoordChange I p z z (u i)) = u i :=
        fun i => tangentCoordChange_symm (mem_chart_source H z) hz' (u i)
      refine ⟨fun i => tangentCoordChange I p z z (u i), ?_, fun i => ?_⟩
      · obtain ⟨h, hiff⟩ := hzo
        refine (hiff _).2 ?_
        convert hu using 1
        funext i
        exact hback (Fin.cast hE i)
      · rw [differential_eq_fderiv_comp hΦ hzs hz]
        exact congrArg (fderiv ℝ f (φ z)) (hback i)
    obtain ⟨w, hw, hDw⟩ := hfr x' hxs hx' (hxo o ho)
    obtain ⟨w', hw', hDw'⟩ := hfr y hys hy (hyo o ho)
    refine cross_plane_pos hr hr' (hpos hE w hw) (hpos' hE w' hw') ?_
    rwa [hDw 0, hDw 1, hDw' 0, hDw' 1]

/-- Near a compact set of interior points the surface is flat at one scale. -/
lemma exists_isFlatAt [CompactSpace M] (hE : finrank ℝ E = 2) (hΦ : ContMDiff I 𝓘(ℝ, V) ∞ Φ)
    (hinj : Function.Injective Φ) (himm : ∀ x, Function.Injective (differential I 𝓘(ℝ, V) Φ x))
    {K : Set V} (hK : IsCompact K) (hKΦ : K ⊆ Φ '' I.interior M) {η : ℝ} (hη : 0 < η)
    {O : Set (ManifoldOrientation I M)} (hO : O.Finite) :
    ∃ r > 0, ∀ a ∈ range Φ ∩ thickening r K, a ∈ Φ '' I.interior M ∧ IsFlatAt I Φ O η r a := by
  have hbd : IsClosed (Φ '' I.boundary M) :=
    ((I.isClosed_boundary (n := ∞) (by simp)).isCompact.image hΦ.continuous).isClosed
  have hdisj : Disjoint K (Φ '' I.boundary M) := by
    refine disjoint_left.2 fun a ha hab => ?_
    obtain ⟨x, hx, rfl⟩ := hKΦ ha
    obtain ⟨y, hy, hyx⟩ := hab
    exact (I.disjoint_interior_boundary (M := M)).le_bot ⟨hx, hinj hyx ▸ hy⟩
  obtain ⟨r₀, hr₀, hr₀d⟩ := hdisj.exists_cthickenings hK hbd
  have hzone : range Φ ∩ cthickening r₀ K ⊆ Φ '' I.interior M := by
    rintro _ ⟨⟨x, rfl⟩, hx⟩
    refine ⟨x, by_contra fun hxi => hr₀d.le_bot ⟨hx, self_subset_cthickening _ ?_⟩, rfl⟩
    exact ⟨x, by rwa [← I.compl_interior], rfl⟩
  have hZ : IsCompact (range Φ ∩ cthickening r₀ K) :=
    (isCompact_range hΦ.continuous).inter_right isClosed_cthickening
  obtain ⟨r, hr, hflat⟩ : ∃ r > 0, ∀ a ∈ range Φ ∩ cthickening r₀ K, IsFlatAt I Φ O η r a := by
    refine hZ.induction_on (p := fun A => ∃ r > 0, ∀ a ∈ A, a ∈ range Φ → IsFlatAt I Φ O η r a)
      ⟨1, one_pos, fun a h => h.elim⟩ (fun A B hAB ⟨r, hr, h⟩ => ⟨r, hr, fun a ha => h a (hAB ha)⟩)
      (fun A B ⟨r, hr, h⟩ ⟨r', hr', h'⟩ => ⟨min r r', lt_min hr hr', fun a ha haS => ?_⟩)
      (fun a ha => ?_) |>.imp fun r h => ⟨h.1, fun a ha => h.2 a ha ha.1⟩
    · exact ha.elim (fun ha => (h a ha haS).mono (min_le_left _ _))
        fun ha => (h' a ha haS).mono (min_le_right _ _)
    · obtain ⟨x, hx, rfl⟩ := hzone ha
      obtain ⟨ρ, hρ, r, hr, h⟩ := exists_isFlatAt_nhds hE hΦ hinj himm hη hx hO
      exact ⟨ball (Φ x) ρ, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hρ), r, hr,
        fun a ha haS => h a ⟨haS, ha⟩⟩
  refine ⟨min r r₀, lt_min hr hr₀, fun a ha => ?_⟩
  have ha' : a ∈ range Φ ∩ cthickening r₀ K :=
    ⟨ha.1, thickening_subset_cthickening_of_le (min_le_right _ _) K ha.2⟩
  exact ⟨hzone ha', (hflat a ha').mono (min_le_left _ _)⟩

/-- Near a compact set of interior points of an embedded surface there is at one scale a plane at
each point over which the surface is a nearly flat graph. -/
theorem exists_flat [CompactSpace M] (hE : finrank ℝ E = 2) (hΦ : ContMDiff I 𝓘(ℝ, V) ∞ Φ)
    (hinj : Function.Injective Φ) (himm : ∀ x, Function.Injective (differential I 𝓘(ℝ, V) Φ x))
    {K : Set V} (hK : IsCompact K) (hKΦ : K ⊆ Φ '' I.interior M) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ a ∈ range Φ ∩ thickening r K, a ∈ Φ '' I.interior M ∧ ∃ ι : ℂ →ₗᵢ[ℝ] V,
      (∀ x ∈ range Φ ∩ ball a r, ∀ y ∈ range Φ ∩ ball a r,
        ‖x - y - ι (plane ι (x - y))‖ ≤ η * ‖x - y‖) ∧
      ∀ u : ℂ, ‖u‖ < r / 2 → ∃ x ∈ range Φ ∩ ball a r, plane ι (x - a) = u := by
  obtain ⟨r, hr, h⟩ := exists_isFlatAt hE hΦ hinj himm hK hKΦ hη finite_empty
  refine ⟨r, hr, fun a ha => ⟨(h a ha).1, ?_⟩⟩
  obtain ⟨⟨x, hx, rfl⟩, hflat⟩ := h a ha
  obtain ⟨ι, hι⟩ := exists_range_eq (Φ := Φ) hE (himm x)
  have ht : IsTangentPlane I Φ (Φ x) ι := ⟨x, hx, rfl, hι⟩
  refine ⟨ι, hflat.near ι ht, fun u hu => ?_⟩
  obtain ⟨y, hy, hyu, hyn⟩ := hflat.onto ι ht u hu
  exact ⟨y, ⟨hy, by rw [mem_ball, dist_eq_norm]; linarith⟩, hyu⟩

/-- On an oriented surface the planes may moreover be parametrised so that any two at nearby
points project to one another positively. -/
theorem exists_flat_oriented [CompactSpace M] (hE : finrank ℝ E = 2) (o : ManifoldOrientation I M)
    (hΦ : ContMDiff I 𝓘(ℝ, V) ∞ Φ) (hinj : Function.Injective Φ)
    (himm : ∀ x, Function.Injective (differential I 𝓘(ℝ, V) Φ x)) {K : Set V} (hK : IsCompact K)
    (hK₀ : K.Nonempty) (hKΦ : K ⊆ Φ '' I.interior M) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∃ chart : V → (ℂ →ₗᵢ[ℝ] V), ∀ a ∈ range Φ ∩ thickening r K,
      a ∈ Φ '' I.interior M ∧
      (∀ x ∈ range Φ ∩ ball a r, ∀ y ∈ range Φ ∩ ball a r,
        ‖x - y - chart a (plane (chart a) (x - y))‖ ≤ η * ‖x - y‖) ∧
      (∀ u : ℂ, ‖u‖ < r / 2 → ∃ x ∈ range Φ ∩ ball a r, plane (chart a) (x - a) = u) ∧
      ∀ b ∈ range Φ ∩ thickening r K, ‖a - b‖ < r / 2 →
        0 < cross (plane (chart b) (chart a 1)) (plane (chart b) (chart a Complex.I)) := by
  obtain ⟨r, hr, h⟩ := exists_isFlatAt hE hΦ hinj himm hK hKΦ hη (finite_singleton o)
  obtain ⟨a₀, ha₀⟩ := hK₀
  obtain ⟨x₀, hx₀, -⟩ := hKΦ ha₀
  have hne : Nonempty (ℂ →ₗᵢ[ℝ] V) := ⟨(exists_range_eq (Φ := Φ) hE (himm x₀)).choose⟩
  have hchart : ∀ a, ∃ ι, a ∈ range Φ ∩ thickening r K → IsPositivePlane Φ o a ι := fun a => by
    by_cases ha : a ∈ range Φ ∩ thickening r K
    · obtain ⟨x, hx, rfl⟩ := (h a ha).1
      exact (exists_isPositivePlane hE o hx (himm x)).imp fun _ hι _ => hι
    · exact ⟨Classical.arbitrary _, fun h => absurd h ha⟩
  choose chart hchart using hchart
  refine ⟨r, hr, chart, fun a ha => ⟨(h a ha).1, (h a ha).2.near _ (hchart a ha).isTangentPlane,
    fun u hu => ?_, fun b hb hab => ?_⟩⟩
  · obtain ⟨y, hy, hyu, hyn⟩ := (h a ha).2.onto _ (hchart a ha).isTangentPlane u hu
    exact ⟨y, ⟨hy, by rw [mem_ball, dist_eq_norm]; linarith⟩, hyu⟩
  · exact (h a ha).2.sign o rfl b _ _ (by rw [mem_ball', dist_eq_norm]; linarith) (hchart a ha)
      (hchart b hb)

end Canon.SurfaceCells
