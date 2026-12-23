/-
Exchanging the two points in the integrals of a kernel over small spheres.
-/
import Canon.Lemmas.Manifold.BoundaryKernel.Puncture
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth
import Canon.Lemmas.Manifold.Integral.ParametricContinuity

/-!
# Small spheres of first and of second points

Let a form on pairs of distinct points, read near the diagonal at an interior point in the
coordinates `(p, r, w) ↦ (p, p + r w)`, extend continuously to `r = 0`.  Then its integrals over
small spheres of second points about a fixed first point and over small spheres of first points
about the fixed second point have limits that differ by the degree of the antipodal map.

* `Manifold.BoundaryKernel.continuous_integral_of_forms`: continuity in a parameter of the
  integral, in any degree.
* `Manifold.BoundaryKernel.integral_pullback_antipode`: the antipodal map and the integral.
* `Manifold.BoundaryKernel.tendsto_integral_sphere_swap`: the comparison of the limits.
-/

open Set Filter Module Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.BoundaryKernel

/-- The integral of a family of forms of top degree whose values on coordinate frames are
continuous depends continuously on the parameter. -/
theorem continuous_integral_of_forms {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {G : Type*} [TopologicalSpace G]
    {J : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    [IsManifold J ∞ N] [T2Space N] [CompactSpace N] {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [FirstCountableTopology X] (o : Orientation J N) {k : ℕ}
    (hk : k = finrank ℝ F) {β : X → (y : N) → TangentSpace J y [⋀^Fin k]→L[ℝ] ℝ}
    (hβ : ∀ c : N, ContinuousOn (fun p : X × N =>
      β p.1 p.2 fun i => chartFrame J c p.2 (Fin.cast hk i)) (univ ×ˢ (extChartAt J c).source)) :
    Continuous fun x => integral J o (β x) := by
  subst hk
  exact continuous_integral_of_forall_continuousOn o hβ

variable {n : ℕ}

/-- The images in the ambient space of the coordinate frames of the sphere are continuous. -/
theorem continuousOn_mvfderiv_chartFrame
    (c : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
    ContinuousOn (fun y => (mvfderiv (𝓡 n) (Subtype.val :
        sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) y
          (chartFrame (𝓡 n) c y i) : EuclideanSpace ℝ (Fin (n + 1))))
      (extChartAt (𝓡 n) c).source := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  set e := extChartAt (𝓡 n) c
  set ι : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1)) :=
    Subtype.val
  have ht : IsOpen e.target := isOpen_extChartAt_target c
  have hι : ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ ι := contMDiff_coe_sphere
  have hg : ContDiffOn ℝ ∞ (ι ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.1 (hι.comp_contMDiffOn (contMDiffOn_extChartAt_symm c))
  have hc := ((hg.continuousOn_fderiv_of_isOpen ht (by simp)).comp (continuousOn_extChartAt c)
    e.mapsTo).clm_apply (continuousOn_const (c := finBasis ℝ (EuclideanSpace ℝ (Fin n)) i))
  refine hc.congr fun y hy => ?_
  have hy' : y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) c).source := by
    rwa [← extChartAt_source (𝓡 n)]
  have hm := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 n) hy'
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hm
  have hs : MDifferentiableAt (𝓡 n) (𝓡 n) e.symm (e y) :=
    ((contMDiffOn_extChartAt_symm c).contMDiffAt (ht.mem_nhds (e.map_source hy))
      ).mdifferentiableAt (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have h2 := mfderiv_comp (e y)
    ((hι (e.symm (e y))).mdifferentiableAt (show (∞ : WithTop ℕ∞) ≠ 0 by simp)) hs
  rw [mfderiv_eq_fderiv, hm] at h2
  show mvfderiv (𝓡 n) ι y (tangentCoordChange (𝓡 n) c y y _) = fderiv ℝ (ι ∘ e.symm) (e y) _
  rw [h2]
  have key : ∀ z, z = y → ∀ w : EuclideanSpace ℝ (Fin n),
      (mfderiv (𝓡 n) (𝓡 (n + 1)) ι z w : EuclideanSpace ℝ (Fin (n + 1))) =
        mvfderiv (𝓡 n) ι y w := by
    rintro z rfl w
    rfl
  exact (key _ (e.left_inv hy) _).symm

/-- The integral of a smooth form pulled back by the antipodal map. -/
theorem integral_pullback_antipode
    {α : (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) →
      TangentSpace (𝓡 n) u [⋀^Fin n]→L[ℝ] ℝ} (hα : IsSmoothForm (𝓡 n) α) :
    integral (𝓡 n) (sphereOrientation n) (pullback (𝓡 n) (𝓡 n)
      (fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => -u) α) =
      (-1 : ℝ) ^ (n + 1) * integral (𝓡 n) (sphereOrientation n) α := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  set A : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    LinearIsometryEquiv.neg ℝ with hA
  let Φ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    ⟨sphereEquiv A, (contMDiff_sphereEquiv (n := n) A).of_le le_top,
      (contMDiff_sphereEquiv (n := n) A.symm).of_le le_top⟩
  have hΦ : (fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => -u) = Φ := by
    funext u
    refine Subtype.ext ?_
    show -(u : EuclideanSpace ℝ (Fin (n + 1))) = A u
    simp [hA]
  have hdet : LinearMap.det (A.toLinearEquiv :
      EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) = (-1) ^ (n + 1) := by
    have h3 : (A.toLinearEquiv : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (n + 1))) = (-1 : ℝ) • LinearMap.id := by
      ext v
      simp [hA]
    rw [h3, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
  rw [hΦ]
  rcases Nat.even_or_odd (n + 1) with hn | hn
  · rw [hn.neg_one_pow, one_mul, integral_pullback_of_preserves (by simp) Φ
      ((preserves_sphereEquiv_iff n A).2 (by rw [hdet, hn.neg_one_pow]; exact one_pos)) hα]
  · rw [hn.neg_one_pow, integral_pullback_of_preserves (by simp) Φ
      ((reverses_sphereEquiv_iff n A).2 (by rw [hdet, hn.neg_one_pow]; norm_num)) hα,
      integral_orientation_neg, neg_one_mul]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] {x : M}
  {η : (z : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z [⋀^Fin n]→L[ℝ] ℝ}

/-- The pull-back by pairs of points read in the chart. -/
theorem pullback_symm_comp {g : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    {u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hg : MDifferentiableAt (𝓡 n)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) g u)
    (h₁ : (g u).1 ∈ interior (extChartAt (𝓡∂ (n + 1)) x).target)
    (h₂ : (g u).2 ∈ interior (extChartAt (𝓡∂ (n + 1)) x).target)
    (v : Fin n → TangentSpace (𝓡 n) u) :
    pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (fun u => ((extChartAt (𝓡∂ (n + 1)) x).symm (g u).1,
          (extChartAt (𝓡∂ (n + 1)) x).symm (g u).2)) η u v =
      formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x, x) η (g u)
        (fun i => (mfderiv (𝓡 n)
          𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) g u (v i) :
          EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))) := by
  set I₂ := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  set e₂ := extChartAt I₂ (x, x) with he₂
  have hgt : g u ∈ interior e₂.target := by
    rw [he₂, extChartAt_prod, PartialEquiv.prod_target, interior_prod_eq]
    exact ⟨h₁, h₂⟩
  have hP : (fun u => ((extChartAt (𝓡∂ (n + 1)) x).symm (g u).1,
      (extChartAt (𝓡∂ (n + 1)) x).symm (g u).2)) = e₂.symm ∘ g := by
    rw [he₂, extChartAt_prod]
    rfl
  have hs : e₂.symm (g u) ∈ (chartAt (ModelProd (EuclideanHalfSpace (n + 1))
      (EuclideanHalfSpace (n + 1))) (x, x)).source := by
    rw [← extChartAt_source I₂]
    exact e₂.map_target (interior_subset hgt)
  have hnh : range I₂ ∈ 𝓝 (g u) := mem_of_superset (mem_interior_iff_mem_nhds.1 hgt)
    (extChartAt_target_subset_range (x, x))
  have hm := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := I₂) hs
  rw [show extChartAt I₂ (x, x) (e₂.symm (g u)) = g u from e₂.right_inv (interior_subset hgt),
    mfderivWithin_of_mem_nhds hnh] at hm
  have hd : MDifferentiableAt
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) I₂ e₂.symm (g u) :=
    ((contMDiffOn_extChartAt_symm (x, x)).contMDiffAt
      (mem_interior_iff_mem_nhds.1 hgt)).mdifferentiableAt (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  rw [hP, pullback_apply, mfderiv_comp u hd hg, hm]
  rfl

/-- **The limits over small spheres of first and of second points.** -/
theorem tendsto_integral_sphere_swap {δ : ℝ} (hδ : 0 < δ)
    (hball : closedBall (extChartAt (𝓡∂ (n + 1)) x x) δ ⊆
      interior (extChartAt (𝓡∂ (n + 1)) x).target)
    (hη : ∀ z : M × M, z.1 ≠ z.2 → ContDiffWithinAt ℝ ∞
      (formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z η)
      (range ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))))
      (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z z))
    {F : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) × ℝ × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}
    (hF : ContinuousOn F {c | c.1 ∈ closedBall (extChartAt (𝓡∂ (n + 1)) x x) δ ∧
      c.1 + c.2.1 • c.2.2 ∈ closedBall (extChartAt (𝓡∂ (n + 1)) x x) δ ∧
      0 ≤ c.2.1 ∧ c.2.2 ≠ 0})
    (hFη : ∀ c, c.1 ∈ closedBall (extChartAt (𝓡∂ (n + 1)) x x) δ →
      c.1 + c.2.1 • c.2.2 ∈ closedBall (extChartAt (𝓡∂ (n + 1)) x x) δ →
      0 < c.2.1 → c.2.2 ≠ 0 →
      F c = (formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x, x) η
        (c.1, c.1 + c.2.1 • c.2.2)).compContinuousLinearMap
          (fderiv ℝ (fun c : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ×
            EuclideanSpace ℝ (Fin (n + 1)) => (c.1, c.1 + c.2.1 • c.2.2)) c))
    {L : ℝ} (hL : Tendsto (fun r : ℝ => integral (𝓡 n) (sphereOrientation n)
      (pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
          ((extChartAt (𝓡∂ (n + 1)) x).symm (extChartAt (𝓡∂ (n + 1)) x x +
            r • (u : EuclideanSpace ℝ (Fin (n + 1)))), x)) η)) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun r : ℝ => integral (𝓡 n) (sphereOrientation n)
      (pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
          (x, (extChartAt (𝓡∂ (n + 1)) x).symm (extChartAt (𝓡∂ (n + 1)) x x +
            r • (u : EuclideanSpace ℝ (Fin (n + 1)))))) η)) (𝓝[>] 0)
      (𝓝 ((-1) ^ (n + 1) * L)) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  set e := extChartAt (𝓡∂ (n + 1)) x
  set c₀ := e x
  set Φ : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) :=
    fun c => (c.1, c.1 + c.2.1 • c.2.2)
  set ι : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1)) :=
    Subtype.val
  have hdim : n = finrank ℝ (EuclideanSpace ℝ (Fin n)) := finrank_euclideanSpace_fin.symm
  -- the curve of spheres, for `a = 0` second points and for `a = 1` first points
  set A : ℝ → ℝ → EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) × ℝ × EuclideanSpace ℝ (Fin (n + 1)) :=
    fun a t v => (c₀ - (a * t) • v, t, v)
  set DA : ℝ → ℝ → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) × ℝ × EuclideanSpace ℝ (Fin (n + 1)) :=
    fun a t => (-((a * t) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))))).prod
      ((0 : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).prod
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1)))))
  have hDA : ∀ a t v, HasFDerivAt (A a t) (DA a t) v := fun a t v =>
    (((hasFDerivAt_id v).const_smul (a * t)).const_sub c₀).prodMk
      ((hasFDerivAt_const t v).prodMk (hasFDerivAt_id v))
  set β : ℝ → Icc (0 : ℝ) δ → (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) →
      TangentSpace (𝓡 n) u [⋀^Fin n]→L[ℝ] ℝ := fun a t u =>
    (F (A a t (ι u))).compContinuousLinearMap
      ((DA a t).comp (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
        mvfderiv (𝓡 n) ι u))
  have hnorm : ∀ (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (a : ℝ) (t : Icc (0 : ℝ) δ),
      a ∈ Icc (0 : ℝ) 1 → c₀ - (a * t) • (ι u) ∈ closedBall c₀ δ ∧
        c₀ - (a * t) • (ι u) + (t : ℝ) • ι u ∈ closedBall c₀ δ := by
    intro u a t ha
    have hu : ‖ι u‖ = 1 := norm_eq_of_mem_sphere u
    have h₁ : c₀ - (a * t) • ι u + (t : ℝ) • ι u = c₀ + ((1 - a) * t) • ι u := by module
    rw [h₁]
    constructor <;>
      rw [mem_closedBall, dist_eq_norm] <;>
      simp only [sub_sub_cancel_left, add_sub_cancel_left, norm_neg, norm_smul, hu, mul_one,
        Real.norm_eq_abs]
    · rw [abs_of_nonneg (mul_nonneg ha.1 t.2.1)]
      nlinarith [ha.2, t.2.1, t.2.2]
    · rw [abs_of_nonneg (mul_nonneg (sub_nonneg.2 ha.2) t.2.1)]
      nlinarith [ha.1, t.2.1, t.2.2]
  have hcont : ∀ a ∈ Icc (0 : ℝ) 1, Continuous fun t : Icc (0 : ℝ) δ =>
      integral (𝓡 n) (sphereOrientation n) (β a t) := by
    intro a ha
    refine continuous_integral_of_forms _ hdim fun c => ?_
    have hval : Continuous fun p : Icc (0 : ℝ) δ × sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
        A a p.1 (ι p.2) := by
      simp only [A, ι]
      fun_prop
    have hFc : Continuous fun p : Icc (0 : ℝ) δ ×
        sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => F (A a p.1 (ι p.2)) :=
      hF.comp_continuous hval fun p => ⟨(hnorm p.2 a p.1 ha).1, (hnorm p.2 a p.1 ha).2, p.1.2.1,
        ne_zero_of_mem_unit_sphere p.2⟩
    have hvec : ∀ i : Fin n, ContinuousOn (fun p : Icc (0 : ℝ) δ ×
        sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => DA a p.1 (mvfderiv (𝓡 n) ι p.2
          (chartFrame (𝓡 n) c p.2 (Fin.cast hdim i)) : EuclideanSpace ℝ (Fin (n + 1))))
        (univ ×ˢ (extChartAt (𝓡 n) c).source) := by
      intro i
      have hw : ContinuousOn (fun p : Icc (0 : ℝ) δ ×
          sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => (mvfderiv (𝓡 n) ι p.2
            (chartFrame (𝓡 n) c p.2 (Fin.cast hdim i)) : EuclideanSpace ℝ (Fin (n + 1))))
          (univ ×ˢ (extChartAt (𝓡 n) c).source) :=
        (continuousOn_mvfderiv_chartFrame c _).comp continuousOn_snd fun p hp => hp.2
      have ht : Continuous fun p : Icc (0 : ℝ) δ ×
          sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => -(a * (p.1 : ℝ)) := by fun_prop
      refine (((ht.continuousOn.smul hw).prodMk
        ((continuousOn_const (c := (0 : ℝ))).prodMk hw))).congr fun p _ => ?_
      simp [DA]
    exact (continuous_eval.comp_continuousOn
      (hFc.continuousOn.prodMk (continuousOn_pi.2 hvec))).congr fun p _ => rfl
  have hpull : ∀ a ∈ Icc (0 : ℝ) 1, ∀ t : Icc (0 : ℝ) δ, 0 < (t : ℝ) →
      pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (fun u => (e.symm (Φ (A a t (ι u))).1, e.symm (Φ (A a t (ι u))).2)) η = β a t := by
    intro a ha t ht
    funext u
    ext v
    have hι : HasMFDerivAt (𝓡 n) (𝓡 (n + 1)) ι u (mfderiv (𝓡 n) (𝓡 (n + 1)) ι u) :=
      ((contMDiff_coe_sphere (n := n) (m := ∞) u).mdifferentiableAt (by simp)).hasMFDerivAt
    have hmem := hnorm u a t ha
    have hΦd : DifferentiableAt ℝ Φ (A a t (ι u)) := by fun_prop
    have hg := HasMFDerivAt.comp u (hΦd.hasFDerivAt.comp (ι u) (hDA a t (ι u))).hasMFDerivAt hι
    refine (pullback_symm_comp (g := fun u => Φ (A a t (ι u))) hg.mdifferentiableAt
      (hball hmem.1) (hball hmem.2) v).trans ?_
    show _ = F (A a t (ι u)) _
    rw [hFη (A a t (ι u)) hmem.1 hmem.2 ht (ne_zero_of_mem_unit_sphere u),
      show (fun u => Φ (A a t (ι u))) = (Φ ∘ A a t) ∘ ι from rfl, hg.mfderiv]
    rfl
  set G : ℝ → Icc (0 : ℝ) δ → ℝ := fun a t => integral (𝓡 n) (sphereOrientation n) (β a t)
  set zero : Icc (0 : ℝ) δ := ⟨0, left_mem_Icc.2 hδ.le⟩
  have hzero : G 1 zero = G 0 zero := by
    simp only [G, β, A, DA, zero, mul_zero]
  have hlim : ∀ a ∈ Icc (0 : ℝ) 1, ∀ f : ℝ → ℝ, (∀ t : Icc (0 : ℝ) δ, 0 < (t : ℝ) →
      f t = G a t) → Tendsto f (𝓝[>] 0) (𝓝 (G a zero)) := by
    intro a ha f hf
    set G' : ℝ → ℝ := fun r => G a (projIcc 0 δ hδ.le r)
    have hG' : Continuous G' := (hcont a ha).comp continuous_projIcc
    have h0 : G' 0 = G a zero := congrArg (G a) (projIcc_left (h := hδ.le))
    refine ((hG'.tendsto' 0 _ h0).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    show G a (projIcc 0 δ hδ.le r) = f r
    rw [projIcc_of_mem _ (Ioo_subset_Icc_self hr)]
    exact (hf ⟨r, Ioo_subset_Icc_self hr⟩ hr.1).symm
  have hsecond := hlim 0 (left_mem_Icc.2 zero_le_one) (fun r => integral (𝓡 n) (sphereOrientation n)
    (pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
        (x, e.symm (c₀ + r • (u : EuclideanSpace ℝ (Fin (n + 1)))))) η)) fun t ht => by
    show _ = integral (𝓡 n) (sphereOrientation n) (β 0 t)
    rw [← hpull 0 (left_mem_Icc.2 zero_le_one) t ht]
    simp only [Φ, A, zero_mul, zero_smul, sub_zero,
      show e.symm c₀ = x from e.left_inv (mem_extChartAt_source x)]
    rfl
  have hfirst := hlim 1 (right_mem_Icc.2 zero_le_one) (fun r => (-1 : ℝ) ^ (n + 1) *
    integral (𝓡 n) (sphereOrientation n) (pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
        (e.symm (c₀ + r • (u : EuclideanSpace ℝ (Fin (n + 1)))), x)) η)) fun t ht => by
    set f := fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
      (e.symm (c₀ + (t : ℝ) • (u : EuclideanSpace ℝ (Fin (n + 1)))), x)
    have hmem : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        c₀ + (t : ℝ) • (u : EuclideanSpace ℝ (Fin (n + 1))) ∈ closedBall c₀ δ := fun u => by
      simp [norm_smul, abs_of_pos ht, t.2.2]
    have hfs : ContMDiff (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ∞ f := by
      refine ContMDiff.prodMk ?_ contMDiff_const
      exact (contMDiffOn_extChartAt_symm x).comp_contMDiff (contMDiff_const.add
        ((contMDiff_const : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞
          fun _ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => (t : ℝ)).smul
            contMDiff_coe_sphere)) fun u => interior_subset (hball (hmem u))
    have hne : ∀ u, (f u).1 ≠ (f u).2 := fun u he => by
      have h1 := congrArg e he
      rw [e.right_inv (interior_subset (hball (hmem u)))] at h1
      have h2 : (t : ℝ) • (u : EuclideanSpace ℝ (Fin (n + 1))) = 0 :=
        left_eq_add.1 (h1.symm : c₀ = c₀ + (t : ℝ) • (u : EuclideanSpace ℝ (Fin (n + 1))))
      exact ne_zero_of_mem_unit_sphere u ((smul_eq_zero.1 h2).resolve_left ht.ne')
    have hα : IsSmoothForm (𝓡 n) (pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) f η) :=
      isSmoothForm_of_forall_contDiffWithinAt fun u =>
        contDiffWithinAt_formInChart_pullback (Eventually.of_forall fun u' => hfs u')
          (hη _ (hne u))
    have hneg : ContMDiff (𝓡 n) (𝓡 n) ∞
        (fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => -u) :=
      (contMDiff_neg_sphere (n := n)).of_le le_top
    rw [← integral_pullback_antipode hα,
      ← pullback_comp (hfs.mdifferentiable (by simp)) (hneg.mdifferentiable (by simp))]
    show _ = integral (𝓡 n) (sphereOrientation n) (β 1 t)
    rw [← hpull 1 (right_mem_Icc.2 zero_le_one) t ht]
    have hf' : f ∘ (fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => -u) =
        fun u => (e.symm (Φ (A 1 t (ι u))).1, e.symm (Φ (A 1 t (ι u))).2) := by
      funext u
      simp only [f, Φ, A, ι, Function.comp_apply, one_mul, coe_neg_sphere, smul_neg,
        sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero,
        show e.symm c₀ = x from e.left_inv (mem_extChartAt_source x)]
    rw [hf']
  rw [hzero] at hfirst
  have := tendsto_nhds_unique hfirst (hL.const_mul ((-1 : ℝ) ^ (n + 1)))
  rwa [this] at hsecond

end Manifold.BoundaryKernel
