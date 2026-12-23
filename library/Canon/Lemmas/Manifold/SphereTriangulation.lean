/-
The sphere triangulated as the boundary of a simplex, and its fundamental cycle.
-/
import Canon.Lemmas.Manifold.SphereFundamentalCycle
import Canon.Lemmas.Triangulation.FundamentalClassMap
import Canon.Lemmas.Triangulation.SimplexBoundaryOrientation
import Canon.Manifold.Orientation.ModelChange
import Canon.StateSum.ManifoldInvariant

/-!
# The sphere as the boundary of a simplex

The simplex of `ℝⁿ⁺¹` with the vertices `-(e₀ + ⋯ + eₙ), e₀, …, eₙ` has the origin in its
interior, and the radial projection from the origin is a homeomorphism from its boundary onto the
unit sphere `Sⁿ`.  This makes the boundary of the `(n + 1)`-simplex a triangulation of the sphere
`Sⁿ` itself, not only of its own realisation; with the signs `(-1) ^ a` on the simplices opposite
the vertices `a`, the singular chain of this triangulation is a fundamental cycle of the sphere
with its standard orientation.

## Main definitions

* `Manifold.simplexVertex n`: the vertices `-(e₀ + ⋯ + eₙ), e₀, …, eₙ`.
* `Manifold.simplexBoundaryHomeomorphSphere n`: the radial projection, a homeomorphism from the
  boundary of the simplex onto the sphere.
* `Manifold.sphereTriangulation n`, `Manifold.sphereTriangulationOrientation n`: the triangulation
  of `Sⁿ` by the boundary of the `(n + 1)`-simplex, and its orientation.

## Main results

* `Manifold.exists_homeomorph_simplexBoundary_sphere`: the radial projection is a homeomorphism.
* `Manifold.singularChain_sphereTriangulationOrientation`: the chain of the oriented triangulation
  is the radially projected boundary of the simplex.
* `Manifold.isFundamentalCycle_sphereTriangulation`: it is a fundamental cycle of the sphere.

## The half-space model

A manifold charted over `ℝᵐ`, `m ≠ 0`, is also a manifold charted over the half-space
(`Manifold.OverHalfSpace`): each chart is followed by the chart `ψ` of the half-space that applies
the exponential to the coordinate `0`.  Fundamental cycles do not see the difference:

* `Manifold.exists_boundary_eq_sub_logShift`: a small affine simplex of a chart `φ` through `x`
  is homologous, away from `x`, to a simplex that is affine in the chart `ψ ∘ φ`.
* `Manifold.IsFundamentalCycle.overHalfSpace`: a fundamental cycle of `(M, o)` is a fundamental
  cycle of `OverHalfSpace m M` with the orientation `OverHalfSpace.orientation m o`.
* `Manifold.IsFundamentalCycle.singularChain_overHalfSpace`,
  `Manifold.isFundamentalCycle_overHalfSpace_sphereTriangulation`: the same for the chain of an
  oriented triangulation, and for the triangulated sphere.
-/

open CategoryTheory Simplicial Opposite
open scoped Manifold
open Module AlgebraicTopology

universe u

namespace Manifold

/-- The vertices `-(e₀ + ⋯ + eₙ), e₀, …, eₙ` of a simplex of `ℝⁿ⁺¹` around the origin. -/
noncomputable def simplexVertex (n : ℕ) : Fin (n + 2) → EuclideanSpace ℝ (Fin (n + 1)) :=
  Fin.cons (-∑ i, EuclideanSpace.single i (1 : ℝ)) fun i => EuclideanSpace.single i 1

/-- The points of the realisation of the boundary of a simplex are the points of the standard
simplex with a vanishing coordinate. -/
theorem mem_realization_simplexBoundary_iff {n : ℕ} {y : Fin (n + 2) → ℝ} :
    y ∈ (AbstractSimplicialComplex.simplexBoundaryB n).stdRealization ↔
      y ∈ stdSimplex ℝ (Fin (n + 2)) ∧ ∃ i, y i = 0 := by
  constructor
  · intro hy
    obtain ⟨s, hs, hy1, hy2⟩ := Set.mem_iUnion₂.1 hy
    obtain ⟨i, hi⟩ : ∃ i, i ∉ s := by
      by_contra hcon
      exact hs.2 (Finset.eq_univ_iff_forall.2 fun i => by_contra fun hi => hcon ⟨i, hi⟩)
    exact ⟨hy1, i, hy2 i hi⟩
  · rintro ⟨hy, i, hi⟩
    refine Set.mem_iUnion₂.2 ⟨Finset.univ.erase i,
      AbstractSimplicialComplex.erase_univ_mem_faces_simplexBoundary i, hy, fun j hj => ?_⟩
    have hji : j = i := by simpa using hj
    rw [hji]
    exact hi

/-- The coordinates of a combination of the vertices `simplexVertex n`: the `k`-th coordinate is
the coefficient of `e_k` minus the coefficient of the vertex `-(e₀ + ⋯ + eₙ)`. -/
theorem sum_smul_simplexVertex_apply (n : ℕ) (y : Fin (n + 2) → ℝ) (k : Fin (n + 1)) :
    (∑ i, y i • simplexVertex n i) k = y k.succ - y 0 := by
  rw [Fin.sum_univ_succ]
  simp only [simplexVertex, Fin.cons_zero, Fin.cons_succ, smul_neg, PiLp.add_apply,
    PiLp.neg_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
    PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

/-- A combination of the vertices `simplexVertex n` with coefficients in the boundary of the
standard simplex is not zero: the origin lies inside the simplex, not on its boundary. -/
theorem sum_smul_simplexVertex_ne_zero {n : ℕ} {y : Fin (n + 2) → ℝ}
    (hy : y ∈ (AbstractSimplicialComplex.simplexBoundaryB n).stdRealization) :
    ∑ i, y i • simplexVertex n i ≠ 0 := by
  obtain ⟨hy1, i0, hi0⟩ := mem_realization_simplexBoundary_iff.1 hy
  intro h0
  have hk : ∀ k : Fin (n + 1), y k.succ = y 0 := fun k => by
    have h1 := sum_smul_simplexVertex_apply n y k
    rw [h0] at h1
    have h2 : (0 : EuclideanSpace ℝ (Fin (n + 1))) k = 0 := rfl
    linarith
  have hall : ∀ j, y j = y 0 := fun j => Fin.cases rfl hk j
  have hz : ∀ j, y j = 0 := fun j => by rw [hall j, ← hall i0, hi0]
  have hsum := hy1.2
  simp [hz] at hsum

/-- **The radial projection.**  The radial projection from the origin is a homeomorphism from
the boundary of the simplex with the vertices `simplexVertex n` onto the unit sphere. -/
theorem exists_homeomorph_simplexBoundary_sphere (n : ℕ) :
    ∃ e : (AbstractSimplicialComplex.simplexBoundaryB n).stdRealization ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ∀ y, (e y : EuclideanSpace ℝ (Fin (n + 1))) =
        ‖∑ i, (y : Fin (n + 2) → ℝ) i • simplexVertex n i‖⁻¹ •
          ∑ i, (y : Fin (n + 2) → ℝ) i • simplexVertex n i := by
  classical
  let L : (Fin (n + 2) → ℝ) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun y => ∑ i, y i • simplexVertex n i
  have hLk : ∀ y k, L y k = y k.succ - y 0 := fun y k => sum_smul_simplexVertex_apply n y k
  have hL0 : ∀ y : (AbstractSimplicialComplex.simplexBoundaryB n).stdRealization,
      L y ≠ 0 := fun y => sum_smul_simplexVertex_ne_zero y.2
  have hLc : Continuous L :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  let f : (AbstractSimplicialComplex.simplexBoundaryB n).stdRealization →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := fun y =>
    ⟨‖L y‖⁻¹ • L y, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hL0 y))]⟩
  have hfc : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun y : (AbstractSimplicialComplex.simplexBoundaryB n).stdRealization =>
        L y := hLc.comp continuous_subtype_val
    exact (h1.norm.inv₀ fun y => norm_ne_zero_iff.2 (hL0 y)).smul h1
  have hinj : Function.Injective f := by
    intro y y' hyy'
    have h1 : ‖L y‖⁻¹ • L y = ‖L y'‖⁻¹ • L y' := congrArg Subtype.val hyy'
    have hny : ‖L y‖ ≠ 0 := norm_ne_zero_iff.2 (hL0 y)
    set c : ℝ := ‖L y‖ * ‖L y'‖⁻¹ with hc
    have hcpos : 0 < c :=
      mul_pos (norm_pos_iff.2 (hL0 y)) (inv_pos.2 (norm_pos_iff.2 (hL0 y')))
    have h2 : L y = c • L y' := by
      have h := congrArg (fun z => ‖L y‖ • z) h1
      simp only [smul_smul, mul_inv_cancel₀ hny, one_smul] at h
      rw [h]
    obtain ⟨hy1, j0, hj0⟩ := mem_realization_simplexBoundary_iff.1 y.2
    obtain ⟨hy1', j1, hj1⟩ := mem_realization_simplexBoundary_iff.1 y'.2
    have h3 : ∀ j, (y : Fin (n + 2) → ℝ) j - (y : Fin (n + 2) → ℝ) 0 =
        c * ((y' : Fin (n + 2) → ℝ) j - (y' : Fin (n + 2) → ℝ) 0) := by
      intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp
      · have h := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) => z k) h2
        simpa only [hLk, PiLp.smul_apply, smul_eq_mul] using h
    have h4 : (y : Fin (n + 2) → ℝ) 0 = c * (y' : Fin (n + 2) → ℝ) 0 := by
      have a1 := h3 j0
      have a2 := h3 j1
      rw [hj0] at a1
      rw [hj1] at a2
      have b1 : 0 ≤ (y' : Fin (n + 2) → ℝ) j0 := hy1'.1 j0
      have b2 : 0 ≤ (y : Fin (n + 2) → ℝ) j1 := hy1.1 j1
      nlinarith [mul_nonneg hcpos.le b1]
    have h5 : ∀ j, (y : Fin (n + 2) → ℝ) j = c * (y' : Fin (n + 2) → ℝ) j := by
      intro j
      have h := h3 j
      linarith
    have hc1 : c = 1 := by
      have s1 := hy1.2
      have s2 := hy1'.2
      have h : ∑ j, (y : Fin (n + 2) → ℝ) j = c * ∑ j, (y' : Fin (n + 2) → ℝ) j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => h5 j
      rw [s1, s2, mul_one] at h
      exact h.symm
    apply Subtype.ext
    funext j
    rw [h5 j, hc1, one_mul]
  have hsurj : Function.Surjective f := by
    intro u
    let c : Fin (n + 2) → ℝ := Fin.cons 0 fun k => (u : EuclideanSpace ℝ (Fin (n + 1))) k
    obtain ⟨j0, -, hj0⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
    let d : Fin (n + 2) → ℝ := fun j => c j - c j0
    have hd0 : ∀ j, 0 ≤ d j := fun j => sub_nonneg.2 (hj0 j (Finset.mem_univ j))
    have hdj0 : d j0 = 0 := sub_self _
    set S : ℝ := ∑ j, d j with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => hd0 j
    have hun : ‖(u : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
    have hSpos : 0 < S := by
      rcases hS0.lt_or_eq with h | h
      · exact h
      · exfalso
        have hall : ∀ j, d j = 0 := fun j =>
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hd0 j).1 h.symm j (Finset.mem_univ j)
        have hcc : ∀ j, c j = c j0 := fun j => sub_eq_zero.1 (hall j)
        have hu : (u : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
          ext k
          have h1 : c k.succ = c 0 := by rw [hcc k.succ, hcc 0]
          simpa [c] using h1
        rw [hu, norm_zero] at hun
        exact zero_ne_one hun
    let y : Fin (n + 2) → ℝ := fun j => d j / S
    have hy : y ∈ (AbstractSimplicialComplex.simplexBoundaryB n).stdRealization :=
      mem_realization_simplexBoundary_iff.2 ⟨⟨fun j => div_nonneg (hd0 j) hS0, by
        rw [← Finset.sum_div, div_self hSpos.ne']⟩, j0, by simp [y, hdj0]⟩
    have hLy : L y = S⁻¹ • (u : EuclideanSpace ℝ (Fin (n + 1))) := by
      ext k
      rw [hLk]
      simp only [y, d, c, Fin.cons_succ, Fin.cons_zero, PiLp.smul_apply, smul_eq_mul]
      field_simp
      ring
    refine ⟨⟨y, hy⟩, Subtype.ext ?_⟩
    show ‖L y‖⁻¹ • L y = u
    rw [hLy, norm_smul, hun, mul_one, norm_inv, Real.norm_of_nonneg hS0, inv_inv, smul_smul,
      mul_inv_cancel₀ hSpos.ne', one_smul]
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) hfc,
    fun y => rfl⟩

/-- The radial projection from the boundary of the simplex with the vertices `simplexVertex n`
onto the unit sphere, as a homeomorphism. -/
noncomputable def simplexBoundaryHomeomorphSphere (n : ℕ) :
    (AbstractSimplicialComplex.simplexBoundaryB n).stdRealization ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  Classical.choose (exists_homeomorph_simplexBoundary_sphere n)

/-- The radial projection sends a point of the boundary of the simplex to the point of the
simplex of `ℝⁿ⁺¹` with the same barycentric coordinates, divided by its norm. -/
theorem coe_simplexBoundaryHomeomorphSphere (n : ℕ)
    (y : (AbstractSimplicialComplex.simplexBoundaryB n).stdRealization) :
    (simplexBoundaryHomeomorphSphere n y : EuclideanSpace ℝ (Fin (n + 1))) =
      ‖∑ i, (y : Fin (n + 2) → ℝ) i • simplexVertex n i‖⁻¹ •
        ∑ i, (y : Fin (n + 2) → ℝ) i • simplexVertex n i :=
  Classical.choose_spec (exists_homeomorph_simplexBoundary_sphere n) y

/-- The triangulation of the sphere `Sⁿ` by the boundary of the `(n + 1)`-simplex: the
triangulation of the boundary of the simplex, moved to the sphere by the radial projection. -/
noncomputable def sphereTriangulation (n : ℕ) :
    TriangulationB (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  (TriangulationB.simplexBoundaryB n).mapHomeomorph (simplexBoundaryHomeomorphSphere n)

/-- The orientation of the triangulation of the sphere by the boundary of the simplex in which
the simplex opposite the vertex `a` has the sign `(-1) ^ a`. -/
noncomputable def sphereTriangulationOrientation (n : ℕ) : (sphereTriangulation n).Orientation n :=
  (TriangulationB.simplexBoundaryB.orientation n).mapHomeomorph (simplexBoundaryHomeomorphSphere n)

/-- The vertices `-(e₀ + ⋯ + eₙ), e₀, …, eₙ` surround the origin. -/
theorem surrounds_simplexVertex (n : ℕ) : Surrounds (simplexVertex n) := by
  refine ⟨⟨fun _ => 1, fun _ => one_pos, ?_⟩, ?_⟩
  · simp only [one_smul]
    rw [Fin.sum_univ_succ]
    simp only [simplexVertex, Fin.cons_zero, Fin.cons_succ]
    exact neg_add_cancel _
  · rw [eq_top_iff, ← (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    refine ⟨i.succ, ?_⟩
    simp only [simplexVertex, Fin.cons_succ, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply]

/-- The face of the simplex opposite the vertex `-(e₀ + ⋯ + eₙ)` is the standard basis, of
determinant `1`. -/
theorem det_simplexVertex_comp_succAbove_zero (n : ℕ) :
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det (simplexVertex n ∘ Fin.succAbove 0) =
      1 := by
  have h : simplexVertex n ∘ Fin.succAbove 0 =
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis := by
    funext i
    simp only [Function.comp_apply, Fin.succAbove_zero, simplexVertex, Fin.cons_succ,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  rw [h, Basis.det_self]

/-- The faces of the simplex with the vertices `simplexVertex n` miss the origin. -/
theorem toMap_affSimplex_simplexVertex_ne_zero (n : ℕ) (j : Fin (n + 2))
    (t : stdSimplex ℝ (Fin (n + 1))) :
    SingularSimplex.toMap (affSimplex (simplexVertex n ∘ j.succAbove)) t ≠ 0 := by
  rw [toMap_affSimplex]
  exact (surrounds_simplexVertex n).sum_smul_succAbove_ne_zero finrank_euclideanSpace_fin j t

/-- The simplex of the triangulation of the sphere opposite the vertex `a` is the radial
projection of the face of the simplex of `ℝⁿ⁺¹` opposite `a`. -/
theorem toSSet_facet_sphereTriangulation (n : ℕ) (a : Fin (n + 2)) :
    TriangulationB.Simplex.toSSet (T := sphereTriangulation n)
        (TriangulationB.simplexBoundaryB.facet a) =
      radialSimplex (affSimplex (simplexVertex n ∘ a.succAbove))
        (toMap_affSimplex_simplexVertex_ne_zero n a) := by
  refine SingularSimplex.ext_toMap fun t => Subtype.ext ?_
  rw [toMap_radialSimplex, toMap_affSimplex]
  have hv : ((TriangulationB.simplexBoundaryB.facet a).vertex : Fin (n + 1) → Fin (n + 2)) =
      a.succAbove := funext (TriangulationB.simplexBoundaryB.facet_vertex a)
  have h1 : ∀ (f : Fin (n + 1) → Fin (n + 2)) (hy : (stdSimplex.map f t : Fin (n + 2) → ℝ) ∈
      (AbstractSimplicialComplex.simplexBoundaryB n).stdRealization),
      (simplexBoundaryHomeomorphSphere n ⟨stdSimplex.map f t, hy⟩ :
        EuclideanSpace ℝ (Fin (n + 1))) =
      ‖∑ k, (t : Fin (n + 1) → ℝ) k • (simplexVertex n ∘ f) k‖⁻¹ •
        ∑ k, (t : Fin (n + 1) → ℝ) k • (simplexVertex n ∘ f) k := by
    intro f hy
    have h := SingularSimplex.affine_map (simplexVertex n) f t
    rw [SingularSimplex.affine_apply, SingularSimplex.affine_apply] at h
    rw [coe_simplexBoundaryHomeomorphSphere, ← h]
  have h : TriangulationB.Simplex.toSSet (T := sphereTriangulation n)
      (TriangulationB.simplexBoundaryB.facet a) = SingularSimplex.ofMap
        (TriangulationB.Simplex.toSingular (T := sphereTriangulation n)
          (TriangulationB.simplexBoundaryB.facet a)) := rfl
  rw [h, SingularSimplex.toMap_ofMap, ← hv]
  exact h1 _ _

/-- The singular chain of the oriented triangulation of the sphere by the boundary of the simplex
is the boundary of the simplex with the vertices `simplexVertex n`, projected radially. -/
theorem singularChain_sphereTriangulationOrientation (n : ℕ) :
    (sphereTriangulationOrientation n).singularChain = sphereBoundaryChain (simplexVertex n) := by
  rw [sphereBoundaryChain_eq_sum _ (toMap_affSimplex_simplexVertex_ne_zero n)]
  refine (Fintype.sum_equiv (TriangulationB.simplexBoundaryB.facetEquiv n) _ _ fun a => ?_).symm
  rw [TriangulationB.simplexBoundaryB.facetEquiv_apply, toSSet_facet_sphereTriangulation]
  congr 1
  have h : (sphereTriangulationOrientation n).sign (TriangulationB.simplexBoundaryB.facet a) =
      (-1) ^ (a : ℕ) := TriangulationB.simplexBoundaryB.orientation_sign_facet a
  rw [h, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

/-- **The triangulated sphere.**  The singular chain of the boundary of the `(n + 1)`-simplex,
as a triangulation of the sphere `Sⁿ` with the signs `(-1) ^ a`, is a fundamental cycle of the
sphere with its standard orientation. -/
theorem isFundamentalCycle_sphereTriangulation (n : ℕ) :
    IsFundamentalCycle (sphereOrientation n) (sphereTriangulationOrientation n).singularChain := by
  rw [singularChain_sphereTriangulationOrientation]
  refine isFundamentalCycle_sphereBoundaryChain n (surrounds_simplexVertex n) ?_
  rw [det_simplexVertex_comp_succAbove_zero]
  exact one_pos

section HalfSpace

variable (m : ℕ) [NeZero m]

/-- The chart of the half-space that applies the exponential to the coordinate `0`, as a map
of `ℝᵐ`: it adds a multiple of the first basis vector. -/
theorem expChart_val_eq (y : EuclideanSpace ℝ (Fin m)) :
    (EuclideanHalfSpace.expChart m y).val =
      y + (Real.exp (y 0) - y 0) • EuclideanSpace.single (0 : Fin m) (1 : ℝ) := by
  rw [EuclideanHalfSpace.expChart_apply]
  ext i
  by_cases h : i = 0
  · subst h
    simp
  · simp [h]

/-- The inverse of the chart of the half-space, on points with positive coordinate `0`. -/
theorem expChart_symm_modelSymm_eq {y : EuclideanSpace ℝ (Fin m)} (hy : 0 < y 0) :
    (EuclideanHalfSpace.expChart m).symm ((𝓡∂ m).symm y) =
      y + (Real.log (y 0) - y 0) • EuclideanSpace.single (0 : Fin m) (1 : ℝ) := by
  rw [EuclideanHalfSpace.expChart_symm_apply]
  ext i
  by_cases h : i = 0
  · subst h
    simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left hy.le]
  · simp [modelWithCornersEuclideanHalfSpace_symm_apply, h]

/-- The derivative of the chart of the half-space at `p`, as a map of `ℝᵐ`: the coordinate `0`
is multiplied by `exp (p 0)`. -/
noncomputable def expChartDeriv (p : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  ContinuousLinearMap.id ℝ _ + (Real.exp (p 0) - 1) •
    (EuclideanSpace.proj (0 : Fin m) : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single (0 : Fin m) (1 : ℝ))

/-- The derivative of the chart of the half-space, in coordinates. -/
theorem expChartDeriv_apply (p v : EuclideanSpace ℝ (Fin m)) :
    expChartDeriv m p v =
      v + ((Real.exp (p 0) - 1) * v 0) • EuclideanSpace.single (0 : Fin m) (1 : ℝ) := by
  simp [expChartDeriv, smul_smul]

/-- The chart of the half-space is differentiable, with the derivative `expChartDeriv`. -/
theorem hasFDerivAt_expChart_val (p : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin m) =>
        (EuclideanHalfSpace.expChart m y).val)
      (expChartDeriv m p) p := by
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin m) => y 0)
      (EuclideanSpace.proj (0 : Fin m) : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (0 : Fin m) : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).hasFDerivAt
  have h1 := ((hasFDerivAt_id p).add
    ((h0.exp.sub h0).smul_const (EuclideanSpace.single (0 : Fin m) (1 : ℝ))))
  have heq : (fun y : EuclideanSpace ℝ (Fin m) =>
      (EuclideanHalfSpace.expChart m y).val) =
      fun y => id y + (Real.exp (y 0) - y 0) • EuclideanSpace.single (0 : Fin m) (1 : ℝ) :=
    funext (expChart_val_eq m)
  rw [heq]
  have hD : expChartDeriv m p = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) +
      (Real.exp (p 0) • (EuclideanSpace.proj (0 : Fin m) : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) -
        (EuclideanSpace.proj (0 : Fin m) : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)).smulRight
        (EuclideanSpace.single (0 : Fin m) (1 : ℝ)) := by
    ext v i
    simp [expChartDeriv, sub_smul]
  rw [hD]
  exact h1

/-- The inverse of the chart of the half-space, read in the linear coordinates given by its
derivative at any point: `v ↦ v + (log (1 + v 0) - v 0) • e₀`. -/
noncomputable def logShift (v : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  v + (Real.log (1 + v 0) - v 0) • EuclideanSpace.single (0 : Fin m) (1 : ℝ)

variable {m}

/-- For `|r| ≤ 1/2` the difference `r - log (1 + r)` lies between `0` and `|r|`. -/
theorem abs_log_one_add_sub_le {r : ℝ} (hr : |r| ≤ 1 / 2) : |Real.log (1 + r) - r| ≤ |r| := by
  have h1 := abs_le.1 hr
  have hpos : 0 < 1 + r := by linarith [h1.1]
  have hup : Real.log (1 + r) ≤ r := by
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have hlow : 1 - (1 + r)⁻¹ ≤ Real.log (1 + r) := Real.one_sub_inv_le_log_of_pos hpos
  have hinv : (1 + r)⁻¹ ≤ 1 - r + 2 * r ^ 2 := by
    rw [inv_le_iff_one_le_mul₀' hpos]
    nlinarith [sq_nonneg r, mul_nonneg (sq_nonneg r) (by linarith [h1.1] : (0 : ℝ) ≤ 1 + 2 * r)]
  have hsq : 2 * r ^ 2 ≤ |r| := by
    have h2 : r ^ 2 = |r| * |r| := by rw [abs_mul_abs_self, sq]
    nlinarith [abs_nonneg r]
  rw [abs_le]
  constructor
  · linarith
  · linarith [abs_nonneg r]

/-- If `s r + (1 - s) log (1 + r) = 0` with `0 ≤ s ≤ 1` and `1 + r > 0`, then `r = 0`. -/
theorem eq_zero_of_mul_add_mul_log_eq_zero {r s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hr : 0 < 1 + r) (h : s * r + (1 - s) * Real.log (1 + r) = 0) : r = 0 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hlog : Real.log (1 + r) < 0 := Real.log_neg hr (by linarith)
    rcases hs0.eq_or_lt with h0 | h0
    · rw [← h0] at h
      simp only [zero_mul, sub_zero, one_mul, zero_add] at h
      exact hlog.ne h
    · nlinarith [mul_nonneg (sub_nonneg.2 hs1) (neg_nonneg.2 hlog.le)]
  · have hlog : 0 < Real.log (1 + r) := Real.log_pos (by linarith)
    rcases hs0.eq_or_lt with h0 | h0
    · rw [← h0] at h
      simp only [zero_mul, sub_zero, one_mul, zero_add] at h
      exact hlog.ne' h
    · nlinarith [mul_nonneg (sub_nonneg.2 hs1) hlog.le]

/-- **From a chart to the same chart followed by the chart of the half-space.**  Let `φ` be a
chart of `X` with values in `ℝᵐ`, with open target, and let `τ` be a singular simplex which is,
in the chart, the affine simplex with the vertices `a`, and passes through `x` only at a point
of the open simplex.  Then, for some `ε > 0`, the simplex `τ` differs by a boundary and a chain
that misses `x` from the simplex `τ'` which reads, in the chart, as
`t ↦ φ x + logShift (ε • (∑ t a - φ x))`: the affine simplex with the vertices
`ψ (φ x) + ψ'(ε • (a k - φ x))` of the half-space, read through the inverse of the chart `ψ` of
the half-space, where `ψ'` is the derivative of `ψ` at `φ x`. -/
theorem exists_boundary_eq_sub_logShift {X : Type u} [TopologicalSpace X] {n : ℕ}
    (φ : PartialEquiv X (EuclideanSpace ℝ (Fin m))) (hφ : ContinuousOn φ.symm φ.target)
    (hopen : IsOpen φ.target) {x : X} (hx : x ∈ φ.source)
    (a : Fin (n + 1) → EuclideanSpace ℝ (Fin m)) (t₀ : stdSimplex ℝ (Fin (n + 1)))
    (hp : ∑ k, t₀.1 k • a k = φ x)
    (hinj : ∀ t : stdSimplex ℝ (Fin (n + 1)), ∑ k, t.1 k • a k = φ x → ∀ k, 0 < t.1 k)
    (hU : ∀ t : stdSimplex ℝ (Fin (n + 1)), ∑ k, t.1 k • a k ∈ φ.target)
    (τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)
    (hτ : ∀ t : stdSimplex ℝ (Fin (n + 1)),
      SingularSimplex.toMap τ t = φ.symm (∑ k, t.1 k • a k)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ (τ' : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)
      (w : singularChain X (n + 1)) (u : singularChain X n),
      (∀ t : stdSimplex ℝ (Fin (n + 1)),
        0 < 1 + (ε • (∑ k, t.1 k • a k - φ x)) 0 ∧
        φ x + logShift m (ε • (∑ k, t.1 k • a k - φ x)) ∈ φ.target ∧
        SingularSimplex.toMap τ' t =
          φ.symm (φ x + logShift m (ε • (∑ k, t.1 k • a k - φ x)))) ∧
      u ∈ singularChainsIn X {x}ᶜ n ∧
      singularChainBoundary X (n + 1) w = Finsupp.single τ 1 - Finsupp.single τ' 1 - u := by
  classical
  set p := φ x with hpdef
  set e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single (0 : Fin m) (1 : ℝ) with he₀
  have he₀0 : e₀ 0 = 1 := by simp [he₀]
  have he₀norm : ‖e₀‖ = 1 := by simp [he₀]
  have hpU : p ∈ φ.target := φ.map_source hx
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hopen p hpU
  let q : stdSimplex ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m) :=
    fun t => ∑ k, t.1 k • a k - p
  have hqc : Continuous q :=
    (continuous_finsetSum _ fun k _ =>
      ((continuous_apply k).comp continuous_subtype_val).smul continuous_const).sub
      continuous_const
  set R : ℝ := ∑ k, ‖a k - p‖ with hR
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun k _ => norm_nonneg _
  have hqR : ∀ t, ‖q t‖ ≤ R := by
    intro t
    have h1 : q t = ∑ k, t.1 k • (a k - p) := by
      simp only [q, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, t.2.2, one_smul]
    rw [h1]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_smul, Real.norm_of_nonneg (t.2.1 k)]
    have hk1 : t.1 k ≤ 1 := by
      rw [← t.2.2]
      exact Finset.single_le_sum (fun i _ => t.2.1 i) (Finset.mem_univ k)
    exact mul_le_of_le_one_left (norm_nonneg _) hk1
  set η : ℝ := min (1 / 2) (ρ / 3) with hη
  have hηpos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη2 : η ≤ 1 / 2 := min_le_left _ _
  have hη3 : η ≤ ρ / 3 := min_le_right _ _
  set ε : ℝ := min 1 (η / (R + 1)) with hε
  have hεpos : 0 < ε := lt_min one_pos (div_pos hηpos (by linarith))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεR : ε * R < η := by
    have h1 : ε ≤ η / (R + 1) := min_le_right _ _
    have h2 : η / (R + 1) * R < η := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 hR0) h2
  have hvnorm : ∀ t, ‖ε • q t‖ < η := fun t => by
    rw [norm_smul, Real.norm_of_nonneg hεpos.le]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hqR t) hεpos.le) hεR
  have hv0 : ∀ t, |(ε • q t) 0| < η := fun t =>
    lt_of_le_of_lt (PiLp.norm_apply_le (ε • q t) 0) (hvnorm t)
  have hpos1 : ∀ t, 0 < 1 + (ε • q t) 0 := fun t => by
    have := (abs_lt.1 (hv0 t)).1
    linarith
  -- the point `p` is met only inside the open simplex
  have hq0 : ∀ t : stdSimplex ℝ (Fin (n + 1)), (∃ i, t.1 i = 0) → q t ≠ 0 := by
    rintro t ⟨i, hi⟩ h
    have := hinj t (sub_eq_zero.1 h) i
    rw [hi] at this
    exact lt_irrefl _ this
  -- the first homotopy: shrinking the simplex towards `p`
  have hG1mem : ∀ (t : stdSimplex ℝ (Fin (n + 1))) (s : unitInterval),
      p + ((1 - (s : ℝ)) + s * ε) • q t ∈ φ.target := by
    intro t s
    set lam : ℝ := (1 - (s : ℝ)) + s * ε with hlam
    have hlam0 : 0 ≤ lam := add_nonneg (sub_nonneg.2 s.2.2) (mul_nonneg s.2.1 hεpos.le)
    have hlam1 : lam ≤ 1 := by nlinarith [s.2.1, s.2.2]
    have ht' : (1 - lam) • t₀.1 + lam • t.1 ∈ stdSimplex ℝ (Fin (n + 1)) :=
      (convex_stdSimplex ℝ _) t₀.2 t.2 (sub_nonneg.2 hlam1) hlam0 (by ring)
    have h1 := hU ⟨_, ht'⟩
    have h2 : ∑ k, ((1 - lam) • t₀.1 + lam • t.1) k • a k = p + lam • q t := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
        Finset.sum_add_distrib, ← Finset.smul_sum, hp, q]
      module
    rw [← h2]
    exact h1
  let H1 : C(stdSimplex ℝ (Fin (n + 1)) × unitInterval, X) :=
    ⟨fun z => φ.symm (p + ((1 - (z.2 : ℝ)) + z.2 * ε) • q z.1),
      hφ.comp_continuous (continuous_const.add
        (((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).add
          ((continuous_subtype_val.comp continuous_snd).mul continuous_const)).smul
          (hqc.comp continuous_fst))) fun z => hG1mem z.1 z.2⟩
  obtain ⟨w1, u1, hu1, hw1⟩ := exists_boundary_eq_sub_of_homotopy ({x}ᶜ : Set X) H1 (by
    intro t ht s
    rw [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro hxs
    have h1 : p + ((1 - (s : ℝ)) + s * ε) • q t = p := by
      have := congrArg φ hxs
      rwa [show H1 (t, s) = φ.symm (p + ((1 - (s : ℝ)) + s * ε) • q t) from rfl,
        φ.right_inv (hG1mem t s)] at this
    have h2 : ((1 - (s : ℝ)) + s * ε) • q t = 0 := by
      rwa [add_eq_left] at h1
    have hlam : 0 < (1 - (s : ℝ)) + s * ε := by nlinarith [s.2.1, s.2.2]
    exact hq0 t ht ((smul_eq_zero.1 h2).resolve_left hlam.ne'))
  -- the second homotopy: straightening the curved simplex
  have hlogc : Continuous fun t : stdSimplex ℝ (Fin (n + 1)) =>
      Real.log (1 + (ε • q t) 0) :=
    Continuous.log (continuous_const.add
      ((PiLp.continuous_apply 2 _ (0 : Fin m)).comp (hqc.const_smul ε)))
      fun t => (hpos1 t).ne'
  have hcoord : Continuous fun t : stdSimplex ℝ (Fin (n + 1)) => (ε • q t) 0 :=
    (PiLp.continuous_apply 2 _ (0 : Fin m)).comp (hqc.const_smul ε)
  have hG2mem : ∀ (t : stdSimplex ℝ (Fin (n + 1))) (s : unitInterval),
      p + (ε • q t + ((1 - (s : ℝ)) * (Real.log (1 + (ε • q t) 0) - (ε • q t) 0)) • e₀) ∈
        φ.target := by
    intro t s
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    have hr : |(ε • q t) 0| ≤ 1 / 2 := (hv0 t).le.trans hη2
    have h1 := abs_log_one_add_sub_le hr
    have h2 : ‖((1 - (s : ℝ)) * (Real.log (1 + (ε • q t) 0) - (ε • q t) 0)) • e₀‖ ≤
        |(ε • q t) 0| := by
      rw [norm_smul, he₀norm, mul_one, Real.norm_eq_abs, abs_mul]
      have h3 : abs (1 - (s : ℝ)) ≤ 1 := abs_le.2 ⟨by linarith [s.2.2], by linarith [s.2.1]⟩
      calc abs (1 - (s : ℝ)) * abs (Real.log (1 + (ε • q t) 0) - (ε • q t) 0)
          ≤ 1 * abs ((ε • q t) 0) := mul_le_mul h3 h1 (abs_nonneg _) zero_le_one
        _ = abs ((ε • q t) 0) := one_mul _
    have h4 := norm_add_le (ε • q t)
      (((1 - (s : ℝ)) * (Real.log (1 + (ε • q t) 0) - (ε • q t) 0)) • e₀)
    linarith [hvnorm t, hv0 t]
  let H2 : C(stdSimplex ℝ (Fin (n + 1)) × unitInterval, X) :=
    ⟨fun z => φ.symm (p + (ε • q z.1 +
        ((1 - (z.2 : ℝ)) * (Real.log (1 + (ε • q z.1) 0) - (ε • q z.1) 0)) • e₀)),
      hφ.comp_continuous (continuous_const.add (((hqc.comp continuous_fst).const_smul ε).add
        (((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
          ((hlogc.comp continuous_fst).sub (hcoord.comp continuous_fst))).smul
          continuous_const))) fun z => hG2mem z.1 z.2⟩
  obtain ⟨w2, u2, hu2, hw2⟩ := exists_boundary_eq_sub_of_homotopy ({x}ᶜ : Set X) H2 (by
    intro t ht s
    rw [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro hxs
    have h1 : p + (ε • q t +
        ((1 - (s : ℝ)) * (Real.log (1 + (ε • q t) 0) - (ε • q t) 0)) • e₀) = p := by
      have := congrArg φ hxs
      rwa [show H2 (t, s) = φ.symm (p + (ε • q t +
          ((1 - (s : ℝ)) * (Real.log (1 + (ε • q t) 0) - (ε • q t) 0)) • e₀)) from rfl,
        φ.right_inv (hG2mem t s)] at this
    have h2 : ε • q t +
        ((1 - (s : ℝ)) * (Real.log (1 + (ε • q t) 0) - (ε • q t) 0)) • e₀ = 0 := by
      rwa [add_eq_left] at h1
    have h3 := congrArg (fun y : EuclideanSpace ℝ (Fin m) => y 0) h2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₀0, mul_one,
      PiLp.zero_apply] at h3
    have h4 : (ε • q t) 0 = 0 := by
      refine eq_zero_of_mul_add_mul_log_eq_zero s.2.1 s.2.2 (hpos1 t) ?_
      simp only [PiLp.smul_apply, smul_eq_mul]
      linarith
    have h5 : ε • q t = 0 := by
      rw [h4] at h2
      simpa using h2
    exact hq0 t ht ((smul_eq_zero.1 h5).resolve_left hεpos.ne'))
  -- the ends of the two homotopies
  have e10 : SingularSimplex.ofMap (H1.comp ⟨fun t => (t, 0), by fun_prop⟩) = τ := by
    rw [← SingularSimplex.ofMap_toMap τ]
    refine congrArg SingularSimplex.ofMap (ContinuousMap.ext fun t => ?_)
    rw [hτ]
    show φ.symm (p + ((1 - ((0 : unitInterval) : ℝ)) + ((0 : unitInterval) : ℝ) * ε) • q t) = _
    simp [q]
  have e11 : SingularSimplex.ofMap (H1.comp ⟨fun t => (t, 1), by fun_prop⟩) =
      SingularSimplex.ofMap (H2.comp ⟨fun t => (t, 1), by fun_prop⟩) := by
    refine congrArg SingularSimplex.ofMap (ContinuousMap.ext fun t => ?_)
    show φ.symm (p + ((1 - ((1 : unitInterval) : ℝ)) + ((1 : unitInterval) : ℝ) * ε) • q t) =
      φ.symm (p + (ε • q t + ((1 - ((1 : unitInterval) : ℝ)) *
        (Real.log (1 + (ε • q t) 0) - (ε • q t) 0)) • e₀))
    simp
  have hshift : ∀ t : stdSimplex ℝ (Fin (n + 1)),
      p + (ε • q t + ((1 - ((0 : unitInterval) : ℝ)) *
        (Real.log (1 + (ε • q t) 0) - (ε • q t) 0)) • e₀) = p + logShift m (ε • q t) := by
    intro t
    rw [Set.Icc.coe_zero, sub_zero, one_mul]
    rfl
  refine ⟨ε, hεpos, SingularSimplex.ofMap (H2.comp ⟨fun t => (t, 0), by fun_prop⟩),
    w2 - w1, u2 - u1, fun t => ⟨hpos1 t, ?_, ?_⟩, Submodule.sub_mem _ hu2 hu1, ?_⟩
  · show p + logShift m (ε • q t) ∈ φ.target
    rw [← hshift t]
    exact hG2mem t 0
  · rw [SingularSimplex.toMap_ofMap]
    show φ.symm (p + (ε • q t + ((1 - ((0 : unitInterval) : ℝ)) *
        (Real.log (1 + (ε • q t) 0) - (ε • q t) 0)) • e₀)) = φ.symm (p + logShift m (ε • q t))
    rw [hshift t]
  · rw [map_sub, hw1, hw2, e10, e11]
    abel

variable (m) in
/-- The inverse of the chart of the half-space at the point `ψ p + ψ' v`, where `ψ'` is the
derivative of the chart `ψ` at `p`: it is `p + logShift v`. -/
theorem expChart_symm_expChart_add_deriv (p v : EuclideanSpace ℝ (Fin m))
    (hv : 0 < 1 + v 0) :
    0 < ((EuclideanHalfSpace.expChart m p).val + expChartDeriv m p v) 0 ∧
      (EuclideanHalfSpace.expChart m).symm
        ((𝓡∂ m).symm ((EuclideanHalfSpace.expChart m p).val + expChartDeriv m p v)) =
        p + logShift m v := by
  have h0 : ((EuclideanHalfSpace.expChart m p).val + expChartDeriv m p v) 0 =
      Real.exp (p 0) * (1 + v 0) := by
    rw [expChart_val_eq, expChartDeriv_apply]
    simp
    ring
  have hpos : 0 < ((EuclideanHalfSpace.expChart m p).val + expChartDeriv m p v) 0 := by
    rw [h0]
    exact mul_pos (Real.exp_pos _) hv
  refine ⟨hpos, ?_⟩
  rw [expChart_symm_modelSymm_eq m hpos, h0, Real.log_mul (Real.exp_pos _).ne' hv.ne',
    Real.log_exp, expChart_val_eq, expChartDeriv_apply, logShift]
  module


variable (m) in
/-- The differential of the identity map from a manifold over `ℝᵐ` to the same manifold charted
over the half-space is the derivative of the chart of the half-space. -/
theorem hasMFDerivAt_overHalfSpace_equiv {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] (x : M) :
    HasMFDerivAt (𝓡 m) (𝓡∂ m)
      (ModelChange.equiv (EuclideanHalfSpace.expChart m) M (chartAt_mem_source_expChart m M)) x
      (expChartDeriv m (chartAt (EuclideanSpace ℝ (Fin m)) x x)) := by
  refine ⟨(ModelChange.homeomorph _ M _).continuous.continuousAt, ?_⟩
  have h1 := hasFDerivAt_expChart_val m (chartAt (EuclideanSpace ℝ (Fin m)) x x)
  have h2 : writtenInExtChartAt (𝓡 m) (𝓡∂ m) x
      (ModelChange.equiv (EuclideanHalfSpace.expChart m) M (chartAt_mem_source_expChart m M))
      =ᶠ[nhds (chartAt (EuclideanSpace ℝ (Fin m)) x x)]
      fun y : EuclideanSpace ℝ (Fin m) => (EuclideanHalfSpace.expChart m y).val := by
    filter_upwards [(chartAt (EuclideanSpace ℝ (Fin m)) x).open_target.mem_nhds
      (mem_chart_target _ x)] with y hy
    show (EuclideanHalfSpace.expChart m (chartAt (EuclideanSpace ℝ (Fin m)) x
      ((chartAt (EuclideanSpace ℝ (Fin m)) x).symm y))).val = _
    rw [(chartAt (EuclideanSpace ℝ (Fin m)) x).right_inv hy]
  exact (h1.congr_of_eventuallyEq h2).hasFDerivWithinAt


/-- **Fundamental cycles and the half-space model.**  A fundamental cycle of an oriented manifold
charted over `ℝᵐ` is a fundamental cycle of the same manifold charted over the half-space, with
the corresponding orientation. -/
theorem IsFundamentalCycle.overHalfSpace {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) 1 M]
    {o : Orientation (𝓡 m) M} {n : ℕ} {z : singularChain M n} (hz : IsFundamentalCycle o z) :
    IsFundamentalCycle (OverHalfSpace.orientation m o)
      (Finsupp.lmapDomain ℤ ℤ ((TopCat.toSSet.map (TopCat.ofHom
        (ModelChange.homeomorph (EuclideanHalfSpace.expChart m) M
          (chartAt_mem_source_expChart m M) : C(M, OverHalfSpace m M)))).app (op ⦋n⦌)) z) := by
  classical
  have hz' : Finsupp.lmapDomain ℤ ℤ ((TopCat.toSSet.map (TopCat.ofHom
        (ModelChange.homeomorph (EuclideanHalfSpace.expChart m) M
          (chartAt_mem_source_expChart m M) : C(M, OverHalfSpace m M)))).app (op ⦋n⦌)) z =
      (show singularChain (OverHalfSpace m M) n from z) := by
    have hid : ∀ σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋n⦌,
        ((TopCat.toSSet.map (TopCat.ofHom
          (ModelChange.homeomorph (EuclideanHalfSpace.expChart m) M
            (chartAt_mem_source_expChart m M) : C(M, OverHalfSpace m M)))).app (op ⦋n⦌)) σ =
          (show (TopCat.toSSet.obj (TopCat.of (OverHalfSpace m M))) _⦋n⦌ from σ) :=
      fun σ => rfl
    rw [Finsupp.lmapDomain_apply]
    exact (Finsupp.mapDomain_congr fun σ _ => hid σ).trans Finsupp.mapDomain_id
  rw [hz']
  obtain ⟨hfin, hbd, hloc⟩ := hz
  refine ⟨hfin, ?_, ?_⟩
  · have h1 : (𝓡 m).boundary M = ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
    have h2 : (𝓡∂ m).boundary (OverHalfSpace m M) = ∅ :=
      ModelWithCorners.Boundaryless.boundary_eq_empty
    rw [h2]
    rw [h1] at hbd
    exact hbd
  · intro x' _
    -- the point, as a point of `M`
    let x : M := x'
    obtain ⟨a, b, t₀, τ, w, u, c, hb, hor, ht₀, hcenter, hτ, hu, hw⟩ :=
      hloc x BoundarylessManifold.isInteriorPoint
    set p : EuclideanSpace ℝ (Fin m) := extChartAt (𝓡 m) x x with hp
    -- the simplex meets `p` only at `t₀`: its vertices are affinely independent
    have hinj : ∀ t : stdSimplex ℝ (Fin (n + 1)), ∑ k, t.1 k • a k = p → ∀ k, 0 < t.1 k := by
      intro t ht
      suffices h : t = t₀ by
        rw [h]
        exact ht₀
      have hd0 : ∑ k, (t.1 k - t₀.1 k) = 0 := by
        rw [Finset.sum_sub_distrib, t.2.2, t₀.2.2, sub_self]
      have hd : ∑ k, (t.1 k - t₀.1 k) • (a k - a 0) = 0 := by
        simp only [smul_sub, sub_smul, Finset.sum_sub_distrib, ← Finset.sum_smul]
        rw [ht, hcenter, t.2.2, t₀.2.2]
        simp
      rw [Fin.sum_univ_succ, sub_self, smul_zero, zero_add] at hd
      have hd' : ∑ i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin m))),
          (t.1 (finCongr hfin i).succ - t₀.1 (finCongr hfin i).succ) • b i = 0 := by
        refine Eq.trans (Fintype.sum_equiv (finCongr hfin) _ _ fun i => ?_) hd
        rw [hb i (finCongr hfin i).succ (by simp)]
        rfl
      have hli := Fintype.linearIndependent_iff.1 b.linearIndependent _ hd'
      have hsucc : ∀ j : Fin n, t.1 j.succ = t₀.1 j.succ := by
        intro j
        have := hli ((finCongr hfin).symm j)
        rw [Equiv.apply_symm_apply] at this
        exact sub_eq_zero.1 this
      have hzero : t.1 0 = t₀.1 0 := by
        rw [Fin.sum_univ_succ] at hd0
        have h1 : ∑ j : Fin n, (t.1 j.succ - t₀.1 j.succ) = 0 :=
          Finset.sum_eq_zero fun j _ => sub_eq_zero.2 (hsucc j)
        rw [h1, add_zero] at hd0
        exact sub_eq_zero.1 hd0
      exact Subtype.ext (funext fun k => Fin.cases hzero hsucc k)
    obtain ⟨ε, hε, τ', w', u', hτ', hu', hw'⟩ := exists_boundary_eq_sub_logShift
      (extChartAt (𝓡 m) x) (continuousOn_extChartAt_symm x) (isOpen_extChartAt_target x)
      (mem_extChartAt_source x) a t₀ hcenter hinj (fun t => (hτ t).1) τ (fun t => (hτ t).2)
    -- the differential of the identity map carries the orientation to the new one
    obtain ⟨A, hA, hAo⟩ := ModelChange.preserves_equiv (contMDiffOn_expChart m 1)
      (contMDiffOn_expChart_symm m 1) o x
    have hAD : ∀ v, A v = expChartDeriv m p v := by
      intro v
      rw [hA, (hasMFDerivAt_overHalfSpace_equiv m x).mfderiv]
      rfl
    have hAo' : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) A
        (o.toFun x) = (OverHalfSpace.orientation m o).toFun x' := by
      have h2 : ∀ (e : finrank ℝ (EuclideanSpace ℝ (Fin m)) = finrank ℝ (EuclideanSpace ℝ (Fin m)))
          (y : _root_.Orientation ℝ (TangentSpace (𝓡∂ m) x')
            (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m))))),
          _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ m) x') (finCongr e) y = y := by
        intro e y
        rw [finCongr_refl, _root_.Orientation.reindex_refl]
        rfl
      exact (h2 A.finrank_eq _).symm.trans hAo
    -- the new simplex
    let a' : Fin (n + 1) → EuclideanSpace ℝ (Fin m) := fun k =>
      (EuclideanHalfSpace.expChart m p).val + expChartDeriv m p (ε • (a k - p))
    have hsum : ∀ t : stdSimplex ℝ (Fin (n + 1)), ∑ k, t.1 k • a' k =
        (EuclideanHalfSpace.expChart m p).val +
          expChartDeriv m p (ε • (∑ k, t.1 k • a k - p)) := by
      intro t
      have h1 : ∑ k, t.1 k • a k - p = ∑ k, t.1 k • (a k - p) := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, t.2.2, one_smul]
      rw [h1, Finset.smul_sum, map_sum]
      simp only [a', smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, t.2.2, one_smul]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, map_smul, map_smul]
      exact smul_comm _ _ _
    let bε : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) ℝ (TangentSpace (𝓡 m) x) :=
      b.unitsSMul fun _ => Units.mk0 ε hε.ne'
    have hbε : bε.orientation = b.orientation := by
      rw [Basis.orientation_unitsSMul]
      refine Module.Ray.units_smul_of_pos _ ?_ _
      rw [Units.val_inv_eq_inv_val, inv_pos, Units.coe_prod]
      exact Finset.prod_pos fun _ _ => hε
    let b' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) ℝ (TangentSpace (𝓡∂ m) x') :=
      bε.map A
    have hb'or : b'.orientation =
        _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) A b.orientation := by
      rw [← hbε]
      exact Basis.orientation_map bε A
    refine ⟨a', b', t₀, τ', w + c • w', u + c • u', c, ?_, ?_, ht₀, ?_, ?_, ?_, ?_⟩
    · intro i k hk
      show A (bε i) = a' k - a' 0
      rw [hAD, Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0, hb i k hk]
      simp only [a', add_sub_add_left_eq_sub]
      rw [← map_sub, ← smul_sub, sub_sub_sub_cancel_right]
      rfl
    · rcases hor with ⟨h1, hc⟩ | ⟨h1, hc⟩
      · exact Or.inl ⟨by rw [hb'or, h1, hAo'], hc⟩
      · refine Or.inr ⟨?_, hc⟩
        rw [hb'or, h1, _root_.Orientation.map_neg, hAo']
        rfl
    · rw [hsum t₀, hcenter, sub_self, smul_zero, map_zero, add_zero]
      rfl
    · intro t
      obtain ⟨h1, h2, h3⟩ := hτ' t
      obtain ⟨h4, h5⟩ := expChart_symm_expChart_add_deriv m p _ h1
      rw [← hsum t] at h4 h5
      refine ⟨?_, ?_⟩
      · rw [extChartAt_target]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · show 0 < ((𝓡∂ m).symm (∑ k, t.1 k • a' k)).1 0
          rw [modelWithCornersEuclideanHalfSpace_symm_apply]
          simpa using h4
        · show (EuclideanHalfSpace.expChart m).symm ((𝓡∂ m).symm (∑ k, t.1 k • a' k)) ∈
            (chartAt (EuclideanSpace ℝ (Fin m)) x).target
          rw [h5]
          have h6 := h2
          rw [extChartAt_target] at h6
          exact h6.1
        · rw [range_modelWithCornersEuclideanHalfSpace]
          exact h4.le
      · show SingularSimplex.toMap τ' t = (chartAt (EuclideanSpace ℝ (Fin m)) x).symm
          ((EuclideanHalfSpace.expChart m).symm ((𝓡∂ m).symm (∑ k, t.1 k • a' k)))
        rw [h5]
        exact h3
    · exact Submodule.add_mem _ hu (Submodule.smul_mem _ c hu')
    · show singularChainBoundary M (n + 1) (w + c • w') =
        z - Finsupp.single τ' c - (u + c • u')
      rw [map_add, map_smul, hw, hw']
      have e2 : (Finsupp.single τ' c : singularChain M n) = c • Finsupp.single τ' 1 := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      have e3 : (Finsupp.single τ c : singularChain M n) = c • Finsupp.single τ 1 := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [e2, e3]
      module

/-- The singular chain of an oriented triangulation moved along a homeomorphism is the image of
the singular chain of the triangulation. -/
theorem _root_.TriangulationB.Orientation.singularChain_mapHomeomorph {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {d : ℕ} {T : TriangulationB X}
    (oT : T.Orientation d) (e : X ≃ₜ Y) :
    (oT.mapHomeomorph e).singularChain =
      Finsupp.lmapDomain ℤ ℤ
        ((TopCat.toSSet.map (TopCat.ofHom (e : C(X, Y)))).app (op ⦋d⦌)) oT.singularChain := by
  rw [TriangulationB.Orientation.singularChain, TriangulationB.Orientation.singularChain, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rfl

/-- **Triangulations and the half-space model.**  If the singular chain of an oriented
triangulation is a fundamental cycle of an oriented manifold charted over `ℝᵐ`, then the same
triangulation, moved along the identity map, has a fundamental cycle of the manifold charted over
the half-space as its singular chain. -/
theorem IsFundamentalCycle.singularChain_overHalfSpace {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) 1 M]
    {o : Orientation (𝓡 m) M} {n : ℕ} {T : TriangulationB M} {oT : T.Orientation n}
    (h : IsFundamentalCycle o oT.singularChain) :
    IsFundamentalCycle (OverHalfSpace.orientation m o)
      (oT.mapHomeomorph (ModelChange.homeomorph (EuclideanHalfSpace.expChart m) M
        (chartAt_mem_source_expChart m M))).singularChain := by
  rw [TriangulationB.Orientation.singularChain_mapHomeomorph]
  exact h.overHalfSpace

variable (m) in
/-- **The triangulated sphere over the half-space.**  The sphere `Sᵐ`, `m ≠ 0`, charted over the
half-space, with the orientation that corresponds to its standard orientation: the boundary of
the `(m + 1)`-simplex, as a triangulation with the signs `(-1) ^ a`, has a fundamental cycle as
its singular chain. -/
theorem isFundamentalCycle_overHalfSpace_sphereTriangulation :
    IsFundamentalCycle (OverHalfSpace.orientation m (sphereOrientation m))
      ((sphereTriangulationOrientation m).mapHomeomorph
        (ModelChange.homeomorph (EuclideanHalfSpace.expChart m)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
          (chartAt_mem_source_expChart m _))).singularChain :=
  (isFundamentalCycle_sphereTriangulation m).singularChain_overHalfSpace

end HalfSpace

end Manifold
