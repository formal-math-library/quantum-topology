/-
The positive orderings of the boundary of a simplex as a triangulated sphere.
-/
import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.Lemmas.Manifold.Orientation.OpensExtend
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Triangulation.PositiveOrdering

/-!
# Positive orderings on the sphere

The sphere `Sⁿ` is triangulated by the radial projection of the simplex with the vertices
`-(e₀ + ⋯ + eₙ), e₀, …, eₙ`.  An ordering `s` of a facet is positive for the standard orientation
exactly when the vectors of its vertices have positive determinant, and the same holds in every
manifold that receives the sphere by a map under which the orientations correspond.
-/

open scoped Manifold
open Module

noncomputable section

namespace Manifold

variable {n : ℕ}

/-- Adding multiples of the first vector to the others keeps the determinant. -/
theorem det_cons_add_smul_const (e : Basis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1))))
    (x : EuclideanSpace ℝ (Fin (n + 1))) (w : Fin n → EuclideanSpace ℝ (Fin (n + 1)))
    (c : Fin n → ℝ) :
    e.det (Fin.cons x fun j => w j + c j • x) = e.det (Fin.cons x w) := by
  rw [Basis.det_apply, Basis.det_apply, ← Matrix.det_transpose,
    ← Matrix.det_transpose (e.toMatrix (Fin.cons x w))]
  refine Matrix.det_eq_of_forall_row_eq_smul_add_const (Fin.cons 0 c) 0 rfl fun i j => ?_
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [Basis.toMatrix_apply]

/-- The point of the simplex spanned by the vertices `s` with the coordinates `t`. -/
def facetPoint (s : Fin (n + 1) → Fin (n + 2)) (t : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  simplexVertex n (s 0) + ∑ i, t i • (simplexVertex n (s i.succ) - simplexVertex n (s 0))

/-- The combination of the vertices with the barycentric coordinates of `t` along `s` is the
point of the facet. -/
theorem sum_map_barycentric_smul_simplexVertex (s : Fin (n + 1) → Fin (n + 2))
    (t : TriangulationB.openSimplex n) :
    ∑ i, stdSimplex.map s (TriangulationB.barycentric t) i • simplexVertex n i =
      facetPoint s t.1 := by
  classical
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_smul]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl
    fun a (ha : a ∈ Finset.univ.filter fun a => s a = i) =>
      congrArg (fun b => TriangulationB.barycentric t a • simplexVertex n b)
        (Finset.mem_filter.1 ha).2.symm) ?_
  rw [Finset.sum_fiberwise Finset.univ s
    fun a => TriangulationB.barycentric t a • simplexVertex n (s a), Fin.sum_univ_succ]
  show (1 - ∑ i, t.1 i) • simplexVertex n (s 0) + ∑ i, t.1 i • simplexVertex n (s i.succ) = _
  simp only [facetPoint, smul_sub, Finset.sum_sub_distrib, sub_smul, one_smul, ← Finset.sum_smul]
  abel

variable {s : Fin (n + 1) → Fin (n + 2)} (hs : Function.Injective s)

include hs in
/-- A facet of the boundary of the simplex is a face. -/
theorem image_mem_simplexBoundary :
    Finset.univ.image s ∈ (AbstractSimplicialComplex.simplexBoundaryB n).faces := by
  refine ⟨Finset.univ_nonempty.image s, fun h => ?_⟩
  have := congrArg Finset.card h
  rw [Finset.card_image_of_injective _ hs] at this
  simp at this

/-- The point of the open facet in the sphere. -/
def facetRadial (t : TriangulationB.openSimplex n) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  ⟨‖facetPoint s t.1‖⁻¹ • facetPoint s t.1, by
    have h : facetPoint s t.1 ≠ 0 := by
      rw [← sum_map_barycentric_smul_simplexVertex]
      exact sum_smul_simplexVertex_ne_zero (AbstractSimplicialComplex.map_mem_realization _ s
        (image_mem_simplexBoundary hs) (fun j => Finset.mem_image_of_mem s (Finset.mem_univ j)) _)
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩

/-- The triangulation sends barycentric coordinates to the radial image of the facet. -/
theorem simplexBoundaryHomeomorphSphere_barycentric (t : TriangulationB.openSimplex n)
    (h : (stdSimplex.map s (TriangulationB.barycentric t) : Fin (n + 2) → ℝ) ∈
      (AbstractSimplicialComplex.simplexBoundaryB n).stdRealization) :
    simplexBoundaryHomeomorphSphere n ⟨_, h⟩ = facetRadial hs t := by
  refine Subtype.ext ((coe_simplexBoundaryHomeomorphSphere n _).trans ?_)
  show _ = ‖facetPoint s t.1‖⁻¹ • facetPoint s t.1
  rw [sum_map_barycentric_smul_simplexVertex]

/-- A point of the open facet, as a point of `ℝⁿ⁺¹`, is not zero. -/
theorem facetPoint_ne_zero (hs : Function.Injective s) (t : TriangulationB.openSimplex n) :
    facetPoint s t.1 ≠ 0 := fun h => by
  have h1 : ‖facetPoint s t.1‖⁻¹ * ‖facetPoint s t.1‖ = 1 := by
    have := (facetRadial hs t).2
    rwa [mem_sphere_zero_iff_norm, facetRadial, norm_smul, norm_inv, norm_norm] at this
  rw [h, norm_zero, mul_zero] at h1
  exact zero_ne_one h1

/-- The radial image of the open facet is smooth. -/
theorem contMDiff_facetRadial : ContMDiff (𝓡 n) (𝓡 n) 1 (facetRadial hs) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  refine ContMDiff.codRestrict_sphere ?_ _
  intro t
  have hL : ContDiff ℝ 1 (facetPoint s) :=
    contDiff_const.add (ContDiff.sum fun i _ =>
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).smul contDiff_const)
  have h0 := facetPoint_ne_zero hs t
  exact ((((hL.contDiffAt.norm ℝ h0).inv (norm_ne_zero_iff.2 h0)).smul hL.contDiffAt).contMDiffAt
    ).comp t contMDiff_subtype_val.contMDiffAt

open Classical in
/-- The radial image of the facet, extended to the whole of `ℝⁿ`. -/
def facetRadialExt (y : EuclideanSpace ℝ (Fin n)) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  if h : y ∈ TriangulationB.openSimplex n then facetRadial hs ⟨y, h⟩
  else ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The radial image of a facet preserves orientation at a point exactly when the vectors of the
vertices have positive determinant. -/
theorem preservesAt_facetRadial_iff (t : TriangulationB.openSimplex n) :
    ((Orientation.euclidean n).restrictOpens (TriangulationB.openSimplex n)).PreservesAt
        (sphereOrientation n) (facetRadial hs) t ↔
      0 < (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det (simplexVertex n ∘ s) := by
  classical
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set f := facetRadialExt hs
  have hfe : ∀ y : TriangulationB.openSimplex n, f y.1 = facetRadial hs y := fun y => dif_pos y.2
  have hfd : MDifferentiableAt (𝓡 n) (𝓡 n) f t.1 :=
    (contMDiffAt_of_eq_on_opens (contMDiff_facetRadial hs) hfe t).mdifferentiableAt one_ne_zero
  have hcomp : f ∘ Subtype.val = facetRadial hs := funext hfe
  have hiff : ((Orientation.euclidean n).restrictOpens (TriangulationB.openSimplex n)).PreservesAt
      (sphereOrientation n) (facetRadial hs) t ↔
        (Orientation.euclidean n).PreservesAt (sphereOrientation n) f t.1 := by
    rw [← hcomp]
    exact ⟨fun h => Orientation.PreservesAt.of_comp_right
        (Orientation.restrictOpens_preserves _ _ t) h hfd
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero),
      fun h => h.comp (Orientation.restrictOpens_preserves _ _ t) hfd
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)⟩
  rw [hiff, preservesAt_euclidean_sphereOrientation_iff n hfd]
  set L := facetPoint s
  set B : Fin n → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun j => simplexVertex n (s j.succ) - simplexVertex n (s 0)
  set a : EuclideanSpace ℝ (Fin n) → ℝ := fun y => ‖L y‖⁻¹
  have h0 : L t.1 ≠ 0 := facetPoint_ne_zero hs t
  have ha : 0 < a t.1 := inv_pos.2 (norm_pos_iff.2 h0)
  have hev : (fun y => (f y : EuclideanSpace ℝ (Fin (n + 1)))) =ᶠ[nhds t.1]
      fun y => a y • L y := by
    filter_upwards [(TriangulationB.openSimplex n).2.mem_nhds t.2] with y hy
    exact congrArg Subtype.val (hfe ⟨y, hy⟩)
  have hL : HasFDerivAt L (∑ i, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (B i)) t.1 :=
    (HasFDerivAt.fun_sum fun i _ =>
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := t.1)).smul_const (B i)).const_add _
  have hd : DifferentiableAt ℝ a t.1 :=
    (hL.differentiableAt.norm ℝ h0).inv (norm_ne_zero_iff.2 h0)
  have hcol : (fun j : Fin n => fderiv ℝ (fun y => (f y : EuclideanSpace ℝ (Fin (n + 1)))) t.1
      (EuclideanSpace.single j (1 : ℝ))) = fun j => a t.1 • B j +
        ((fderiv ℝ a t.1 (EuclideanSpace.single j (1 : ℝ))) / a t.1) • (a t.1 • L t.1) := by
    funext j
    rw [hev.fderiv_eq, (hd.hasFDerivAt.fun_smul hL).fderiv]
    simp [smul_smul, ha.ne', Finset.sum_ite_eq', ite_smul]
  rw [hcol, show (f t.1 : EuclideanSpace ℝ (Fin (n + 1))) = a t.1 • L t.1 from
    congrArg Subtype.val (hfe t), det_cons_add_smul_const]
  set e := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  have h1 : (Fin.cons (a t.1 • L t.1) fun j => a t.1 • B j) =
      fun i => a t.1 • (Fin.cons (L t.1) B : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) i := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> simp
  have h2 : e.det (Fin.cons (L t.1) B) = e.det (simplexVertex n ∘ s) := by
    have hsplit : L t.1 = simplexVertex n (s 0) + ∑ i, t.1 i • B i := rfl
    rw [← Fin.update_cons_zero (x := simplexVertex n (s 0)), hsplit]
    rw [AlternatingMap.map_update_add, AlternatingMap.map_update_sum]
    simp only [AlternatingMap.map_update_smul]
    rw [Finset.sum_eq_zero fun i _ => ?_, add_zero, Fin.update_cons_zero]
    · have hB : B = fun j => simplexVertex n (s j.succ) + (-1 : ℝ) • simplexVertex n (s 0) :=
        funext fun j => by simp only [B, neg_smul, one_smul, sub_eq_add_neg]
      rw [hB, det_cons_add_smul_const]
      congr 1
      funext i
      refine Fin.cases ?_ (fun _ => ?_) i <;> simp
    · rw [AlternatingMap.map_eq_zero_of_eq e.det _ (i := 0) (j := i.succ) ?_
        (Fin.succ_ne_zero i).symm, smul_zero]
      simp
  rw [h1, AlternatingMap.map_smul_univ, h2, smul_eq_mul]
  exact mul_pos_iff_of_pos_left (Finset.prod_pos fun _ _ => ha)

/-- **Positive facets of the sphere.**  Let `Φ` be a map of the sphere to an oriented manifold `M`
under which maps of open simplices into the sphere and into `M` preserve orientation together, and
let `π : M → X` be injective, with `π ∘ Φ` a homeomorphism `h` of the sphere with `X`.  For the
triangulation of the sphere carried to `X` by `h` an ordering of a facet is positive exactly when
the vectors of its vertices have positive determinant. -/
theorem isPositiveOrdering_sphereTriangulation_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {X : Type} [TopologicalSpace X]
    (o : Orientation I M) {π : M → X} (hπ : Function.Injective π)
    {Φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → M}
    (hΦ : ∀ c : TriangulationB.openSimplex n → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      MDifferentiable (𝓡 n) (𝓡 n) c →
        (((Orientation.euclidean n).restrictOpens _).Preserves o (fun t => Φ (c t)) ↔
          ((Orientation.euclidean n).restrictOpens _).Preserves (sphereOrientation n) c))
    (h : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ X) (hh : ∀ x, π (Φ x) = h x)
    (s : Fin (n + 1) → Fin (n + 2)) :
    ((sphereTriangulation n).mapHomeomorph h).IsPositiveOrderingOver o π s ↔
      Function.Injective s ∧
        0 < (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det (simplexVertex n ∘ s) := by
  have key : ∀ hs : Function.Injective s, ∀ t : TriangulationB.openSimplex n,
      ∀ hm : (stdSimplex.map s (TriangulationB.barycentric t) : Fin (n + 2) → ℝ) ∈
        (AbstractSimplicialComplex.simplexBoundaryB n).stdRealization,
      ((sphereTriangulation n).mapHomeomorph h).toHomeomorph ⟨_, hm⟩ = π (Φ (facetRadial hs t)) :=
    fun hs t hm => by
      rw [hh, ← simplexBoundaryHomeomorphSphere_barycentric hs t hm]
      rfl
  obtain ⟨t₀⟩ : Nonempty (TriangulationB.openSimplex n) := by
    refine ⟨WithLp.toLp 2 fun _ => 1 / (n + 1 : ℝ), fun i => ?_, ?_⟩
    · show (0 : ℝ) < 1 / (n + 1)
      positivity
    · show ∑ _i : Fin n, (1 / (n + 1 : ℝ)) < 1
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div,
        div_lt_one (by positivity)]
      linarith
  constructor
  · rintro ⟨hs, hmem, F, hF, hpres⟩
    refine ⟨hs, ?_⟩
    have hFeq : F = fun t => Φ (facetRadial hs t) :=
      funext fun t => hπ ((hF t).trans (key hs t _))
    rw [hFeq, hΦ _ ((contMDiff_facetRadial hs).mdifferentiable one_ne_zero)] at hpres
    exact (preservesAt_facetRadial_iff hs t₀).1 (hpres t₀)
  · rintro ⟨hs, hdet⟩
    refine ⟨hs, image_mem_simplexBoundary hs, fun t => Φ (facetRadial hs t),
      fun t => (key hs t _).symm, ?_⟩
    rw [hΦ _ ((contMDiff_facetRadial hs).mdifferentiable one_ne_zero)]
    exact fun t => (preservesAt_facetRadial_iff hs t).2 hdet

/-- The determinant of the vertices of an ordering, as an integer. -/
def facetDet (s : Fin (n + 1) → Fin (n + 2)) : ℤ :=
  (Matrix.of fun i j : Fin (n + 1) =>
    if s j = 0 then -1 else if s j = i.succ then 1 else 0).det

/-- The determinant of the vectors of the vertices is that of the integer matrix. -/
theorem det_simplexVertex_comp (s : Fin (n + 1) → Fin (n + 2)) :
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det (simplexVertex n ∘ s) =
      (facetDet s : ℝ) := by
  classical
  rw [facetDet, ← eq_intCast (Int.castRingHom ℝ), RingHom.map_det, Basis.det_apply]
  congr 1
  ext i j
  simp only [Basis.toMatrix_apply, Function.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.of_apply, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  rcases Fin.eq_zero_or_eq_succ (s j) with h | ⟨k, h⟩ <;> rw [h]
  · simp [simplexVertex]
  · by_cases hk : k = i <;> simp [simplexVertex, hk, Fin.succ_ne_zero, Ne.symm]

/-- The orderings of the facets with positive determinant. -/
abbrev positiveFacets (n : ℕ) : Set (Fin (n + 1) → Fin (n + 2)) :=
  {s | Function.Injective s ∧ 0 < facetDet s}

/-- The positive orderings of the sphere, in the form of a set. -/
theorem setOf_isPositiveOrdering_sphereTriangulation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {X : Type} [TopologicalSpace X]
    (o : Orientation I M) {π : M → X} (hπ : Function.Injective π)
    {Φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → M}
    (hΦ : ∀ c : TriangulationB.openSimplex n → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      MDifferentiable (𝓡 n) (𝓡 n) c →
        (((Orientation.euclidean n).restrictOpens _).Preserves o (fun t => Φ (c t)) ↔
          ((Orientation.euclidean n).restrictOpens _).Preserves (sphereOrientation n) c))
    (h : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ X) (hh : ∀ x, π (Φ x) = h x) :
    {s | ((sphereTriangulation n).mapHomeomorph h).IsPositiveOrderingOver o π s} = positiveFacets n := by
  ext s
  refine (isPositiveOrdering_sphereTriangulation_iff o hπ hΦ h hh s).trans ?_
  exact and_congr_right fun _ =>
    (Iff.of_eq (congrArg (0 < ·) (det_simplexVertex_comp (n := n) s))).trans Int.cast_pos

end Manifold
