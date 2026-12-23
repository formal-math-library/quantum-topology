/-
Tests for surgery along a framed sphere.
-/
import Canon.Manifold.Surgery
import Canon.Manifold.AttachingSphere
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.SphereProdBall
import Canon.Lemmas.Manifold.Surgery.Collar
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.Manifold.Surgery.OneLine
import Canon.Lemmas.Manifold.Surgery.TwoLines
import Canon.Lemmas.Manifold.Surgery.ZeroSphere

/-!
# Tests for `Manifold.FramedSphere.IsSurgery`

* The core of a framed sphere lies in its image, is the whole image when the disc is a point,
  contains no point `S(u, w)` with `w ≠ 0`, and is the attaching sphere
  `Surgery.attachingSphere` of the handle.
* `M(∅) = M`: surgery along `∅` gives the manifold back and nothing else; a point with the
  opposite sign, or a point together with a zero-sphere, is not the result.
* `M(0) = M ⊔ Sⁿ` for every manifold `M` modelled on `ℝⁿ`, whichever of its two orientations the
  added sphere carries; the result is never empty, is not the manifold itself, is not obtained by
  laying the sphere over the manifold, and in dimension zero it adds one point of each sign.
* A framed sphere of the dimension of the manifold: surgery removes its image.  For a framed
  `0`-sphere onto the first summand of `S⁰ ⊔ P` the result is `P`; in particular
  `(S⁰ ⊔ S⁰)(S) = S⁰`.  The manifold itself, or a point with the wrong sign, is not the result,
  and when the framed sphere fills the manifold the result is empty, as for the framed `k`-sphere
  `Sᵏ × D⁰` of `Sᵏ × ℝ⁰` given by a reflection, in every dimension `k`.
* Surgery keeps the boundary: when the manifold has a boundary point off the core, a manifold
  without boundary is not the result.
* A surgery of index one: two lines, cut at their origins along a framed `0`-sphere with a foot
  on each and reconnected crosswise, give two lines, and not a single line, whose complement of
  two points has too few pieces.  The result of a surgery with a handle is never empty; the belt
  sphere of the handle is closed with dense complement, so that the orientation of the result
  is determined by the identification away from the belt sphere, and the identification does
  not extend continuously over the belt sphere with values off the core.
* The results of surgery along a framed sphere form a class closed under orientation-preserving
  diffeomorphism.
-/

namespace Manifold

namespace FramedSphere

open scoped Manifold Topology ContDiff
open Module Metric Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  {o : Orientation I M} {k m : ℕ}

/-! ### The core -/

/-- The core of a framed sphere lies in its image. -/
theorem Embedding.core_subset_range (S : Embedding o k m) : S.core ⊆ range S.toFun := by
  rintro _ ⟨u, rfl⟩
  exact ⟨_, rfl⟩

/-- When the disc is a point the core of a framed sphere is its whole image. -/
theorem Embedding.core_eq_range (S : Embedding o k 0) : S.core = range S.toFun := by
  refine Subset.antisymm S.core_subset_range ?_
  rintro _ ⟨p, rfl⟩
  exact ⟨p.1, congrArg S.toFun (Prod.ext rfl (Subtype.ext (Subsingleton.elim _ _)))⟩

/-- The point `S(u, w)` of the image of a framed sphere lies on the core exactly when `w = 0`. -/
theorem Embedding.toFun_mem_core_iff (S : Embedding o k m)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    (w : closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) :
    S.toFun (u, w) ∈ S.core ↔ (w : EuclideanSpace ℝ (Fin m)) = 0 := by
  constructor
  · rintro ⟨u', hu'⟩
    exact (congrArg (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 => (p.2 : EuclideanSpace ℝ (Fin m)))
      (S.injective' hu')).symm
  · intro hw
    exact ⟨u, congrArg S.toFun (Prod.ext rfl (Subtype.ext hw.symm))⟩

/-- The core of a framed sphere is the attaching sphere `Surgery.attachingSphere` of the handle
that the surgery along it attaches. -/
theorem Embedding.core_eq_attachingSphere (S : Embedding o k m) :
    S.core = Surgery.attachingSphere S.toFun := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl, rfl⟩
  · rintro ⟨⟨u, w⟩, hw, rfl⟩
    exact ⟨u, congrArg S.toFun (Prod.ext rfl (Subtype.ext hw.symm))⟩

/-! ### The formal symbol `∅` -/

/-- `M(∅) = M`: the results of surgery along `∅` are the oriented manifolds diffeomorphic to `M`
by an orientation-preserving diffeomorphism. -/
theorem isSurgery_empty_iff (o : Orientation I M) (o' : Orientation I N) :
    (empty : FramedSphere o).IsSurgery o' ↔ o.Diffeomorphic o' :=
  Iff.rfl

/-- `M(∅) = M`: the manifold itself is a result of surgery along `∅`. -/
theorem isSurgery_empty_self (o : Orientation I M) : (empty : FramedSphere o).IsSurgery o :=
  ⟨Diffeomorph.refl I M ∞, Orientation.preserves_diffeomorph_refl o⟩

/-- Non-example. Surgery along `∅` keeps the orientation: the point with the opposite sign is
not a result of surgery on the point along `∅`. -/
theorem not_isSurgery_empty_neg_point :
    ¬ (empty : FramedSphere (Orientation.euclidean 0)).IsSurgery (-Orientation.euclidean 0) := by
  rintro ⟨φ, hφ⟩
  exact Module.Ray.ne_neg_self _
    (Orientation.toFun_eq_of_preservesAt_of_finrank_eq_zero (by simp) (hφ 0))

/-- Non-example. Surgery along `∅` adds nothing: the disjoint union of the point and the
zero-sphere, which is the result of surgery on the point along `0`, is not a result of surgery
on the point along `∅`. -/
theorem not_isSurgery_empty_point_sum_sphere :
    ¬ (empty : FramedSphere (Orientation.euclidean 0)).IsSurgery
      ((Orientation.euclidean 0).sum (sphereOrientation 0)) := by
  rintro ⟨φ, -⟩
  obtain ⟨x, hx⟩ := φ.toEquiv.surjective (Sum.inl 0)
  obtain ⟨y, hy⟩ := φ.toEquiv.surjective (Sum.inr sphereZeroPos)
  rw [Subsingleton.elim y x, hx] at hy
  exact Sum.inl_ne_inr hy

/-! ### The formal symbol `0` -/

/-- `M(0) = M ⊔ Sⁿ`: for a manifold `M` modelled on `ℝⁿ`, the disjoint union of `M` and the
sphere `Sⁿ` with its standard orientation is a result of surgery along `0`. -/
theorem isSurgery_zero_sum_sphere {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    (o : Orientation (𝓡 n) M) :
    (zero : FramedSphere o).IsSurgery (o.sum (sphereOrientation n)) :=
  ⟨n, Sum.inl, Sum.inr, finrank_euclideanSpace_fin.symm,
    (Orientation.preserves_inl o (sphereOrientation n)).isLocalDiffeomorph ContMDiff.inl,
    (Orientation.preserves_inr o (sphereOrientation n)).isLocalDiffeomorph ContMDiff.inr,
    Sum.inl_injective, Sum.inr_injective, Orientation.preserves_inl _ _,
    Orientation.preserves_inr _ _, isCompl_range_inl_range_inr⟩

/-- The orientation of the added sphere does not matter: the disjoint union of `M` and the
sphere `Sⁿ` with the opposite of its standard orientation is also a result of surgery along `0`,
since a reflection of the sphere reverses its orientation. -/
theorem isSurgery_zero_sum_sphere_neg {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    (o : Orientation (𝓡 n) M) :
    (zero : FramedSphere o).IsSurgery (o.sum (-sphereOrientation n)) := by
  have hv : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := by simp
  have hdet := det_reflection_orthogonal_span_singleton _ hv
  have hrev := (reverses_sphereEquiv_iff n _).2 (hdet.trans_lt (by norm_num))
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  refine ⟨n, Sum.inl, Sum.inr ∘ sphereEquiv (Submodule.span ℝ
      {(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1)))})ᗮ.reflection,
    finrank_euclideanSpace_fin.symm,
    (Orientation.preserves_inl o (-sphereOrientation n)).isLocalDiffeomorph ContMDiff.inl,
    Orientation.Preserves.isLocalDiffeomorph
      ((Orientation.preserves_inr_comp_iff o (-sphereOrientation n) _ _).2 hrev)
      (ContMDiff.inr.comp ((contMDiff_sphereEquiv (n := n) _).of_le le_top)),
    Sum.inl_injective, Sum.inr_injective.comp (sphereEquiv _).injective,
    Orientation.preserves_inl _ _, (Orientation.preserves_inr_comp_iff _ _ _ _).2 hrev, ?_⟩
  rw [(sphereEquiv _).surjective.range_comp]
  exact isCompl_range_inl_range_inr

/-- Non-example. The result of surgery along `0` is never empty. -/
theorem not_isSurgery_zero_of_isEmpty [IsEmpty N] (o : Orientation I M) (o' : Orientation I N) :
    ¬ (zero : FramedSphere o).IsSurgery o' := by
  rintro ⟨n, -, b, -⟩
  exact isEmptyElim (b ⟨EuclideanSpace.single 0 1, by simp⟩)

/-- Non-example. Surgery along `0` adds a sphere: the point itself is not a result of surgery on
the point along `0`. -/
theorem not_isSurgery_zero_self_point :
    ¬ (zero : FramedSphere (Orientation.euclidean 0)).IsSurgery (Orientation.euclidean 0) := by
  rintro ⟨n, -, b, -, -, -, -, hb, -⟩
  have h := congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
    (x : EuclideanSpace ℝ (Fin (n + 1))) 0)
    (hb (Subsingleton.elim (b ⟨EuclideanSpace.single 0 1, by simp⟩)
      (b (-⟨EuclideanSpace.single 0 1, by simp⟩))))
  simp at h
  norm_num at h

/-- Non-example. The added sphere is disjoint from the manifold: the zero-sphere alone, in which
a point and a zero-sphere could only be laid one over the other, is not a result of surgery on
the point along `0`. -/
theorem not_isSurgery_zero_point_sphere :
    ¬ (zero : FramedSphere (Orientation.euclidean 0)).IsSurgery (sphereOrientation 0) := by
  rintro ⟨n, a, b, hn, -, -, -, hb, -, -, hab⟩
  obtain rfl : n = 0 := by rw [hn, finrank_euclideanSpace_fin]
  have hne : b sphereZeroPos ≠ b sphereZeroNeg := fun h => by
    have h' := congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 =>
      (x : EuclideanSpace ℝ (Fin 1)) 0) (hb h)
    simp at h'
    norm_num at h'
  have hdisj : ∀ x, a 0 ≠ b x := fun x h =>
    hab.disjoint.le_bot ⟨mem_range_self 0, h ▸ mem_range_self x⟩
  rcases coe_sphere_zero_apply_eq_one_or (a 0) with h0 | h0 <;>
    rcases coe_sphere_zero_apply_eq_one_or (b sphereZeroPos) with h1 | h1 <;>
    rcases coe_sphere_zero_apply_eq_one_or (b sphereZeroNeg) with h2 | h2
  · exact hdisj _ (sphere_zero_ext (h0.trans h1.symm))
  · exact hdisj _ (sphere_zero_ext (h0.trans h1.symm))
  · exact hdisj _ (sphere_zero_ext (h0.trans h2.symm))
  · exact hne (sphere_zero_ext (h1.trans h2.symm))
  · exact hne (sphere_zero_ext (h1.trans h2.symm))
  · exact hdisj _ (sphere_zero_ext (h0.trans h2.symm))
  · exact hdisj _ (sphere_zero_ext (h0.trans h1.symm))
  · exact hdisj _ (sphere_zero_ext (h0.trans h1.symm))

/-- Non-example. In dimension zero surgery along `0` adds a zero-sphere, which has one point of
each sign: three points of sign `+` are not a result of surgery on the point of sign `+` along
`0`. -/
theorem not_isSurgery_zero_three_points :
    ¬ (zero : FramedSphere (Orientation.euclidean 0)).IsSurgery
      ((Orientation.euclidean 0).sum
        ((Orientation.euclidean 0).sum (Orientation.euclidean 0))) := by
  rintro ⟨n, a, b, hn, -, -, -, -, -, hb, -⟩
  obtain rfl : n = 0 := by rw [hn, finrank_euclideanSpace_fin]
  have h1 := Orientation.toFun_eq_of_preservesAt_of_finrank_eq_zero (by simp) (hb sphereZeroNeg)
  have h2 := neg_sphereOrientation_zero_toFun_of_neg sphereZeroNeg (by simp)
  have h3 : ∀ y, ((Orientation.euclidean 0).sum
      ((Orientation.euclidean 0).sum (Orientation.euclidean 0))).toFun y =
      (finBasis ℝ (EuclideanSpace ℝ (Fin 0))).orientation := by
    rintro (y | y | y) <;> exact Orientation.euclidean_zero_toFun y
  exact Module.Ray.ne_neg_self (finBasis ℝ (EuclideanSpace ℝ (Fin 0))).orientation
    (((congrArg Neg.neg (h1.trans (h3 _))).symm.trans h2).symm)

/-! ### Framed spheres of the dimension of the manifold -/

/-- Let `P` be an oriented manifold of dimension zero.  For a framed `0`-sphere in `S⁰ ⊔ P` whose
image is the first summand, surgery removes that summand: `(S⁰ ⊔ P)(S) = P`. -/
theorem isSurgery_sum_zero {P : Type*} [TopologicalSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) P] [IsManifold (𝓡 0) ∞ P] [T2Space P]
    (oP : Orientation (𝓡 0) P) (S : Embedding ((sphereOrientation 0).sum oP) 0 0)
    (hS : range S.toFun = range Sum.inl)
    (h : 0 + 0 = finrank ℝ (EuclideanSpace ℝ (Fin 0))) :
    (sphere 0 0 h S).IsSurgery oP := by
  refine ⟨Sum.inr, ∅, rfl,
    ((Orientation.preserves_inr (sphereOrientation 0) oP).isLocalDiffeomorph ContMDiff.inr).isLocalDiffeomorphOn _,
    Sum.inr_injective.injOn,
    fun y _ => Orientation.preserves_inr _ _ y, ?_⟩
  rw [compl_empty, image_univ, S.core_eq_range, hS, compl_range_inl]

/-- Example (the instance `(S⁰ ⊔ S⁰)(S) = S⁰`). There is a framed `0`-sphere in `S⁰ ⊔ S⁰` whose
image is the first copy of `S⁰`, and the zero-sphere with its standard orientation is the result
of surgery along it. -/
theorem exists_isSurgery_sum_zero :
    ∃ S : Embedding ((sphereOrientation 0).sum (sphereOrientation 0)) 0 0,
      range S.toFun = range Sum.inl ∧
        ∀ h : 0 + 0 = finrank ℝ (EuclideanSpace ℝ (Fin 0)),
          (sphere 0 0 h S).IsSurgery (sphereOrientation 0) := by
  obtain ⟨S, -, hS⟩ := exists_embedding_inl_neg (sphereOrientation 0)
  exact ⟨S, hS, fun h => isSurgery_sum_zero _ S hS h⟩

/-- Non-example. Surgery removes the image of the framed sphere: for a framed `0`-sphere in
`S⁰ ⊔ ℝ⁰` whose image is the first summand, the manifold `S⁰ ⊔ ℝ⁰` itself is not a result of
surgery along it. -/
theorem not_isSurgery_sum_zero_self
    (S : Embedding ((sphereOrientation 0).sum (Orientation.euclidean 0)) 0 0)
    (hS : range S.toFun = range Sum.inl)
    (h : 0 + 0 = finrank ℝ (EuclideanSpace ℝ (Fin 0))) :
    ¬ (sphere 0 0 h S).IsSurgery ((sphereOrientation 0).sum (Orientation.euclidean 0)) := by
  rintro ⟨i, B, hB, -, hi, -, himg⟩
  obtain rfl : B = ∅ := hB
  rw [compl_empty, image_univ, S.core_eq_range, hS, compl_range_inl] at himg
  have h1 : ∀ y, i y = Sum.inr 0 := fun y => by
    obtain ⟨t, ht⟩ : i y ∈ range Sum.inr := himg ▸ mem_range_self y
    rw [← ht, Subsingleton.elim t 0]
  rw [compl_empty] at hi
  exact Sum.inl_ne_inr (hi (mem_univ _) (mem_univ _)
    ((h1 (Sum.inl sphereZeroPos)).trans (h1 (Sum.inr 0)).symm))

/-- Non-example. Surgery keeps the orientation away from the framed sphere: for a framed
`0`-sphere in `S⁰ ⊔ ℝ⁰` whose image is the first summand, the point with the sign opposite to
that of the second summand is not a result of surgery along it. -/
theorem not_isSurgery_sum_zero_neg_point
    (S : Embedding ((sphereOrientation 0).sum (Orientation.euclidean 0)) 0 0)
    (hS : range S.toFun = range Sum.inl)
    (h : 0 + 0 = finrank ℝ (EuclideanSpace ℝ (Fin 0))) :
    ¬ (sphere 0 0 h S).IsSurgery (-Orientation.euclidean 0) := by
  rintro ⟨i, B, hB, -, -, hpres, himg⟩
  obtain rfl : B = ∅ := hB
  rw [compl_empty, image_univ, S.core_eq_range, hS, compl_range_inl] at himg
  obtain ⟨t, ht⟩ : i 0 ∈ range Sum.inr := himg ▸ mem_range_self 0
  have h1 := Orientation.toFun_eq_of_preservesAt_of_finrank_eq_zero (by simp)
    (hpres 0 (by simp))
  rw [← ht] at h1
  exact Module.Ray.ne_neg_self _ h1.symm

/-- A framed sphere that fills the manifold: surgery along it leaves the empty manifold. -/
theorem isSurgery_of_isEmpty_of_surjective [IsEmpty N] (S : Embedding o k 0)
    (hS : Function.Surjective S.toFun) (h : k + 0 = finrank ℝ E) (o' : Orientation I N) :
    (sphere k 0 h S).IsSurgery o' := by
  refine ⟨fun y => isEmptyElim y, ∅, rfl, fun y => isEmptyElim y.1, fun y => isEmptyElim y,
    fun y => isEmptyElim y, ?_⟩
  rw [S.core_eq_range, hS.range_eq, compl_univ]
  exact image_eq_empty.2 (eq_empty_of_isEmpty _)

/-- Conversely, if the empty manifold is a result of surgery along a framed sphere of the
dimension of the manifold, then the framed sphere fills the manifold. -/
theorem surjective_of_isSurgery_of_isEmpty [IsEmpty N] (S : Embedding o k 0)
    (h : k + 0 = finrank ℝ E) (o' : Orientation I N) (hS : (sphere k 0 h S).IsSurgery o') :
    Function.Surjective S.toFun := by
  obtain ⟨i, B, -, -, -, -, himg⟩ := hS
  rw [S.core_eq_range, eq_empty_of_isEmpty Bᶜ, image_empty] at himg
  exact range_eq_univ.1 (compl_empty_iff.1 himg.symm)

/-- Example (every dimension). For a linear isometry `A` of `ℝᵏ⁺¹` of negative determinant, such
as a reflection, the framed `k`-sphere `(x, y) ↦ (A x, y)` of `Sᵏ × ℝ⁰` fills the manifold, and
surgery along it leaves the empty manifold: the handle `Dᵏ⁺¹ × S⁻¹` is empty. -/
theorem exists_isSurgery_sphere_isometry (k : ℕ)
    (A : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
    (hA : LinearMap.det (A.toLinearEquiv :
      EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1))) < 0)
    {P : Type*} [TopologicalSpace P]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin 0))) P]
    [IsManifold ((𝓡 k).prod (𝓡 0)) ∞ P] [T2Space P] [IsEmpty P]
    (o' : Orientation ((𝓡 k).prod (𝓡 0)) P) :
    ∃ S : Embedding ((sphereOrientation k).prod (Orientation.euclidean 0)) k 0,
      (∀ p, S.toFun p = (sphereEquiv A p.1, (p.2 : EuclideanSpace ℝ (Fin 0)))) ∧
      ∀ h : k + 0 = finrank ℝ (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 0)),
        (sphere k 0 h S).IsSurgery o' := by
  let S : Embedding ((sphereOrientation k).prod (Orientation.euclidean 0)) k 0 :=
    { toFun := fun p => (sphereEquiv A p.1, p.2)
      injective' := fun _ _ h => Prod.ext ((sphereEquiv A).injective (congrArg Prod.fst h))
        (Subtype.ext (congrArg Prod.snd h))
      exists_extension' := ⟨Prod.map (sphereEquiv A) id, contMDiff_prodMap_sphereEquiv k 0 A,
        fun _ => rfl,
        fun _ => Orientation.preservesAt_neg_prodMap_sphereEquiv_of_det_neg k 0 A hA _⟩ }
  refine ⟨S, fun _ => rfl, fun h => isSurgery_of_isEmpty_of_surjective S (fun q => ?_) h o'⟩
  exact ⟨((sphereEquiv A).symm q.1, ⟨q.2, by
    rw [Subsingleton.elim q.2 0]
    exact mem_closedBall_self zero_le_one⟩),
    Prod.ext ((sphereEquiv A).apply_symm_apply q.1) rfl⟩

/-! ### Surgery with a handle -/

omit [IsManifold I ∞ N] in
/-- The belt sphere of a handle is closed. -/
theorem Embedding.IsBeltSphere.isClosed {S : Embedding o k m} {i : N → M} {B : Set N}
    (hB : S.IsBeltSphere i B) : IsClosed B := by
  cases m with
  | zero =>
    obtain rfl : B = ∅ := hB
    exact isClosed_empty
  | succ m' =>
    obtain ⟨g, -, hg, -, rfl, -⟩ := hB
    have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (m' + 1))
    exact ((isCompact_singleton.prod isCompact_univ).image_of_continuousOn
      (hg.continuousOn.mono (prod_mono (singleton_subset_iff.2 (mem_ball_self one_pos))
        Subset.rfl))).isClosed

omit [IsManifold I ∞ N] [T2Space N] in
/-- The complement of the belt sphere of a handle is dense: the point `g(0, v)` of the belt
sphere is the limit of the points `g(θu, v)` of the handle as `θ` decreases to `0`. -/
theorem Embedding.IsBeltSphere.dense_compl {S : Embedding o k m} {i : N → M} {B : Set N}
    (hB : S.IsBeltSphere i B) : Dense Bᶜ := by
  cases m with
  | zero =>
    obtain rfl : B = ∅ := hB
    rw [compl_empty]
    exact dense_univ
  | succ m' =>
    obtain ⟨g, hginj, hg, -, rfl, -⟩ := hB
    have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (m' + 1))
    intro y
    by_cases hy : y ∈ g '' ({0} ×ˢ univ)
    · obtain ⟨⟨x, v⟩, ⟨hx, -⟩, rfl⟩ := hy
      obtain rfl : x = 0 := hx
      have h0 : ((0 : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (k + 1))), v) =
          ((0 : EuclideanSpace ℝ (Fin (k + 1))), v) := by rw [zero_smul]
      have hcont : ContinuousAt (fun θ : ℝ =>
          g (θ • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (k + 1))), v)) 0 := by
        refine ContinuousAt.comp (f := fun θ : ℝ =>
          (θ • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (k + 1))), v)) ?_
          ((continuous_id.smul continuous_const).prodMk continuous_const).continuousAt
        rw [h0]
        exact hg.continuousOn.continuousAt ((isOpen_ball.prod isOpen_univ).mem_nhds
          ⟨mem_ball_self one_pos, mem_univ _⟩)
      have htend : Filter.Tendsto (fun θ : ℝ =>
          g (θ • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (k + 1))), v))
          (𝓝[>] (0 : ℝ)) (𝓝 (g (0, v))) := by
        have h1 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        rwa [h0] at h1
      refine mem_closure_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with θ hθ
      rintro ⟨q, ⟨hq, -⟩, hgq⟩
      have hq' : q.1 = 0 := hq
      have hmem : (θ • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (k + 1))), v) ∈
          closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×ˢ
            (univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m' + 1))) 1)) :=
        ⟨by rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hθ.1.le]
            simpa using hθ.2.le, mem_univ _⟩
      have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin (k + 1)) ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (m' + 1))) 1 => p.1 0)
        (hginj ⟨by rw [hq']; exact mem_closedBall_self zero_le_one, mem_univ _⟩ hmem hgq)
      simp [hq'] at h1
      exact hθ.1.ne h1
    · exact subset_closure hy

omit [T2Space N] in
/-- The orientation of the result of a surgery is determined by the identification away from
the belt sphere: two orientations of `N` for which `i` preserves orientation on the complement of
the belt sphere are equal.  So nothing is left free on the belt sphere. -/
theorem Embedding.IsBeltSphere.orientation_eq [FiniteDimensional ℝ E] {S : Embedding o k m}
    {i : N → M} {B : Set N} (hB : S.IsBeltSphere i B) {o' o'' : Orientation I N}
    (h' : ∀ y ∈ Bᶜ, o'.PreservesAt o i y) (h'' : ∀ y ∈ Bᶜ, o''.PreservesAt o i y) :
    o' = o'' := by
  have hagree : ∀ y ∈ Bᶜ, o'.toFun y = o''.toFun y := fun y hy => by
    obtain ⟨A, hA, hAo⟩ := h' y hy
    obtain ⟨A', hA', hA'o⟩ := h'' y hy
    have hAA' : A = A' := LinearEquiv.ext fun v => (hA v).trans (hA' v).symm
    subst hAA'
    exact (_root_.Orientation.congr A).injective (hAo.trans hA'o.symm)
  refine Orientation.ext fun y => ?_
  rcases Orientation.toFun_eq_or_eq_neg o' o'' y with h | h
  · exact h
  · exfalso
    obtain ⟨z, hz, hzB⟩ := hB.dense_compl.inter_open_nonempty _
      (Orientation.isOpen_setOf_eq_neg o' o'') ⟨y, h⟩
    exact Module.Ray.ne_neg_self _ ((hagree z hzB).symm.trans hz)

/-- Non-example. When the disc has positive dimension a handle is glued in, so the result of
surgery is never empty. -/
theorem not_isSurgery_succ_of_isEmpty [IsEmpty N] (S : Embedding o k (m + 1))
    (h : k + (m + 1) = finrank ℝ E) (o' : Orientation I N) :
    ¬ (sphere k (m + 1) h S).IsSurgery o' := by
  rintro ⟨i, B, ⟨g, -⟩, -⟩
  exact isEmptyElim (g (0, ⟨EuclideanSpace.single 0 1, by simp⟩))

/-- Example (a surgery of index one). In two lines `ℝ¹ ⊔ ℝ¹` take the framed `0`-sphere with one
foot on each line: it carries `(1, y)` to the point `-y` of the first line and `(-1, y)` to the
point `y` of the second line.  Surgery along it cuts both lines at the origin and joins the four
rays crosswise through the handle `D¹ × S⁰`: the result is again two lines. -/
theorem exists_isSurgery_two_lines :
    ∃ S : Embedding ((Orientation.euclidean 1).sum (Orientation.euclidean 1)) 0 1,
      (∀ p, S.toFun p = if 0 < (p.1 : EuclideanSpace ℝ (Fin 1)) 0
        then Sum.inl (-(p.2 : EuclideanSpace ℝ (Fin 1)))
        else Sum.inr (p.2 : EuclideanSpace ℝ (Fin 1))) ∧
      ∀ h : 0 + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 1)),
        (sphere 0 1 h S).IsSurgery ((Orientation.euclidean 1).sum (Orientation.euclidean 1)) := by
  obtain ⟨S, hS⟩ := exists_embedding_two_lines
  refine ⟨S, hS, fun h => ?_⟩
  have hcore : S.core = {z | twoLinesCoord z = 0} := by
    rw [← range_twoLinesFrame_zero]
    exact congrArg range (funext fun u => hS _)
  refine ⟨twoLinesCut, _, ⟨twoLinesHandle, twoLinesHandle_injective.injOn,
    contMDiff_twoLinesHandle.contMDiffOn, fun q _ => bijective_mfderiv_twoLinesHandle q, rfl,
    ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro u v w θ hθ hw
    rw [hS, twoLinesCut_twoLinesHandle u v hθ.1, hw]
  · rw [twoLinesHandle_image_zero]
    exact fun y => (Orientation.preservesAt_twoLinesCut y.2).isLocalDiffeomorphAt
      (BoundarylessManifold.isInteriorPoint' y.1)
      ((isClosed_eq continuous_twoLinesCoord continuous_const).isOpen_compl.eventually_mem y.2 |>.mono
        fun z hz => contMDiffOn_twoLinesCut.contMDiffAt
          ((isClosed_eq continuous_twoLinesCoord continuous_const).isOpen_compl.mem_nhds hz))
  · rw [twoLinesHandle_image_zero]
    exact injOn_twoLinesCut
  · rw [twoLinesHandle_image_zero]
    exact fun y hy => Orientation.preservesAt_twoLinesCut hy
  · rw [twoLinesHandle_image_zero, hcore]
    exact twoLinesCut_image_compl

omit [IsManifold I ∞ N] [T2Space N] in
/-- The identification of the complement of the belt sphere with the complement of the core does
not extend over the belt sphere: if the map `i` is continuous at a point of the belt sphere, its
value there lies on the core.  The points `(θu, v)` of the handle tend to the belt sphere as
`θ` decreases to `0`, while their images `S(u, θv)` tend to the core. -/
theorem Embedding.IsBeltSphere.apply_mem_core_of_continuousAt {S : Embedding o k (m + 1)}
    {i : N → M} {B : Set N} (hB : S.IsBeltSphere i B) {y : N} (hy : y ∈ B)
    (hi : ContinuousAt i y) : i y ∈ S.core := by
  obtain ⟨g, -, hg, -, rfl, hglue⟩ := hB
  obtain ⟨⟨x, v⟩, ⟨hx, -⟩, rfl⟩ := hy
  obtain rfl : x = 0 := hx
  let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have hgc : ContinuousAt g (0, v) :=
    hg.continuousOn.continuousAt ((isOpen_ball.prod isOpen_univ).mem_nhds
      ⟨mem_ball_self one_pos, mem_univ _⟩)
  have h0 : ((0 : ℝ) • (u : EuclideanSpace ℝ (Fin (k + 1))), v) =
      ((0 : EuclideanSpace ℝ (Fin (k + 1))), v) := by rw [zero_smul]
  have hφ : ContinuousAt (fun θ : ℝ => i (g (θ • (u : EuclideanSpace ℝ (Fin (k + 1))), v))) 0 := by
    refine ContinuousAt.comp (f := fun θ : ℝ =>
      g (θ • (u : EuclideanSpace ℝ (Fin (k + 1))), v)) ?_ ?_
    · rw [h0]
      exact hi
    · refine ContinuousAt.comp (f := fun θ : ℝ =>
        (θ • (u : EuclideanSpace ℝ (Fin (k + 1))), v)) ?_
        ((continuous_id.smul continuous_const).prodMk continuous_const).continuousAt
      rw [h0]
      exact hgc
  have key := S.eq_toFun_zero_of_continuousAt u
    (v := (v : EuclideanSpace ℝ (Fin (m + 1)))) (by simp) hφ
    (fun w θ hθ hw => hglue u v w θ hθ hw)
  rw [h0] at key
  exact key ▸ ⟨u, rfl⟩

/-- Non-example (index one). The surgery on two lines along the framed `0`-sphere with one foot
on each line joins the four rays in pairs: a single line, with either of its orientations, is
not a result, because a line minus the two points of a belt sphere has only three pieces. -/
theorem not_isSurgery_two_lines_line
    (S : Embedding ((Orientation.euclidean 1).sum (Orientation.euclidean 1)) 0 1)
    (hS : ∀ p, S.toFun p = if 0 < (p.1 : EuclideanSpace ℝ (Fin 1)) 0
      then Sum.inl (-(p.2 : EuclideanSpace ℝ (Fin 1)))
      else Sum.inr (p.2 : EuclideanSpace ℝ (Fin 1)))
    (h : 0 + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 1)))
    (o' : Orientation (𝓡 1) (EuclideanSpace ℝ (Fin 1))) :
    ¬ (sphere 0 1 h S).IsSurgery o' := by
  have hcore : S.core = {z | twoLinesCoord z = 0} := by
    rw [← range_twoLinesFrame_zero]
    exact congrArg range (funext fun u => hS _)
  exact S.not_isSurgery_line_of_core_eq hcore o'

/-! ### Boundary -/

/-- A boundary point of the manifold off the core survives the surgery as a boundary point of the
result. -/
theorem Embedding.IsSurgery.exists_isBoundaryPoint {S : Embedding o k m} {o' : Orientation I N}
    (hS : S.IsSurgery o') {x : M} (hx : x ∉ S.core) (hbd : I.IsBoundaryPoint x) :
    ∃ y : N, I.IsBoundaryPoint y := by
  obtain ⟨i, B, -, hi, -, -, himg⟩ := hS
  obtain ⟨y, hy, rfl⟩ : x ∈ i '' Bᶜ := himg.symm ▸ hx
  exact ⟨y, ((hi ⟨y, hy⟩).isBoundaryPoint_iff (by simp)).2 hbd⟩

/-- Non-example. A manifold without boundary is not the result of surgery along `0` on a manifold
that has a boundary point: adding a sphere keeps the boundary. -/
theorem not_isSurgery_zero_of_forall_isInteriorPoint {o' : Orientation I N}
    (hN : ∀ y : N, I.IsInteriorPoint y) {x : M} (hbd : I.IsBoundaryPoint x) :
    ¬ (zero : FramedSphere o).IsSurgery o' := by
  rintro ⟨n, a, b, -, ha, -⟩
  exact (I.isInteriorPoint_iff_not_isBoundaryPoint _).1 (((ha x).isInteriorPoint_iff (by simp)).2
    (hN _)) hbd

/-- Non-example. A manifold without boundary is not the result of surgery along a framed sphere
on a manifold that has a boundary point off the core. -/
theorem not_isSurgery_sphere_of_forall_isInteriorPoint {o' : Orientation I N}
    (hN : ∀ y : N, I.IsInteriorPoint y) (S : Embedding o k m) (h : k + m = finrank ℝ E) {x : M}
    (hx : x ∉ S.core) (hbd : I.IsBoundaryPoint x) : ¬ (sphere k m h S).IsSurgery o' := by
  intro hS
  obtain ⟨y, hy⟩ := Embedding.IsSurgery.exists_isBoundaryPoint hS hx hbd
  exact (I.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hN y) hy

/-! ### Invariance -/

/-- The results of surgery along a framed sphere are closed under orientation-preserving
diffeomorphism: an oriented manifold diffeomorphic to a result of surgery is a result of
surgery. -/
theorem IsSurgery.of_diffeomorphic {N' : Type*} [TopologicalSpace N'] [ChartedSpace H N']
    [IsManifold I ∞ N'] [T2Space N'] {T : FramedSphere o} {o' : Orientation I N}
    {o'' : Orientation I N'} (hT : T.IsSurgery o') (hd : o'.Diffeomorphic o'') :
    T.IsSurgery o'' := by
  obtain ⟨ψ, hψ⟩ := hd
  cases T with
  | empty =>
    obtain ⟨φ, hφ⟩ := hT
    exact ⟨φ.trans ψ, hφ.diffeomorph_trans hψ⟩
  | zero =>
    obtain ⟨n, a, b, hn, ha, hb, hai, hbi, hao, hbo, hc⟩ := hT
    refine ⟨n, ψ ∘ a, ψ ∘ b, hn, fun x => (ha x).comp I N' (ψ.isLocalDiffeomorph (a x)),
      fun x => (hb x).comp I N' (ψ.isLocalDiffeomorph (b x)),
      ψ.injective.comp hai, ψ.injective.comp hbi,
      fun x => (hψ (a x)).comp (hao x) (ψ.mdifferentiable (by simp) _)
        ((ha x).mdifferentiableAt (by simp)),
      fun x => (hψ (b x)).comp (hbo x) (ψ.mdifferentiable (by simp) _)
        ((hb x).mdifferentiableAt (by simp)), ?_⟩
    rw [range_comp, range_comp]
    refine eq_compl_iff_isCompl.1 ?_
    rw [hc.eq_compl, image_compl_eq (f := (ψ : N → N')) ψ.bijective]
  | sphere k m h S =>
    obtain ⟨i, B, hB, hi, hinj, hpres, himg⟩ := hT
    have hmaps : ∀ y ∈ (ψ '' B)ᶜ, ψ.symm y ∈ Bᶜ := fun y hy hy' =>
      hy ⟨ψ.symm y, hy', ψ.apply_symm_apply y⟩
    refine ⟨i ∘ ψ.symm, ψ '' B, ?_,
      fun y => (ψ.symm.isLocalDiffeomorph y.1).comp I M (hi ⟨_, hmaps y.1 y.2⟩), ?_, ?_, ?_⟩
    · cases m with
      | zero =>
        obtain rfl : B = ∅ := hB
        exact image_empty _
      | succ m' =>
        obtain ⟨g, hginj, hg, hgbij, rfl, hglue⟩ := hB
        have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (m' + 1))
        refine ⟨ψ ∘ g, ψ.injective.comp_injOn hginj, ψ.contMDiff.comp_contMDiffOn hg,
          fun q hq => ?_, (image_comp ψ g _).symm, fun u v w θ hθ hw => ?_⟩
        · have hgd : MDifferentiableAt ((𝓡 (k + 1)).prod (𝓡 m')) I g q :=
            (hg.contMDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds hq)).mdifferentiableAt
              (by simp)
          rw [mfderiv_comp q (ψ.mdifferentiable (by simp) _) hgd]
          exact (ψ.mfderivToContinuousLinearEquiv (by simp) (g q)).bijective.comp (hgbij q hq)
        · change i (ψ.symm (ψ (g (θ • (u : EuclideanSpace ℝ (Fin (k + 1))), v)))) = _
          rw [ψ.symm_apply_apply]
          exact hglue u v w θ hθ hw
    · intro y hy y' hy' hyy'
      have := hinj (hmaps y hy) (hmaps y' hy') hyy'
      exact ψ.symm.injective this
    · intro y hy
      exact (hpres _ (hmaps y hy)).comp (hψ.diffeomorph_symm y)
        ((hi ⟨_, hmaps y hy⟩).mdifferentiableAt (by simp))
        (ψ.symm.mdifferentiable (by simp) _)
    · rw [image_comp, ← image_compl_eq (f := (ψ : N → N')) ψ.bijective]
      have hsymm : ψ.symm '' (ψ '' Bᶜ) = Bᶜ := by
        rw [← image_comp]
        have : (ψ.symm ∘ ψ : N → N) = id := funext ψ.symm_apply_apply
        rw [this, image_id]
      rw [hsymm, himg]

end FramedSphere

end Manifold
