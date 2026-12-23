/-
Tests of framed spheres.
-/
import Canon.Manifold.FramedSphere
import Canon.Manifold.Orientation.Sum
import Canon.Lemmas.Analysis.AbsPow
import Canon.Lemmas.Manifold.Orientation.SphereProdBall
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Tests of framed spheres

* Properties: a framed `k`-sphere `Sᵏ × Dᵐ → M` has `k + m = dim M`; it is a topological
  embedding with compact image; every extension of it to `Sᵏ × ℝᵐ` reverses orientation at the
  points `(x, y)` with `‖y‖ < 1`, so the same map is not a framed sphere for the reversed
  orientation of `M`.
* The two formal symbols are distinct from each other and from the framed `k`-spheres, and a
  framed sphere is a symbol or a framed `k`-sphere with `k ≤ dim M`.
* Examples: the framed `0`-sphere `S⁰ × D⁰ → S⁰ ⊔ S⁰` onto the first copy, which exchanges the
  two points; for a linear isometry `A` of `ℝᵏ⁺¹` of determinant `-1`, such as a reflection, the
  map `(x, y) ↦ (A x, y)` is a framed `k`-sphere in `Sᵏ × ℝᵐ`; two intervals in the line, one
  traversed backwards, form a framed `0`-sphere in the line, also when a smooth function that is
  not analytic bends them.
* Non-examples: the inclusion of `Sᵏ × Dᵐ` into `Sᵏ × ℝᵐ`, which preserves orientation; two
  intervals of the line laid on top of each other, an orientation-reversing immersion that is not
  injective; maps into the line with finitely many derivatives only; a smooth injective map whose
  differential vanishes on the boundary of the disc only; a product `Sᵏ × Dᵐ` of the wrong
  dimension.
-/

namespace Manifold

namespace FramedSphere

open scoped Manifold Topology ContDiff
open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Orientation I M} {k m : ℕ}

/-! ### Properties of a framed `k`-sphere -/

/-- Property. A framed sphere `Sᵏ × Dᵐ → M` is injective. -/
theorem Embedding.injective (S : Embedding o k m) : Function.Injective S.toFun :=
  S.injective'

/-- Property. The source of a framed sphere `Sᵏ × Dᵐ → M` has the dimension of `M`: the sphere
has dimension `k` with `0 ≤ k ≤ dim M`, and the disc has the complementary dimension. -/
theorem Embedding.add_eq_finrank (S : Embedding o k m) : k + m = finrank ℝ E := by
  obtain ⟨F, -, -, hF⟩ := S.exists_extension'
  obtain ⟨A, -, -⟩ := hF (⟨EuclideanSpace.single 0 1, by simp⟩, ⟨0, by simp⟩)
  have h : finrank ℝ (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) = finrank ℝ E :=
    A.finrank_eq
  rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h
  exact h

/-- Property. A framed sphere is continuous. -/
theorem Embedding.continuous (S : Embedding o k m) : Continuous S.toFun := by
  obtain ⟨F, hF, hFS, -⟩ := S.exists_extension'
  have h : S.toFun = fun p => F (p.1, p.2) := funext fun p => (hFS p).symm
  rw [h]
  exact hF.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

/-- Property. A framed sphere is an embedding: a homeomorphism of `Sᵏ × Dᵐ` onto its image, which
is closed in `M`. -/
theorem Embedding.isClosedEmbedding (S : Embedding o k m) :
    Topology.IsClosedEmbedding S.toFun := by
  have : CompactSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  exact S.continuous.isClosedEmbedding S.injective

/-- Property. The image of a framed sphere is compact. -/
theorem Embedding.isCompact_range (S : Embedding o k m) : IsCompact (Set.range S.toFun) := by
  have : CompactSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  exact _root_.isCompact_range S.continuous

/-- Property. A framed sphere reverses orientation, whichever smooth extension is used to say
so: every map of `Sᵏ × ℝᵐ` that restricts to it on `Sᵏ × Dᵐ` has, at each point `(x, y)` with
`‖y‖ < 1`, an invertible differential carrying the product orientation of `Sᵏ × ℝᵐ` to the
opposite of the orientation of `M`. -/
theorem Embedding.preservesAt_neg_of_extension (S : Embedding o k m)
    {G : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × EuclideanSpace ℝ (Fin m) → M}
    (hG : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1, G (p.1, p.2) = S.toFun p)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (y : EuclideanSpace ℝ (Fin m))
    (hy : ‖y‖ < 1) :
    ((sphereOrientation k).prod (Orientation.euclidean m)).PreservesAt (-o) G (x, y) := by
  obtain ⟨F, -, hFS, hF⟩ := S.exists_extension'
  exact (hF (x, ⟨y, mem_closedBall_zero_iff.2 hy.le⟩)).congr_of_eventuallyEq
    (eventuallyEq_of_eqOn_sphere_prod_closedBall (fun p => (hFS p).trans (hG p).symm) x hy)

/-- Property. No extension of a framed sphere preserves orientation at a point `(x, y)` with
`‖y‖ < 1`. -/
theorem Embedding.not_preservesAt_of_extension (S : Embedding o k m)
    {G : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × EuclideanSpace ℝ (Fin m) → M}
    (hG : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1, G (p.1, p.2) = S.toFun p)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (y : EuclideanSpace ℝ (Fin m))
    (hy : ‖y‖ < 1) :
    ¬ ((sphereOrientation k).prod (Orientation.euclidean m)).PreservesAt o G (x, y) :=
  fun h => h.not_neg (S.preservesAt_neg_of_extension hG x y hy)

/-- Property. The orientation of `M` matters: a framed sphere in `M` is not a framed sphere in
`M` with the reversed orientation. -/
theorem Embedding.not_exists_neg (S : Embedding o k m) :
    ¬ ∃ S' : Embedding (-o) k m, S'.toFun = S.toFun := by
  rintro ⟨S', hS'⟩
  obtain ⟨F, -, hFS, hF⟩ := S'.exists_extension'
  let x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have h1 := S.preservesAt_neg_of_extension (fun p => (hFS p).trans (congrFun hS' p)) x 0
    (by simp)
  exact h1.not_neg (hF (x, ⟨0, by simp⟩))

/-- Property. There is no framed sphere `Sᵏ × Dᵐ → M` unless `k + m` is the dimension of `M`. -/
theorem Embedding.isEmpty_of_ne (h : k + m ≠ finrank ℝ E) : IsEmpty (Embedding o k m) :=
  ⟨fun S => h S.add_eq_finrank⟩

/-! ### The two formal symbols -/

/-- Property. The two formal symbols `0` and `∅` are different framed spheres. -/
theorem zero_ne_empty : (zero : FramedSphere o) ≠ empty := by
  intro h
  cases h

/-- Property. A framed `k`-sphere is neither of the two formal symbols. -/
theorem sphere_ne_zero_and_ne_empty (h : k + m = finrank ℝ E) (S : Embedding o k m) :
    sphere k m h S ≠ zero ∧ sphere k m h S ≠ empty :=
  ⟨nofun, nofun⟩

/-- Property. A framed sphere is the symbol `0`, the symbol `∅` or a framed `k`-sphere, and a
framed `k`-sphere is determined by its embedding. -/
theorem eq_zero_or_eq_empty_or_exists (T : FramedSphere o) :
    T = zero ∨ T = empty ∨ ∃ (k m : ℕ) (h : k + m = finrank ℝ E) (S : Embedding o k m),
      T = sphere k m h S := by
  cases T with
  | zero => exact Or.inl rfl
  | empty => exact Or.inr (Or.inl rfl)
  | sphere k m h S => exact Or.inr (Or.inr ⟨k, m, h, S, rfl⟩)

/-- Property (in the line). There are no further formal symbols: a framed sphere in the line is
the symbol `0`, the symbol `∅` or a framed `k`-sphere given by an embedding. -/
theorem eq_zero_or_eq_empty_or_exists_line (T : FramedSphere (Orientation.euclidean 1)) :
    T = zero ∨ T = empty ∨
      ∃ (k m : ℕ) (h : k + m = finrank ℝ (EuclideanSpace ℝ (Fin 1)))
        (S : Embedding (Orientation.euclidean 1) k m), T = sphere k m h S :=
  eq_zero_or_eq_empty_or_exists T

/-- Property. Two framed `k`-spheres are equal only if their embeddings are. -/
theorem sphere_injective (h h' : k + m = finrank ℝ E) (S S' : Embedding o k m)
    (hS : sphere k m h S = sphere k m h' S') : S = S' := by
  cases hS
  rfl

/-- Value. The symbols have no dimension and a framed `k`-sphere has dimension `k`. -/
theorem index_values (h : k + m = finrank ℝ E) (S : Embedding o k m) :
    (zero : FramedSphere o).index = none ∧ (empty : FramedSphere o).index = none ∧
      (sphere k m h S).index = some k :=
  ⟨rfl, rfl, rfl⟩

/-- Property. The sphere of a framed sphere in `M` has dimension at most that of `M`:
`0 ≤ k ≤ n`. -/
theorem index_le_finrank (T : FramedSphere o) (j : ℕ) (hj : T.index = some j) :
    j ≤ finrank ℝ E := by
  cases T with
  | zero => cases hj
  | empty => cases hj
  | sphere k m h S =>
    have hk : k = j := Option.some.inj hj
    omega

/-! ### Examples -/

/-- Example. For a linear isometry `A` of `ℝᵏ⁺¹` of negative determinant, the map
`(x, y) ↦ (A x, y)` is a framed `k`-sphere in the manifold `Sᵏ × ℝᵐ` with its product
orientation, which is not compact for `m ≥ 1`. -/
theorem exists_embedding_isometry (k m : ℕ)
    (A : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
    (hA : LinearMap.det (A.toLinearEquiv :
      EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1))) < 0) :
    ∃ S : Embedding ((sphereOrientation k).prod (Orientation.euclidean m)) k m,
      ∀ p, S.toFun p = (sphereEquiv A p.1, (p.2 : EuclideanSpace ℝ (Fin m))) :=
  ⟨{ toFun := fun p => (sphereEquiv A p.1, p.2)
     injective' := fun _ _ h => Prod.ext ((sphereEquiv A).injective (congrArg Prod.fst h))
       (Subtype.ext (congrArg Prod.snd h))
     exists_extension' := ⟨Prod.map (sphereEquiv A) id, contMDiff_prodMap_sphereEquiv k m A,
       fun _ => rfl,
       fun _ => Orientation.preservesAt_neg_prodMap_sphereEquiv_of_det_neg k m A hA _⟩ },
    fun _ => rfl⟩

/-- Example. The reflection of `Sᵏ` in the hyperplane orthogonal to the first basis vector,
times the inclusion of the disc, is a framed `k`-sphere in `Sᵏ × ℝᵐ`; with it, the manifold
`Sᵏ × ℝᵐ` has a framed sphere of dimension `k`. -/
theorem exists_sphere_reflection (k m : ℕ) :
    ∃ T : FramedSphere ((sphereOrientation k).prod (Orientation.euclidean m)),
      T.index = some k ∧
      ∃ (h : k + m = finrank ℝ (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)))
        (S : Embedding ((sphereOrientation k).prod (Orientation.euclidean m)) k m),
        T = sphere k m h S ∧ ∀ p, S.toFun p =
          (sphereEquiv (Submodule.span ℝ
            {(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (k + 1)))})ᗮ.reflection p.1,
            (p.2 : EuclideanSpace ℝ (Fin m))) := by
  have hv : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (k + 1))) ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (k + 1)) => v 0) h
    simp at h0
  obtain ⟨S, hS⟩ := exists_embedding_isometry k m _
    (by rw [det_reflection_orthogonal_span_singleton _ hv]; norm_num)
  have h : k + m = finrank ℝ (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) := by
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  exact ⟨sphere k m h S, rfl, h, S, rfl, hS⟩

/-- Example (dimension zero). The exchange of the two points of `S⁰` is a framed `0`-sphere
`S⁰ × D⁰ → S⁰ × ℝ⁰` in the two-point manifold `S⁰ × ℝ⁰`: it carries the positive point to the
negative one and conversely. -/
theorem exists_embedding_zero :
    ∃ S : Embedding ((sphereOrientation 0).prod (Orientation.euclidean 0)) 0 0,
      ∀ p, S.toFun p = (-p.1, (p.2 : EuclideanSpace ℝ (Fin 0))) := by
  obtain ⟨S, hS⟩ := exists_embedding_isometry 0 0 (LinearIsometryEquiv.neg ℝ)
    det_neg_euclideanSpace_one_neg
  refine ⟨S, fun p => ?_⟩
  rw [hS p]
  exact Prod.ext (Subtype.ext (by simp)) rfl

/-- Example (`n = k = 0`). The framed `0`-sphere `S⁰ × D⁰ → S⁰ ⊔ S⁰` onto the first copy of
`S⁰`: it carries `(x, y)` to the point `-x` of the first copy, exchanging the positive and the
negative point as an orientation-reversing map must in dimension zero. -/
theorem exists_embedding_sum_zero :
    ∃ S : Embedding ((sphereOrientation 0).sum (sphereOrientation 0)) 0 0,
      (∀ p, S.toFun p = Sum.inl (-p.1)) ∧ Set.range S.toFun = Set.range Sum.inl := by
  have hneg : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1,
      sphereEquiv (LinearIsometryEquiv.neg ℝ) x = -x := fun x => Subtype.ext (by simp)
  refine ⟨{ toFun := fun p => Sum.inl (sphereEquiv (LinearIsometryEquiv.neg ℝ) p.1)
            injective' := fun p q h => Prod.ext
              ((sphereEquiv (LinearIsometryEquiv.neg ℝ)).injective (Sum.inl_injective h))
              (Subtype.ext (Subsingleton.elim _ _))
            exists_extension' := ⟨_, contMDiff_inl_neg_fst_sphere_zero, fun _ => rfl,
              fun _ => Orientation.preservesAt_neg_inl_neg_fst_sphere_zero _⟩ },
    fun p => congrArg Sum.inl (hneg p.1), ?_⟩
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨(-x, ⟨0, by simp⟩), by
      change Sum.inl (sphereEquiv (LinearIsometryEquiv.neg ℝ) (-x)) = Sum.inl x
      rw [hneg, neg_neg]⟩

/-- Example (`n = k = 0`). The sphere of a framed sphere may have the dimension of the manifold:
the two-point manifold `S⁰ ⊔ S⁰` has a framed sphere of dimension `0`. -/
theorem exists_index_sum_zero :
    ∃ T : FramedSphere ((sphereOrientation 0).sum (sphereOrientation 0)), T.index = some 0 := by
  obtain ⟨S, -⟩ := exists_embedding_sum_zero
  exact ⟨sphere 0 0 (by rw [finrank_euclideanSpace_fin]) S, rfl⟩

/-- Example. A framed `0`-sphere in the line: the two intervals `[2, 4]` and `[-4, -2]`, where
the point `(1, y)` of `S⁰ × D¹` goes to `3 - y` and the point `(-1, y)` to `y - 3`. -/
theorem exists_embedding_line :
    ∃ S : Embedding (Orientation.euclidean 1) 0 1,
      ∀ p, S.toFun p = (p.1 : EuclideanSpace ℝ (Fin 1)) 0 •
        (EuclideanSpace.single 0 3 - (p.2 : EuclideanSpace ℝ (Fin 1))) := by
  have hval : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 ×
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
      zeroSphereScale (-1) (EuclideanSpace.single 0 3) (p.1, p.2) =
        (p.1 : EuclideanSpace ℝ (Fin 1)) 0 •
          (EuclideanSpace.single 0 3 - (p.2 : EuclideanSpace ℝ (Fin 1))) := by
    intro p
    rw [zeroSphereScale_apply, neg_one_smul, sub_eq_add_neg]
  refine ⟨{ toFun := fun p => zeroSphereScale (-1) (EuclideanSpace.single 0 3) (p.1, p.2)
            injective' := ?_
            exists_extension' := ⟨zeroSphereScale (-1) (EuclideanSpace.single 0 3),
              contMDiff_zeroSphereScale _ _, fun _ => rfl,
              fun _ => Orientation.preservesAt_neg_zeroSphereScale_of_neg (by norm_num) _ _⟩ },
    hval⟩
  intro p q h
  beta_reduce at h
  rw [hval, hval] at h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h
  simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.single_apply, if_true,
    smul_eq_mul] at h0
  have hp : |(p.2 : EuclideanSpace ℝ (Fin 1)) 0| ≤ 1 :=
    (PiLp.norm_apply_le (p.2 : EuclideanSpace ℝ (Fin 1)) 0).trans
      (mem_closedBall_zero_iff.1 p.2.2)
  have hq : |(q.2 : EuclideanSpace ℝ (Fin 1)) 0| ≤ 1 :=
    (PiLp.norm_apply_le (q.2 : EuclideanSpace ℝ (Fin 1)) 0).trans
      (mem_closedBall_zero_iff.1 q.2.2)
  rw [abs_le] at hp hq
  have key : (p.1 : EuclideanSpace ℝ (Fin 1)) 0 = (q.1 : EuclideanSpace ℝ (Fin 1)) 0 ∧
      (p.2 : EuclideanSpace ℝ (Fin 1)) 0 = (q.2 : EuclideanSpace ℝ (Fin 1)) 0 := by
    rcases coe_sphere_zero_apply_eq_one_or p.1 with h1 | h1 <;>
      rcases coe_sphere_zero_apply_eq_one_or q.1 with h2 | h2 <;>
      rw [h1, h2] at h0 <;> refine ⟨?_, ?_⟩ <;> linarith
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · ext i
    rw [Fin.fin_one_eq_zero i]
    exact key.1
  · ext i
    rw [Fin.fin_one_eq_zero i]
    exact key.2

/-- Example. The line has a framed sphere of dimension `0`. -/
theorem exists_index_line :
    ∃ T : FramedSphere (Orientation.euclidean 1), T.index = some 0 := by
  obtain ⟨S, -⟩ := exists_embedding_line
  exact ⟨sphere 0 1 (by rw [finrank_euclideanSpace_fin]) S, rfl⟩

/-- Example. Two bent intervals: for a smooth increasing function `g` whose derivative has no zero
and whose values on `[-1, 1]` are smaller than `3`, the map of `S⁰ × D¹` into the line that sends
`(x, y)` to `x (3 - g y)` is a framed `0`-sphere. -/
theorem exists_embedding_line_of_deriv_pos {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg' : ∀ t, 0 < deriv g t) (hg3 : ∀ t, |t| ≤ 1 → |g t| < 3) :
    ∃ S : Embedding (Orientation.euclidean 1) 0 1,
      ∀ p, S.toFun p = EuclideanSpace.single 0 ((p.1 : EuclideanSpace ℝ (Fin 1)) 0 *
        (3 - g ((p.2 : EuclideanSpace ℝ (Fin 1)) 0))) := by
  let φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun y => g (y 0) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))
  have hφ : ContDiff ℝ ∞ φ := (hg.comp (contDiff_piLp_apply 2)).smul contDiff_const
  have hφd : ∀ y, HasFDerivAt φ (deriv g (y 0) • ContinuousLinearMap.id ℝ _) y := by
    intro y
    have h := (((hg.differentiable (by simp)) (y 0)).hasDerivAt.comp_hasFDerivAt y
      (EuclideanSpace.proj (0 : Fin 1) (𝕜 := ℝ)).hasFDerivAt).smul_const
        (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))
    refine h.congr_fderiv ?_
    ext v i
    rw [Fin.fin_one_eq_zero i]
    simp
  have hφo : ∀ y, (Orientation.euclidean 1).PreservesAt (Orientation.euclidean 1) φ y := by
    intro y
    rw [Orientation.euclidean_preservesAt_iff_det_pos, (hφd y).fderiv]
    have h1 : (fun j => (deriv g (y 0) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))
        (EuclideanSpace.single j (1 : ℝ))) =
          fun j => deriv g (y 0) • EuclideanSpace.single j (1 : ℝ) := rfl
    rw [h1, Basis.det_apply]
    simp [Basis.toMatrix_apply, hg']
  have hval : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 ×
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
      zeroSphereScale (-1) (EuclideanSpace.single 0 3) (p.1, φ p.2) =
        EuclideanSpace.single 0 ((p.1 : EuclideanSpace ℝ (Fin 1)) 0 *
          (3 - g ((p.2 : EuclideanSpace ℝ (Fin 1)) 0))) := by
    intro p
    ext i
    rw [Fin.fin_one_eq_zero i]
    simp only [zeroSphereScale_apply, φ, PiLp.smul_apply, PiLp.add_apply, PiLp.single_apply,
      if_true, smul_eq_mul]
    ring
  refine ⟨{ toFun := fun p => zeroSphereScale (-1) (EuclideanSpace.single 0 3) (p.1, φ p.2)
            injective' := ?_
            exists_extension' := ⟨zeroSphereScale (-1) (EuclideanSpace.single 0 3) ∘ Prod.map id φ,
              (contMDiff_zeroSphereScale _ _).comp (contMDiff_id.prodMap hφ.contMDiff),
              fun _ => rfl, fun p => ?_⟩ }, hval⟩
  · intro p q h
    beta_reduce at h
    rw [hval, hval] at h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h
    simp only [PiLp.single_apply, if_true] at h0
    have hb : ∀ r : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1, |g (r.1 0)| < 3 :=
      fun r => hg3 _ ((PiLp.norm_apply_le r.1 0).trans (mem_closedBall_zero_iff.1 r.2))
    have hp := abs_lt.1 (hb p.2)
    have hq := abs_lt.1 (hb q.2)
    have key : (p.1 : EuclideanSpace ℝ (Fin 1)) 0 = (q.1 : EuclideanSpace ℝ (Fin 1)) 0 ∧
        g (p.2.1 0) = g (q.2.1 0) := by
      rcases coe_sphere_zero_apply_eq_one_or p.1 with h1 | h1 <;>
        rcases coe_sphere_zero_apply_eq_one_or q.1 with h2 | h2 <;>
        rw [h1, h2] at h0 <;> refine ⟨?_, ?_⟩ <;> linarith
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · ext i
      rw [Fin.fin_one_eq_zero i]
      exact key.1
    · ext i
      rw [Fin.fin_one_eq_zero i]
      exact (strictMono_of_deriv_pos hg').injective key.2
  · have h := (Orientation.preservesAt_id (sphereOrientation 0) p.1).prodMap
      (hφo p.2.1) mdifferentiableAt_id
      (hφd p.2.1).differentiableAt.mdifferentiableAt (p := (p.1, p.2.1))
    exact (Orientation.preservesAt_neg_zeroSphereScale_of_neg (by norm_num) _ _).comp h
      ((contMDiff_zeroSphereScale _ _).mdifferentiable (by simp) _)
      (mdifferentiableAt_id.prodMap (hφd p.2.1).differentiableAt.mdifferentiableAt)

/-- Example. A framed sphere need not be analytic: with the flat function `expNegInvGlue`, which
vanishes for `t ≤ 0` and is `exp (-1/t)` for `t > 0`, the map of `S⁰ × D¹` into the line that
sends `(x, y)` to `x (3 - y - expNegInvGlue y)` is a framed `0`-sphere. -/
theorem exists_embedding_line_not_analytic :
    ∃ S : Embedding (Orientation.euclidean 1) 0 1,
      ∀ p, S.toFun p = EuclideanSpace.single 0 ((p.1 : EuclideanSpace ℝ (Fin 1)) 0 *
        (3 - ((p.2 : EuclideanSpace ℝ (Fin 1)) 0 +
          expNegInvGlue ((p.2 : EuclideanSpace ℝ (Fin 1)) 0)))) := by
  have hs : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  refine exists_embedding_line_of_deriv_pos (g := fun t => t + expNegInvGlue t)
    (contDiff_id.add hs) (fun t => ?_) fun t ht => ?_
  · rw [((hasDerivAt_id' t).fun_add (hs.differentiable (by simp) t).hasDerivAt).deriv]
    linarith [expNegInvGlue.monotone.deriv_nonneg (x := t)]
  · have h1 : expNegInvGlue t ≤ 1 := by
      unfold expNegInvGlue
      split_ifs with h
      · exact zero_le_one
      · exact Real.exp_le_one_iff.2 (by simpa using (not_le.1 h).le)
    have h0 := expNegInvGlue.nonneg t
    rw [abs_le] at ht
    rw [abs_lt]
    constructor <;> linarith

/-! ### Non-examples -/

/-- Non-example. The inclusion of `Sᵏ × Dᵐ` into `Sᵏ × ℝᵐ` preserves orientation, so it is not a
framed sphere. -/
theorem not_exists_embedding_inclusion (k m : ℕ) :
    ¬ ∃ S : Embedding ((sphereOrientation k).prod (Orientation.euclidean m)) k m,
      ∀ p, S.toFun p = (p.1, (p.2 : EuclideanSpace ℝ (Fin m))) := by
  rintro ⟨S, hS⟩
  let x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  exact S.not_preservesAt_of_extension (G := id) (fun p => (hS p).symm) x 0 (by simp)
    (Orientation.preservesAt_id _ _)

/-- Non-example (`n = k = 0`). The map `S⁰ × D⁰ → S⁰ ⊔ S⁰` carrying `(x, y)` to the point `x` of
the first copy is an embedding onto the first copy, but it preserves orientation, so it is not a
framed sphere. -/
theorem not_exists_embedding_sum_zero_inl :
    ¬ ∃ S : Embedding ((sphereOrientation 0).sum (sphereOrientation 0)) 0 0,
      ∀ p, S.toFun p = Sum.inl p.1 := by
  rintro ⟨S, hS⟩
  let x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  exact S.not_preservesAt_of_extension (G := fun q => Sum.inl q.1) (fun p => (hS p).symm) x 0
    (by simp) (Orientation.preservesAt_inl_fst_sphere_zero _)

/-- Non-example. More generally, for a linear isometry `A` of `ℝᵏ⁺¹` of positive determinant,
such as a rotation, the map `(x, y) ↦ (A x, y)` is not a framed sphere in `Sᵏ × ℝᵐ`. -/
theorem not_exists_embedding_isometry_of_det_pos (k m : ℕ)
    (A : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
    (hA : 0 < LinearMap.det (A.toLinearEquiv :
      EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1)))) :
    ¬ ∃ S : Embedding ((sphereOrientation k).prod (Orientation.euclidean m)) k m,
      ∀ p, S.toFun p = (sphereEquiv A p.1, (p.2 : EuclideanSpace ℝ (Fin m))) := by
  rintro ⟨S, hS⟩
  let x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  exact S.not_preservesAt_of_extension (G := Prod.map (sphereEquiv A) id)
    (fun p => (hS p).symm) x 0 (by simp)
    (Orientation.preservesAt_prodMap_sphereEquiv_of_det_pos k m A hA _)

/-- Non-example. Two intervals laid on top of each other: the map of `S⁰ × D¹` into the line
sending `(1, y)` to `-y` and `(-1, y)` to `y` reverses orientation and is an immersion, but it
is not injective, so it is not a framed sphere. -/
theorem not_exists_embedding_overlap :
    ¬ ∃ S : Embedding (Orientation.euclidean 1) 0 1,
      ∀ p, S.toFun p = -((p.1 : EuclideanSpace ℝ (Fin 1)) 0 • (p.2 : EuclideanSpace ℝ (Fin 1))) := by
  rintro ⟨S, hS⟩
  let x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let x' : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 := ⟨EuclideanSpace.single 0 (-1), by simp⟩
  let y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let y' : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := ⟨EuclideanSpace.single 0 (-1), by simp⟩
  have h : S.toFun (x, y) = S.toFun (x', y') := by
    rw [hS, hS]
    ext i
    rw [Fin.fin_one_eq_zero i]
    simp [x, x', y, y']
  have h1 := congrArg (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 ×
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 => (p.1 : EuclideanSpace ℝ (Fin 1)) 0)
    (S.injective h)
  simp [x, x'] at h1
  norm_num at h1

/-- Non-example. A framed sphere is smooth: the map of `S⁰ × D¹` into the line that sends `(x, y)`
to `x (3 - y - y |y| ^ (2 m + 1))` is injective and reverses orientation, but it has only `2 m + 1`
continuous derivatives. -/
theorem not_exists_embedding_line_of_finite_class (m : ℕ) :
    ¬ ∃ S : Embedding (Orientation.euclidean 1) 0 1,
      ∀ p, S.toFun p = (p.1 : EuclideanSpace ℝ (Fin 1)) 0 •
        (EuclideanSpace.single 0 3 - (1 + |(p.2 : EuclideanSpace ℝ (Fin 1)) 0| ^ (2 * m + 1)) •
          (p.2 : EuclideanSpace ℝ (Fin 1))) := by
  rintro ⟨S, hS⟩
  obtain ⟨F, hF, hFS, -⟩ := S.exists_extension'
  let x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let ι : ℝ → EuclideanSpace ℝ (Fin 1) := fun t => EuclideanSpace.single 0 t
  have hι : ContDiff ℝ ∞ ι := by
    refine (contDiff_piLp 2).2 fun i => ?_
    rw [Fin.fin_one_eq_zero i, show (fun t => ι t 0) = id from funext fun t => by simp [ι]]
    exact contDiff_id
  have hg : ContDiff ℝ ∞ fun t : ℝ => F (x, ι t) 0 :=
    (contDiff_piLp_apply 2).comp
      (hF.comp (contMDiff_const.prodMk hι.contMDiff)).contDiff
  refine Real.not_contDiffAt_pow_mul_abs_pow 1 m
    (((contDiffAt_const (c := 3)).sub contDiffAt_id).sub hg.contDiffAt |>.congr_of_eventuallyEq ?_)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
  have ht' : |t| ≤ 1 := by simpa using (mem_ball_zero_iff.1 ht).le
  have h := (hFS (x, ⟨ι t, by simpa [ι] using ht'⟩)).trans (hS _)
  have h0 : F (x, ι t) 0 = 3 - (1 + |t| ^ (2 * m + 1)) * t := by
    rw [show F (x, ι t) = _ from h]
    simp [x, ι]
  simp only [h0, id]
  ring

/-- Non-example. A framed sphere is an immersion up to the boundary of the disc: the map of
`S⁰ × D¹` into the line that sends `(x, y)` to `x (3 - y (3 - y²) / 2)` is smooth and injective and
reverses orientation where `|y| < 1`, but its differential vanishes where `|y| = 1`. -/
theorem not_exists_embedding_line_of_critical_boundary :
    ¬ ∃ S : Embedding (Orientation.euclidean 1) 0 1,
      ∀ p, S.toFun p = (p.1 : EuclideanSpace ℝ (Fin 1)) 0 •
        (EuclideanSpace.single 0 3 - ((3 - (p.2 : EuclideanSpace ℝ (Fin 1)) 0 ^ 2) / 2) •
          (p.2 : EuclideanSpace ℝ (Fin 1))) := by
  rintro ⟨S, hS⟩
  obtain ⟨F, hF, hFS, hF'⟩ := S.exists_extension'
  let x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  obtain ⟨A, hA, -⟩ := hF' (x, ⟨(1 : ℝ) • e, by simp [e]⟩)
  have hd : HasFDerivAt (fun t : ℝ => F (x, t • e)) (_ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) 1 :=
    ((hF.mdifferentiable (by simp) (x, (1 : ℝ) • e)).hasMFDerivAt.comp (1 : ℝ)
      ((hasMFDerivAt_const x (1 : ℝ)).prodMk
        (ContinuousLinearMap.toSpanSingleton ℝ e).hasFDerivAt.hasMFDerivAt)).hasFDerivAt
  have hg : HasDerivAt (fun t : ℝ => (3 - (3 - t ^ 2) / 2 * t) • e) 0 1 := by
    have h := (((((hasDerivAt_pow 2 (1 : ℝ)).const_sub 3).div_const 2).mul
      (hasDerivAt_id (1 : ℝ))).const_sub 3).smul_const e
    refine h.congr_deriv ?_
    norm_num
  have hset : Set.EqOn (fun t : ℝ => F (x, t • e)) (fun t : ℝ => (3 - (3 - t ^ 2) / 2 * t) • e)
      (Set.Icc 0 1) := by
    intro t ht
    have h := (hFS (x, ⟨t • e, by
      simpa [e, norm_smul, abs_of_nonneg ht.1] using ht.2⟩)).trans (hS _)
    refine h.trans ?_
    ext i
    rw [Fin.fin_one_eq_zero i]
    simp [x, e]
  have h0 := (uniqueDiffOn_Icc (zero_lt_one' ℝ) 1 (by simp)).eq hd.hasFDerivWithinAt
    (hg.hasFDerivAt.hasFDerivWithinAt.congr hset (hset (by simp)))
  have h1 : ((0, (1 : ℝ) • e) : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)) = 0 :=
    A.map_eq_zero_iff.1 ((hA _).trans ((DFunLike.congr_fun h0 (1 : ℝ)).trans
      (one_smul ℝ (0 : EuclideanSpace ℝ (Fin 1)))))
  simpa [e] using congrArg (fun v => v.2 0) h1

/-- Non-example. A product `Sᵏ × Dᵐ` of the wrong dimension: there is no framed sphere
`S¹ × D¹ → ℝ¹`, nor `S⁰ × D⁰ → ℝ¹`. -/
theorem isEmpty_embedding_line :
    IsEmpty (Embedding (Orientation.euclidean 1) 1 1) ∧
      IsEmpty (Embedding (Orientation.euclidean 1) 0 0) :=
  ⟨Embedding.isEmpty_of_ne (by rw [finrank_euclideanSpace_fin]; norm_num),
    Embedding.isEmpty_of_ne (by rw [finrank_euclideanSpace_fin]; norm_num)⟩

end FramedSphere

end Manifold
