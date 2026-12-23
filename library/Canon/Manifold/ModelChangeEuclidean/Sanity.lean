import Canon.Manifold.ModelChangeEuclidean
import Canon.Lemmas.Manifold.DiffeomorphComp
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Checks for the changes between Euclidean models

* The cylinder `[0, 1] × M` over a closed manifold `M` becomes a compact Hausdorff manifold over
  the half-space of dimension `m + 1`, and the half-open collar `[0, ∞) × M` has boundary
  `{0} × M`.
* `[0, ∞) × ℝ^m` itself becomes the half-space, with `halfSpaceProdHomeomorph m` as its chart.
* The open cylinder `ℝ × M` becomes a manifold without boundary over the half-space.
* The half-space, which has boundary, cannot be charted over `ℝ^m` by `OverEuclidean`; a manifold
  over `ℝ^m` moved to the half-space model and back has its original smooth structure.
* The sphere `S³`, a manifold over `ℝ^3`, becomes a manifold without boundary over the
  half-space of dimension `3`.
-/

namespace Manifold

namespace ModelChangeEuclideanSanity

open scoped Manifold ContDiff Topology
open Set

variable (m : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]

/-! ### The product with the half-line -/

/-- The first coordinate of the inverse of `halfSpaceProdHomeomorph m` is the coordinate `0`. -/
theorem halfSpaceProdHomeomorph_symm_apply_fst (x : EuclideanHalfSpace (m + 1)) :
    ((halfSpaceProdHomeomorph m).symm x).1.val 0 = x.val 0 :=
  rfl

/-- The second component of the inverse of `halfSpaceProdHomeomorph m` consists of the later
coordinates. -/
theorem halfSpaceProdHomeomorph_symm_apply_snd (x : EuclideanHalfSpace (m + 1)) (j : Fin m) :
    ((halfSpaceProdHomeomorph m).symm x).2 j = x.val j.succ :=
  rfl

/-- The cylinder `[0, 1] × M` is a smooth manifold over the half-space of dimension `m + 1`. -/
theorem isManifold_cylinder [IsManifold (𝓡 m) ∞ M] :
    IsManifold (𝓡∂ (m + 1)) ∞ (ProdOverHalfSpace m (Set.Icc (0 : ℝ) 1 × M)) :=
  inferInstance

/-- The cylinder over a compact space is compact. -/
theorem compactSpace_cylinder [CompactSpace M] :
    CompactSpace (ProdOverHalfSpace m (Set.Icc (0 : ℝ) 1 × M)) :=
  inferInstance

/-- The cylinder over a Hausdorff space is Hausdorff. -/
theorem t2Space_cylinder [T2Space M] : T2Space (ProdOverHalfSpace m (Set.Icc (0 : ℝ) 1 × M)) :=
  inferInstance

/-- The space `[0, ∞) × ℝ^m`, charted over the half-space, has the single chart
`halfSpaceProdHomeomorph m`. -/
theorem chartAt_modelProd (p : ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin m))) :
    chartAt (EuclideanHalfSpace (m + 1)) (ModelChange.equiv _ _
      (chartAt_mem_source_halfSpaceProdHomeomorph m _) p) =
        (halfSpaceProdHomeomorph m).toOpenPartialHomeomorph := by
  change chartAt (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin m))) p ≫ₕ _ = _
  rw [chartAt_self_eq, OpenPartialHomeomorph.refl_trans]

/-- The boundary of the half-line `[0, ∞)` is its origin. -/
theorem boundary_halfLine :
    (𝓡∂ 1).boundary (EuclideanHalfSpace 1) = {p | p.val 0 = 0} := by
  ext p
  change (𝓡∂ 1).IsBoundaryPoint p ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  simp [chartAt_self_eq, eq_comm]

/-- The boundary of the collar `[0, ∞) × M`, charted over the half-space, is `{0} × M`. -/
theorem boundary_collar [IsManifold (𝓡 m) 1 M] [BoundarylessManifold (𝓡 m) M] :
    (𝓡∂ (m + 1)).boundary (ProdOverHalfSpace m (EuclideanHalfSpace 1 × M)) =
      ModelChange.equiv _ _ _ '' {p : EuclideanHalfSpace 1 × M | p.1.val 0 = 0} := by
  rw [ProdOverHalfSpace.boundary_eq, ModelWithCorners.boundary_of_boundaryless_right,
    boundary_halfLine]
  congr 1
  ext p
  exact ⟨fun hp => hp.1, fun hp => ⟨hp, mem_univ _⟩⟩

/-- The identity map from `[0, ∞) × M` to itself charted over the half-space is a local
diffeomorphism. -/
theorem isLocalDiffeomorph_equiv [IsManifold (𝓡 m) ∞ M] :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
      (ModelChange.equiv _ (EuclideanHalfSpace 1 × M)
        (chartAt_mem_source_halfSpaceProdHomeomorph m _)) :=
  (ProdOverHalfSpace.diffeomorph m (EuclideanHalfSpace 1 × M) ∞).isLocalDiffeomorph

/-- A map into `[0, ∞) × M` is a local diffeomorphism for the half-space model exactly when it is
one for the product model. -/
theorem isLocalDiffeomorph_equiv_comp_iff [IsManifold (𝓡 m) ∞ M] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
    {J : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    (g : N → EuclideanHalfSpace 1 × M) :
    IsLocalDiffeomorph J (𝓡∂ (m + 1)) ∞ (fun y => ModelChange.equiv _ _
        (chartAt_mem_source_halfSpaceProdHomeomorph m _) (g y)) ↔
      IsLocalDiffeomorph J ((𝓡∂ 1).prod (𝓡 m)) ∞ g :=
  (ProdOverHalfSpace.diffeomorph m
    (EuclideanHalfSpace 1 × M) ∞).isLocalDiffeomorph_diffeomorph_comp_iff

/-! ### The product with the line -/

/-- The open cylinder `ℝ × M` is a smooth manifold over the half-space of dimension `m + 1`. -/
theorem isManifold_realProd [IsManifold (𝓡 m) ∞ M] :
    IsManifold (𝓡∂ (m + 1)) ∞ (RealProdOverHalfSpace m (ℝ × M)) :=
  inferInstance

/-- The open cylinder `ℝ × M`, charted over the half-space, has empty boundary. -/
theorem boundary_realProd : (𝓡∂ (m + 1)).boundary (RealProdOverHalfSpace m (ℝ × M)) = ∅ :=
  ModelWithCorners.Boundaryless.boundary_eq_empty

/-- The point `(0, 0)` of `ℝ × ℝ^m` is sent by `realProdHalfSpace m` to the point with first
coordinate `1`: the image avoids the boundary of the half-space. -/
theorem realProdHalfSpace_zero_apply_zero :
    (realProdHalfSpace m (0, 0)).val 0 = 1 := by
  rw [realProdHalfSpace_apply_zero, Real.exp_zero]

/-- The inverse of `realProdHalfSpace m` takes the logarithm of the coordinate `0`. -/
theorem realProdHalfSpace_symm_apply_fst (x : EuclideanHalfSpace (m + 1)) :
    ((realProdHalfSpace m).symm x).1 = Real.log (x.val 0) :=
  rfl

/-- No boundary point of the half-space is a value of `realProdHalfSpace m`. -/
theorem realProdHalfSpace_apply_zero_ne_zero
    (p : ModelProd ℝ (EuclideanSpace ℝ (Fin m))) : (realProdHalfSpace m p).val 0 ≠ 0 := by
  rw [realProdHalfSpace_apply_zero]
  exact (Real.exp_pos _).ne'

/-- The identity map from `ℝ × M` to itself charted over the half-space is a local
diffeomorphism. -/
theorem isLocalDiffeomorph_equiv_realProd [IsManifold (𝓡 m) ∞ M] :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
      (ModelChange.equiv _ (ℝ × M) (chartAt_mem_source_realProdHalfSpace m _)) :=
  (RealProdOverHalfSpace.diffeomorph m (ℝ × M) ∞).isLocalDiffeomorph

/-! ### Between the half-space and `ℝ^m` -/

/-- The half-space has boundary points, so it cannot be charted over `ℝ^m` through
`halfSpaceInterior`: the hypothesis of `ModelChange` fails at the origin. -/
theorem not_forall_chartAt_mem_source_halfSpaceInterior [NeZero m] :
    ¬ ∀ x : EuclideanHalfSpace m,
      chartAt (EuclideanHalfSpace m) x x ∈ (halfSpaceInterior m).source := by
  intro h
  have h0 := h ⟨0, by simp⟩
  rw [chartAt_self_eq] at h0
  exact lt_irrefl (0 : ℝ) h0

/-- `OverHalfSpace m M` has empty boundary. -/
theorem boundary_overHalfSpace [NeZero m] : (𝓡∂ m).boundary (OverHalfSpace m M) = ∅ :=
  ModelWithCorners.Boundaryless.boundary_eq_empty

/-- In a chart of `OverHalfSpace m M`, the coordinate `0` is the exponential of the coordinate
`0` in the corresponding chart of `M`. -/
theorem chartAt_overHalfSpace_apply_zero [NeZero m] (x y : M) :
    (chartAt (EuclideanHalfSpace m) (ModelChange.equiv _ M (chartAt_mem_source_expChart m M) x)
      (ModelChange.equiv _ M (chartAt_mem_source_expChart m M) y)).val 0 =
        Real.exp (chartAt (EuclideanSpace ℝ (Fin m)) x y 0) := by
  change (EuclideanHalfSpace.expChart m (chartAt (EuclideanSpace ℝ (Fin m)) x y)).val 0 = _
  rw [EuclideanHalfSpace.expChart_apply]
  simp

/-- Moving a manifold over `ℝ^m` to the half-space model and back gives the same smooth
structure: the identity map is a diffeomorphism. -/
theorem exists_diffeomorph_overEuclidean_overHalfSpace [NeZero m] (k : WithTop ℕ∞)
    [IsManifold (𝓡 m) k M] :
    ∃ Φ : M ≃ₘ^k⟮𝓡 m, 𝓡 m⟯ OverEuclidean m (OverHalfSpace m M),
      ∀ x : M, Φ x = ModelChange.equiv _ _ (chartAt_mem_source_halfSpaceInterior m _)
        (ModelChange.equiv _ M (chartAt_mem_source_expChart m M) x) :=
  ⟨(OverHalfSpace.diffeomorph m M k).trans (OverEuclidean.diffeomorph m (OverHalfSpace m M) k),
    fun _ => rfl⟩

/-- In a chart of `OverEuclidean m M`, a point has the coordinates that it has in the
corresponding chart of `M`. -/
theorem chartAt_overEuclidean_apply [NeZero m] (S : Type*) [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace m) S] [BoundarylessManifold (𝓡∂ m) S] (x y : S) :
    chartAt (EuclideanSpace ℝ (Fin m))
        (ModelChange.equiv _ S (chartAt_mem_source_halfSpaceInterior m S) x)
        (ModelChange.equiv _ S (chartAt_mem_source_halfSpaceInterior m S) y) =
      (chartAt (EuclideanHalfSpace m) x y).val :=
  rfl

/-- Moving a manifold without boundary over the half-space to the model `ℝ^m` and back gives
the same smooth structure: the identity map is a diffeomorphism. -/
theorem exists_diffeomorph_overHalfSpace_overEuclidean [NeZero m] (k : WithTop ℕ∞)
    (S : Type*) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace m) S]
    [BoundarylessManifold (𝓡∂ m) S] [IsManifold (𝓡∂ m) k S] :
    ∃ Φ : S ≃ₘ^k⟮𝓡∂ m, 𝓡∂ m⟯ OverHalfSpace m (OverEuclidean m S),
      ∀ x : S, Φ x = ModelChange.equiv _ _ (chartAt_mem_source_expChart m _)
        (ModelChange.equiv _ S (chartAt_mem_source_halfSpaceInterior m S) x) :=
  ⟨(OverEuclidean.diffeomorph m S k).trans (OverHalfSpace.diffeomorph m (OverEuclidean m S) k),
    fun _ => rfl⟩

/-- The sphere `S³`, which Mathlib charts over `ℝ^3`, is a compact smooth manifold without
boundary over the half-space of dimension `3`. -/
theorem isManifold_sphere :
    IsManifold (𝓡∂ 3) ∞ (OverHalfSpace 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  inferInstance

/-- The sphere `S³` over the half-space of dimension `3` is compact. -/
theorem compactSpace_sphere :
    CompactSpace (OverHalfSpace 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  inferInstance

/-- The sphere `S³` over the half-space of dimension `3` has no boundary. -/
theorem boundarylessManifold_sphere :
    BoundarylessManifold (𝓡∂ 3)
      (OverHalfSpace 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  inferInstance

end ModelChangeEuclideanSanity

end Manifold
