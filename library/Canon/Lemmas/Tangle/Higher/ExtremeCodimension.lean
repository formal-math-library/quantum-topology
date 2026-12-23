import Canon.Lemmas.Bordism.Higher.TautologicalBundle
import Canon.Lemmas.Tangle.Higher.SphereFraming
import Canon.Lemmas.Tangle.Higher.TangentSpaceAtKer

/-!
# Framed submanifolds of extreme codimension: the whole manifold and a point

Two families of framed submanifolds, in the sense of `HigherTangle.Framing`, of an arbitrary
framed manifold.

* The manifold itself, with or without boundary and corners, is a submanifold of codimension `0`:
  its tangent space is the whole tangent space, its Gauss plane is zero, and the constant homotopy
  frames it.
* A point of a manifold without boundary is a submanifold of full codimension: its tangent space
  is zero and its Gauss plane is the orthogonal complement of the image of the stabilising space.
  For the stable framing of the sphere `S^n` this is the hyperplane orthogonal to the point.

## Main statements

* `HigherTangle.tangentSpaceAt_univ`, `HigherTangle.StableFraming.gaussPlane_univ`.
* `HigherTangle.tangentSpaceAt_singleton`, `HigherTangle.StableFraming.gaussPlane_singleton`.
* `HigherTangle.gaussPlane_sphere_singleton`: the Gauss plane of a point of the stably framed
  sphere.
* `HigherTangle.exists_stableFraming_sphere_singleton`: the summary for the sphere, in terms of
  `HigherTangle.StableFraming` and `HigherTangle.Framing` only.

## Main definitions

* `HigherTangle.Framing.univ τ`: the framing of the whole manifold.
* `HigherTangle.Framing.singleton τ x hc`: the framing of a point.
-/

open scoped Manifold ContDiff Topology

open Set

namespace HigherTangle

section Univ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- The whole manifold has the map to `ℝ^0` as a transverse local equation at each of its
points, on the boundary and at the corners too. -/
theorem isLocalEquationAt_univ (x : X) :
    IsLocalEquationAt I (univ : Set X) x (fun _ : E => (0 : Fin 0 → ℝ)) := by
  have hmem : extChartAt I x x ∈ closure (range I) :=
    subset_closure (extChartAt_target_subset_range x (mem_extChartAt_target x))
  have h0 : (0 : E) ∈ posTangentConeAt (range I) (extChartAt I x x) :=
    zero_mem_tangentConeAt hmem
  refine ⟨contDiff_const, fun w => ⟨0, h0, by rwa [neg_zero], Subsingleton.elim _ _⟩, univ,
    isOpen_univ, mem_univ _, ?_⟩
  ext y
  simp

variable [CompleteSpace E]

/-- The tangent space of the whole manifold at a point is the whole tangent space. -/
theorem tangentSpaceAt_univ (x : X) : tangentSpaceAt I (univ : Set X) x = ⊤ := by
  rw [tangentSpaceAt_eq_ker (mem_univ x) (isLocalEquationAt_univ x)]
  exact eq_top_iff.2 fun v _ => Subsingleton.elim (α := Fin 0 → ℝ) _ _

variable [IsManifold I ∞ X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Gauss plane of the whole manifold at a point is zero. -/
theorem StableFraming.gaussPlane_univ (τ : StableFraming I X W V) (x : X) :
    τ.gaussPlane (univ : Set X) x = ⊥ := by
  rw [StableFraming.gaussPlane, tangentSpaceAt_univ, Submodule.prod_top, Submodule.map_top,
    LinearMap.range_eq_top.2 (τ.1 x).surjective, Submodule.top_orthogonal_eq_bot]

/-- A framed manifold is a framed submanifold of itself, of codimension `0`: the constant
homotopy at the zero plane. -/
noncomputable def Framing.univ [FiniteDimensional ℝ V] (τ : StableFraming I X W V) :
    Framing τ 0 (univ : Set X) ⊥ where
  isSubmanifold x _ := ⟨_, isLocalEquationAt_univ x⟩
  toFun _ _ := RealGrassmannian.ofSubmodule ⊥ (finrank_bot ℝ V)
  continuous_toFun := continuous_const
  map_zero x := by
    rw [RealGrassmannian.toSubmodule_ofSubmodule, τ.gaussPlane_univ]
  map_one _ := RealGrassmannian.toSubmodule_ofSubmodule _ _

end Univ

section Singleton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*} [TopologicalSpace X]
  [ChartedSpace H X]

/-- A point `x` of a manifold without boundary has a transverse local equation: in the chart at
`x`, a linear isomorphism `L` of the model vector space with `ℝ^c` applied to the difference with
the coordinate of `x`. -/
theorem isLocalEquationAt_singleton (x : X) {c : ℕ} (L : E ≃L[ℝ] (Fin c → ℝ)) :
    IsLocalEquationAt I ({x} : Set X) x (fun y : E => L (y - extChartAt I x x)) := by
  have hderiv : ∀ p : E, HasFDerivAt (fun y : E => L (y - extChartAt I x x))
      (L : E →L[ℝ] Fin c → ℝ) p := fun p =>
    (L : E →L[ℝ] Fin c → ℝ).hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const _)
  have hcone : ∀ v : E, v ∈ posTangentConeAt (range I) (extChartAt I x x) := fun v => by
    rw [ModelWithCorners.Boundaryless.range_eq_univ, posTangentConeAt_univ]
    exact mem_univ v
  refine ⟨L.contDiff.comp (contDiff_id.sub contDiff_const), fun w => ⟨L.symm w, hcone _, hcone _,
    ?_⟩, univ, isOpen_univ, mem_univ _, ?_⟩
  · rw [(hderiv _).fderiv]
    simp
  · ext y
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_univ, and_true,
      EmbeddingLike.map_eq_zero_iff, sub_eq_zero]
    refine and_congr_left fun h => ⟨fun hy => ?_, fun hy => ?_⟩
    · have h1 := (extChartAt I x).right_inv h
      rw [hy] at h1
      exact h1.symm
    · rw [hy, (extChartAt I x).left_inv (mem_extChartAt_source x)]

variable [FiniteDimensional ℝ E]

/-- The tangent space of a point of a manifold without boundary is zero. -/
theorem tangentSpaceAt_singleton (x : X) : tangentSpaceAt I ({x} : Set X) x = ⊥ := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let L : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  rw [tangentSpaceAt_eq_ker (mem_singleton x) (isLocalEquationAt_singleton x L)]
  have hderiv : HasFDerivAt (fun y : E => L (y - extChartAt I x x))
      (L : E →L[ℝ] Fin (Module.finrank ℝ E) → ℝ) (extChartAt I x x) :=
    (L : E →L[ℝ] Fin (Module.finrank ℝ E) → ℝ).hasFDerivAt.comp _
      ((hasFDerivAt_id _).sub_const _)
  rw [hderiv.fderiv]
  refine eq_bot_iff.2 fun v hv => ?_
  have hv' : L v = 0 := hv
  exact (Submodule.mem_bot ℝ).2 (L.injective (hv'.trans (map_zero L).symm))

variable [IsManifold I ∞ X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Gauss plane of a point `x` of a framed manifold without boundary is the orthogonal
complement of the image under the framing at `x` of the stabilising space. -/
theorem StableFraming.gaussPlane_singleton (τ : StableFraming I X W V) (x : X) :
    τ.gaussPlane ({x} : Set X) x =
      (((⊥ : Submodule ℝ (TangentSpace I x)).prod (⊤ : Submodule ℝ W)).map
        (τ.1 x : TangentSpace I x × W →ₗ[ℝ] V))ᗮ := by
  rw [StableFraming.gaussPlane, tangentSpaceAt_singleton]

/-- A point of a framed manifold without boundary, of dimension `c`, is a framed submanifold of
codimension `c`: the constant homotopy at its Gauss plane. -/
noncomputable def Framing.singleton [FiniteDimensional ℝ V] (τ : StableFraming I X W V) (x : X)
    {c : ℕ} (hc : Module.finrank ℝ E = c) :
    Framing τ c ({x} : Set X) (τ.gaussPlane ({x} : Set X) x) where
  isSubmanifold := by
    rintro y rfl
    exact ⟨_, isLocalEquationAt_singleton y (ContinuousLinearEquiv.ofFinrankEq (by simp [hc]))⟩
  toFun _ _ := RealGrassmannian.ofSubmodule (τ.gaussPlane ({x} : Set X) x) (by
    have : CompleteSpace E := FiniteDimensional.complete ℝ E
    exact τ.finrank_gaussPlane (mem_singleton x)
      (isLocalEquationAt_singleton x (ContinuousLinearEquiv.ofFinrankEq (by simp [hc]))))
  continuous_toFun := continuous_const
  map_zero := by
    rintro ⟨y, rfl⟩
    exact RealGrassmannian.toSubmodule_ofSubmodule _ _
  map_one _ := RealGrassmannian.toSubmodule_ofSubmodule _ _

end Singleton

section Sphere

variable {n : ℕ}

/-- **The Gauss plane of a point of the stably framed sphere.**  For the stable framing of the
unit sphere `S^n` of `ℝ^(n+1)`, the Gauss plane of the point `z` is the hyperplane of `ℝ^(n+1)`
orthogonal to `z`. -/
theorem gaussPlane_sphere_singleton
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (StableFraming.sphere n).gaussPlane
        ({z} : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) z =
      (ℝ ∙ (z : EuclideanSpace ℝ (Fin (n + 1))))ᗮ := by
  rw [StableFraming.gaussPlane_singleton]
  congr 1
  ext u
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨⟨v, s⟩, ⟨hv, -⟩, rfl⟩
    have hv' : v = 0 := hv
    refine ⟨s, ?_⟩
    show s • (z : EuclideanSpace ℝ (Fin (n + 1))) = (StableFraming.sphere n).1 z (v, s)
    rw [StableFraming.sphere_apply, hv', map_zero, zero_add]
  · rintro ⟨s, rfl⟩
    refine ⟨(0, s), ⟨Submodule.zero_mem _, Submodule.mem_top⟩, ?_⟩
    show (StableFraming.sphere n).1 z (0, s) = s • (z : EuclideanSpace ℝ (Fin (n + 1)))
    rw [StableFraming.sphere_apply, map_zero, zero_add]

/-- **The sphere is stably framed, and the Gauss plane of a point is its tangent hyperplane.**
The unit sphere `S^n` of `ℝ^(n+1)` has an `(n + 1)`-framing, stabilised by a line, for which the
Gauss plane of every point `z` is the hyperplane of `ℝ^(n+1)` orthogonal to `z`, and every point
is a framed submanifold of codimension `n`. -/
theorem exists_stableFraming_sphere_singleton (n : ℕ) :
    ∃ τ : StableFraming (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ℝ
        (EuclideanSpace ℝ (Fin (n + 1))),
      ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        τ.gaussPlane ({z} : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) z =
            (ℝ ∙ (z : EuclideanSpace ℝ (Fin (n + 1))))ᗮ ∧
          Nonempty (Framing τ n ({z} : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
            (ℝ ∙ (z : EuclideanSpace ℝ (Fin (n + 1))))ᗮ) := by
  refine ⟨StableFraming.sphere n, fun z => ⟨gaussPlane_sphere_singleton z, ?_⟩⟩
  rw [← gaussPlane_sphere_singleton z]
  exact ⟨Framing.singleton (StableFraming.sphere n) z finrank_euclideanSpace_fin⟩

end Sphere

end HigherTangle
