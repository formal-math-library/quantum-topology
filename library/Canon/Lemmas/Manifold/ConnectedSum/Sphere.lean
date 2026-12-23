/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Geometry.Manifold.Bordism.Cobordism
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.Manifold.IntervalOverPoint
import Canon.Lemmas.Manifold.SphereBall
import Canon.Manifold.Orientation.ModelChange
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold.Orientation.Sum
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The sphere as a cobordism between empty manifolds

The unit sphere `Sⁿ⁺¹` of `ℝⁿ⁺²` is a closed manifold of dimension `n + 1`; charted over the
product model `ℝⁿ × [0, ∞)` and with its standard orientation, it is an oriented cobordism from
the empty `n`-manifold to itself.  Its two stereographic ball charts, centred at antipodal
points, are smooth embeddings of `ℝⁿ⁺¹` that together cover the sphere, and on the punctured
balls they differ by the inversion `x ↦ x / ‖x‖²` in the unit sphere.  So the sphere is two
copies of `ℝⁿ⁺¹` glued along the punctured spaces by the inversion.

## Main definitions

* `Manifold.Orientation.toTangentOrientation`: an orientation given in the charts, as an
  orientation given by frames.
* `ClosedOrientedManifold.empty n`: the empty closed oriented manifold of dimension `n`.
* `ClosedOrientedManifold.Cobordism.sphere n`: the sphere `Sⁿ⁺¹` as a cobordism from the empty
  manifold to the empty manifold.
* `ClosedOrientedManifold.Cobordism.sphereChart n`,
  `ClosedOrientedManifold.Cobordism.sphereChart' n`: its two ball charts.
* `ClosedOrientedManifold.Cobordism.twoSpheres n`: two disjoint copies of the sphere, as a
  cobordism from the empty manifold to the empty manifold.

## Main statements

* `ClosedOrientedManifold.Cobordism.isSmoothEmbedding_sphereChart`,
  `ClosedOrientedManifold.Cobordism.isSmoothEmbedding_sphereChart'`: the ball charts are smooth
  embeddings.
* `ClosedOrientedManifold.Cobordism.range_sphereChart`,
  `ClosedOrientedManifold.Cobordism.range_sphereChart'`: each covers the sphere except the centre
  of the other.
* `ClosedOrientedManifold.Cobordism.sphereChart_eq_sphereChart'_inversion`: they are glued by
  the inversion.
* `ClosedOrientedManifold.Cobordism.sphere.isConnected_compl_singleton`: the complement of a
  point of the sphere is connected.
* `ClosedOrientedManifold.Cobordism.twoSpheres.not_connectedSpace`: two disjoint spheres are not
  connected.
-/

open scoped Manifold ContDiff
open Set Module Manifold

noncomputable section

/-- An orientation in the sense of charts of a manifold with a model of finite dimension, as an
orientation in the sense of frames, with the same orientations of the tangent spaces.  Near a
point `x₀` the frame consists of the vectors that the chart at `x₀` reads as a fixed basis of the
model space; its sign is constant there because the orientation is constant in that chart. -/
def Manifold.Orientation.toTangentOrientation {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (o : Manifold.Orientation I M) : TangentOrientation I M (finrank ℝ E) where
  toFun := o.toFun
  exists_frame x₀ := by
    classical
    let t := trivializationAt E (TangentSpace I) x₀
    let c : Basis (Fin (finrank ℝ E)) ℝ E := Module.finBasis ℝ E
    let c₀ : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x₀) := c
    refine ⟨t.baseSet ∩ {y | ∃ A : TangentSpace I y ≃ₗ[ℝ] TangentSpace I x₀,
        (∀ w, A w = tangentCoordChange I y x₀ y w) ∧
          Orientation.map (Fin (finrank ℝ E)) A (o.toFun y) = o.toFun x₀},
      Filter.inter_mem (t.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀))
        (o.locally_const x₀),
      fun i y => ⟨y, t.symm y (c i)⟩, fun i => ?_, decide (c₀.orientation = o.toFun x₀), ?_⟩
    · exact t.continuousOn_symm.comp (continuous_id.prodMk continuous_const).continuousOn
        fun y hy => ⟨hy.1, mem_univ _⟩
    · rintro y ⟨hy, A, hA, hAo⟩
      let L : TangentSpace I y ≃L[ℝ] E := t.continuousLinearEquivAt ℝ y hy
      let b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I y) := c.map L.symm.toLinearEquiv
      have hAL : ∀ w, A w = L w := fun w => by
        rw [hA]
        exact (DFunLike.congr_fun
          (TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hy) w).symm.trans
          (congrFun (t.coe_continuousLinearEquivAt_eq (R := ℝ) hy) w).symm
      have hc : b.map A = c₀ := Basis.eq_of_apply_eq fun i => by
        change A (L.symm (c i)) = c i
        rw [hAL]
        exact L.apply_symm_apply (c i)
      refine ⟨b, fun i => ⟨rfl, ?_⟩, ?_⟩
      · change L.symm (c i) = t.symm y (c i)
        exact (congrFun (t.symm_continuousLinearEquivAt_eq (R := ℝ) hy) (c i)).trans
          (t.symmL_apply (R := ℝ) hy (c i))
      · rw [decide_eq_true_iff, ← hc, Basis.orientation_map, ← hAo]
        exact (Orientation.map (Fin (finrank ℝ E)) A).injective.eq_iff.symm

namespace ClosedOrientedManifold

/-- The empty closed oriented manifold of dimension `n`. -/
def empty (n : ℕ) : ClosedOrientedManifold.{0} n :=
  letI : TopologicalSpace PEmpty.{1} := ⊥
  letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) PEmpty.{1} := ChartedSpace.empty _ _
  { carrier := PEmpty.{1}
    isManifold := IsManifold.empty _
    orientation := ⟨fun x => x.elim, fun x => x.elim⟩ }

/-- The empty closed oriented manifold has no points. -/
instance empty.instIsEmpty (n : ℕ) : IsEmpty (empty n) :=
  inferInstanceAs (IsEmpty PEmpty.{1})

namespace Cobordism

/-- The unit sphere `Sⁿ⁺¹` of `ℝⁿ⁺²`, charted over the product model `ℝⁿ × [0, ∞)`. -/
abbrev SphereOver (n : ℕ) : Type :=
  Manifold.OverProdHalf n (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1)

/-- The model vector space of `ℝⁿ × [0, ∞)` has dimension `n + 1`. -/
theorem finrank_modelProd (n : ℕ) :
    finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) = n + 1 := by
  simp

/-- The orientation of the sphere over the product model that the identity carries over from
the standard orientation of the sphere. -/
def sphereOrientation (n : ℕ) : TangentOrientation ((𝓡 n).prod (𝓡∂ 1)) (SphereOver n) (n + 1) :=
  cast (congrArg (TangentOrientation ((𝓡 n).prod (𝓡∂ 1)) (SphereOver n)) (finrank_modelProd n))
    (Manifold.Orientation.toTangentOrientation
      (Manifold.ModelChange.orientation (Manifold.contMDiffOn_euclideanProdHalf n 1)
        (Manifold.contMDiffOn_euclideanProdHalf_symm n 1) (Manifold.sphereOrientation (n + 1))))

/-- The unit sphere `Sⁿ⁺¹` of `ℝⁿ⁺²` with its standard orientation, as a cobordism from the
empty manifold to the empty manifold. -/
def sphere (n : ℕ) : Cobordism (empty n) (empty n) where
  W := SphereOver n
  orientation := sphereOrientation n
  inclIn y := (empty.instIsEmpty n).elim y
  inclOut y := (empty.instIsEmpty n).elim y
  isSmoothEmbedding_inclIn := IntervalOverPoint.isSmoothEmbedding_of_isEmpty _
  isSmoothEmbedding_inclOut := IntervalOverPoint.isSmoothEmbedding_of_isEmpty _
  disjoint_range := by
    rw [range_eq_empty]
    exact empty_disjoint _
  range_union := by
    rw [Manifold.OverProdHalf.boundary_eq_empty, range_eq_empty, union_empty]
  isBoundaryOrientation_in y := (empty.instIsEmpty n).elim y
  isBoundaryOrientation_out y := (empty.instIsEmpty n).elim y

/-- The dimension of `ℝⁿ⁺²`, for the charts of its unit sphere. -/
local instance factFinrank (n : ℕ) :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1 + 1))) = n + 1 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The point `(1, 0, …, 0)` of the unit sphere. -/
def spherePole (n : ℕ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The ball chart of the sphere centred at the point `(-1, 0, …, 0)`. -/
def sphereChart (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) : (sphere n).W :=
  Manifold.OverProdHalf.equiv n (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1)
    (Manifold.sphereBall (spherePole n) x)

/-- The ball chart of the sphere centred at the point `(1, 0, …, 0)`. -/
def sphereChart' (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) : (sphere n).W :=
  Manifold.OverProdHalf.equiv n (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1)
    (Manifold.sphereBall' (spherePole n) x)

/-- A stereographic ball chart of the sphere, after a diffeomorphism of `ℝⁿ⁺¹`, is a smooth
embedding into the sphere over the product model, onto the complement of its pole. -/
theorem isSmoothEmbedding_sphereBall_comp (n : ℕ)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1)
    (T : Diffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) (EuclideanSpace ℝ (Fin (n + 1)))
      (EuclideanSpace ℝ (Fin (n + 1))) ∞) :
    IsSmoothEmbedding (𝓡 (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞
        (fun x => (Manifold.OverProdHalf.equiv n _ (Manifold.sphereBall v (T x)) : SphereOver n)) ∧
      range (fun x => (Manifold.OverProdHalf.equiv n _ (Manifold.sphereBall v (T x)) :
        SphereOver n)) = {Manifold.OverProdHalf.equiv n _ v}ᶜ := by
  set q := Manifold.OverProdHalf.equiv n
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1) with hq
  set g : SphereOver n → EuclideanSpace ℝ (Fin (n + 1)) := fun w =>
    T.symm ((Manifold.doubling (n + 1)).symm (stereographic' (n + 1) v (q.symm w))) with hg
  have hfU : ∀ u, q (Manifold.sphereBall v (T u)) ∈ ({q v}ᶜ : Set (SphereOver n)) := by
    intro u hu
    have h1 : Manifold.sphereBall v (T u) ∈ range (Manifold.sphereBall (n := n + 1) v) :=
      ⟨T u, rfl⟩
    rw [Manifold.range_sphereBall] at h1
    exact h1 (q.injective hu)
  have hgf : ∀ u, g (q (Manifold.sphereBall v (T u))) = u := by
    intro u
    simp only [hg, Equiv.symm_apply_apply, Manifold.sphereBall]
    rw [(stereographic' (n + 1) v).right_inv (by simp), ← Manifold.doubling_apply,
      Diffeomorph.symm_apply_apply, Diffeomorph.symm_apply_apply]
  have hfg : ∀ w ∈ ({q v}ᶜ : Set (SphereOver n)), q (Manifold.sphereBall v (T (g w))) = w := by
    intro w hw
    have hw' : q.symm w ∈ (stereographic' (n + 1) v).source := by
      rw [stereographic'_source]
      intro h
      exact hw (by rw [← h, Equiv.apply_symm_apply]; rfl)
    simp only [hg, Diffeomorph.apply_symm_apply, Manifold.sphereBall]
    rw [← Manifold.doubling_apply, Diffeomorph.apply_symm_apply,
      (stereographic' (n + 1) v).left_inv hw', Equiv.apply_symm_apply]
  refine ⟨Manifold.isSmoothEmbedding_of_leftInverse isOpen_compl_singleton ?_ ?_ hfU hgf hfg,
    Manifold.range_eq_of_leftInverse hfU hfg⟩
  · exact (Manifold.OverProdHalf.contMDiff_equiv n _).comp
      ((Manifold.isLocalDiffeomorph_sphereBall (n := n + 1) v).contMDiff.comp T.contMDiff)
  · refine T.symm.contMDiff.comp_contMDiffOn
      ((Manifold.doubling (n + 1)).symm.contMDiff.comp_contMDiffOn ?_)
    refine (contMDiffOn_of_mem_maximalAtlas
      (Manifold.stereographic'_mem_maximalAtlas v)).comp
      (Manifold.OverProdHalf.contMDiff_equiv_symm n _).contMDiffOn ?_
    intro w hw
    rw [mem_preimage, stereographic'_source]
    intro h
    exact hw (by rw [← h, Equiv.apply_symm_apply]; rfl)

/-- The first ball chart of the sphere is a smooth embedding. -/
theorem isSmoothEmbedding_sphereChart (n : ℕ) :
    IsSmoothEmbedding (𝓡 (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ (sphereChart n) :=
  (isSmoothEmbedding_sphereBall_comp n (spherePole n) (Diffeomorph.refl _ _ _)).1

/-- The second ball chart of the sphere is a smooth embedding. -/
theorem isSmoothEmbedding_sphereChart' (n : ℕ) :
    IsSmoothEmbedding (𝓡 (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ (sphereChart' n) :=
  (isSmoothEmbedding_sphereBall_comp n (-spherePole n)
    (Manifold.stereoTwist (spherePole n)).toContinuousLinearEquiv.toDiffeomorph).1

/-- The centre of the first ball chart is the point `(-1, 0, …, 0)`. -/
theorem sphereChart_zero (n : ℕ) :
    sphereChart n 0 = Manifold.OverProdHalf.equiv n
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1) (-spherePole n) :=
  congrArg _ (Manifold.sphereBall_zero (spherePole n))

/-- The centre of the second ball chart is the point `(1, 0, …, 0)`. -/
theorem sphereChart'_zero (n : ℕ) :
    sphereChart' n 0 = Manifold.OverProdHalf.equiv n
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1) (spherePole n) :=
  congrArg _ (Manifold.sphereBall'_zero (spherePole n))

/-- The two ball charts of the sphere have different centres. -/
theorem sphereChart_zero_ne (n : ℕ) : sphereChart n 0 ≠ sphereChart' n 0 := by
  rw [sphereChart_zero, sphereChart'_zero]
  exact fun h => ne_neg_of_mem_unit_sphere ℝ (spherePole n)
    ((Manifold.OverProdHalf.equiv n _).injective h).symm

/-- The first ball chart covers the sphere except the centre of the second. -/
theorem range_sphereChart (n : ℕ) : range (sphereChart n) = {sphereChart' n 0}ᶜ := by
  rw [sphereChart'_zero]
  exact (isSmoothEmbedding_sphereBall_comp n (spherePole n) (Diffeomorph.refl _ _ _)).2

/-- The second ball chart covers the sphere except the centre of the first. -/
theorem range_sphereChart' (n : ℕ) : range (sphereChart' n) = {sphereChart n 0}ᶜ := by
  rw [sphereChart_zero]
  exact (isSmoothEmbedding_sphereBall_comp n (-spherePole n)
    (Manifold.stereoTwist (spherePole n)).toContinuousLinearEquiv.toDiffeomorph).2

/-- The two ball charts of the sphere are glued by the inversion in the unit sphere. -/
theorem sphereChart_eq_sphereChart'_inversion (n : ℕ) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ≠ 0) : sphereChart n x = sphereChart' n ((‖x‖ ^ 2)⁻¹ • x) := by
  rw [← Manifold.inversion_zero_one, sphereChart, sphereChart',
    Manifold.sphereBall_eq_sphereBall'_inversion (spherePole n) hx]

/-- The sphere `Sⁿ⁺¹` is connected. -/
instance sphere.instConnectedSpace (n : ℕ) : ConnectedSpace (sphere n).W :=
  haveI : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere
      (Module.lt_rank_of_lt_finrank (by rw [finrank_euclideanSpace_fin]; omega)) 0 zero_le_one)
  inferInstanceAs (ConnectedSpace (SphereOver n))

/-- The complement of a point of the sphere is connected. -/
theorem sphere.isConnected_compl_singleton (n : ℕ) (p : (sphere n).W) :
    IsConnected ({p}ᶜ : Set (sphere n).W) := by
  have h := (Manifold.isConnected_compl_singleton_sphere (n + 1)
    ((Manifold.OverProdHalf.equiv n _).symm p)).image
    (Manifold.ModelChange.homeomorph (Manifold.euclideanProdHalf n)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1)
      (Manifold.chartAt_mem_source_euclideanProdHalf n _))
    (Homeomorph.continuous _).continuousOn
  rw [Homeomorph.image_compl, image_singleton] at h
  exact h

/-- Two disjoint copies of the sphere `Sⁿ⁺¹`, each with its standard orientation, as a
cobordism from the empty manifold to the empty manifold. -/
def twoSpheres (n : ℕ) : Cobordism (empty n) (empty n) where
  W := SphereOver n ⊕ SphereOver n
  orientation :=
    cast (congrArg (TangentOrientation ((𝓡 n).prod (𝓡∂ 1)) (SphereOver n ⊕ SphereOver n))
      (finrank_modelProd n))
    (Manifold.Orientation.toTangentOrientation
      ((Manifold.ModelChange.orientation (Manifold.contMDiffOn_euclideanProdHalf n 1)
        (Manifold.contMDiffOn_euclideanProdHalf_symm n 1) (Manifold.sphereOrientation (n + 1))).sum
      (Manifold.ModelChange.orientation (Manifold.contMDiffOn_euclideanProdHalf n 1)
        (Manifold.contMDiffOn_euclideanProdHalf_symm n 1) (Manifold.sphereOrientation (n + 1)))))
  inclIn y := (empty.instIsEmpty n).elim y
  inclOut y := (empty.instIsEmpty n).elim y
  isSmoothEmbedding_inclIn := IntervalOverPoint.isSmoothEmbedding_of_isEmpty _
  isSmoothEmbedding_inclOut := IntervalOverPoint.isSmoothEmbedding_of_isEmpty _
  disjoint_range := by
    rw [range_eq_empty]
    exact empty_disjoint _
  range_union := by
    rw [ModelWithCorners.boundary_disjointUnion, Manifold.OverProdHalf.boundary_eq_empty,
      range_eq_empty, union_empty, image_empty, image_empty, union_empty]
  isBoundaryOrientation_in y := (empty.instIsEmpty n).elim y
  isBoundaryOrientation_out y := (empty.instIsEmpty n).elim y

/-- Two disjoint spheres do not make a connected space. -/
theorem twoSpheres.not_connectedSpace (n : ℕ) : ¬ ConnectedSpace (twoSpheres n).W := by
  intro h
  have hc : Continuous (Sum.isLeft : SphereOver n ⊕ SphereOver n → Bool) :=
    continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩
  have h1 : Sum.isLeft (Sum.inl (sphereChart n 0) : SphereOver n ⊕ SphereOver n) =
      Sum.isLeft (Sum.inr (sphereChart n 0)) :=
    PreconnectedSpace.constant (α := (twoSpheres n).W) h.toPreconnectedSpace hc
  exact Bool.noConfusion h1

end Cobordism

end ClosedOrientedManifold

