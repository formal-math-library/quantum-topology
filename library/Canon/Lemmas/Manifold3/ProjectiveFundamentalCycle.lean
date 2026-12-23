/-
A fundamental cycle of real projective three-space.
-/
import Canon.Lemmas.Manifold3.SphereCover
import Canon.Lemmas.Manifold.TorusCubeCycle
import Canon.Lemmas.Bordism.Lagrangian

/-!
# A fundamental cycle of real projective three-space

Real projective three-space is the quotient `Manifold3.SphereQuotient Quaternion.signSubgroup`
of the unit quaternions by `±1`.  The boundary of the cross-polytope on four linearly
independent vectors `q` of Euclidean four-space is the union of sixteen simplices, one for each
choice of signs of the vectors.  The eight of them whose last vertex is `q 3`, projected radially
to the sphere and then to projective space, with the product of the three remaining signs as
coefficients, form a singular `3`-chain: the opposite simplices have the same image, so each
simplex of projective space is counted once.

The chain is a cycle, because the two simplices next to a face that contains `q 3` cancel, and the
faces opposite to `q 3` cancel in pairs of opposite faces, which have the same image.  Right
multiplication by a unit quaternion is homotopic to the identity and carries the chain on `q`
to the chain on the rotated vectors, so the chains on `q` and on its rotations differ by
boundaries.  Near a point in the image of the open cone on `q`, the chain is, up to a boundary
and a chain missing the point, a simplex which is affine in the chart and positively oriented.
As every point lies in such a cone for a rotation of the standard basis, the chain on the
standard basis is a fundamental cycle.

## Main definitions and results

* `Manifold3.SphereQuotient.mulRight`: right multiplication by a unit quaternion on the
  quotient, with the homotopy `Manifold3.SphereQuotient.mulRightHomotopy` to the identity.
* `Manifold3.projectiveChain q`: the chain of projective space on the vectors `q`.
* `Manifold3.singularChainBoundary_projectiveChain`: the chain is a cycle.
* `Manifold3.exists_boundary_eq_projectiveChain_sub`: the chains on `q` and on a rotation of `q`
  differ by a boundary.
* `Manifold3.isFundamentalCycle_projectiveChain`: the chain on the standard basis is a
  fundamental cycle for the orientation `Manifold3.projectiveOrientation`.
-/

open Metric Set Module CategoryTheory Simplicial Opposite AlgebraicTopology
open scoped Quaternion Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Manifold3

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

namespace SphereQuotient

variable (G : Subgroup (sphere (0 : ℍ[ℝ]) 1))

/-- Right multiplication by a unit quaternion, on the orbit space of the unit quaternions under
left multiplication by a subgroup. -/
def mulRight (h : sphere (0 : ℍ[ℝ]) 1) : C(SphereQuotient G, SphereQuotient G) where
  toFun := Quotient.map' (fun x => x * h) (by
    rintro x y ⟨g, rfl⟩
    exact ⟨g, (mul_assoc (g : sphere (0 : ℍ[ℝ]) 1) y h).symm⟩)
  continuous_toFun := by
    refine (isQuotientMap_mk G).continuous_iff.2 ?_
    exact (continuous_mk G).comp (continuous_id.mul continuous_const)

theorem mulRight_mk (h x : sphere (0 : ℍ[ℝ]) 1) : mulRight G h (mk G x) = mk G (x * h) := rfl

/-- Right multiplication by a unit quaternion is homotopic to the identity of the orbit space:
a path from `1` to `h` gives a homotopy. -/
def mulRightHomotopy {h : sphere (0 : ℍ[ℝ]) 1} (γ : Path (1 : sphere (0 : ℍ[ℝ]) 1) h) :
    (ContinuousMap.id (SphereQuotient G)).Homotopy (mulRight G h) where
  toFun p := mulRight G (γ p.1) p.2
  continuous_toFun := by
    refine (IsOpenQuotientMap.id.prodMap
      ((IsOpenQuotientMap.iff_isOpenMap_isQuotientMap).2
        ⟨isOpenMap_mk G, isQuotientMap_mk G⟩)).continuous_comp_iff.1 ?_
    exact (continuous_mk G).comp (continuous_snd.mul (γ.continuous.comp continuous_fst))
  map_zero_left y := by
    obtain ⟨x, rfl⟩ := mk_surjective G y
    show mulRight G (γ 0) (mk G x) = mk G x
    rw [γ.source, mulRight_mk, mul_one]
  map_one_left y := by
    show mulRight G (γ 1) y = mulRight G h y
    rw [γ.target]

end SphereQuotient

/-! ### Right multiplication by a quaternion, in coordinates -/

/-- Right multiplication by a quaternion, as a linear map of Euclidean four-space through the
coordinates of a quaternion. -/
def coordMulRight (h : ℍ[ℝ]) : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  Quaternion.linearIsometryEquivTuple.toLinearEquiv.toLinearMap ∘ₗ LinearMap.mulRight ℝ h ∘ₗ
    Quaternion.linearIsometryEquivTuple.symm.toLinearEquiv.toLinearMap

theorem coordMulRight_apply (h : ℍ[ℝ]) (v : EuclideanSpace ℝ (Fin 4)) :
    coordMulRight h v =
      Quaternion.linearIsometryEquivTuple (Quaternion.linearIsometryEquivTuple.symm v * h) :=
  rfl

theorem coordMulRight_one : coordMulRight 1 = LinearMap.id := by
  refine LinearMap.ext fun v => ?_
  rw [coordMulRight_apply, mul_one, LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem coordMulRight_mul (h k : ℍ[ℝ]) :
    coordMulRight (h * k) = coordMulRight k ∘ₗ coordMulRight h := by
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.comp_apply, coordMulRight_apply, coordMulRight_apply, coordMulRight_apply,
    LinearIsometryEquiv.symm_apply_apply, mul_assoc]

/-- Right multiplication by a unit quaternion preserves the norm. -/
theorem norm_coordMulRight (h : sphere (0 : ℍ[ℝ]) 1) (v : EuclideanSpace ℝ (Fin 4)) :
    ‖coordMulRight (h : ℍ[ℝ]) v‖ = ‖v‖ := by
  rw [coordMulRight_apply, LinearIsometryEquiv.norm_map, norm_mul, norm_eq_of_mem_sphere h,
    mul_one, LinearIsometryEquiv.norm_map]

/-- Right multiplication by a unit quaternion has positive determinant. -/
theorem det_coordMulRight_pos (h : sphere (0 : ℍ[ℝ]) 1) :
    0 < LinearMap.det (coordMulRight (h : ℍ[ℝ])) := by
  obtain ⟨k, rfl⟩ := Quaternion.exists_mul_self_eq_of_mem_sphere h
  have h1 : ((k * k : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) = (k : ℍ[ℝ]) * (k : ℍ[ℝ]) := rfl
  rw [h1, coordMulRight_mul, LinearMap.det_comp]
  have h2 : LinearMap.det (coordMulRight (k : ℍ[ℝ])) *
      LinearMap.det (coordMulRight ((k⁻¹ : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ])) = 1 := by
    rw [← LinearMap.det_comp, ← coordMulRight_mul]
    have h3 : ((k⁻¹ : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) * (k : ℍ[ℝ]) = 1 := by
      have h4 : ((k⁻¹ * k : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) = 1 := by
        rw [inv_mul_cancel]
        rfl
      exact h4
    rw [h3, coordMulRight_one, LinearMap.det_id]
  have h5 : LinearMap.det (coordMulRight (k : ℍ[ℝ])) ≠ 0 := left_ne_zero_of_mul_eq_one h2
  exact mul_self_pos.2 h5

/-- Right multiplication by a unit quaternion, as a continuous map of the unit sphere of
Euclidean four-space. -/
def sphereMulRight (h : sphere (0 : ℍ[ℝ]) 1) :
    C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) where
  toFun z := Quaternion.unitSphereHomeomorph (Quaternion.unitSphereHomeomorph.symm z * h)
  continuous_toFun := Quaternion.unitSphereHomeomorph.continuous.comp
    (Quaternion.unitSphereHomeomorph.symm.continuous.mul continuous_const)

theorem coe_sphereMulRight (h : sphere (0 : ℍ[ℝ]) 1)
    (z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (sphereMulRight h z : EuclideanSpace ℝ (Fin 4)) =
      coordMulRight (h : ℍ[ℝ]) (z : EuclideanSpace ℝ (Fin 4)) :=
  rfl

/-- The projection onto real projective three-space, as a continuous map. -/
def projectiveCoverMap :
    C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, SphereQuotient Quaternion.signSubgroup) :=
  ⟨projectiveCover, continuous_projectiveCover⟩

theorem mulRight_comp_projectiveCoverMap (h : sphere (0 : ℍ[ℝ]) 1) :
    (SphereQuotient.mulRight Quaternion.signSubgroup h).comp projectiveCoverMap =
      projectiveCoverMap.comp (sphereMulRight h) := by
  refine ContinuousMap.ext fun z => ?_
  show SphereQuotient.mulRight Quaternion.signSubgroup h
      (SphereQuotient.mk _ (Quaternion.unitSphereHomeomorph.symm z)) =
    SphereQuotient.mk _ (Quaternion.unitSphereHomeomorph.symm
      (Quaternion.unitSphereHomeomorph (Quaternion.unitSphereHomeomorph.symm z * h)))
  rw [SphereQuotient.mulRight_mk, Homeomorph.symm_apply_apply]

/-! ### The chain -/

/-- An affine simplex on linearly independent vertices misses the origin. -/
theorem toMap_affSimplex_ne_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    {v : Fin (m + 1) → E} (hv : LinearIndependent ℝ v) (τ : stdSimplex ℝ (Fin (m + 1))) :
    SingularSimplex.toMap (affSimplex v) τ ≠ 0 := by
  rw [toMap_affSimplex]
  intro h
  have h1 := Fintype.linearIndependent_iff.1 hv _ h
  have h2 : ∑ i, (τ : Fin (m + 1) → ℝ) i = 1 := τ.2.2
  rw [Finset.sum_eq_zero fun i _ => h1 i] at h2
  exact zero_ne_one h2

/-- The sign of the vertex `k` of the simplex with the signs `t`: the last vertex has the
sign `1`. -/
def crossSign (t : Fin 3 → ℤˣ) (k : Fin 4) : ℝ :=
  Fin.lastCases (1 : ℝ) (fun i => (((t i : ℤ) : ℝ))) k

theorem crossSign_last (t : Fin 3 → ℤˣ) : crossSign t (Fin.last 3) = 1 :=
  Fin.lastCases_last

theorem crossSign_castSucc (t : Fin 3 → ℤˣ) (i : Fin 3) :
    crossSign t i.castSucc = ((t i : ℤ) : ℝ) :=
  Fin.lastCases_castSucc i

theorem crossSign_ne_zero (t : Fin 3 → ℤˣ) (k : Fin 4) : crossSign t k ≠ 0 := by
  induction k using Fin.lastCases with
  | last => rw [crossSign_last]; exact one_ne_zero
  | cast i =>
    rw [crossSign_castSucc]
    rcases Int.units_eq_one_or (t i) with h | h <;> simp [h]

/-- The vertices of the simplex with the signs `t` of the hemisphere of the cross-polytope on
the vectors `q`: the vectors `± q 0`, `± q 1`, `± q 2` with the signs `t`, and `q 3`. -/
def crossVertex (q : Fin 4 → EuclideanSpace ℝ (Fin 4)) (t : Fin 3 → ℤˣ) :
    Fin 4 → EuclideanSpace ℝ (Fin 4) :=
  fun k => crossSign t k • q k

theorem linearIndependent_crossVertex {q : Fin 4 → EuclideanSpace ℝ (Fin 4)}
    (hq : LinearIndependent ℝ q) (t : Fin 3 → ℤˣ) : LinearIndependent ℝ (crossVertex q t) :=
  hq.units_smul fun k => Units.mk0 (crossSign t k) (crossSign_ne_zero t k)

/-- The chain of affine simplices of the hemisphere of the cross-polytope on the vectors `q`:
the eight simplices on `± q 0`, `± q 1`, `± q 2`, `q 3`, each with the product of its signs. -/
def crossAffineChain (q : Fin 4 → EuclideanSpace ℝ (Fin 4)) :
    singularChain (EuclideanSpace ℝ (Fin 4)) 3 :=
  ∑ t : Fin 3 → ℤˣ, Finsupp.single (affSimplex (crossVertex q t)) (∏ i, (t i : ℤ))

/-- The chain of real projective three-space given by the hemisphere of the cross-polytope on
the vectors `q`, projected radially to the sphere and then to projective space. -/
def projectiveChain (q : Fin 4 → EuclideanSpace ℝ (Fin 4)) :
    singularChain (SphereQuotient Quaternion.signSubgroup) 3 :=
  singularChainPush 3 projectiveCoverMap (radialChain 3 (crossAffineChain q))

/-- The chain of projective space on linearly independent vectors, as a sum of simplices. -/
theorem projectiveChain_eq_sum {q : Fin 4 → EuclideanSpace ℝ (Fin 4)}
    (hq : LinearIndependent ℝ q) :
    projectiveChain q = ∑ t : Fin 3 → ℤˣ, Finsupp.single
      (singularSimplexMap 3 projectiveCoverMap (radialSimplex (affSimplex (crossVertex q t))
        (toMap_affSimplex_ne_zero (linearIndependent_crossVertex hq t)))) (∏ i, (t i : ℤ)) := by
  rw [projectiveChain, crossAffineChain, map_sum, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [radialChain_single _ (toMap_affSimplex_ne_zero (linearIndependent_crossVertex hq t)),
    singularChainPush_single]

/-- The vertices of the face opposite the last vertex of the simplex with the signs `t`. -/
def crossFace (q : Fin 4 → EuclideanSpace ℝ (Fin 4)) (t : Fin 3 → ℤˣ) :
    Fin 3 → EuclideanSpace ℝ (Fin 4) :=
  fun i => ((t i : ℤ) : ℝ) • q i.castSucc

theorem crossVertex_comp_succAbove_last (q : Fin 4 → EuclideanSpace ℝ (Fin 4))
    (t : Fin 3 → ℤˣ) : crossVertex q t ∘ (Fin.last 3).succAbove = crossFace q t := by
  funext i
  simp only [Function.comp_apply, Fin.succAbove_last, crossVertex, crossFace, crossSign_castSucc]

theorem linearIndependent_crossFace {q : Fin 4 → EuclideanSpace ℝ (Fin 4)}
    (hq : LinearIndependent ℝ q) (t : Fin 3 → ℤˣ) : LinearIndependent ℝ (crossFace q t) := by
  rw [← crossVertex_comp_succAbove_last]
  exact (linearIndependent_crossVertex hq t).comp _ Fin.succAbove_right_injective

/-- A face opposite one of the first three vertices does not depend on the sign of that
vertex. -/
theorem crossVertex_update_comp_succAbove (q : Fin 4 → EuclideanSpace ℝ (Fin 4))
    (t : Fin 3 → ℤˣ) (j : Fin 3) (u : ℤˣ) :
    crossVertex q (Function.update t j u) ∘ j.castSucc.succAbove =
      crossVertex q t ∘ j.castSucc.succAbove := by
  funext i
  simp only [Function.comp_apply, crossVertex]
  congr 1
  have hne : j.castSucc.succAbove i ≠ j.castSucc := Fin.succAbove_ne _ _
  generalize j.castSucc.succAbove i = k at hne
  induction k using Fin.lastCases with
  | last => rw [crossSign_last, crossSign_last]
  | cast l =>
    rw [crossSign_castSucc, crossSign_castSucc, Function.update_of_ne]
    exact fun h => hne (by rw [h])

theorem neg_ne_self_units_int (u : ℤˣ) : -u ≠ u := by
  rcases Int.units_eq_one_or u with h | h <;> rw [h] <;> decide

/-- The boundary of the chain of affine simplices of the hemisphere of the cross-polytope: the
faces opposite the last vertex. -/
theorem singularChainBoundary_crossAffineChain (q : Fin 4 → EuclideanSpace ℝ (Fin 4)) :
    singularChainBoundary (EuclideanSpace ℝ (Fin 4)) 3 (crossAffineChain q) =
      -∑ t : Fin 3 → ℤˣ, Finsupp.single (affSimplex (crossFace q t)) (∏ i, (t i : ℤ)) := by
  classical
  rw [crossAffineChain, map_sum]
  simp only [singularChainBoundary_single_eq_sum_single, δ_affSimplex]
  rw [Finset.sum_comm, Fin.sum_univ_castSucc]
  have h1 : ∀ j : Fin 3, ∑ t : Fin 3 → ℤˣ,
      Finsupp.single (affSimplex (crossVertex q t ∘ j.castSucc.succAbove))
        ((-1) ^ (j.castSucc : ℕ) * ∏ i, (t i : ℤ)) = 0 := by
    intro j
    refine Finset.sum_involution (fun t _ => Function.update t j (-t j)) ?_ ?_ ?_ ?_
    · intro t _
      rw [crossVertex_update_comp_succAbove, ← Finsupp.single_add]
      have h2 : ∏ i, ((Function.update t j (-t j) i : ℤˣ) : ℤ) = -∏ i, (t i : ℤ) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase _ (fun i => (t i : ℤ)) (Finset.mem_univ j),
          Function.update_self, Units.val_neg, neg_mul]
        congr 2
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [h2, mul_neg, add_neg_cancel, Finsupp.single_zero]
    · intro t _ _ h
      have h3 := congrFun h j
      rw [Function.update_self] at h3
      exact neg_ne_self_units_int _ h3
    · intro t _
      exact Finset.mem_univ _
    · intro t _
      simp only [Function.update_self, Function.update_idem, neg_neg, Function.update_eq_self]
  rw [Finset.sum_eq_zero fun j _ => h1 j, zero_add, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [crossVertex_comp_succAbove_last, ← Finsupp.single_neg]
  congr 1
  simp

/-- The radial projections of opposite affine simplices have the same image in projective
space. -/
theorem singularSimplexMap_radialSimplex_neg {m : ℕ} (v : Fin (m + 1) → EuclideanSpace ℝ (Fin 4))
    (h : ∀ τ, SingularSimplex.toMap (affSimplex v) τ ≠ 0)
    (h' : ∀ τ, SingularSimplex.toMap (affSimplex (-v)) τ ≠ 0) :
    singularSimplexMap m projectiveCoverMap (radialSimplex (affSimplex (-v)) h') =
      singularSimplexMap m projectiveCoverMap (radialSimplex (affSimplex v) h) := by
  refine SingularSimplex.ext_toMap fun τ => ?_
  rw [toMap_singularSimplexMap, toMap_singularSimplexMap]
  show projectiveCover _ = projectiveCover _
  rw [← projectiveCover_neg (SingularSimplex.toMap (radialSimplex (affSimplex v) h) τ)]
  congr 1
  apply Subtype.ext
  rw [coe_neg_sphere, toMap_radialSimplex, toMap_radialSimplex, toMap_affSimplex,
    toMap_affSimplex]
  have h1 : ∑ i, (τ : Fin (m + 1) → ℝ) i • (-v) i = -∑ i, (τ : Fin (m + 1) → ℝ) i • v i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.neg_apply, smul_neg]
  rw [h1, norm_neg, smul_neg]

/-- The radial projection of an affine simplex depends on the vertices only. -/
theorem radialSimplex_congr {m : ℕ} {v w : Fin (m + 1) → EuclideanSpace ℝ (Fin 4)} (hvw : v = w)
    (hv : ∀ τ, SingularSimplex.toMap (affSimplex v) τ ≠ 0)
    (hw : ∀ τ, SingularSimplex.toMap (affSimplex w) τ ≠ 0) :
    radialSimplex (affSimplex v) hv = radialSimplex (affSimplex w) hw := by
  subst hvw
  rfl

theorem crossFace_neg (q : Fin 4 → EuclideanSpace ℝ (Fin 4)) (t : Fin 3 → ℤˣ) :
    crossFace q (-t) = -crossFace q t := by
  funext i
  simp only [crossFace, Pi.neg_apply, Units.val_neg, Int.cast_neg, neg_smul]

/-- **The chain of the hemisphere of a cross-polytope is a cycle of projective space.** -/
theorem singularChainBoundary_projectiveChain {q : Fin 4 → EuclideanSpace ℝ (Fin 4)}
    (hq : LinearIndependent ℝ q) :
    singularChainBoundary (SphereQuotient Quaternion.signSubgroup) 3 (projectiveChain q) = 0 := by
  classical
  have h1 : singularChainBoundary (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3
      (radialChain 3 (crossAffineChain q)) =
      radialChain 2 (singularChainBoundary (EuclideanSpace ℝ (Fin 4)) 3 (crossAffineChain q)) := by
    rw [crossAffineChain, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact singularChainBoundary_radialChain_single _
      (toMap_affSimplex_ne_zero (linearIndependent_crossVertex hq t)) _
  rw [projectiveChain, singularChainBoundary_singularChainPush, h1,
    singularChainBoundary_crossAffineChain, map_neg, map_neg, map_sum, map_sum, neg_eq_zero]
  have h2 : ∀ t : Fin 3 → ℤˣ, singularChainPush (3 - 1) projectiveCoverMap
      (radialChain 2 (Finsupp.single (affSimplex (crossFace q t)) (∏ i, (t i : ℤ)))) =
      Finsupp.single (singularSimplexMap 2 projectiveCoverMap
        (radialSimplex (affSimplex (crossFace q t))
          (toMap_affSimplex_ne_zero (linearIndependent_crossFace hq t)))) (∏ i, (t i : ℤ)) := by
    intro t
    rw [radialChain_single _ (toMap_affSimplex_ne_zero (linearIndependent_crossFace hq t))]
    exact singularChainPush_single _ _ _ _
  rw [Finset.sum_congr rfl fun t _ => h2 t]
  refine Finset.sum_involution (fun t _ => -t) ?_ ?_ ?_ ?_
  · intro t _
    have h3 : singularSimplexMap 2 projectiveCoverMap
        (radialSimplex (affSimplex (crossFace q (-t)))
          (toMap_affSimplex_ne_zero (linearIndependent_crossFace hq (-t)))) =
        singularSimplexMap 2 projectiveCoverMap
          (radialSimplex (affSimplex (crossFace q t))
            (toMap_affSimplex_ne_zero (linearIndependent_crossFace hq t))) := by
      have h4 := singularSimplexMap_radialSimplex_neg (crossFace q t)
        (toMap_affSimplex_ne_zero (linearIndependent_crossFace hq t))
        (by rw [← crossFace_neg]
            exact toMap_affSimplex_ne_zero (linearIndependent_crossFace hq (-t)))
      rw [← h4]
      exact congrArg (singularSimplexMap 2 projectiveCoverMap)
        (radialSimplex_congr (crossFace_neg q t) _ _)
    have h5 : ∏ i, (((-t) i : ℤˣ) : ℤ) = -∏ i, (t i : ℤ) := by
      simp only [Pi.neg_apply, Units.val_neg, Finset.prod_neg, Finset.card_univ,
        Fintype.card_fin]
      norm_num
    rw [h3, h5, ← Finsupp.single_add, add_neg_cancel, Finsupp.single_zero]
  · intro t _ _ h
    exact neg_ne_self_units_int _ (congrFun h 0)
  · intro t _
    exact Finset.mem_univ _
  · intro t _
    exact neg_neg t

/-! ### Rotations -/

theorem crossVertex_comp (L : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
    (q : Fin 4 → EuclideanSpace ℝ (Fin 4)) (t : Fin 3 → ℤˣ) :
    crossVertex (L ∘ q) t = L ∘ crossVertex q t := by
  funext k
  simp only [crossVertex, Function.comp_apply, map_smul]

theorem linearIndependent_coordMulRight_comp {q : Fin 4 → EuclideanSpace ℝ (Fin 4)}
    (hq : LinearIndependent ℝ q) (h : sphere (0 : ℍ[ℝ]) 1) :
    LinearIndependent ℝ (coordMulRight (h : ℍ[ℝ]) ∘ q) := by
  refine hq.map' _ (LinearMap.ker_eq_bot'.2 fun v hv => ?_)
  have h1 := norm_coordMulRight h v
  rw [hv, norm_zero] at h1
  exact norm_eq_zero.1 h1.symm

/-- Right multiplication by a unit quaternion carries the chain of the hemisphere of the
cross-polytope on `q` to the chain on the rotated vectors. -/
theorem singularChainPush_mulRight_projectiveChain {q : Fin 4 → EuclideanSpace ℝ (Fin 4)}
    (hq : LinearIndependent ℝ q) (h : sphere (0 : ℍ[ℝ]) 1) :
    singularChainPush 3 (SphereQuotient.mulRight Quaternion.signSubgroup h) (projectiveChain q) =
      projectiveChain (coordMulRight (h : ℍ[ℝ]) ∘ q) := by
  rw [projectiveChain_eq_sum hq,
    projectiveChain_eq_sum (linearIndependent_coordMulRight_comp hq h), map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [singularChainPush_single]
  refine congrArg (fun s => Finsupp.single s (∏ i, (t i : ℤ))) ?_
  refine SingularSimplex.ext_toMap fun τ => ?_
  rw [toMap_singularSimplexMap, toMap_singularSimplexMap, toMap_singularSimplexMap]
  set z := SingularSimplex.toMap (radialSimplex (affSimplex (crossVertex q t))
    (toMap_affSimplex_ne_zero (linearIndependent_crossVertex hq t))) τ with hz
  have h1 : SphereQuotient.mulRight Quaternion.signSubgroup h (projectiveCoverMap z) =
      projectiveCoverMap (sphereMulRight h z) :=
    DFunLike.congr_fun (mulRight_comp_projectiveCoverMap h) z
  show SphereQuotient.mulRight Quaternion.signSubgroup h (projectiveCoverMap z) =
    projectiveCoverMap _
  rw [h1]
  congr 1
  apply Subtype.ext
  rw [coe_sphereMulRight, hz, toMap_radialSimplex, toMap_radialSimplex, toMap_affSimplex,
    toMap_affSimplex, map_smul, map_sum]
  have h2 : ∑ k, (τ : Fin 4 → ℝ) k • crossVertex (coordMulRight (h : ℍ[ℝ]) ∘ q) t k =
      coordMulRight (h : ℍ[ℝ]) (∑ k, (τ : Fin 4 → ℝ) k • crossVertex q t k) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [crossVertex_comp, Function.comp_apply, map_smul]
  rw [h2, norm_coordMulRight, map_sum]

theorem singularChainPush_id' {X : Type} [TopologicalSpace X] (n : ℕ) (c : singularChain X n) :
    singularChainPush n (ContinuousMap.id X) c = c := by
  have h : singularSimplexMap n (ContinuousMap.id X) = id :=
    funext fun s => SingularSimplex.ext_toMap fun _ => rfl
  rw [singularChainPush, Finsupp.lmapDomain_apply, h, Finsupp.mapDomain_id]

/-- **Rotating the cross-polytope changes the chain of projective space by a boundary.** -/
theorem exists_boundary_eq_projectiveChain_sub {q : Fin 4 → EuclideanSpace ℝ (Fin 4)}
    (hq : LinearIndependent ℝ q) (h : sphere (0 : ℍ[ℝ]) 1) :
    ∃ W : singularChain (SphereQuotient Quaternion.signSubgroup) 4,
      singularChainBoundary (SphereQuotient Quaternion.signSubgroup) 4 W =
        projectiveChain (coordMulRight (h : ℍ[ℝ]) ∘ q) - projectiveChain q := by
  have hpc : PathConnectedSpace (sphere (0 : ℍ[ℝ]) 1) := by
    refine isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere ?_ 0 zero_le_one)
    rw [Quaternion.rank_eq_four]
    norm_num
  obtain ⟨γ⟩ := hpc.joined (1 : sphere (0 : ℍ[ℝ]) 1) h
  obtain ⟨W, hW⟩ := exists_boundary_eq_mapDomain_sub_of_homotopy
    (SphereQuotient.mulRightHomotopy Quaternion.signSubgroup γ) (projectiveChain q)
    (singularChainBoundary_projectiveChain hq)
  refine ⟨W, ?_⟩
  have h1 : singularChainBoundary (SphereQuotient Quaternion.signSubgroup) 4 W =
      singularChainPush 3 (SphereQuotient.mulRight Quaternion.signSubgroup h)
          (projectiveChain q) -
        singularChainPush 3 (ContinuousMap.id (SphereQuotient Quaternion.signSubgroup))
          (projectiveChain q) := hW
  rw [h1, singularChainPush_mulRight_projectiveChain hq h, singularChainPush_id']

/-! ### The fundamental cycle -/

/-- The standard basis vectors of Euclidean four-space. -/
def stdVec (k : Fin 4) : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single k (1 : ℝ)

theorem stdVec_eq : stdVec = ⇑(EuclideanSpace.basisFun (Fin 4) ℝ).toBasis := by
  funext k
  simp [stdVec]

theorem linearIndependent_stdVec : LinearIndependent ℝ stdVec := by
  rw [stdVec_eq]
  exact (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.linearIndependent

/-- The barycentre of the standard basis vectors, divided by its norm, is half their sum. -/
theorem norm_half_sum_stdVec : ‖(2 : ℝ)⁻¹ • ∑ k, stdVec k‖ = 1 := by
  have h1 : ∀ i : Fin 4, (∑ k, stdVec k) i = 1 := by
    intro i
    simp [stdVec, Finset.sum_apply]
  rw [norm_smul, EuclideanSpace.norm_eq]
  simp only [h1, Real.norm_eq_abs, abs_one, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h2 : √((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [h2, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  norm_num

theorem crossVertex_one (q : Fin 4 → EuclideanSpace ℝ (Fin 4)) : crossVertex q 1 = q := by
  funext k
  have h : crossSign 1 k = 1 := by
    induction k using Fin.lastCases with
    | last => exact crossSign_last 1
    | cast i => rw [crossSign_castSucc]; simp
  rw [crossVertex, h, one_smul]

/-- **A fundamental cycle of real projective three-space**: the hemisphere of the standard
cross-polytope, projected radially to the sphere and then to projective space, for the
orientation `Manifold3.projectiveOrientation`. -/
theorem isFundamentalCycle_projectiveChain :
    Manifold.IsFundamentalCycle projectiveOrientation (projectiveChain stdVec) := by
  classical
  refine ⟨finrank_euclideanSpace_fin, ?_, ?_⟩
  · rw [singularChainBoundary_projectiveChain linearIndependent_stdVec]
    exact Submodule.zero_mem _
  · intro y _
    obtain ⟨x, U, rfl, hself, htarget, hlift, hderiv⟩ :=
      exists_linearEquiv_extChartAt_projectiveCover y
    -- the rotation that takes the barycentre of the standard simplex to `x`
    set x₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
      ⟨(2 : ℝ)⁻¹ • ∑ k, stdVec k, mem_sphere_zero_iff_norm.2 norm_half_sum_stdVec⟩ with hx₀
    set h : sphere (0 : ℍ[ℝ]) 1 := (Quaternion.unitSphereHomeomorph.symm x₀)⁻¹ *
      Quaternion.unitSphereHomeomorph.symm x with hh
    set q : Fin 4 → EuclideanSpace ℝ (Fin 4) := coordMulRight (h : ℍ[ℝ]) ∘ stdVec with hq
    have hqli : LinearIndependent ℝ q := linearIndependent_coordMulRight_comp
      linearIndependent_stdVec h
    have hxq : (x : EuclideanSpace ℝ (Fin 4)) = ∑ k, (2 : ℝ)⁻¹ • q k := by
      have h1 : sphereMulRight h x₀ = x := by
        show Quaternion.unitSphereHomeomorph (Quaternion.unitSphereHomeomorph.symm x₀ * h) = x
        rw [hh, mul_inv_cancel_left, Homeomorph.apply_symm_apply]
      have h2 := coe_sphereMulRight h x₀
      rw [h1] at h2
      rw [h2, hx₀, ← Finset.smul_sum, map_smul, map_sum]
      rfl
    have hdet : 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det q := by
      rw [hq, stdVec_eq, Basis.det_comp, Basis.det_self, mul_one]
      exact det_coordMulRight_pos h
    obtain ⟨W, hW⟩ := exists_boundary_eq_projectiveChain_sub linearIndependent_stdVec h
    -- the small simplex of the chart of the sphere at `x`
    have hV : U ⁻¹' (extChartAt (𝓡 3) (projectiveCover x)).target ∈
        𝓝 (0 : EuclideanSpace ℝ (Fin 3)) := by
      have h1 : ContinuousAt U (0 : EuclideanSpace ℝ (Fin 3)) :=
        U.toContinuousLinearEquiv.continuous.continuousAt
      exact h1.preimage_mem_nhds (by rw [map_zero]; exact htarget)
    obtain ⟨a, b, t₀, τ, w, u, hb, hor, ht₀, hcenter, hτ, hu, hw⟩ :=
      Manifold.exists_small_chart_simplex_of_mem_openCone 3 x q hqli (fun _ => (2 : ℝ)⁻¹)
        (fun _ => by norm_num) hxq (toMap_affSimplex_ne_zero hqli) hV
    -- the other simplices miss the point
    have hmiss : ∀ t : Fin 3 → ℤˣ, t ≠ 1 → ∀ τ' : stdSimplex ℝ (Fin 4),
        projectiveCover (SingularSimplex.toMap (radialSimplex (affSimplex (crossVertex q t))
          (toMap_affSimplex_ne_zero (linearIndependent_crossVertex hqli t))) τ') ≠
        projectiveCover x := by
      intro t ht τ' heq
      set s := ∑ k, (τ' : Fin 4 → ℝ) k • crossVertex q t k with hs
      have hs0 : s ≠ 0 := by
        have := toMap_affSimplex_ne_zero (linearIndependent_crossVertex hqli t) τ'
        rwa [toMap_affSimplex] at this
      have hc : 0 < ‖s‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hs0)
      have hval : (SingularSimplex.toMap (radialSimplex (affSimplex (crossVertex q t))
          (toMap_affSimplex_ne_zero (linearIndependent_crossVertex hqli t))) τ' :
            EuclideanSpace ℝ (Fin 4)) =
              ∑ k, (‖s‖⁻¹ * ((τ' : Fin 4 → ℝ) k * crossSign t k)) • q k := by
        rw [toMap_radialSimplex, toMap_affSimplex, ← hs, hs, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [crossVertex, smul_smul, smul_smul, mul_assoc]
      have hcoef : ∀ (ε : ℝ), (∑ k, (‖s‖⁻¹ * ((τ' : Fin 4 → ℝ) k * crossSign t k)) • q k =
          ε • ∑ k, (2 : ℝ)⁻¹ • q k) →
          ∀ k, ‖s‖⁻¹ * ((τ' : Fin 4 → ℝ) k * crossSign t k) = ε * 2⁻¹ := by
        intro ε hε k
        have h1 : ∑ k, (‖s‖⁻¹ * ((τ' : Fin 4 → ℝ) k * crossSign t k) - ε * 2⁻¹) • q k = 0 := by
          simp only [sub_smul, Finset.sum_sub_distrib, mul_smul ε, ← Finset.smul_sum]
          rw [sub_eq_zero]
          simpa only [← Finset.smul_sum, mul_smul] using hε
        have h2 := Fintype.linearIndependent_iff.1 hqli _ h1 k
        linarith
      rcases projectiveCover_eq_iff.1 heq with h1 | h1
      · -- the simplex passes through `x`
        have h2 := congrArg (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) h1
        rw [hval] at h2
        have h3 := hcoef 1 (by rw [one_smul, ← hxq]; exact h2.symm)
        apply ht
        funext i
        have h4 := h3 i.castSucc
        rw [crossSign_castSucc, one_mul] at h4
        have h5 : 0 ≤ (τ' : Fin 4 → ℝ) i.castSucc := τ'.2.1 _
        rcases Int.units_eq_one_or (t i) with h6 | h6
        · rw [h6]; rfl
        · rw [h6] at h4
          simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, mul_neg,
            mul_one] at h4
          have h7 : 0 ≤ ‖s‖⁻¹ * (τ' : Fin 4 → ℝ) i.castSucc := mul_nonneg hc.le h5
          linarith
      · -- the simplex passes through `-x`
        have h2 := congrArg (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) h1
        rw [coe_neg_sphere, hval] at h2
        have h3 := hcoef (-1) (by rw [neg_one_smul, ← hxq, h2, neg_neg])
        have h4 := h3 (Fin.last 3)
        rw [crossSign_last, mul_one] at h4
        have h5 : 0 ≤ (τ' : Fin 4 → ℝ) (Fin.last 3) := τ'.2.1 _
        have h7 : 0 ≤ ‖s‖⁻¹ * (τ' : Fin 4 → ℝ) (Fin.last 3) := mul_nonneg hc.le h5
        linarith
    -- the orientation
    obtain ⟨A, hA, hAo⟩ := preserves_projectiveCover x
    have hAU : ∀ v, A v = U v := fun v => (hA v).trans (hderiv v)
    have horb : b.orientation = (Manifold.sphereOrientation 3).toFun x := hor.2 hdet
    -- the chain splits into the simplex through the point and the others
    set rest : singularChain (SphereQuotient Quaternion.signSubgroup) 3 :=
      ∑ t ∈ Finset.univ.erase (1 : Fin 3 → ℤˣ), Finsupp.single
        (singularSimplexMap 3 projectiveCoverMap (radialSimplex (affSimplex (crossVertex q t))
          (toMap_affSimplex_ne_zero (linearIndependent_crossVertex hqli t)))) (∏ i, (t i : ℤ))
      with hrest
    have hsplit : projectiveChain q = Finsupp.single (singularSimplexMap 3 projectiveCoverMap
        (radialSimplex (affSimplex q) (toMap_affSimplex_ne_zero hqli))) 1 + rest := by
      rw [projectiveChain_eq_sum hqli,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Fin 3 → ℤˣ))]
      congr 1
      have h1 : ∏ i : Fin 3, (((1 : Fin 3 → ℤˣ) i : ℤˣ) : ℤ) = 1 := by simp
      rw [h1]
      exact congrArg (fun s => Finsupp.single (singularSimplexMap 3 projectiveCoverMap s) (1 : ℤ))
        (radialSimplex_congr (crossVertex_one q) _ _)
    have hrestmem : rest ∈ singularChainsIn (SphereQuotient Quaternion.signSubgroup)
        {projectiveCover x}ᶜ 3 := by
      refine Submodule.sum_mem _ fun t ht => ?_
      refine single_mem_singularChainsIn_of_forall_mem _ (fun τ' => ?_) _
      rw [toMap_singularSimplexMap]
      exact hmiss t (Finset.ne_of_mem_erase ht) τ'
    have humem : singularChainPush 3 projectiveCoverMap u ∈
        singularChainsIn (SphereQuotient Quaternion.signSubgroup) {projectiveCover x}ᶜ 3 := by
      refine singularChainPush_mem_singularChainsIn 3 projectiveCoverMap (fun z hz => ?_) hu
      intro hzx
      rcases projectiveCover_eq_iff.1 hzx with h1 | h1
      · exact hz.1 h1.symm
      · exact hz.2 (by rw [h1, neg_neg]; exact Set.mem_singleton _)
    refine ⟨fun k => U (a k), b.map A, t₀, singularSimplexMap 3 projectiveCoverMap τ,
      -(W + singularChainPush 4 projectiveCoverMap w),
      rest - singularChainPush 3 projectiveCoverMap u, 1, ?_, ?_, ht₀, ?_, ?_, ?_, ?_⟩
    · intro i k hk
      rw [Basis.map_apply, hAU, hb i k hk, map_sub]
    · left
      refine ⟨?_, rfl⟩
      rw [Basis.orientation_map, horb, ← hAo,
        show finCongr A.finrank_eq = Equiv.refl _ from Equiv.ext fun i => rfl]
      exact (DFunLike.congr_fun (Orientation.reindex_refl (R := ℝ)
        (M := TangentSpace (𝓡 3) (projectiveCover x))
        (ι := Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))))) _).symm
    · rw [hself, ← map_zero U, ← hcenter, map_sum]
      simp only [map_smul]
    · intro t
      have h1 : ∑ k, t.1 k • U (a k) = U (∑ k, t.1 k • a k) := by
        rw [map_sum]
        simp only [map_smul]
      rw [h1]
      refine ⟨(hτ t).1, ?_⟩
      rw [hlift, ← (hτ t).2]
      rfl
    · exact Submodule.sub_mem _ hrestmem humem
    · rw [map_neg, map_add, hW, singularChainBoundary_singularChainPush, hw, hsplit]
      simp only [map_sub, singularChainPush_single]
      abel

end Manifold3
