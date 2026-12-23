/-
A fundamental cycle of the lens space of the unit quaternions modulo the powers of `i`.
-/
import Canon.Lemmas.Manifold3.SphereCover
import Canon.Lemmas.Manifold3.ProjectiveFundamentalCycle
import Canon.Lemmas.Manifold.FundamentalCycleClosed

/-!
# A fundamental cycle of a lens space

The lens space `L(4, 1)` is the orbit space `Manifold3.SphereQuotient Quaternion.quarterSubgroup`
of the unit quaternions under left multiplication by the cyclic subgroup `{1, i, -1, -i}`.  In
the coordinates of a quaternion, left multiplication by `i` is the linear map
`(a, b, c, d) ↦ (-b, a, -d, c)` of Euclidean four-space.

Let `q` be a frame of Euclidean four-space with `q 1 = i q 0` and `q 3 = i q 2`.  The four
simplices of the boundary of the cross-polytope on `q` around the edge from `q 0` to `q 1`, with
the vertices `(q 0, q 1, q 2, q 3)`, `(q 0, q 1, q 3, -q 2)`, `(q 0, q 1, -q 2, -q 3)` and
`(q 0, q 1, -q 3, q 2)`, form a fundamental domain of the group on the boundary of the
cross-polytope.  Projected radially to the sphere and then to the lens space, they form a
singular `3`-chain.

The chain is a cycle: the faces opposite the last two vertices cancel in pairs of equal
triangles, and the faces opposite the first two vertices cancel in pairs of triangles which
differ by the multiplication by `i`.  The chain does not change when the frame is multiplied
by `i`.  At the image of the barycentre of the first simplex, the chain is homologous, relative
to the complement of this point, to a positively oriented simplex which is affine in the chart:
on the sphere the first simplex is homologous to such a simplex relative to the complement of
the four points over the image, because the homology relative to the complement of a finite set
is detected at its points, and the three other simplices miss the four points.  As the lens
space is connected, the chain on the standard frame is a fundamental cycle.

## Main definitions and results

* `Quaternion.quarterSubgroup`: the subgroup `{1, i, -1, -i}` of the unit quaternions.
* `Manifold3.coordMulLeftI`, `Manifold3.sphereMulLeftI`: left multiplication by `i`, in
  coordinates and on the sphere; `Manifold3.sphereCover_quarterSubgroup_eq_iff`: the fibres of
  the projection of the sphere onto the lens space.
* `Manifold3.lensChain q`: the chain of the lens space on the frame `q`.
* `Manifold3.singularChainBoundary_lensChain`: the chain is a cycle.
* `Manifold3.isFundamentalCycle_lensChain`: the chain on the standard frame is a fundamental
  cycle for the orientation `Manifold3.SphereQuotient.orientation`.
-/

open Metric Set Module CategoryTheory Simplicial Opposite AlgebraicTopology
open scoped Quaternion Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Quaternion

/-- The quaternion `i`. -/
def iQuatB : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

theorem iQuat_re : iQuatB.re = 0 := rfl

theorem iQuat_imI : iQuatB.imI = 1 := rfl

theorem iQuat_imJ : iQuatB.imJ = 0 := rfl

theorem iQuat_imK : iQuatB.imK = 0 := rfl

theorem re_iQuat_mul (a : ℍ[ℝ]) : (iQuatB * a).re = -a.imI := by
  simp [Quaternion.re_mul, iQuat_re, iQuat_imI, iQuat_imJ, iQuat_imK]

theorem imI_iQuat_mul (a : ℍ[ℝ]) : (iQuatB * a).imI = a.re := by
  simp [Quaternion.imI_mul, iQuat_re, iQuat_imI, iQuat_imJ, iQuat_imK]

theorem imJ_iQuat_mul (a : ℍ[ℝ]) : (iQuatB * a).imJ = -a.imK := by
  simp [Quaternion.imJ_mul, iQuat_re, iQuat_imI, iQuat_imJ, iQuat_imK]

theorem imK_iQuat_mul (a : ℍ[ℝ]) : (iQuatB * a).imK = a.imJ := by
  simp [Quaternion.imK_mul, iQuat_re, iQuat_imI, iQuat_imJ, iQuat_imK]

/-- The quaternion `i` has norm one. -/
theorem norm_iQuat : ‖iQuatB‖ = 1 := by
  have h : ‖iQuatB‖ * ‖iQuatB‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', iQuat_re, iQuat_imI,
      iQuat_imJ, iQuat_imK]
    norm_num
  nlinarith [norm_nonneg iQuatB]

/-- The quaternion `i`, as a unit quaternion. -/
def iUnitB : sphere (0 : ℍ[ℝ]) 1 :=
  ⟨iQuatB, mem_sphere_zero_iff_norm.2 norm_iQuat⟩

theorem iQuat_mul_self : iQuatB * iQuatB = -1 := by
  ext
  · rw [re_iQuat_mul, iQuat_imI]; simp
  · rw [imI_iQuat_mul, iQuat_re]; simp
  · rw [imJ_iQuat_mul, iQuat_imK]; simp
  · rw [imK_iQuat_mul, iQuat_imJ]; simp

theorem iUnit_mul_self : (iUnitB * iUnitB : sphere (0 : ℍ[ℝ]) 1) = -1 :=
  Subtype.ext iQuat_mul_self

theorem iUnit_pow_four : iUnitB ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_two iUnitB, iUnit_mul_self, neg_one_sq]

/-- The unit quaternion `i` has order four. -/
theorem orderOf_iUnit : orderOf iUnitB = 4 := by
  have h := orderOf_eq_prime_pow (x := iUnitB) (p := 2) (n := 1)
    (by rw [pow_one, pow_two, iUnit_mul_self]; exact neg_one_ne_one_sphere)
    (by norm_num; exact iUnit_pow_four)
  simpa using h

/-- The cyclic subgroup `{1, i, -1, -i}` of the group of unit quaternions. -/
def quarterSubgroup : Subgroup (sphere (0 : ℍ[ℝ]) 1) :=
  Subgroup.zpowers iUnitB

/-- The subgroup `{1, i, -1, -i}` has four elements. -/
theorem card_quarterSubgroup : Nat.card quarterSubgroup = 4 := by
  unfold quarterSubgroup
  rw [Nat.card_zpowers, orderOf_iUnit]

/-- The subgroup `{1, i, -1, -i}` is finite. -/
instance finite_quarterSubgroup : Finite quarterSubgroup :=
  Nat.finite_of_card_ne_zero (by rw [card_quarterSubgroup]; norm_num)

/-- A unit quaternion lies in the subgroup `{1, i, -1, -i}` exactly when it is one of these. -/
theorem mem_quarterSubgroup_iff {g : sphere (0 : ℍ[ℝ]) 1} :
    g ∈ quarterSubgroup ↔ g = 1 ∨ g = iUnitB ∨ g = -1 ∨ g = -iUnitB := by
  unfold quarterSubgroup
  have h2 : iUnitB ^ (2 : ℤ) = -1 := by
    rw [zpow_ofNat, pow_two, iUnit_mul_self]
  have h3 : iUnitB ^ (3 : ℤ) = -iUnitB := by
    have h : iUnitB ^ (3 : ℤ) = iUnitB * iUnitB * iUnitB := by
      rw [zpow_ofNat, pow_succ, pow_two]
    rw [h, iUnit_mul_self, neg_one_mul]
  have h4 : iUnitB ^ (4 : ℤ) = 1 := by
    rw [zpow_ofNat, iUnit_pow_four]
  constructor
  · rintro ⟨k, rfl⟩
    have hk : k = 4 * (k / 4) + k % 4 := (Int.mul_ediv_add_emod k 4).symm
    have hk0 : 0 ≤ k % 4 := Int.emod_nonneg k (by norm_num)
    have hk4 : k % 4 < 4 := Int.emod_lt_of_pos k (by norm_num)
    have e : iUnitB ^ k = iUnitB ^ (k % 4) := by
      conv_lhs => rw [hk, zpow_add, zpow_mul, h4, one_zpow, one_mul]
    simp only [e]
    generalize k % 4 = r at hk0 hk4
    interval_cases r
    · left; exact zpow_zero _
    · right; left; exact zpow_one _
    · right; right; left; exact h2
    · right; right; right; exact h3
  · rintro (rfl | rfl | rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _
    · rw [← h2]; exact Subgroup.zpow_mem_zpowers _ _
    · rw [← h3]; exact Subgroup.zpow_mem_zpowers _ _

end Quaternion

namespace Manifold3

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-! ### Left multiplication by `i`, in coordinates -/

/-- Left multiplication by the quaternion `i`, as a linear map of Euclidean four-space through
the coordinates of a quaternion: `(a, b, c, d) ↦ (-b, a, -d, c)`. -/
def coordMulLeftI : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  Quaternion.linearIsometryEquivTuple.toLinearEquiv.toLinearMap ∘ₗ
    LinearMap.mulLeft ℝ Quaternion.iQuatB ∘ₗ
    Quaternion.linearIsometryEquivTuple.symm.toLinearEquiv.toLinearMap

theorem coordMulLeftI_apply (v : EuclideanSpace ℝ (Fin 4)) :
    coordMulLeftI v = Quaternion.linearIsometryEquivTuple
      (Quaternion.iQuatB * Quaternion.linearIsometryEquivTuple.symm v) :=
  rfl

theorem coordMulLeftI_apply_zero (v : EuclideanSpace ℝ (Fin 4)) : coordMulLeftI v 0 = -v 1 := by
  rw [coordMulLeftI_apply]
  exact Quaternion.re_iQuat_mul _

theorem coordMulLeftI_apply_one (v : EuclideanSpace ℝ (Fin 4)) : coordMulLeftI v 1 = v 0 := by
  rw [coordMulLeftI_apply]
  exact Quaternion.imI_iQuat_mul _

theorem coordMulLeftI_apply_two (v : EuclideanSpace ℝ (Fin 4)) : coordMulLeftI v 2 = -v 3 := by
  rw [coordMulLeftI_apply]
  exact Quaternion.imJ_iQuat_mul _

theorem coordMulLeftI_apply_three (v : EuclideanSpace ℝ (Fin 4)) : coordMulLeftI v 3 = v 2 := by
  rw [coordMulLeftI_apply]
  exact Quaternion.imK_iQuat_mul _

/-- Left multiplication by `i` twice is the antipodal map. -/
theorem coordMulLeftI_coordMulLeftI (v : EuclideanSpace ℝ (Fin 4)) :
    coordMulLeftI (coordMulLeftI v) = -v := by
  rw [coordMulLeftI_apply, coordMulLeftI_apply, LinearIsometryEquiv.symm_apply_apply, ← mul_assoc,
    Quaternion.iQuat_mul_self, neg_one_mul, map_neg, LinearIsometryEquiv.apply_symm_apply]

/-- Left multiplication by `i` preserves the norm. -/
theorem norm_coordMulLeftI (v : EuclideanSpace ℝ (Fin 4)) : ‖coordMulLeftI v‖ = ‖v‖ := by
  rw [coordMulLeftI_apply, LinearIsometryEquiv.norm_map, norm_mul, Quaternion.norm_iQuat,
    one_mul, LinearIsometryEquiv.norm_map]

theorem coordMulLeftI_injective : Function.Injective coordMulLeftI := by
  intro v w h
  have h1 := congrArg coordMulLeftI h
  rw [coordMulLeftI_coordMulLeftI, coordMulLeftI_coordMulLeftI] at h1
  exact neg_injective h1

theorem coordMulLeftI_stdVec_zero : coordMulLeftI (stdVec 0) = stdVec 1 := by
  ext k
  fin_cases k <;>
    simp [coordMulLeftI_apply_zero, coordMulLeftI_apply_one, coordMulLeftI_apply_two,
      coordMulLeftI_apply_three, stdVec]

theorem coordMulLeftI_stdVec_two : coordMulLeftI (stdVec 2) = stdVec 3 := by
  ext k
  fin_cases k <;>
    simp [coordMulLeftI_apply_zero, coordMulLeftI_apply_one, coordMulLeftI_apply_two,
      coordMulLeftI_apply_three, stdVec]

/-- Left multiplication by `i`, as a continuous map of the unit sphere of Euclidean
four-space. -/
def sphereMulLeftI :
    C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) where
  toFun z := Quaternion.unitSphereHomeomorph
    (Quaternion.iUnitB * Quaternion.unitSphereHomeomorph.symm z)
  continuous_toFun := Quaternion.unitSphereHomeomorph.continuous.comp
    (continuous_const.mul Quaternion.unitSphereHomeomorph.symm.continuous)

theorem coe_sphereMulLeftI (z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (sphereMulLeftI z : EuclideanSpace ℝ (Fin 4)) =
      coordMulLeftI (z : EuclideanSpace ℝ (Fin 4)) :=
  rfl

/-- Left multiplication by `i` twice is the antipodal map of the sphere. -/
theorem sphereMulLeftI_sphereMulLeftI (z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphereMulLeftI (sphereMulLeftI z) = -z := by
  apply Subtype.ext
  rw [coe_sphereMulLeftI, coe_sphereMulLeftI, coordMulLeftI_coordMulLeftI, coe_neg_sphere]

/-- A point of the sphere and its product with `i` have the same image in the lens space. -/
theorem sphereCover_sphereMulLeftI (z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphereCover Quaternion.quarterSubgroup (sphereMulLeftI z) =
      sphereCover Quaternion.quarterSubgroup z := by
  rw [sphereCover_def, sphereCover_def]
  refine ((SphereQuotient.mk_eq_mk_iff _).2 ⟨Quaternion.iUnitB, ?_, ?_⟩).symm
  · exact Quaternion.mem_quarterSubgroup_iff.2 (Or.inr (Or.inl rfl))
  · exact Homeomorph.symm_apply_apply _ _

/-- Two points of the sphere have the same image in the lens space exactly when the second is
the first multiplied by a power of `i`. -/
theorem sphereCover_quarterSubgroup_eq_iff {x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    sphereCover Quaternion.quarterSubgroup x = sphereCover Quaternion.quarterSubgroup y ↔
      y = x ∨ y = sphereMulLeftI x ∨ y = -x ∨ y = -sphereMulLeftI x := by
  have hi : ∀ z, sphereCover Quaternion.quarterSubgroup (sphereMulLeftI z) =
      sphereCover Quaternion.quarterSubgroup z := sphereCover_sphereMulLeftI
  have hneg : ∀ z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      sphereCover Quaternion.quarterSubgroup (-z) = sphereCover Quaternion.quarterSubgroup z := by
    intro z
    rw [← sphereMulLeftI_sphereMulLeftI, hi, hi]
  constructor
  · intro h
    rw [sphereCover_def, sphereCover_def, SphereQuotient.mk_eq_mk_iff] at h
    obtain ⟨g, hg, hy⟩ := h
    have hy' : y = Quaternion.unitSphereHomeomorph
        (g * Quaternion.unitSphereHomeomorph.symm x) := by
      rw [← hy, Homeomorph.apply_symm_apply]
    rcases Quaternion.mem_quarterSubgroup_iff.1 hg with rfl | rfl | rfl | rfl
    · left
      rw [hy', one_mul, Homeomorph.apply_symm_apply]
    · right; left
      exact hy'
    · right; right; left
      rw [hy', neg_one_mul, ← unitSphereHomeomorph_symm_neg, Homeomorph.apply_symm_apply]
    · right; right; right
      rw [hy']
      apply Subtype.ext
      rw [coe_neg_sphere, coe_sphereMulLeftI, coordMulLeftI_apply,
        Quaternion.coe_unitSphereHomeomorph]
      show Quaternion.linearIsometryEquivTuple (-Quaternion.iQuatB *
        Quaternion.linearIsometryEquivTuple.symm (x : EuclideanSpace ℝ (Fin 4))) = _
      rw [neg_mul, map_neg]
  · rintro (rfl | rfl | rfl | rfl)
    · rfl
    · exact (hi x).symm
    · exact (hneg x).symm
    · rw [hneg, hi]

/-! ### The chain -/

/-- The index of the vector of a frame which is, up to sign, the vertex `k` of the simplex
`n`. -/
def lensPerm : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![0, 1, 3, 2], ![0, 1, 2, 3], ![0, 1, 3, 2]]

/-- The sign of the vertex `k` of the simplex `n`. -/
def lensSign : Fin 4 → Fin 4 → ℝ :=
  ![![1, 1, 1, 1], ![1, 1, 1, -1], ![1, 1, -1, -1], ![1, 1, -1, 1]]

theorem lensPerm_injective (n : Fin 4) : Function.Injective (lensPerm n) := by
  revert n
  decide

theorem lensSign_ne_zero (n k : Fin 4) : lensSign n k ≠ 0 := by
  fin_cases n <;> fin_cases k <;> norm_num [lensSign]

/-- The vertices of the simplex `n` of the lens space on the frame `q`: the four simplices are
`(q 0, q 1, q 2, q 3)`, `(q 0, q 1, q 3, -q 2)`, `(q 0, q 1, -q 2, -q 3)` and
`(q 0, q 1, -q 3, q 2)`, the simplices of the cross-polytope on `q` around the edge from `q 0`
to `q 1`. -/
def lensVertex (q : Fin 4 → EuclideanSpace ℝ (Fin 4)) (n : Fin 4) :
    Fin 4 → EuclideanSpace ℝ (Fin 4) :=
  fun k => lensSign n k • q (lensPerm n k)

theorem linearIndependent_lensVertex {q : Fin 4 → EuclideanSpace ℝ (Fin 4)}
    (hq : LinearIndependent ℝ q) (n : Fin 4) : LinearIndependent ℝ (lensVertex q n) :=
  (hq.comp (lensPerm n) (lensPerm_injective n)).units_smul
    fun k => Units.mk0 (lensSign n k) (lensSign_ne_zero n k)

theorem lensVertex_comp (L : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
    (q : Fin 4 → EuclideanSpace ℝ (Fin 4)) (n : Fin 4) :
    lensVertex (L ∘ q) n = L ∘ lensVertex q n := by
  funext k
  simp only [lensVertex, Function.comp_apply, map_smul]

theorem lensVertex_zero (q : Fin 4 → EuclideanSpace ℝ (Fin 4)) : lensVertex q 0 = q := by
  funext k
  fin_cases k <;> simp [lensVertex, lensSign, lensPerm]

/-- The chain of affine simplices on the frame `q`: the four simplices of the cross-polytope on
`q` around the edge from `q 0` to `q 1`. -/
def lensAffineChain (q : Fin 4 → EuclideanSpace ℝ (Fin 4)) :
    singularChain (EuclideanSpace ℝ (Fin 4)) 3 :=
  ∑ n : Fin 4, Finsupp.single (affSimplex (lensVertex q n)) 1

/-- The chain of the lens space, the orbit space of the unit quaternions under `{1, i, -1, -i}`,
on the frame `q`: the four simplices around the edge from `q 0` to `q 1`, projected radially to
the sphere and then to the lens space. -/
def lensChain (q : Fin 4 → EuclideanSpace ℝ (Fin 4)) :
    singularChain (SphereQuotient Quaternion.quarterSubgroup) 3 :=
  singularChainPush 3 (sphereCoverMap Quaternion.quarterSubgroup)
    (radialChain 3 (lensAffineChain q))

/-- The chain of the lens space on a linearly independent frame, as a sum of simplices. -/
theorem lensChain_eq_sum {q : Fin 4 → EuclideanSpace ℝ (Fin 4)} (hq : LinearIndependent ℝ q) :
    lensChain q = ∑ n : Fin 4, Finsupp.single
      (singularSimplexMap 3 (sphereCoverMap Quaternion.quarterSubgroup)
        (radialSimplex (affSimplex (lensVertex q n))
          (toMap_affSimplex_ne_zero (linearIndependent_lensVertex hq n)))) 1 := by
  rw [lensChain, lensAffineChain, map_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [radialChain_single _ (toMap_affSimplex_ne_zero (linearIndependent_lensVertex hq n)),
    singularChainPush_single]

/-- The radial projections of an affine simplex and of its product with `i` have the same image
in the lens space. -/
theorem singularSimplexMap_radialSimplex_coordMulLeftI {m : ℕ}
    (v : Fin (m + 1) → EuclideanSpace ℝ (Fin 4))
    (h : ∀ τ, SingularSimplex.toMap (affSimplex v) τ ≠ 0)
    (h' : ∀ τ, SingularSimplex.toMap (affSimplex (coordMulLeftI ∘ v)) τ ≠ 0) :
    singularSimplexMap m (sphereCoverMap Quaternion.quarterSubgroup)
        (radialSimplex (affSimplex (coordMulLeftI ∘ v)) h') =
      singularSimplexMap m (sphereCoverMap Quaternion.quarterSubgroup)
        (radialSimplex (affSimplex v) h) := by
  refine SingularSimplex.ext_toMap fun τ => ?_
  rw [toMap_singularSimplexMap, toMap_singularSimplexMap]
  show sphereCover _ _ = sphereCover _ _
  rw [← sphereCover_sphereMulLeftI (SingularSimplex.toMap (radialSimplex (affSimplex v) h) τ)]
  congr 1
  apply Subtype.ext
  rw [coe_sphereMulLeftI, toMap_radialSimplex, toMap_radialSimplex, toMap_affSimplex,
    toMap_affSimplex, map_smul]
  have h2 : ∑ k, (τ : Fin (m + 1) → ℝ) k • (coordMulLeftI ∘ v) k =
      coordMulLeftI (∑ k, (τ : Fin (m + 1) → ℝ) k • v k) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Function.comp_apply, map_smul]
  rw [h2, norm_coordMulLeftI]

theorem linearIndependent_coordMulLeftI_comp {ι : Type*} {v : ι → EuclideanSpace ℝ (Fin 4)}
    (hv : LinearIndependent ℝ v) : LinearIndependent ℝ (coordMulLeftI ∘ v) :=
  hv.map' _ (LinearMap.ker_eq_bot.2 coordMulLeftI_injective)

/-- **The chain of the lens space does not change when the frame is multiplied by `i`.** -/
theorem lensChain_coordMulLeftI_comp {q : Fin 4 → EuclideanSpace ℝ (Fin 4)}
    (hq : LinearIndependent ℝ q) : lensChain (coordMulLeftI ∘ q) = lensChain q := by
  rw [lensChain_eq_sum (linearIndependent_coordMulLeftI_comp hq), lensChain_eq_sum hq]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h1 := singularSimplexMap_radialSimplex_coordMulLeftI (lensVertex q n)
    (toMap_affSimplex_ne_zero (linearIndependent_lensVertex hq n))
    (toMap_affSimplex_ne_zero
      (linearIndependent_coordMulLeftI_comp (linearIndependent_lensVertex hq n)))
  rw [← h1]
  exact congrArg (fun s => Finsupp.single
    (singularSimplexMap 3 (sphereCoverMap Quaternion.quarterSubgroup) s) (1 : ℤ))
    (radialSimplex_congr (lensVertex_comp coordMulLeftI q n) _ _)

/-- The chain of the lens space carried by the radial projection of the affine triangle with
the vertices `w`. -/
def lensFace (w : Fin 3 → EuclideanSpace ℝ (Fin 4)) :
    singularChain (SphereQuotient Quaternion.quarterSubgroup) 2 :=
  singularChainPush 2 (sphereCoverMap Quaternion.quarterSubgroup)
    (radialChain 2 (Finsupp.single (affSimplex w) 1))

theorem lensFace_coordMulLeftI_comp {w : Fin 3 → EuclideanSpace ℝ (Fin 4)}
    (hw : LinearIndependent ℝ w) : lensFace (coordMulLeftI ∘ w) = lensFace w := by
  rw [lensFace, lensFace,
    radialChain_single _ (toMap_affSimplex_ne_zero (linearIndependent_coordMulLeftI_comp hw)),
    radialChain_single _ (toMap_affSimplex_ne_zero hw), singularChainPush_single,
    singularChainPush_single, singularSimplexMap_radialSimplex_coordMulLeftI]

/-- **The chain of the lens space on a frame `q` with `q 1 = i q 0` and `q 3 = i q 2` is a
cycle.**  The faces opposite the last two vertices cancel in pairs of equal triangles, and the
faces opposite the first two vertices cancel in pairs of triangles which differ by the
multiplication by `i`, and so have the same image in the lens space. -/
theorem singularChainBoundary_lensChain {q : Fin 4 → EuclideanSpace ℝ (Fin 4)}
    (hq : LinearIndependent ℝ q) (h0 : coordMulLeftI (q 0) = q 1)
    (h2 : coordMulLeftI (q 2) = q 3) :
    singularChainBoundary (SphereQuotient Quaternion.quarterSubgroup) 3 (lensChain q) = 0 := by
  classical
  have h3' : coordMulLeftI (q 3) = -q 2 := by rw [← h2, coordMulLeftI_coordMulLeftI]
  have h1 : singularChainBoundary (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3
      (radialChain 3 (lensAffineChain q)) =
      radialChain 2 (singularChainBoundary (EuclideanSpace ℝ (Fin 4)) 3 (lensAffineChain q)) := by
    rw [lensAffineChain, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    exact singularChainBoundary_radialChain_single _
      (toMap_affSimplex_ne_zero (linearIndependent_lensVertex hq n)) _
  have hterm : ∀ n : Fin 4, singularChainPush (3 - 1) (sphereCoverMap Quaternion.quarterSubgroup)
      (radialChain 2 (singularChainBoundary (EuclideanSpace ℝ (Fin 4)) 3
        (Finsupp.single (affSimplex (lensVertex q n)) 1))) =
      ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • lensFace (lensVertex q n ∘ i.succAbove) := by
    intro n
    rw [singularChainBoundary_single_eq_sum_single, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [δ_affSimplex, mul_one, lensFace, ← Finsupp.smul_single_one, map_smul, map_smul]
  have hface : ∀ n i : Fin 4, LinearIndependent ℝ (lensVertex q n ∘ i.succAbove) := fun n i =>
    (linearIndependent_lensVertex hq n).comp _ Fin.succAbove_right_injective
  -- the faces opposite the last two vertices
  have a0 : lensVertex q 0 ∘ (2 : Fin 4).succAbove =
      lensVertex q 1 ∘ (3 : Fin 4).succAbove := by
    funext k
    fin_cases k <;> simp [lensVertex, lensSign, lensPerm, Fin.succAbove]
  have a1 : lensVertex q 1 ∘ (2 : Fin 4).succAbove =
      lensVertex q 2 ∘ (3 : Fin 4).succAbove := by
    funext k
    fin_cases k <;> simp [lensVertex, lensSign, lensPerm, Fin.succAbove]
  have a2 : lensVertex q 2 ∘ (2 : Fin 4).succAbove =
      lensVertex q 3 ∘ (3 : Fin 4).succAbove := by
    funext k
    fin_cases k <;> simp [lensVertex, lensSign, lensPerm, Fin.succAbove]
  have a3 : lensVertex q 3 ∘ (2 : Fin 4).succAbove =
      lensVertex q 0 ∘ (3 : Fin 4).succAbove := by
    funext k
    fin_cases k <;> simp [lensVertex, lensSign, lensPerm, Fin.succAbove]
  -- the faces opposite the first two vertices
  have b0 : lensVertex q 1 ∘ (0 : Fin 4).succAbove =
      coordMulLeftI ∘ (lensVertex q 0 ∘ (1 : Fin 4).succAbove) := by
    funext k
    fin_cases k <;> simp [lensVertex, lensSign, lensPerm, Fin.succAbove, h0, h2, h3']
  have b1 : lensVertex q 2 ∘ (0 : Fin 4).succAbove =
      coordMulLeftI ∘ (lensVertex q 1 ∘ (1 : Fin 4).succAbove) := by
    funext k
    fin_cases k <;> simp [lensVertex, lensSign, lensPerm, Fin.succAbove, h0, h2, h3']
  have b2 : lensVertex q 3 ∘ (0 : Fin 4).succAbove =
      coordMulLeftI ∘ (lensVertex q 2 ∘ (1 : Fin 4).succAbove) := by
    funext k
    fin_cases k <;> simp [lensVertex, lensSign, lensPerm, Fin.succAbove, h0, h2, h3']
  have b3 : lensVertex q 0 ∘ (0 : Fin 4).succAbove =
      coordMulLeftI ∘ (lensVertex q 3 ∘ (1 : Fin 4).succAbove) := by
    funext k
    fin_cases k <;> simp [lensVertex, lensSign, lensPerm, Fin.succAbove, h0, h2, h3']
  rw [lensChain, singularChainBoundary_singularChainPush, h1, lensAffineChain, map_sum, map_sum,
    map_sum, Finset.sum_congr rfl fun n _ => hterm n]
  simp only [Fin.sum_univ_four]
  rw [a0, a1, a2, a3, b0, b1, b2, b3, lensFace_coordMulLeftI_comp (hface 0 1),
    lensFace_coordMulLeftI_comp (hface 1 1), lensFace_coordMulLeftI_comp (hface 2 1),
    lensFace_coordMulLeftI_comp (hface 3 1)]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_smul]
  norm_num
  abel

/-! ### The points over the image of the barycentre -/

/-- Left multiplication by `i` has positive determinant: twice it is the square of `1 + i`. -/
theorem det_coordMulLeftI_pos : 0 < LinearMap.det coordMulLeftI := by
  have hLL : coordMulLeftI ∘ₗ coordMulLeftI = (-1 : ℝ) • LinearMap.id :=
    LinearMap.ext fun v => by simp [coordMulLeftI_coordMulLeftI]
  have h1 : LinearMap.det coordMulLeftI * LinearMap.det coordMulLeftI = 1 := by
    rw [← LinearMap.det_comp, hLL, LinearMap.det_smul, LinearMap.det_id,
      finrank_euclideanSpace_fin]
    norm_num
  have hT : (LinearMap.id + coordMulLeftI) ∘ₗ (LinearMap.id + coordMulLeftI) =
      (2 : ℝ) • coordMulLeftI := by
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, map_add,
      coordMulLeftI_coordMulLeftI, two_smul]
    abel
  have h2 : (2 : ℝ) ^ 4 * LinearMap.det coordMulLeftI =
      LinearMap.det (LinearMap.id + coordMulLeftI) *
        LinearMap.det (LinearMap.id + coordMulLeftI) := by
    rw [← LinearMap.det_comp, hT, LinearMap.det_smul, finrank_euclideanSpace_fin]
  have h3 : LinearMap.det coordMulLeftI ≠ 0 := left_ne_zero_of_mul_eq_one h1
  have h4 : 0 ≤ (2 : ℝ) ^ 4 * LinearMap.det coordMulLeftI := h2 ▸ mul_self_nonneg _
  have h5 : 0 ≤ LinearMap.det coordMulLeftI := by
    by_contra hneg
    have : (2 : ℝ) ^ 4 * LinearMap.det coordMulLeftI < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (not_le.1 hneg)
    linarith
  exact lt_of_le_of_ne h5 (Ne.symm h3)

/-- The coordinates in a frame `q` with `q 1 = i q 0` and `q 3 = i q 2`: linear forms `φ j` with
`φ j (q k) = δ_jk`.  The half sum `x` of the frame has the coordinates `1/2`, and `i x` has the
coordinates `-1/2, 1/2, -1/2, 1/2`. -/
theorem exists_coord_lensFrame {q : Fin 4 → EuclideanSpace ℝ (Fin 4)}
    (hq : LinearIndependent ℝ q) (h0 : coordMulLeftI (q 0) = q 1)
    (h2 : coordMulLeftI (q 2) = q 3) {x : EuclideanSpace ℝ (Fin 4)}
    (hxq : x = ∑ k, (2 : ℝ)⁻¹ • q k) :
    ∃ φ : Fin 4 → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ,
      (∀ j k, φ j (q k) = if k = j then 1 else 0) ∧ (∀ j, φ j x = 2⁻¹) ∧
        φ 0 (coordMulLeftI x) = -2⁻¹ ∧ φ 1 (coordMulLeftI x) = 2⁻¹ := by
  classical
  set b : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) :=
    basisOfLinearIndependentOfCardEqFinrank hq (by simp) with hb
  have hbq : ⇑b = q := coe_basisOfLinearIndependentOfCardEqFinrank hq _
  have hφ : ∀ j k, b.coord j (q k) = if k = j then 1 else 0 := by
    intro j k
    rw [← hbq, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  have h1' : coordMulLeftI (q 1) = -q 0 := by rw [← h0, coordMulLeftI_coordMulLeftI]
  have h3' : coordMulLeftI (q 3) = -q 2 := by rw [← h2, coordMulLeftI_coordMulLeftI]
  refine ⟨b.coord, hφ, fun j => ?_, ?_, ?_⟩
  · rw [hxq, map_sum]
    simp only [map_smul, hφ, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  · rw [hxq, map_sum, map_sum, Fin.sum_univ_four]
    simp only [map_smul, h0, h2, h1', h3', map_neg, hφ, smul_eq_mul, Fin.reduceEq, if_true,
      if_false]
    norm_num
  · rw [hxq, map_sum, map_sum, Fin.sum_univ_four]
    simp only [map_smul, h0, h2, h1', h3', map_neg, hφ, smul_eq_mul, Fin.reduceEq, if_true,
      if_false]
    norm_num

/-- **The simplices of the lens space on a frame against the points over the image of the
barycentre.**  Let `x` be the half sum of a frame `q` with `q 1 = i q 0` and `q 3 = i q 2`.  The
radial projection of each of the four simplices on `q` misses `i x`, `-x` and `-i x`, and the
last three simplices miss `x`. -/
theorem toMap_radialSimplex_lensVertex_ne {q : Fin 4 → EuclideanSpace ℝ (Fin 4)}
    (hq : LinearIndependent ℝ q) (h0 : coordMulLeftI (q 0) = q 1)
    (h2 : coordMulLeftI (q 2) = q 3) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hxq : (x : EuclideanSpace ℝ (Fin 4)) = ∑ k, (2 : ℝ)⁻¹ • q k) (n : Fin 4)
    (τ : stdSimplex ℝ (Fin 4)) :
    SingularSimplex.toMap (radialSimplex (affSimplex (lensVertex q n))
        (toMap_affSimplex_ne_zero (linearIndependent_lensVertex hq n))) τ ≠ sphereMulLeftI x ∧
      SingularSimplex.toMap (radialSimplex (affSimplex (lensVertex q n))
        (toMap_affSimplex_ne_zero (linearIndependent_lensVertex hq n))) τ ≠ -x ∧
      SingularSimplex.toMap (radialSimplex (affSimplex (lensVertex q n))
        (toMap_affSimplex_ne_zero (linearIndependent_lensVertex hq n))) τ ≠ -sphereMulLeftI x ∧
      (n ≠ 0 → SingularSimplex.toMap (radialSimplex (affSimplex (lensVertex q n))
        (toMap_affSimplex_ne_zero (linearIndependent_lensVertex hq n))) τ ≠ x) := by
  obtain ⟨φ, hφ, hφx, hφ0, hφ1⟩ := exists_coord_lensFrame hq h0 h2 hxq
  set s := ∑ k, (τ : Fin 4 → ℝ) k • lensVertex q n k with hs
  have hs0 : s ≠ 0 := by
    have := toMap_affSimplex_ne_zero (linearIndependent_lensVertex hq n) τ
    rwa [toMap_affSimplex] at this
  have hc : 0 < ‖s‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hs0)
  have hval : (SingularSimplex.toMap (radialSimplex (affSimplex (lensVertex q n))
      (toMap_affSimplex_ne_zero (linearIndependent_lensVertex hq n))) τ :
        EuclideanSpace ℝ (Fin 4)) = ‖s‖⁻¹ • s := by
    rw [toMap_radialSimplex, toMap_affSimplex]
  have hτ : ∀ k, 0 ≤ (τ : Fin 4 → ℝ) k := fun k => τ.2.1 k
  have hs0' : φ 0 s = (τ : Fin 4 → ℝ) 0 := by
    rw [hs, map_sum, Fin.sum_univ_four]
    simp only [map_smul, lensVertex, hφ, smul_eq_mul]
    fin_cases n <;> simp [lensSign, lensPerm]
  have hs1' : φ 1 s = (τ : Fin 4 → ℝ) 1 := by
    rw [hs, map_sum, Fin.sum_univ_four]
    simp only [map_smul, lensVertex, hφ, smul_eq_mul]
    fin_cases n <;> simp [lensSign, lensPerm]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun hn h => ?_⟩
  · have h1 := congrArg (fun z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      φ 0 (z : EuclideanSpace ℝ (Fin 4))) h
    simp only [hval, coe_sphereMulLeftI, map_smul, hs0', hφ0, smul_eq_mul] at h1
    have := mul_nonneg hc.le (hτ 0)
    linarith
  · have h1 := congrArg (fun z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      φ 0 (z : EuclideanSpace ℝ (Fin 4))) h
    simp only [hval, coe_neg_sphere, map_neg, map_smul, hs0', hφx, smul_eq_mul] at h1
    have := mul_nonneg hc.le (hτ 0)
    linarith
  · have h1 := congrArg (fun z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      φ 1 (z : EuclideanSpace ℝ (Fin 4))) h
    simp only [hval, coe_neg_sphere, coe_sphereMulLeftI, map_neg, map_smul, hs1', hφ1,
      smul_eq_mul] at h1
    have := mul_nonneg hc.le (hτ 1)
    linarith
  · have hx2 : ∀ j, ‖s‖⁻¹ * φ j s = 2⁻¹ := by
      intro j
      have h1 := congrArg (fun z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        φ j (z : EuclideanSpace ℝ (Fin 4))) h
      simpa only [hval, map_smul, hφx, smul_eq_mul] using h1
    have hneg : ∃ j k, φ j s = -(τ : Fin 4 → ℝ) k := by
      fin_cases n
      · exact absurd rfl hn
      · refine ⟨2, 3, ?_⟩
        rw [hs, map_sum, Fin.sum_univ_four]
        simp [lensVertex, hφ, lensSign, lensPerm]
      · refine ⟨2, 2, ?_⟩
        rw [hs, map_sum, Fin.sum_univ_four]
        simp [lensVertex, hφ, lensSign, lensPerm]
      · refine ⟨3, 2, ?_⟩
        rw [hs, map_sum, Fin.sum_univ_four]
        simp [lensVertex, hφ, lensSign, lensPerm]
    obtain ⟨j, k, hjk⟩ := hneg
    have h3 := hx2 j
    rw [hjk] at h3
    have := mul_nonneg hc.le (hτ k)
    linarith

/-! ### The fundamental cycle -/

/-- **The chain of the lens space represents the orientation at the image of the barycentre.**
Let `x` be the half sum of a positive frame `q` with `q 1 = i q 0` and `q 3 = i q 2`, and let the
chart of the lens space at the image of `x` be read on the sphere at `x` through the linear
automorphism `U`.  Then the chain on `q` is homologous, relative to the complement of the image
of `x`, to a positively oriented simplex around it which is affine in the chart.  The simplex
through `x` is, on the sphere, homologous to such a simplex relative to the complement of the
four points over the image of `x`, since the homology relative to the complement of a finite
set is detected at its points. -/
theorem isLocalCycleAt_lensChain {q : Fin 4 → EuclideanSpace ℝ (Fin 4)}
    (hq : LinearIndependent ℝ q) (h0 : coordMulLeftI (q 0) = q 1)
    (h2 : coordMulLeftI (q 2) = q 3)
    (hdet : 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det q)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hxq : (x : EuclideanSpace ℝ (Fin 4)) = ∑ k, (2 : ℝ)⁻¹ • q k)
    (U : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hself : extChartAt (𝓡 3) (sphereCover Quaternion.quarterSubgroup x)
      (sphereCover Quaternion.quarterSubgroup x) = 0)
    (htarget : (extChartAt (𝓡 3) (sphereCover Quaternion.quarterSubgroup x)).target ∈
      𝓝 (0 : EuclideanSpace ℝ (Fin 3)))
    (hlift : ∀ w : EuclideanSpace ℝ (Fin 3),
      (extChartAt (𝓡 3) (sphereCover Quaternion.quarterSubgroup x)).symm (U w) =
        sphereCover Quaternion.quarterSubgroup ((extChartAt (𝓡 3) x).symm w))
    (hderiv : ∀ v : TangentSpace (𝓡 3) x,
      mfderiv (𝓡 3) (𝓡 3) (sphereCover Quaternion.quarterSubgroup) x v = U v) :
    Manifold.IsLocalCycleAt (SphereQuotient.orientation Quaternion.quarterSubgroup) (lensChain q)
      (sphereCover Quaternion.quarterSubgroup x) := by
  classical
  set G := Quaternion.quarterSubgroup with hG
  -- the three other points over the image of `x`
  set Q : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    {sphereMulLeftI x, -x, -sphereMulLeftI x} with hQ
  have hQclosed : IsClosed Q := (Set.toFinite Q).isClosed
  have hfib : ∀ z, sphereCover G z = sphereCover G x → z = x ∨ z ∈ Q := by
    intro z hz
    rcases sphereCover_quarterSubgroup_eq_iff.1 hz.symm with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have hσ := fun n τ => toMap_radialSimplex_lensVertex_ne hq h0 h2 x hxq n τ
  obtain ⟨φ, -, hφx, hφ0, hφ1⟩ := exists_coord_lensFrame hq h0 h2 hxq
  have hxQ : x ∉ Q := by
    rintro (h | h | h)
    · have h1 := congrArg (fun z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        φ 0 (z : EuclideanSpace ℝ (Fin 4))) h
      simp only [coe_sphereMulLeftI, hφx, hφ0] at h1
      linarith
    · have h1 := congrArg (fun z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        φ 0 (z : EuclideanSpace ℝ (Fin 4))) h
      simp only [coe_neg_sphere, map_neg, hφx] at h1
      linarith
    · have h1 := congrArg (fun z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        φ 1 (z : EuclideanSpace ℝ (Fin 4))) h
      simp only [coe_neg_sphere, coe_sphereMulLeftI, map_neg, hφx, hφ1] at h1
      linarith
  -- a small simplex of the chart of the sphere at `x`, away from the three other points
  obtain ⟨-, -, -, -, -, htgt, -, -⟩ := Manifold.exists_linearMap_extChartAt_sphere 3 x
  have hcont : Continuous (extChartAt (𝓡 3) x).symm := by
    rw [← continuousOn_univ, ← htgt]
    exact continuousOn_extChartAt_symm x
  have hsymm0 : (extChartAt (𝓡 3) x).symm 0 = x := by
    rw [← Manifold.extChartAt_sphere_self 3 x]
    exact (extChartAt (𝓡 3) x).left_inv (mem_extChartAt_source x)
  have hV0 : (extChartAt (𝓡 3) x).symm ⁻¹' Qᶜ ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 3)) :=
    hcont.continuousAt.preimage_mem_nhds
      (by rw [hsymm0]; exact hQclosed.isOpen_compl.mem_nhds hxQ)
  have hV1 : U ⁻¹' (extChartAt (𝓡 3) (sphereCover G x)).target ∈
      𝓝 (0 : EuclideanSpace ℝ (Fin 3)) := by
    have h1 : ContinuousAt U (0 : EuclideanSpace ℝ (Fin 3)) :=
      U.toContinuousLinearEquiv.continuous.continuousAt
    exact h1.preimage_mem_nhds (by rw [map_zero]; exact htarget)
  obtain ⟨a, b, t₀, τ, w, u, hb, hor, ht₀, hcenter, hτ, hu, hw⟩ :=
    Manifold.exists_small_chart_simplex_of_mem_openCone 3 x q hq (fun _ => (2 : ℝ)⁻¹)
      (fun _ => by norm_num) hxq (toMap_affSimplex_ne_zero hq) (Filter.inter_mem hV1 hV0)
  set σ₀ := radialSimplex (affSimplex q) (toMap_affSimplex_ne_zero hq) with hσ₀
  have e0 : radialSimplex (affSimplex (lensVertex q 0))
      (toMap_affSimplex_ne_zero (linearIndependent_lensVertex hq 0)) = σ₀ :=
    radialSimplex_congr (lensVertex_zero q) _ _
  have hτQ : ∀ t, SingularSimplex.toMap τ t ∈ Qᶜ := by
    intro t
    have h1 : (extChartAt (𝓡 3) x).symm (∑ k, t.1 k • a k) ∈ Qᶜ := (hτ t).1.2
    rw [← (hτ t).2] at h1
    exact h1
  have hσQ : ∀ t, SingularSimplex.toMap σ₀ t ∈ Qᶜ := by
    intro t hmem
    have h3 := hσ 0 t
    rw [e0] at h3
    rcases hmem with h | h | h
    · exact h3.1 h
    · exact h3.2.1 h
    · exact h3.2.2.1 h
  set z : singularChain (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3 :=
    Finsupp.single τ 1 - Finsupp.single σ₀ 1 with hz
  have hzQ : z ∈ singularChainsIn (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) Qᶜ 3 :=
    Submodule.sub_mem _ (single_mem_singularChainsIn_of_forall_mem _ hτQ _)
      (single_mem_singularChainsIn_of_forall_mem _ hσQ _)
  have hwz : singularChainBoundary (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (3 + 1) w = z - u :=
    hw
  -- the homology relative to the complement of the four points is detected at the points
  set P : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := insert x Q with hP
  have hPc : Pᶜ = {x}ᶜ ∩ Qᶜ := by
    rw [hP, Set.insert_eq, Set.compl_union]
  have hdetect := Manifold.isLocallyDetected_of_isInteriorPoint (I := 𝓡 3) (n := 3)
    finrank_euclideanSpace_fin (Set.toFinite P).isCompact
    (fun p _ => BoundarylessManifold.isInteriorPoint)
  have hzb : singularChainBoundary (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3 z ∈
      singularChainsIn (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) Pᶜ (3 - 1) := by
    rw [hPc]
    refine mem_singularChainsIn_inter ?_ (singularChainBoundary_mem_singularChainsIn hzQ)
    have h1 : z =
        singularChainBoundary (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (3 + 1) w + u := by
      rw [hwz]
      abel
    rw [h1, map_add, singularChainBoundary_singularChainBoundary 2 w, zero_add]
    exact singularChainBoundary_mem_singularChainsIn
      (singularChainsIn_mono Set.inter_subset_left _ hu)
  have hloc : ∀ p ∈ P, HomologousRel {p}ᶜ z 0 := by
    intro p hp
    rcases hp with rfl | hp
    · exact ⟨-w, -u, Submodule.neg_mem _ (singularChainsIn_mono Set.inter_subset_left _ hu), by
        rw [map_neg, hwz]; abel⟩
    · exact ⟨0, -z, Submodule.neg_mem _ (singularChainsIn_mono
        (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 hp)) _ hzQ), by simp⟩
  obtain ⟨w', u', hu', hw'⟩ := hdetect.2 z hzb hloc
  -- the orientation
  obtain ⟨A, hA, hAo⟩ := preserves_sphereCover G x
  have hAU : ∀ v, A v = U v := fun v => (hA v).trans (hderiv v)
  have horb : b.orientation = (Manifold.sphereOrientation 3).toFun x := hor.2 hdet
  -- the chain splits into the simplex through the point and the others
  set rest : singularChain (SphereQuotient G) 3 :=
    ∑ n ∈ Finset.univ.erase (0 : Fin 4), Finsupp.single
      (singularSimplexMap 3 (sphereCoverMap G) (radialSimplex (affSimplex (lensVertex q n))
        (toMap_affSimplex_ne_zero (linearIndependent_lensVertex hq n)))) 1 with hrest
  have hsplit : lensChain q =
      Finsupp.single (singularSimplexMap 3 (sphereCoverMap G) σ₀) 1 + rest := by
    rw [lensChain_eq_sum hq, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 4))]
    congr 1
    exact congrArg (fun s => Finsupp.single (singularSimplexMap 3 (sphereCoverMap G) s) (1 : ℤ))
      e0
  have hrestmem : rest ∈ singularChainsIn (SphereQuotient G) {sphereCover G x}ᶜ 3 := by
    refine Submodule.sum_mem _ fun n hn => ?_
    refine single_mem_singularChainsIn_of_forall_mem _ (fun τ' => ?_) _
    rw [toMap_singularSimplexMap]
    intro heq
    have h4 := hσ n τ'
    rcases hfib _ heq with h5 | h5 | h5 | h5
    · exact h4.2.2.2 (Finset.ne_of_mem_erase hn) h5
    · exact h4.1 h5
    · exact h4.2.1 h5
    · exact h4.2.2.1 h5
  have humem : singularChainPush 3 (sphereCoverMap G) u' ∈
      singularChainsIn (SphereQuotient G) {sphereCover G x}ᶜ 3 := by
    refine singularChainPush_mem_singularChainsIn 3 (sphereCoverMap G) (fun z' hz' => ?_) hu'
    intro hzx
    rcases hfib z' hzx with h1 | h1
    · exact hz' (by rw [h1, hP]; exact Set.mem_insert _ _)
    · exact hz' (Set.mem_insert_of_mem _ h1)
  refine ⟨fun k => U (a k), b.map A, t₀, singularSimplexMap 3 (sphereCoverMap G) τ,
    singularChainPush 4 (sphereCoverMap G) w',
    rest + singularChainPush 3 (sphereCoverMap G) u', 1, ?_, ?_, ht₀, ?_, ?_, ?_, ?_⟩
  · intro i k hk
    rw [Basis.map_apply, hAU, hb i k hk, map_sub]
  · left
    refine ⟨?_, rfl⟩
    rw [Basis.orientation_map, horb, ← hAo,
      show finCongr A.finrank_eq = Equiv.refl _ from Equiv.ext fun i => rfl]
    exact (DFunLike.congr_fun (Orientation.reindex_refl (R := ℝ)
      (M := TangentSpace (𝓡 3) (sphereCover G x))
      (ι := Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))))) _).symm
  · rw [hself, ← map_zero U, ← hcenter, map_sum]
    simp only [map_smul]
  · intro t
    have h1 : ∑ k, t.1 k • U (a k) = U (∑ k, t.1 k • a k) := by
      rw [map_sum]
      simp only [map_smul]
    rw [h1]
    refine ⟨(hτ t).1.1, ?_⟩
    rw [hlift, ← (hτ t).2]
    rfl
  · exact Submodule.add_mem _ hrestmem humem
  · rw [singularChainBoundary_singularChainPush, hw', hsplit, hz]
    simp only [map_sub, map_zero, singularChainPush_single]
    abel

/-- **A fundamental cycle of the lens space**, the orbit space of the unit quaternions under
`{1, i, -1, -i}`: the four simplices of the standard cross-polytope around the edge from the
first to the second basis vector, projected radially to the sphere and then to the lens space,
for the orientation `Manifold3.SphereQuotient.orientation`.  The chain is a cycle which
represents the orientation at the image of the barycentre of the first simplex, hence at every
point, the lens space being connected. -/
theorem isFundamentalCycle_lensChain :
    Manifold.IsFundamentalCycle (SphereQuotient.orientation Quaternion.quarterSubgroup)
      (lensChain stdVec) := by
  classical
  set G := Quaternion.quarterSubgroup with hG
  have hcyc : singularChainBoundary (SphereQuotient G) 3 (lensChain stdVec) = 0 :=
    singularChainBoundary_lensChain linearIndependent_stdVec coordMulLeftI_stdVec_zero
      coordMulLeftI_stdVec_two
  have : BoundarylessManifold (𝓡 3) (SphereQuotient G) := SphereQuotient.boundarylessManifold G
  -- the frames obtained from the standard frame by the multiplication by `i`
  have step : ∀ (q : Fin 4 → EuclideanSpace ℝ (Fin 4))
      (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (LinearIndependent ℝ q ∧ coordMulLeftI (q 0) = q 1 ∧ coordMulLeftI (q 2) = q 3 ∧
        0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det q ∧
        (x : EuclideanSpace ℝ (Fin 4)) = ∑ k, (2 : ℝ)⁻¹ • q k ∧
        lensChain q = lensChain stdVec) →
      (LinearIndependent ℝ (coordMulLeftI ∘ q) ∧
        coordMulLeftI ((coordMulLeftI ∘ q) 0) = (coordMulLeftI ∘ q) 1 ∧
        coordMulLeftI ((coordMulLeftI ∘ q) 2) = (coordMulLeftI ∘ q) 3 ∧
        0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det (coordMulLeftI ∘ q) ∧
        (sphereMulLeftI x : EuclideanSpace ℝ (Fin 4)) =
          ∑ k, (2 : ℝ)⁻¹ • (coordMulLeftI ∘ q) k ∧
        lensChain (coordMulLeftI ∘ q) = lensChain stdVec) := by
    rintro q x ⟨hq, h0, h2, hdet, hxq, hch⟩
    refine ⟨linearIndependent_coordMulLeftI_comp hq, congrArg coordMulLeftI h0,
      congrArg coordMulLeftI h2, ?_, ?_, (lensChain_coordMulLeftI_comp hq).trans hch⟩
    · rw [Basis.det_comp]
      exact mul_pos det_coordMulLeftI_pos hdet
    · rw [coe_sphereMulLeftI, hxq, map_sum]
      simp only [map_smul, Function.comp_apply]
  -- the barycentre of the first simplex
  set x₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    ⟨(2 : ℝ)⁻¹ • ∑ k, stdVec k, mem_sphere_zero_iff_norm.2 norm_half_sum_stdVec⟩
  have base : LinearIndependent ℝ stdVec ∧ coordMulLeftI (stdVec 0) = stdVec 1 ∧
      coordMulLeftI (stdVec 2) = stdVec 3 ∧
      0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det stdVec ∧
      (x₀ : EuclideanSpace ℝ (Fin 4)) = ∑ k, (2 : ℝ)⁻¹ • stdVec k ∧
      lensChain stdVec = lensChain stdVec := by
    refine ⟨linearIndependent_stdVec, coordMulLeftI_stdVec_zero, coordMulLeftI_stdVec_two, ?_,
      ?_, rfl⟩
    · rw [stdVec_eq, Basis.det_self]
      exact one_pos
    · exact Finset.smul_sum
  -- the chain represents the orientation at the image of the barycentre
  have hloc : Manifold.IsLocalCycleAt (SphereQuotient.orientation G) (lensChain stdVec)
      (sphereCover G x₀) := by
    obtain ⟨x, U, hxy, hself, htarget, hlift, hderiv⟩ :=
      exists_linearEquiv_extChartAt_sphereCover G (sphereCover G x₀)
    have hframe : ∃ q : Fin 4 → EuclideanSpace ℝ (Fin 4), LinearIndependent ℝ q ∧
        coordMulLeftI (q 0) = q 1 ∧ coordMulLeftI (q 2) = q 3 ∧
        0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det q ∧
        (x : EuclideanSpace ℝ (Fin 4)) = ∑ k, (2 : ℝ)⁻¹ • q k ∧
        lensChain q = lensChain stdVec := by
      have s1 := step _ _ base
      have s2 := step _ _ s1
      have s3 := step _ _ s2
      rcases sphereCover_quarterSubgroup_eq_iff.1 hxy.symm with h | h | h | h
      · exact ⟨_, h ▸ base⟩
      · exact ⟨_, h ▸ s1⟩
      · rw [← sphereMulLeftI_sphereMulLeftI] at h
        exact ⟨_, h ▸ s2⟩
      · rw [← sphereMulLeftI_sphereMulLeftI] at h
        exact ⟨_, h ▸ s3⟩
    obtain ⟨q, hq, h0, h2, hdet, hxq, hch⟩ := hframe
    rw [← hxy] at hself htarget hlift ⊢
    rw [← hch]
    exact isLocalCycleAt_lensChain hq h0 h2 hdet x hxq U hself htarget hlift hderiv
  refine Manifold.isFundamentalCycle_iff.2 ⟨finrank_euclideanSpace_fin, ?_, fun y _ => ?_⟩
  · rw [hcyc]
    exact Submodule.zero_mem _
  · exact Manifold.IsLocalCycleAt.of_isPreconnected finrank_euclideanSpace_fin isOpen_univ
      isPreconnected_univ (fun _ _ => BoundarylessManifold.isInteriorPoint)
      (by rw [hcyc]; exact Submodule.zero_mem _) (Set.mem_univ _) (Set.mem_univ _) hloc

end Manifold3
