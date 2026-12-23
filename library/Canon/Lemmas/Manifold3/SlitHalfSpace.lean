/-
The half-space of dimension three without a line of its boundary plane: a path-connected
3-manifold whose boundary has two components.
-/
import Canon.Lemmas.Manifold3.HalfSpacePlane

/-!
# The slit half-space

Raw facts about an open subset `U` of the half-space `ℝ³₊` whose points are the points with
`x₀ ≠ 0 ∨ x₁ ≠ 0`: the half-space without the line `x₀ = x₁ = 0` of its boundary plane.  It is
used as a connected 3-manifold whose boundary is not connected.

* `Manifold3.isOpen_slit`: the set `x₀ ≠ 0 ∨ x₁ ≠ 0` is open in the half-space.
* `Manifold3.boundary_opens_halfSpace`: the boundary of an open subset of the half-space consists
  of its points with `x₀ = 0`.
* `Manifold3.pathConnectedSpace_of_slit`: the slit half-space is path-connected.
* `Manifold3.isPathConnected_slitSide`, `Manifold3.connectedComponentIn_boundary_slit`: for a sign
  `s ≠ 0`, the half `0 < s * x₁` of the boundary is path-connected, and it is the connected
  component of each of its points in the boundary.
* `Manifold3.slitSide_union_slitSide`, `Manifold3.disjoint_slitSide`: the two halves are disjoint
  and cover the boundary.
-/

open Set Topology TopologicalSpace
open scoped Manifold

namespace Manifold3

/-- The half-space without the line `x₀ = x₁ = 0` of its boundary plane is open in the
half-space. -/
theorem isOpen_slit : IsOpen {x : EuclideanHalfSpace 3 | x.val 0 ≠ 0 ∨ x.val 1 ≠ 0} :=
  (isOpen_ne_fun ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_subtype_val)
    continuous_const).union
  (isOpen_ne_fun ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_subtype_val)
    continuous_const)

/-- The boundary of an open subset of the half-space consists of its points with `x₀ = 0`. -/
theorem boundary_opens_halfSpace (U : Opens (EuclideanHalfSpace 3)) :
    (𝓡∂ 3).boundary U = {x : U | x.val.val 0 = 0} := by
  rw [ModelWithCorners.boundary_open, boundary_euclideanHalfSpace_three]
  rfl

variable {U : Opens (EuclideanHalfSpace 3)}

/-- The slit half-space is path-connected: it is star-shaped about the point `(1, 0, 0)`. -/
theorem pathConnectedSpace_of_slit
    (hU : ∀ x : EuclideanHalfSpace 3, x ∈ U ↔ x.val 0 ≠ 0 ∨ x.val 1 ≠ 0) :
    PathConnectedSpace U := by
  have hstar : StarConvex ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      {v : EuclideanSpace ℝ (Fin 3) | 0 ≤ v 0 ∧ (v 0 ≠ 0 ∨ v 1 ≠ 0)} := by
    intro v hv a b ha hb hab
    obtain ⟨hv0, hv1⟩ := hv
    simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply, if_true] at hv0 hv1 ⊢
    have h10 : ((1 : Fin 3) = 0) = False := by simp
    simp only [h10, if_false, mul_one, mul_zero, zero_add]
    refine ⟨by positivity, ?_⟩
    rcases ha.eq_or_lt with ha0 | ha0
    · have hb1 : b = 1 := by linarith
      subst hb1
      rw [← ha0]
      simpa using hv1
    · exact Or.inl (by nlinarith [mul_nonneg hb hv0])
  have h1 := (hstar.isPathConnected (by simp)).preimage_coe
    (U := {v : EuclideanSpace ℝ (Fin 3) | 0 ≤ v 0}) fun v hv => hv.1
  have h2 : (U : Set (EuclideanHalfSpace 3)) = Subtype.val ⁻¹'
      {v : EuclideanSpace ℝ (Fin 3) | 0 ≤ v 0 ∧ (v 0 ≠ 0 ∨ v 1 ≠ 0)} := by
    ext x
    exact ⟨fun h => ⟨x.2, (hU x).1 h⟩, fun h => (hU x).2 h.2⟩
  refine isPathConnected_iff_pathConnectedSpace.1 ?_
  rw [h2]
  exact h1

/-- Each half of the boundary of the slit half-space lies in the boundary. -/
theorem slitSide_subset_boundary (s : ℝ) :
    {x : U | x.val.val 0 = 0 ∧ 0 < s * x.val.val 1} ⊆ (𝓡∂ 3).boundary U := by
  rw [boundary_opens_halfSpace]
  exact fun x hx => hx.1

/-- The boundary of the slit half-space is the union of its two halves. -/
theorem slitSide_union_slitSide
    (hU : ∀ x : EuclideanHalfSpace 3, x ∈ U ↔ x.val 0 ≠ 0 ∨ x.val 1 ≠ 0) :
    {x : U | x.val.val 0 = 0 ∧ 0 < 1 * x.val.val 1} ∪
      {x : U | x.val.val 0 = 0 ∧ 0 < -1 * x.val.val 1} = (𝓡∂ 3).boundary U := by
  refine Subset.antisymm (union_subset (slitSide_subset_boundary _) (slitSide_subset_boundary _))
    fun x hx => ?_
  rw [boundary_opens_halfSpace] at hx
  have hx1 : x.val.val 1 ≠ 0 := ((hU x.1).1 x.2).resolve_left (not_not.2 hx)
  rcases lt_or_gt_of_ne hx1 with h | h
  · exact Or.inr ⟨hx, by linarith⟩
  · exact Or.inl ⟨hx, by linarith⟩

/-- The two halves of the boundary of the slit half-space do not meet. -/
theorem disjoint_slitSide :
    Disjoint {x : U | x.val.val 0 = 0 ∧ 0 < 1 * x.val.val 1}
      {x : U | x.val.val 0 = 0 ∧ 0 < -1 * x.val.val 1} := by
  rw [Set.disjoint_left]
  rintro x ⟨-, h1⟩ ⟨-, h2⟩
  linarith

/-- Each half of the boundary of the slit half-space is path-connected. -/
theorem isPathConnected_slitSide
    (hU : ∀ x : EuclideanHalfSpace 3, x ∈ U ↔ x.val 0 ≠ 0 ∨ x.val 1 ≠ 0) {s : ℝ} (hs : s ≠ 0) :
    IsPathConnected {x : U | x.val.val 0 = 0 ∧ 0 < s * x.val.val 1} := by
  have hc : Convex ℝ {v : EuclideanSpace ℝ (Fin 3) | v 0 = 0 ∧ 0 < s * v 1} := by
    intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    refine ⟨by simp [hx.1, hy.1], ?_⟩
    rcases ha.eq_or_lt with ha0 | ha0
    · have hb1 : b = 1 := by linarith
      subst hb1
      rw [← ha0]
      simpa using hy.2
    · nlinarith [mul_pos ha0 hx.2, mul_nonneg hb hy.2.le]
  have hne : {v : EuclideanSpace ℝ (Fin 3) | v 0 = 0 ∧ 0 < s * v 1}.Nonempty :=
    ⟨(planePoint s 0).val, by simp [planePoint], by
      have h : (planePoint s 0).val 1 = s := by simp [planePoint]
      rw [h]
      exact mul_self_pos.2 hs⟩
  have h1 := (hc.isPathConnected hne).preimage_coe
    (U := {v : EuclideanSpace ℝ (Fin 3) | 0 ≤ v 0}) fun v hv => hv.1.ge
  exact h1.preimage_coe (U := (U : Set (EuclideanHalfSpace 3))) fun x hx =>
    (hU x).2 (Or.inr fun h0 => by
      have := hx.2
      rw [h0, mul_zero] at this
      exact lt_irrefl _ this)

/-- Each half of the boundary of the slit half-space is the connected component of each of its
points in the boundary. -/
theorem connectedComponentIn_boundary_slit
    (hU : ∀ x : EuclideanHalfSpace 3, x ∈ U ↔ x.val 0 ≠ 0 ∨ x.val 1 ≠ 0) {s : ℝ} (hs : s ≠ 0)
    {x : U} (hx : x.val.val 0 = 0 ∧ 0 < s * x.val.val 1) :
    connectedComponentIn ((𝓡∂ 3).boundary U) x =
      {y : U | y.val.val 0 = 0 ∧ 0 < s * y.val.val 1} := by
  have hc1 : Continuous fun y : U => s * y.val.val 1 :=
    continuous_const.mul ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val))
  refine Subset.antisymm (fun y hy => ?_)
    ((isPathConnected_slitSide hU hs).isConnected.isPreconnected.subset_connectedComponentIn hx
      (slitSide_subset_boundary s))
  have hyF := connectedComponentIn_subset _ _ hy
  have hsub : connectedComponentIn ((𝓡∂ 3).boundary U) x ⊆ {y : U | 0 < s * y.val.val 1} :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (isOpen_lt continuous_const hc1) (isOpen_lt hc1 continuous_const)
      (Set.disjoint_left.2 fun z (h1 : 0 < s * z.val.val 1) (h2 : s * z.val.val 1 < 0) =>
        lt_asymm h1 h2)
      (fun z hz => by
        have hzF := connectedComponentIn_subset _ _ hz
        rw [boundary_opens_halfSpace] at hzF
        have hz1 : z.val.val 1 ≠ 0 := ((hU z.1).1 z.2).resolve_left (not_not.2 hzF)
        rcases lt_or_gt_of_ne (mul_ne_zero hs hz1) with h | h
        · exact Or.inr h
        · exact Or.inl h)
      ⟨x, mem_connectedComponentIn (slitSide_subset_boundary s hx), hx.2⟩
  rw [boundary_opens_halfSpace] at hyF
  exact ⟨hyF, hsub hy⟩

end Manifold3
