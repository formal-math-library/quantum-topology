/-
Slices of a product whose first factor has charts into the closed half-space.
-/
import Canon.Lemmas.TopManifold.FlatChart
import Canon.Lemmas.TopManifold.Inversion

/-!
# Slices of a product with a manifold with boundary

`TopManifold.isProperSubmanifold_prod_singleton` treats the slice `Y × {p}` of a product in which
`Y` has charts into `ℝᵏ`.  Here `Y` has charts into the closed half-space instead: a point of the
slice over a boundary point of `Y` gets a submanifold chart of type (β), a point over an interior
point a chart of type (α).

* `TopManifold.halfSpaceAppend k m`: the homeomorphism `{a ∈ ℝᵏ | 0 ≤ a 0} × ℝᵐ ≃ₜ
  {c ∈ ℝᵏ⁺ᵐ | 0 ≤ c 0}`.
* `TopManifold.hasBoundaryChartAt_prod_singleton`: the chart of type (β).
* `TopManifold.isProperSubmanifold_prod_singleton_of_halfSpace`: the slice is a proper
  submanifold.
-/

open Set Topology

namespace TopManifold

variable {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]

/-- The coordinate of index `0` of the concatenation of `a` and `b` is that of `a`. -/
theorem euclideanAppend_apply_zero {k m : ℕ} [NeZero k] [NeZero (k + m)]
    (a : EuclideanSpace ℝ (Fin k)) (b : EuclideanSpace ℝ (Fin m)) :
    euclideanAppend k m (a, b) 0 = a 0 := by
  have h0 : (0 : Fin (k + m)) = Fin.castAdd m (0 : Fin k) := Fin.ext rfl
  rw [euclideanAppend_apply, h0, Fin.append_left]

/-- The homeomorphism `{a ∈ ℝᵏ | 0 ≤ a 0} × ℝᵐ ≃ₜ {c ∈ ℝᵏ⁺ᵐ | 0 ≤ c 0}` that writes the
coordinates of the second vector after those of the first. -/
noncomputable def halfSpaceAppend (k m : ℕ) [NeZero k] [NeZero (k + m)] :
    EuclideanHalfSpace k × EuclideanSpace ℝ (Fin m) ≃ₜ EuclideanHalfSpace (k + m) where
  toFun p := ⟨euclideanAppend k m (p.1.1, p.2), by
    rw [euclideanAppend_apply_zero]
    exact p.1.2⟩
  invFun c := (⟨((euclideanAppend k m).symm c.1).1, by
    rw [← euclideanAppend_apply_zero _ ((euclideanAppend k m).symm c.1).2]
    simpa using c.2⟩, ((euclideanAppend k m).symm c.1).2)
  left_inv p := by
    refine Prod.ext (Subtype.ext ?_) ?_ <;> simp
  right_inv c := Subtype.ext (by simp)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The underlying vector of `halfSpaceAppend k m (a, b)` is the concatenation of `a` and `b`. -/
theorem halfSpaceAppend_val {k m : ℕ} [NeZero k] [NeZero (k + m)]
    (a : EuclideanHalfSpace k) (b : EuclideanSpace ℝ (Fin m)) :
    (halfSpaceAppend k m (a, b)).1 = euclideanAppend k m (a.1, b) :=
  rfl

/-- A slice `Y × {p}` of a product has a chart of type (β) at a point `(y, p)`, as soon as `Y`
has a chart into the closed half-space of `ℝᵏ` sending `y` to the bounding hyperplane and `X` has
a chart into `ℝᵐ` that sends `p` to `0`. -/
theorem hasBoundaryChartAt_prod_singleton {k m : ℕ} [NeZero k] [NeZero (k + m)]
    (ψ : OpenPartialHomeomorph Y (EuclideanHalfSpace k))
    (φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin m))) {y : Y} {p : X}
    (hy : y ∈ ψ.source) (hy0 : (ψ y).1 0 = 0) (hp : p ∈ φ.source) (h0 : φ p = 0) :
    HasBoundaryChartAt (k + m) k (univ ×ˢ {p} : Set (Y × X)) (y, p) := by
  refine ⟨Nat.pos_of_ne_zero (NeZero.ne k),
    (ψ.prod φ).trans (halfSpaceAppend k m).toOpenPartialHomeomorph, ?_, ?_, ?_⟩
  · simp [hy, hp]
  · change (halfSpaceAppend k m (ψ y, φ p)).1 0 = 0
    rw [halfSpaceAppend_val, euclideanAppend_apply_zero]
    exact hy0
  · ext v
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.prod_source,
      Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ, mem_image, mem_inter_iff,
      mem_prod, mem_univ, mem_singleton_iff, true_and, OpenPartialHomeomorph.coe_trans,
      Homeomorph.toOpenPartialHomeomorph_apply, Function.comp_apply,
      OpenPartialHomeomorph.prod_apply, OpenPartialHomeomorph.trans_target,
      Homeomorph.toOpenPartialHomeomorph_target, univ_inter, mem_preimage,
      OpenPartialHomeomorph.prod_target, Prod.exists, mem_ofPred_eq]
    constructor
    · rintro ⟨a, b, ⟨⟨ha, hb⟩, rfl⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · simp [ψ.map_source ha, φ.map_source hb]
      · rw [h0, halfSpaceAppend_val]
        exact (euclideanAppend_mem_coordPlane _ _).2 rfl
    · rintro ⟨hv, hvP⟩
      obtain ⟨⟨a, b⟩, rfl⟩ := (halfSpaceAppend k m).surjective v
      rw [halfSpaceAppend_val, euclideanAppend_mem_coordPlane] at hvP
      subst hvP
      simp only [Homeomorph.toOpenPartialHomeomorph_symm_apply, Homeomorph.symm_apply_apply] at hv
      refine ⟨ψ.symm a, p, ⟨⟨ψ.map_target hv.1, hp⟩, rfl⟩, ?_⟩
      rw [ψ.right_inv hv.1, h0]

/-- In a product `Y × X` in which `Y` has charts into the closed half-space of `ℝᵏ`, and the `T₁`
space `X` has a chart into `ℝᵐ` at `p`, the slice `Y × {p}` is a proper `k`-dimensional
submanifold. -/
theorem isProperSubmanifold_prod_singleton_of_halfSpace {k m : ℕ} [NeZero k] [NeZero (k + m)]
    [T1Space X]
    (hY : ∀ y : Y, ∃ ψ : OpenPartialHomeomorph Y (EuclideanHalfSpace k), y ∈ ψ.source)
    {p : X} (hX : ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin m)), p ∈ φ.source) :
    IsProperSubmanifold (k + m) k (univ ×ˢ {p} : Set (Y × X)) := by
  refine ⟨Nat.le_add_right k m, isClosed_univ.prod isClosed_singleton, ?_⟩
  rintro ⟨y, q⟩ hq
  obtain rfl : q = p := by simpa using hq
  obtain ⟨ψ, hy⟩ := hY y
  obtain ⟨φ, hp⟩ := hX
  obtain ⟨φ', hp', h0⟩ := exists_chart_eq_zero φ hp
  rcases (ψ y).2.eq_or_lt with h | h
  · exact Or.inr (hasBoundaryChartAt_prod_singleton ψ φ' hy h.symm hp' h0)
  · exact Or.inl (hasFlatChartAt_prod_singleton (ψ.trans (halfSpaceInteriorChart k)) φ'
      ⟨hy, h⟩ hp' h0)

end TopManifold
