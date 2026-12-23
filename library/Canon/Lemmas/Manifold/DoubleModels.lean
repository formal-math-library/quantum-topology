import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Maps.Basic

/-!
# Topological facts behind doubles

* `GluedCopies`: if a space `N` is the union of the images of two closed embeddings
  `j₀ j₁ : M → N` which identify a point of the first copy with a point of the second exactly
  when both are one and the same point of a set `B ⊆ M`, then `N` is determined up to a
  compatible homeomorphism (`GluedCopies.exists_homeomorph`).  This is the topological content
  of the uniqueness of the double of a manifold with boundary.
* `DoubleModels`: elementary facts about the two half circles `t ↦ exp (±i π t)`, `t ∈ [0,1]`,
  and about the closed half-space and its mirror image in Euclidean space.

They are stated without any notion of the library, so that tests about doubles of manifolds, and
their counter-proofs, can share them.
-/

open Set Topology
open scoped Manifold

namespace GluedCopies

variable {M N N' : Type*}

/-- The comparison map between two spaces glued from two copies of `M`: it sends `j₀ x` to
`k₀ x` and `j₁ y` to `k₁ y`. -/
noncomputable def compare (j₀ j₁ : M → N) (k₀ k₁ : M → N') [Nonempty N'] (n : N) : N' :=
  open Classical in
  if h : n ∈ range j₀ then k₀ h.choose
  else if h' : n ∈ range j₁ then k₁ h'.choose else Classical.arbitrary N'

variable {B : Set M} {j₀ j₁ : M → N} {k₀ k₁ : M → N'}

theorem compare_left [Nonempty N'] (hj₀ : Function.Injective j₀) (x : M) :
    compare j₀ j₁ k₀ k₁ (j₀ x) = k₀ x := by
  have h : j₀ x ∈ range j₀ := mem_range_self x
  simp only [compare, h, dif_pos]
  exact congrArg k₀ (hj₀ h.choose_spec)

theorem compare_right [Nonempty N'] (hj₁ : Function.Injective j₁)
    (hj : ∀ x y, j₀ x = j₁ y ↔ x = y ∧ x ∈ B) (hk : ∀ x y, k₀ x = k₁ y ↔ x = y ∧ x ∈ B)
    (y : M) : compare j₀ j₁ k₀ k₁ (j₁ y) = k₁ y := by
  by_cases h : j₁ y ∈ range j₀
  · simp only [compare, h, dif_pos]
    obtain ⟨hxy, hB⟩ := (hj _ _).1 h.choose_spec
    rw [hxy] at hB ⊢
    exact (hk y y).2 ⟨rfl, hB⟩
  · have h' : j₁ y ∈ range j₁ := mem_range_self y
    simp only [compare, h, h', dif_pos, dif_neg, not_false_eq_true]
    exact congrArg k₁ (hj₁ h'.choose_spec)

variable [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace N']

theorem continuous_compare [Nonempty N'] (hj₀ : IsClosedEmbedding j₀) (hj₁ : IsClosedEmbedding j₁)
    (hcover : range j₀ ∪ range j₁ = univ)
    (hj : ∀ x y, j₀ x = j₁ y ↔ x = y ∧ x ∈ B) (hk₀ : Continuous k₀) (hk₁ : Continuous k₁)
    (hk : ∀ x y, k₀ x = k₁ y ↔ x = y ∧ x ∈ B) : Continuous (compare j₀ j₁ k₀ k₁) := by
  rw [← continuousOn_univ, ← hcover]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hj₀.isClosed_range hj₁.isClosed_range
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (range j₀).domRestrict (compare j₀ j₁ k₀ k₁) =
        k₀ ∘ (hj₀.isEmbedding.toHomeomorph).symm := by
      funext ⟨n, x, hx⟩
      subst hx
      simp only [domRestrict_apply, Function.comp_apply]
      rw [compare_left hj₀.injective]
      congr 1
      exact ((hj₀.isEmbedding.toHomeomorph).symm_apply_apply x).symm
    rw [this]
    exact hk₀.comp (Homeomorph.continuous _)
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (range j₁).domRestrict (compare j₀ j₁ k₀ k₁) =
        k₁ ∘ (hj₁.isEmbedding.toHomeomorph).symm := by
      funext ⟨n, y, hy⟩
      subst hy
      simp only [domRestrict_apply, Function.comp_apply]
      rw [compare_right hj₁.injective hj hk]
      congr 1
      exact ((hj₁.isEmbedding.toHomeomorph).symm_apply_apply y).symm
    rw [this]
    exact hk₁.comp (Homeomorph.continuous _)

/-- Two spaces glued from two closed copies of `M` along the same set `B` are homeomorphic by
a homeomorphism compatible with the four embeddings. -/
theorem exists_homeomorph (hj₀ : IsClosedEmbedding j₀) (hj₁ : IsClosedEmbedding j₁)
    (hjcover : range j₀ ∪ range j₁ = univ) (hj : ∀ x y, j₀ x = j₁ y ↔ x = y ∧ x ∈ B)
    (hk₀ : IsClosedEmbedding k₀) (hk₁ : IsClosedEmbedding k₁)
    (hkcover : range k₀ ∪ range k₁ = univ) (hk : ∀ x y, k₀ x = k₁ y ↔ x = y ∧ x ∈ B) :
    ∃ h : N ≃ₜ N', h ∘ j₀ = k₀ ∧ h ∘ j₁ = k₁ := by
  rcases isEmpty_or_nonempty M with hM | hM
  · have hN : IsEmpty N := by
      refine ⟨fun n => ?_⟩
      have : n ∈ range j₀ ∪ range j₁ := hjcover ▸ mem_univ n
      rcases this with ⟨x, -⟩ | ⟨x, -⟩ <;> exact hM.elim x
    have hN' : IsEmpty N' := by
      refine ⟨fun n => ?_⟩
      have : n ∈ range k₀ ∪ range k₁ := hkcover ▸ mem_univ n
      rcases this with ⟨x, -⟩ | ⟨x, -⟩ <;> exact hM.elim x
    exact ⟨Homeomorph.empty, funext fun x => hM.elim x, funext fun x => hM.elim x⟩
  · obtain ⟨x₀⟩ := hM
    have : Nonempty N := ⟨j₀ x₀⟩
    have : Nonempty N' := ⟨k₀ x₀⟩
    have hfl := fun x => compare_left (j₁ := j₁) (k₀ := k₀) (k₁ := k₁) hj₀.injective x
    have hfr := fun y => compare_right (k₀ := k₀) (k₁ := k₁) hj₁.injective hj hk y
    have hgl := fun x => compare_left (j₁ := k₁) (k₀ := j₀) (k₁ := j₁) hk₀.injective x
    have hgr := fun y => compare_right (k₀ := j₀) (k₁ := j₁) hk₁.injective hk hj y
    refine ⟨⟨⟨compare j₀ j₁ k₀ k₁, compare k₀ k₁ j₀ j₁, fun n => ?_, fun n => ?_⟩,
      continuous_compare hj₀ hj₁ hjcover hj hk₀.continuous hk₁.continuous hk,
      continuous_compare hk₀ hk₁ hkcover hk hj₀.continuous hj₁.continuous hj⟩,
      funext hfl, funext hfr⟩
    · have : n ∈ range j₀ ∪ range j₁ := hjcover ▸ mem_univ n
      rcases this with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · rw [hfl, hgl]
      · rw [hfr, hgr]
    · have : n ∈ range k₀ ∪ range k₁ := hkcover ▸ mem_univ n
      rcases this with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · rw [hgl, hfl]
      · rw [hgr, hfr]

end GluedCopies

namespace DoubleModels

section HalfCircles

/-- The upper half circle `t ↦ exp (i π x)` meets the lower half circle `t ↦ exp (-i π y)`
exactly when `x = y` is an end point of `[0,1]`. -/
theorem exp_pi_mul_eq_exp_neg_pi_mul_iff (x y : Icc (0 : ℝ) 1) :
    Circle.exp (Real.pi * x) = Circle.exp (-(Real.pi * y)) ↔ x = y ∧ (x = ⊥ ∨ x = ⊤) := by
  have hπ := Real.pi_pos
  have hx0 : (0 : ℝ) ≤ x := x.2.1
  have hx1 : (x : ℝ) ≤ 1 := x.2.2
  have hy0 : (0 : ℝ) ≤ y := y.2.1
  have hy1 : (y : ℝ) ≤ 1 := y.2.2
  simp only [Circle.exp_eq_exp]
  constructor
  · rintro ⟨m, hm⟩
    have h : (x : ℝ) + y = 2 * m := by
      have : Real.pi * ((x : ℝ) + y) = Real.pi * (2 * m) := by linarith
      exact mul_left_cancel₀ hπ.ne' this
    have hm0 : (0 : ℝ) ≤ 2 * m := by linarith
    have hm1 : (2 : ℝ) * m ≤ 2 := by linarith
    have hm0' : (0 : ℤ) ≤ m := by exact_mod_cast (by linarith : (0 : ℝ) ≤ m)
    have hm1' : m ≤ (1 : ℤ) := by exact_mod_cast (by linarith : (m : ℝ) ≤ 1)
    interval_cases m
    · have hx : (x : ℝ) = 0 := by simp at h; linarith
      have hy : (y : ℝ) = 0 := by simp at h; linarith
      exact ⟨Subtype.ext (hx.trans hy.symm), Or.inl (Subtype.ext hx)⟩
    · have hx : (x : ℝ) = 1 := by simp at h; linarith
      have hy : (y : ℝ) = 1 := by simp at h; linarith
      exact ⟨Subtype.ext (hx.trans hy.symm), Or.inr (Subtype.ext hx)⟩
  · rintro ⟨rfl, h | h⟩
    · have hx : (x : ℝ) = 0 := congrArg Subtype.val h
      exact ⟨0, by rw [hx]; simp⟩
    · have hx : (x : ℝ) = 1 := congrArg Subtype.val h
      exact ⟨1, by rw [hx]; simp; ring⟩

/-- The upper half circle is parametrised injectively by `[0,1]`. -/
theorem injective_exp_pi_mul :
    Function.Injective fun t : Icc (0 : ℝ) 1 => Circle.exp (Real.pi * t) := by
  have hπ := Real.pi_pos
  intro x y h
  have hx0 : (0 : ℝ) ≤ x := x.2.1
  have hx1 : (x : ℝ) ≤ 1 := x.2.2
  have hy0 : (0 : ℝ) ≤ y := y.2.1
  have hy1 : (y : ℝ) ≤ 1 := y.2.2
  simp only [Circle.exp_eq_exp] at h
  obtain ⟨m, hm⟩ := h
  have h : (x : ℝ) - y = 2 * m := by
    have : Real.pi * ((x : ℝ) - y) = Real.pi * (2 * m) := by linarith
    exact mul_left_cancel₀ hπ.ne' this
  have hm0' : (-1 : ℤ) < m := by exact_mod_cast (by linarith : (-1 : ℝ) < m)
  have hm1' : m < (1 : ℤ) := by exact_mod_cast (by linarith : (m : ℝ) < 1)
  have : m = 0 := by omega
  subst this
  apply Subtype.ext
  simp at h
  linarith

/-- The lower half circle is parametrised injectively by `[0,1]`. -/
theorem injective_exp_neg_pi_mul :
    Function.Injective fun t : Icc (0 : ℝ) 1 => Circle.exp (-(Real.pi * t)) := by
  have hπ := Real.pi_pos
  intro x y h
  have hx0 : (0 : ℝ) ≤ x := x.2.1
  have hx1 : (x : ℝ) ≤ 1 := x.2.2
  have hy0 : (0 : ℝ) ≤ y := y.2.1
  have hy1 : (y : ℝ) ≤ 1 := y.2.2
  simp only [Circle.exp_eq_exp] at h
  obtain ⟨m, hm⟩ := h
  have h : (y : ℝ) - x = 2 * m := by
    have : Real.pi * ((y : ℝ) - x) = Real.pi * (2 * m) := by linarith
    exact mul_left_cancel₀ hπ.ne' this
  have hm0' : (-1 : ℤ) < m := by exact_mod_cast (by linarith : (-1 : ℝ) < m)
  have hm1' : m < (1 : ℤ) := by exact_mod_cast (by linarith : (m : ℝ) < 1)
  have : m = 0 := by omega
  subst this
  apply Subtype.ext
  simp at h
  linarith

/-- The two half circles cover the circle. -/
theorem range_exp_pi_mul_union_range_exp_neg_pi_mul :
    (range fun t : Icc (0 : ℝ) 1 => Circle.exp (Real.pi * t)) ∪
      (range fun t : Icc (0 : ℝ) 1 => Circle.exp (-(Real.pi * t))) = univ := by
  have hπ := Real.pi_pos
  rw [eq_univ_iff_forall]
  intro z
  obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := Circle.surjOn_exp_neg_pi_pi (mem_univ z)
  rcases le_or_gt 0 θ with h | h
  · left
    refine ⟨⟨θ / Real.pi, div_nonneg h hπ.le, (div_le_one hπ).2 hθ1⟩, ?_⟩
    simp only
    congr 1
    field_simp
  · right
    refine ⟨⟨-θ / Real.pi, div_nonneg (by linarith) hπ.le, (div_le_one hπ).2 (by linarith)⟩, ?_⟩
    simp only
    congr 1
    field_simp

end HalfCircles

section HalfSpace

variable (n : ℕ) [NeZero n]

/-- The boundary of the closed half-space, as a manifold over itself, is the hyperplane
`x₀ = 0`. -/
theorem boundary_euclideanHalfSpace :
    (𝓡∂ n).boundary (EuclideanHalfSpace n) = {x | x.val 0 = 0} := by
  ext x
  rw [ModelWithCorners.boundary, mem_ofPred_eq, ModelWithCorners.isBoundaryPoint_iff,
    frontier_range_modelWithCornersEuclideanHalfSpace]
  simp [extChartAt, chartAt_self_eq, eq_comm]

/-- The reflection of Euclidean space in the hyperplane `x₀ = 0`. -/
noncomputable def reflect (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Function.update x.ofLp 0 (-(x 0)))

/-- The reflection negates the coordinate `x₀`. -/
theorem reflect_apply_zero (x : EuclideanSpace ℝ (Fin n)) : reflect n x 0 = -(x 0) := by
  simp [reflect]

/-- The reflection keeps the other coordinates. -/
theorem reflect_apply_of_ne (x : EuclideanSpace ℝ (Fin n)) {i : Fin n} (hi : i ≠ 0) :
    reflect n x i = x i := by
  simp [reflect, hi]

/-- The reflection is an involution. -/
theorem reflect_reflect (x : EuclideanSpace ℝ (Fin n)) : reflect n (reflect n x) = x := by
  ext i
  by_cases hi : i = 0
  · subst hi; rw [reflect_apply_zero, reflect_apply_zero, neg_neg]
  · rw [reflect_apply_of_ne n _ hi, reflect_apply_of_ne n _ hi]

/-- The reflection is continuous. -/
theorem continuous_reflect : Continuous (reflect n) := by
  unfold reflect
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun i => ?_
  by_cases hi : i = 0
  · subst hi
    simp only [Function.update_self]
    exact ((PiLp.continuous_apply 2 _ 0)).neg
  · simp only [Function.update_of_ne hi]
    exact PiLp.continuous_apply 2 _ i

/-- The reflection as a homeomorphism. -/
noncomputable def reflectHomeomorph : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) where
  toFun := reflect n
  invFun := reflect n
  left_inv := reflect_reflect n
  right_inv := reflect_reflect n
  continuous_toFun := continuous_reflect n
  continuous_invFun := continuous_reflect n

/-- The inclusion of the closed half-space into Euclidean space is a closed embedding. -/
theorem isClosedEmbedding_halfSpace_val :
    IsClosedEmbedding fun x : EuclideanHalfSpace n => (x.val : EuclideanSpace ℝ (Fin n)) := by
  refine IsClosed.isClosedEmbedding_subtypeVal ?_
  exact isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)

/-- The mirror image of the closed half-space is a closed copy of it in Euclidean space. -/
theorem isClosedEmbedding_halfSpace_reflect :
    IsClosedEmbedding fun x : EuclideanHalfSpace n => reflect n x.val :=
  (reflectHomeomorph n).isClosedEmbedding.comp (isClosedEmbedding_halfSpace_val n)

/-- Every point of Euclidean space lies in the closed half-space or in its mirror image. -/
theorem range_halfSpace_val_union_range_reflect :
    (range fun x : EuclideanHalfSpace n => (x.val : EuclideanSpace ℝ (Fin n))) ∪
      (range fun x : EuclideanHalfSpace n => reflect n x.val) = univ := by
  rw [eq_univ_iff_forall]
  intro z
  rcases le_total 0 (z 0) with h | h
  · exact Or.inl ⟨⟨z, h⟩, rfl⟩
  · refine Or.inr ⟨⟨reflect n z, ?_⟩, reflect_reflect n z⟩
    rw [reflect_apply_zero]
    linarith

/-- A point of the half-space equals the mirror image of another one exactly when both are one
and the same point of the bounding hyperplane. -/
theorem halfSpace_val_eq_reflect_iff (x y : EuclideanHalfSpace n) :
    x.val = reflect n y.val ↔ x = y ∧ x.val 0 = 0 := by
  constructor
  · intro h
    have h0 : x.val 0 = -(y.val 0) := by rw [h, reflect_apply_zero]
    have hx : 0 ≤ x.val 0 := x.2
    have hy : 0 ≤ y.val 0 := y.2
    have hx0 : x.val 0 = 0 := by linarith
    have hy0 : y.val 0 = 0 := by linarith
    refine ⟨Subtype.ext ?_, hx0⟩
    ext i
    by_cases hi : i = 0
    · subst hi; rw [hx0, hy0]
    · rw [h, reflect_apply_of_ne n _ hi]
  · rintro ⟨rfl, hx0⟩
    ext i
    by_cases hi : i = 0
    · subst hi; rw [reflect_apply_zero, hx0, neg_zero]
    · rw [reflect_apply_of_ne n _ hi]

end HalfSpace

end DoubleModels
