/-
A manifold as a connected sum with the 3-sphere.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Published5.SphereSum.UnknotBalls

/-!
# The connected sum with the 3-sphere

A manifold is glued from itself and the 3-sphere along any ball.
-/

universe v u

open CategoryTheory MonoidalCategory Set Metric Module
open scoped Manifold ContDiff

namespace Published5.IsSphereSum

open RibbonGraphB AlgebraicTopology UnknotBalls

section Unit

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {G : Type*} [AddCommGroup G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- A manifold is glued from itself and the 3-sphere along any ball. -/
theorem isGluing_sphere {i : EuclideanSpace ℝ (Fin 3) → M} (h : IsBall (-o) i) :
    IsGluing o (Manifold.sphereOrientation 3) o i (chart true) id
      (i ∘ Function.invFun (chart false)) := by
  have key : ∀ z, (i ∘ Function.invFun (chart false)) (chart false z) = i z := fun z =>
    congrArg i (Function.leftInverse_invFun (injective_chart false) z)
  have hr : range (chart false) = {chart true 0}ᶜ := range_chart false
  have hmem : ∀ z, chart false z ∈ ({chart true 0}ᶜ : Set _) := fun z => hr ▸ mem_range_self z
  have hj₂ : IsLocalDiffeomorphOn (𝓡 3) I ∞ (i ∘ Function.invFun (chart false))
      {chart true 0}ᶜ := by
    rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := hr.superset hy
    show IsLocalDiffeomorphAt (𝓡 3) I ∞ _ (chart false z)
    exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (isLocalDiffeomorph_chart false z)
      (h.1 z) (Filter.Eventually.of_forall key)
  have hid : IsLocalDiffeomorph I I ∞ (id : M → M) :=
    (Diffeomorph.refl I M ∞).isLocalDiffeomorph
  refine ⟨h, ⟨isLocalDiffeomorph_chart true, injective_chart true, preserves_chart true⟩,
    hid.isLocalDiffeomorphOn _, injOn_id _, hj₂, ?_,
    fun x _ => Manifold.Orientation.preservesAt_id o x, ?_, ?_, ?_, ?_⟩
  · intro y hy y' hy' hyy'
    obtain ⟨z, rfl⟩ := hr.superset hy
    obtain ⟨z', rfl⟩ := hr.superset hy'
    rw [key, key] at hyy'
    rw [h.2.1 hyy']
  · intro y hy
    obtain ⟨z, rfl⟩ := hr.superset hy
    have hcomp : (Manifold.Orientation.euclidean 3).PreservesAt (-o)
        ((i ∘ Function.invFun (chart false)) ∘ chart false) z := by
      rw [show (i ∘ Function.invFun (chart false)) ∘ chart false = i from funext key]
      exact h.2.2 z
    have := (Manifold.Orientation.PreservesAt.of_comp_right (preserves_chart false z) hcomp
      ((hj₂ ⟨_, hmem z⟩).mdifferentiableAt (by simp))
      ((isLocalDiffeomorph_chart false z).mdifferentiableAt (by simp))).neg
    simpa [Manifold.Orientation.neg_neg] using this
  · refine eq_univ_of_forall fun x => ?_
    by_cases hx : x = i 0
    · exact Or.inr ⟨chart false 0, hmem 0, by rw [key, hx]⟩
    · exact Or.inl ⟨x, hx, rfl⟩
  · rw [image_id, image_id]
    ext x
    constructor
    · rintro ⟨hx, y, hy, rfl⟩
      obtain ⟨z, rfl⟩ := hr.superset hy
      rw [key] at hx ⊢
      exact ⟨z, fun hz => hx (by rw [mem_singleton_iff.1 hz]; exact mem_singleton _), rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨fun h' => hz (h.2.1 h'), chart false z, hmem z, key z⟩
  · intro x hx
    have hx' : EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 x ≠ 0 := by
      simpa [EuclideanGeometry.inversion_eq_center'] using hx
    rw [chart_eq_chart_not_inversion true hx', EuclideanGeometry.inversion_inversion _ one_ne_zero]
    exact (key x).symm

end Unit

end Published5.IsSphereSum
