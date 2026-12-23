/-
The pieces of a gluing along an empty seam.
-/
import Canon.Lemmas.Manifold.Integral.PreservesPullback
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.Geometry

/-!
# The pieces of a disjoint union

The two pieces are complementary open subsets of the union, and integrals over the union and over
its boundary are sums of those over the pieces and their boundaries.

## Main results

* `QuantisationTheory.BVBFV.Union.forall_pieces`: a point of the union is one of a piece.
* `QuantisationTheory.BVBFV.Union.integral_eq_add`, `QuantisationTheory.BVBFV.Union.integral_boundary_eq_add`.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Set Function
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P) [IsEmpty G.S]

/-- The first piece is an open subset. -/
theorem isLocalDiffeomorph_left :
    IsLocalDiffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ (G.fold ∘ Sum.inl) := fun _ =>
  isLocalDiffeomorphAt_comp_inl_iff.2 (isLocalDiffeomorph_fold G _)

/-- The second piece is an open subset. -/
theorem isLocalDiffeomorph_right :
    IsLocalDiffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ (G.fold ∘ Sum.inr) := fun _ =>
  isLocalDiffeomorphAt_comp_inr_iff.2 (isLocalDiffeomorph_fold G _)

/-- The first piece lies injectively. -/
theorem injective_left : Injective (G.fold ∘ Sum.inl) :=
  (bijective_fold G).1.comp Sum.inl_injective

/-- The second piece lies injectively. -/
theorem injective_right : Injective (G.fold ∘ Sum.inr) :=
  (bijective_fold G).1.comp Sum.inr_injective

/-- The pieces are disjoint. -/
theorem left_ne_right (a : P₁.M) (b : P₂.M) : (G.fold ∘ Sum.inl) a ≠ (G.fold ∘ Sum.inr) b :=
  fun h => by simpa using (bijective_fold G).1 h

omit [IsEmpty G.S] in
/-- **A point of the union is one of a piece.** -/
theorem forall_pieces {p : P.M → Prop} :
    (∀ x, p x) ↔ (∀ a, p ((G.fold ∘ Sum.inl) a)) ∧ ∀ b, p ((G.fold ∘ Sum.inr) b) := by
  refine ⟨fun h => ⟨fun a => h _, fun b => h _⟩, fun h x => ?_⟩
  obtain ⟨z, rfl⟩ := G.isCutAlong.2.2.2.2.2.1.2.2.1 x
  rcases z with a | b
  exacts [h.1 a, h.2 b]

/-- The differential of the first inclusion is bijective. -/
theorem bijective_mfderiv_left (x : P₁.M) :
    Bijective (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) x) :=
  ((isLocalDiffeomorph_left G x).mfderivToContinuousLinearEquiv (by simp)).bijective

/-- The differential of the second inclusion is bijective. -/
theorem bijective_mfderiv_right (x : P₂.M) :
    Bijective (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) x) :=
  ((isLocalDiffeomorph_right G x).mfderivToContinuousLinearEquiv (by simp)).bijective

omit [IsEmpty G.S] in
/-- An integral over the union is the sum of those over the pieces. -/
theorem integral_eq_add {k : ℕ} {α : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin k]→L[ℝ] ℝ}
    (hα : Manifold.IsSmoothForm (𝓡∂ (n + 1)) α) :
    Manifold.integral (𝓡∂ (n + 1)) P.orientation α =
      Manifold.integral (𝓡∂ (n + 1)) P₁.orientation
          (Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α) +
        Manifold.integral (𝓡∂ (n + 1)) P₂.orientation
          (Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α) := by
  have hd : MDifferentiable (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) G.fold :=
    G.contMDiff_fold.mdifferentiable (by simp)
  rw [← G.isCutAlong.integral_pullback (o' := P₁.orientation.sum P₂.orientation)
      (fun x _ => G.preserves_fold x) hα,
    Manifold.integral_sum_pullback _ _ (hα.pullback G.contMDiff_fold).continuousInCharts,
    ← Manifold.pullback_comp hd (ContMDiff.inl.mdifferentiable (n := ∞) (by simp)),
    ← Manifold.pullback_comp hd (ContMDiff.inr.mdifferentiable (n := ∞) (by simp))]

/-- An integral over the boundary of the union is the sum of those over the boundaries of the
pieces. -/
theorem integral_boundary_eq_add {k : ℕ} {β : (z : P.N) → TangentSpace (𝓡 n) z [⋀^Fin k]→L[ℝ] ℝ}
    (hβ : Manifold.IsSmoothForm (𝓡 n) β) :
    Manifold.integral (𝓡 n) P.boundaryOrientation β =
      Manifold.integral (𝓡 n) P₁.boundaryOrientation
          (Manifold.pullback (𝓡 n) (𝓡 n) (boundaryLeft G) β) +
        Manifold.integral (𝓡 n) P₂.boundaryOrientation
          (Manifold.pullback (𝓡 n) (𝓡 n) (boundaryRight G) β) := by
  set Φ := outerDiffeomorph G
  have hd : MDifferentiable (𝓡 n) (𝓡 n) Φ.symm := Φ.symm.mdifferentiable (by simp)
  set β' := Manifold.pullback (𝓡 n) (𝓡 n) Φ.symm β with hβ'
  have hs : Manifold.IsSmoothForm (𝓡 n) β' := hβ.pullback Φ.symm.contMDiff
  have e : Manifold.pullback (𝓡 n) (𝓡 n) Φ β' = β := by
    rw [hβ', ← Manifold.pullback_comp hd (Φ.mdifferentiable (by simp)),
      show ⇑Φ.symm ∘ ⇑Φ = id from funext Φ.symm_apply_apply]
    exact Manifold.pullback_id _
  conv_lhs => rw [← e]
  rw [Manifold.integral_pullback_of_preserves (by simp) Φ
      (o' := P₁.boundaryOrientation.sum P₂.boundaryOrientation) G.preserves_outer hs,
    Manifold.integral_sum_pullback _ _ hs.continuousInCharts, hβ',
    ← Manifold.pullback_comp hd (ContMDiff.inl.mdifferentiable (n := ∞) (by simp)),
    ← Manifold.pullback_comp hd (ContMDiff.inr.mdifferentiable (n := ∞) (by simp))]
  rfl

end QuantisationTheory.BVBFV.Union
