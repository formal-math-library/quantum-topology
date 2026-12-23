/-
The ball, two balls, the cylinder and the solid torus as compact orientable 3-manifolds.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.TangleExterior
import Canon.Lemmas.TopManifold.EuclideanOrientationPair
import Canon.Lemmas.TopManifold.SubmanifoldBasic
import Mathlib.Analysis.Complex.Circle

/-!
# Compact orientable model manifolds

Each of these manifolds injects into `ℝ³`, so it is orientable.

## Main statements

* `Manifold3.CompactOrientableModels.of_homeomorph_ball`, `two_balls`, `cylinder`, `solidTorus`:
  each is compact, a topological 3-manifold and orientable.
-/

namespace Manifold3.CompactOrientableModels

open Metric Set

/-- A 3-manifold that injects continuously into `ℝ³` is orientable. -/
theorem nonempty_orientation_of_injective_euclidean {X : Type} [TopologicalSpace X]
    (hX : TopManifold.IsTopologicalManifold 3 X) {i : X → EuclideanSpace ℝ (Fin 3)}
    (hi : Continuous i) (hinj : Function.Injective i) :
    Nonempty (TopManifold.Orientation 3 X) :=
  FiniteTypeFoundations.nonempty_orientation_of_injective hX
    TopManifold.isTopologicalManifold_euclideanSpace
    (TopManifold.exists_opposite_euclidean_orientations 3).choose hi hinj

/-- A space homeomorphic to the closed 3-ball is a compact orientable 3-manifold. -/
theorem of_homeomorph_ball {X : Type} [TopologicalSpace X]
    (e : X ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    CompactSpace X ∧ TopManifold.IsTopologicalManifold 3 X ∧
      Nonempty (TopManifold.Orientation 3 X) := by
  have hX := TopManifold.isTopologicalManifold_closedBall.of_homeomorph e.symm
  exact ⟨e.symm.compactSpace, hX, nonempty_orientation_of_injective_euclidean hX
    (continuous_subtype_val.comp e.continuous) (Subtype.val_injective.comp e.injective)⟩

/-- Two closed balls form a compact orientable 3-manifold. -/
theorem two_balls :
    CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊕
        closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      TopManifold.IsTopologicalManifold 3 (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊕
        closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      Nonempty (TopManifold.Orientation 3 (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊕
        closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  let B := closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1
  have hB : TopManifold.IsTopologicalManifold 3 B := TopManifold.isTopologicalManifold_closedBall
  have : Nonempty B := ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩
  have hX : TopManifold.IsTopologicalManifold 3 (B ⊕ B) := by
    refine ⟨inferInstance, inferInstance, ?_⟩
    rintro (x | x)
    · let ψ := (Topology.IsOpenEmbedding.inl.toOpenPartialHomeomorph
        (Sum.inl : B → B ⊕ B)).symm
      have hψ : ψ (Sum.inl x) = x :=
        Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ _
      have hs : Sum.inl x ∈ ψ.source := by simp [ψ]
      rcases hB.2.2 x with ⟨Φ, hΦ⟩ | ⟨h3, Φ, hΦ, h0⟩
      · exact Or.inl ⟨ψ.trans Φ, by simp [OpenPartialHomeomorph.trans_source, hψ, hΦ, hs]⟩
      · exact Or.inr ⟨h3, ψ.trans Φ, by simp [OpenPartialHomeomorph.trans_source, hψ, hΦ, hs],
          by simp [hψ, h0]⟩
    · let ψ := (Topology.IsOpenEmbedding.inr.toOpenPartialHomeomorph
        (Sum.inr : B → B ⊕ B)).symm
      have hψ : ψ (Sum.inr x) = x :=
        Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ _
      have hs : Sum.inr x ∈ ψ.source := by simp [ψ]
      rcases hB.2.2 x with ⟨Φ, hΦ⟩ | ⟨h3, Φ, hΦ, h0⟩
      · exact Or.inl ⟨ψ.trans Φ, by simp [OpenPartialHomeomorph.trans_source, hψ, hΦ, hs]⟩
      · exact Or.inr ⟨h3, ψ.trans Φ, by simp [OpenPartialHomeomorph.trans_source, hψ, hΦ, hs],
          by simp [hψ, h0]⟩
  let v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 3
  refine ⟨inferInstance, hX, nonempty_orientation_of_injective_euclidean hX
    (i := Sum.elim (fun x : B => (x : EuclideanSpace ℝ (Fin 3))) fun x : B =>
      (x : EuclideanSpace ℝ (Fin 3)) + v) (by fun_prop) ?_⟩
  have hv : ‖v‖ = 3 := by simp [v]
  have hne : ∀ x y : B, (x : EuclideanSpace ℝ (Fin 3)) ≠ y + v := fun x y h => by
    have hx := mem_closedBall_zero_iff.1 x.2
    have hy := mem_closedBall_zero_iff.1 y.2
    have : v = (x : EuclideanSpace ℝ (Fin 3)) - y := by rw [h, add_sub_cancel_left]
    linarith [norm_sub_le (x : EuclideanSpace ℝ (Fin 3)) y, congrArg norm this]
  rintro (x | x) (y | y) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
  · exact congrArg Sum.inl (Subtype.ext h)
  · exact absurd h (hne x y)
  · exact absurd h.symm (hne y x)
  · exact congrArg Sum.inr (Subtype.ext (add_right_cancel h))

/-- The cylinder on a disc is a compact orientable 3-manifold, being a ball. -/
theorem cylinder :
    CompactSpace (closedBall (0 : ℂ) 1 × unitInterval) ∧
      TopManifold.IsTopologicalManifold 3 (closedBall (0 : ℂ) 1 × unitInterval) ∧
      Nonempty (TopManifold.Orientation 3 (closedBall (0 : ℂ) 1 × unitInterval)) := by
  obtain ⟨e, -⟩ := Convex.exists_homeomorph_of_finrank_eq
    (show Module.finrank ℝ (ℂ × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) by simp)
    ((convex_closedBall (0 : ℂ) 1).prod (convex_Icc (0 : ℝ) 1))
    ((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc)
    (by
      rw [interior_prod_eq, interior_Icc]
      exact ⟨(0, 1 / 2), ball_subset_interior_closedBall (mem_ball_self one_pos),
        by constructor <;> norm_num⟩)
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) (isCompact_closedBall _ _)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩
  exact of_homeomorph_ball ((Homeomorph.Set.prod _ _).symm.trans e)

/-- The solid torus is a compact orientable 3-manifold. -/
theorem solidTorus :
    CompactSpace (closedBall (0 : ℂ) 1 × Circle) ∧
      TopManifold.IsTopologicalManifold 3 (closedBall (0 : ℂ) 1 × Circle) ∧
      Nonempty (TopManifold.Orientation 3 (closedBall (0 : ℂ) 1 × Circle)) := by
  refine ⟨inferInstance, TopManifold.isTopologicalManifold_solidTorus, ?_⟩
  let L : (ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  refine nonempty_orientation_of_injective_euclidean TopManifold.isTopologicalManifold_solidTorus
    (i := fun p => L ((((p.1 : ℂ).re + 2 : ℝ) : ℂ) * (p.2 : ℂ), (p.1 : ℂ).im))
    (by fun_prop) ?_
  rintro ⟨a, z⟩ ⟨b, w⟩ h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (L.injective h)
  have hpos : ∀ c : closedBall (0 : ℂ) 1, 0 < (c : ℂ).re + 2 := fun c => by
    linarith [(abs_le.1 ((Complex.abs_re_le_norm (c : ℂ)).trans
      (mem_closedBall_zero_iff.1 c.2))).1]
  have hr : (a : ℂ).re + 2 = (b : ℂ).re + 2 := by
    have := congrArg norm h1
    simpa only [norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hpos a), abs_of_pos (hpos b), mul_one] using this
  simp only [hr] at h1
  have hz : (z : ℂ) = w := mul_left_cancel₀ (by exact_mod_cast (hpos b).ne') h1
  exact Prod.ext (Subtype.ext (Complex.ext (by linarith) h2)) (Subtype.ext hz)

end Manifold3.CompactOrientableModels
