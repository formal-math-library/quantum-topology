/-
The sign cochain of real projective three-space is the cochain of its double cover.
-/
import Canon.Lemmas.Manifold3.ProjectiveLinking
import Canon.Published3.Topology.DoubleCoverCochain

/-!
# The sign cochain of real projective three-space

A vector of Euclidean four-space is positive when its first non-zero coordinate is.  Over every
point of real projective three-space lies one positive point of the sphere.  The sign cochain
compares the signs of the ends of a lifted edge; so it is the cochain of the double cover for the
positive points, with the values `0` and `1` of the integers in place of the classes modulo two.

## Main results

* `Published3.Links.SignCochain.signCochain_eq`
-/

open Manifold3 Metric CategoryTheory Simplicial AlgebraicTopology

namespace Published3.Links.SignCochain

/-- Over every point of real projective three-space lies a positive point of the sphere. -/
theorem exists_isLexPos (x : SphereQuotient Quaternion.signSubgroup) :
    ∃ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      projectiveCover y = x ∧ IsLexPos (y : EuclideanSpace ℝ (Fin 4)) := by
  obtain ⟨y, rfl⟩ := projectiveCover_surjective x
  by_cases hy : IsLexPos (y : EuclideanSpace ℝ (Fin 4))
  · exact ⟨y, rfl, hy⟩
  · exact ⟨-y, projectiveCover_neg y, (isLexPos_neg_iff (ne_zero_of_mem_unit_sphere y)).2 hy⟩

/-- Positive points of the sphere over the same point of projective space are equal. -/
theorem eq_of_isLexPos {y z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : projectiveCover y = projectiveCover z) (hy : IsLexPos (y : EuclideanSpace ℝ (Fin 4)))
    (hz : IsLexPos (z : EuclideanSpace ℝ (Fin 4))) : y = z := by
  rcases projectiveCover_eq_iff.1 h with rfl | rfl
  · rfl
  · exact absurd hy ((isLexPos_neg_iff (ne_zero_of_mem_unit_sphere y)).1 hz)

/-- **The sign cochain** of real projective three-space is the cochain of its double cover by the
sphere for the choice of the positive point over every point, lifted to the integers `0` and `1`. -/
theorem signCochain_eq : ∃ s : SphereQuotient Quaternion.signSubgroup →
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
    (∀ x, projectiveCover (s x) = x ∧ IsLexPos (s x : EuclideanSpace ℝ (Fin 4))) ∧
      signCochain = fun σ => ((Published3.doubleCoverCochain projectiveCover s σ).val : ℤ) := by
  choose s hs hpos using exists_isLexPos
  refine ⟨s, fun x => ⟨hs x, hpos x⟩, funext fun σ => ?_⟩
  let h := stdSimplexHomeomorphUnitInterval
  have h0 : h.symm 0 = stdSimplex.vertex 0 := h.symm_apply_eq.2 rfl
  have h1 : h.symm 1 = stdSimplex.vertex 1 := h.symm_apply_eq.2 rfl
  have hedge : ∀ t, singularEdge σ t = SingularSimplex.toMap σ (h.symm t) := fun t => rfl
  rw [Published3.doubleCoverCochain]
  split_ifs with hl
  · obtain ⟨l, hl, hl0, hl1⟩ := hl
    rw [Manifold3.signCochain_eq σ (l.comp h) (ContinuousMap.ext fun t =>
      (hl (h t)).trans ((hedge _).trans (by rw [h.symm_apply_apply]))), edgeSign, if_pos,
      ZMod.val_zero, Nat.cast_zero]
    refine iff_of_true ?_ ?_
    · show IsLexPos (l 0 : EuclideanSpace ℝ (Fin 4))
      exact hl0 ▸ hpos _
    · show IsLexPos (l 1 : EuclideanSpace ℝ (Fin 4))
      exact hl1 ▸ hpos _
  · obtain ⟨g, hg⟩ := exists_lift_simplex (SingularSimplex.toMap σ)
    rw [Manifold3.signCochain_eq σ g hg, edgeSign, if_neg, ZMod.val_one, Nat.cast_one]
    have hcomp : ∀ t, projectiveCover (g (h.symm t)) = singularEdge σ t := fun t =>
      congrArg (fun k => k (h.symm t)) hg
    have key : ∀ l : C(unitInterval, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        (∀ t, projectiveCover (l t) = singularEdge σ t) →
        IsLexPos (l 0 : EuclideanSpace ℝ (Fin 4)) → ¬IsLexPos (l 1 : EuclideanSpace ℝ (Fin 4)) :=
      fun l hl' hl0 hl1 => hl ⟨l, hl', eq_of_isLexPos ((hl' 0).trans (hs _).symm) hl0 (hpos _),
        eq_of_isLexPos ((hl' 1).trans (hs _).symm) hl1 (hpos _)⟩
    have hneg := fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      isLexPos_neg_iff (ne_zero_of_mem_unit_sphere y)
    have h2 := key ⟨fun t => g (h.symm t), by fun_prop⟩ hcomp
    have h3 := key ⟨fun t => -g (h.symm t), by fun_prop⟩ fun t =>
      (projectiveCover_neg _).trans (hcomp t)
    simp only [ContinuousMap.coe_mk, h0, h1, coe_neg_sphere, hneg] at h2 h3
    unfold vertexPos
    tauto

end Published3.Links.SignCochain
