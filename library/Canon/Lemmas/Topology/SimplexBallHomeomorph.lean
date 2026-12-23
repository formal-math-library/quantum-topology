/-
The standard simplex is homeomorphic to a closed ball, and its boundary to a sphere.
-/
import Canon.Lemmas.Topology.SimplexBall
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Homeomorphisms from the standard simplex to the ball

Consequences of `SimplexBall.exists_map_closedBall`, stated as homeomorphisms: the standard
`n`-simplex is homeomorphic to the closed unit ball of `ℝⁿ`, and the set of its points with a
vanishing coordinate is homeomorphic to the unit sphere.
-/

open Set Metric Topology

namespace SimplexBall

/-- The standard `n`-simplex is homeomorphic to the closed unit ball of `ℝⁿ`. -/
theorem nonempty_homeomorph_closedBall (n : ℕ) :
    Nonempty (stdSimplex ℝ (Fin (n + 1)) ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  obtain ⟨φ, hc, hi, hr, -⟩ := exists_map_closedBall n
  have hcpt : CompactSpace (stdSimplex ℝ (Fin (n + 1))) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ _)
  have he : IsEmbedding φ := (hc.isClosedEmbedding hi).isEmbedding
  exact ⟨he.toHomeomorph.trans (Homeomorph.setCongr hr)⟩

/-- The boundary of the standard `(n + 1)`-simplex, the set of its points with at least one
vanishing coordinate, is homeomorphic to the unit sphere of `ℝⁿ⁺¹`. -/
theorem nonempty_homeomorph_sphere (n : ℕ) :
    Nonempty ({x : Fin (n + 2) → ℝ | x ∈ stdSimplex ℝ (Fin (n + 2)) ∧ ∃ j, x j = 0} ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  obtain ⟨φ, hc, hi, hr, hb⟩ := exists_map_closedBall (n + 1)
  have hcl : IsClosed {x : Fin (n + 2) → ℝ | x ∈ stdSimplex ℝ (Fin (n + 2)) ∧ ∃ j, x j = 0} := by
    have : {x : Fin (n + 2) → ℝ | x ∈ stdSimplex ℝ (Fin (n + 2)) ∧ ∃ j, x j = 0} =
        stdSimplex ℝ (Fin (n + 2)) ∩ ⋃ j, {x : Fin (n + 2) → ℝ | x j = 0} := by
      ext x
      simp
    rw [this]
    exact (isClosed_stdSimplex ℝ _).inter
      (isClosed_iUnion_of_finite fun j => isClosed_eq (continuous_apply j) continuous_const)
  have hcpt : CompactSpace
      {x : Fin (n + 2) → ℝ | x ∈ stdSimplex ℝ (Fin (n + 2)) ∧ ∃ j, x j = 0} :=
    isCompact_iff_compactSpace.1
      ((isCompact_stdSimplex ℝ _).of_isClosed_subset hcl fun x hx => hx.1)
  let ψ : {x : Fin (n + 2) → ℝ | x ∈ stdSimplex ℝ (Fin (n + 2)) ∧ ∃ j, x j = 0} →
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := fun x =>
    ⟨φ ⟨x.1, x.2.1⟩, by
      rw [mem_sphere_zero_iff_norm]
      exact (hb ⟨x.1, x.2.1⟩).2 x.2.2⟩
  have hψc : Continuous ψ :=
    Continuous.subtype_mk (hc.comp (Continuous.subtype_mk continuous_subtype_val _)) _
  have hψi : Function.Injective ψ := by
    intro x y hxy
    have h1 : φ ⟨x.1, x.2.1⟩ = φ ⟨y.1, y.2.1⟩ := congrArg Subtype.val hxy
    have h2 : (⟨x.1, x.2.1⟩ : stdSimplex ℝ (Fin (n + 2))) = ⟨y.1, y.2.1⟩ := hi h1
    have h3 : x.1 = y.1 := congrArg (fun z : stdSimplex ℝ (Fin (n + 2)) => z.1) h2
    exact Subtype.ext h3
  have hψs : Function.Surjective ψ := by
    rintro ⟨y, hy⟩
    have hy' : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := sphere_subset_closedBall hy
    rw [← hr] at hy'
    obtain ⟨x, rfl⟩ := hy'
    rw [mem_sphere_zero_iff_norm] at hy
    exact ⟨⟨x.1, x.2, (hb x).1 hy⟩, rfl⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ ⟨hψi, hψs⟩) hψc⟩

end SimplexBall
