/-
Tubes of smooth links of the 3-sphere as open solid tori.
-/
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.TubeProduct
import Canon.Lemmas.Knot.SphereTube
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Smooth tubes as open solid tori

A tube of a smooth link is an open embedding of one copy of `S¹ × ℂ` for each component, with the
link as the cores and the open tube of the link as the open unit tubes.

* `Manifold3.exists_openTubes_of_tube`
-/

open scoped Manifold
open Set Topology Metric

namespace Manifold3

/-- A tube of a smooth link gives open solid tori around it with the same open unit tubes. -/
theorem exists_openTubes_of_tube {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
    (T : Knot.Tube L) : ∃ ν : Fin n × (Circle × ℂ) → M, IsOpenEmbedding ν ∧
      ν '' {p | p.2.2 = 0} = L.carrier ∧ ν '' {p | ‖p.2.2‖ < 1} = T.openTube := by
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  let c : Circle ≃ₜ AddCircle (2 * Real.pi) := (AddCircle.homeomorphCircle hπ).symm
  let ν : Fin n × (Circle × ℂ) → M := fun p => T.circleMap p.1 (c p.2.1, p.2.2)
  have hslice : ∀ i, IsOpenEmbedding fun p : Circle × ℂ => ν (i, p) := fun i =>
    (T.isOpenEmbedding_circleMap i).comp
      (c.prodCongr (Homeomorph.refl ℂ)).isOpenEmbedding
  have himage : ∀ (S : Set ℂ) i, (fun p : Circle × ℂ => ν (i, p)) '' (univ ×ˢ S) =
      T i '' (univ ×ˢ S) := by
    intro S i
    ext y
    constructor
    · rintro ⟨⟨u, w⟩, ⟨-, hw⟩, rfl⟩
      obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (c u)
      exact ⟨(t, w), ⟨trivial, hw⟩, (congrArg (fun a => T.circleMap i (a, w)) ht :)⟩
    · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
      refine ⟨(c.symm t, w), ⟨trivial, hw⟩, ?_⟩
      show T.circleMap i (c (c.symm t), w) = _
      rw [c.apply_symm_apply]
      rfl
  have hsplit : ∀ S : Set ℂ, ν '' {p | p.2.2 ∈ S} = ⋃ i, T i '' (univ ×ˢ S) := by
    intro S
    ext y
    simp only [mem_iUnion, ← himage]
    constructor
    · rintro ⟨⟨i, p⟩, hp, rfl⟩
      exact ⟨i, p, ⟨trivial, hp⟩, rfl⟩
    · rintro ⟨i, p, ⟨-, hp⟩, rfl⟩
      exact ⟨(i, p), hp, rfl⟩
  refine ⟨ν, IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_prod_of_discrete_left.2 fun i => (hslice i).continuous) ?_ ?_, ?_, ?_⟩
  · rintro ⟨i, u, w⟩ ⟨j, u', w'⟩ h
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (c u)
    obtain ⟨t', ht'⟩ := QuotientAddGroup.mk_surjective (c u')
    obtain ⟨rfl, -⟩ := T.apply_eq_iff.1 (show T i (t, w) = T j (t', w') by
      simpa [ν, ← ht, ← ht'] using h)
    exact congrArg (Prod.mk i) ((hslice i).injective h)
  · intro U hU
    have : ν '' U = ⋃ i, (fun p => ν (i, p)) '' (Prod.mk i ⁻¹' U) := by
      ext y
      simp only [mem_image, mem_iUnion]
      exact ⟨fun ⟨⟨i, p⟩, h, h'⟩ => ⟨i, p, h, h'⟩, fun ⟨i, p, h, h'⟩ => ⟨(i, p), h, h'⟩⟩
    rw [this]
    exact isOpen_iUnion fun i =>
      (hslice i).isOpenMap _ (hU.preimage (continuous_const.prodMk continuous_id))
  · refine (hsplit {0}).trans ?_
    ext y
    simp only [Knot.Link.carrier, mem_iUnion, mem_range, mem_image]
    constructor
    · rintro ⟨i, ⟨t, w⟩, ⟨-, rfl⟩, rfl⟩
      exact ⟨i, t, (T.core i t).symm⟩
    · rintro ⟨i, t, rfl⟩
      exact ⟨i, (t, 0), ⟨trivial, rfl⟩, T.core i t⟩
  · rw [show {p : Fin n × (Circle × ℂ) | ‖p.2.2‖ < 1} = {p | p.2.2 ∈ ball (0 : ℂ) 1} from
      Set.ext fun p => mem_ball_zero_iff.symm]
    exact hsplit _

/-- The great circle of the 3-sphere with open solid torus around it. -/
theorem exists_openTube_greatCircle :
    ∃ ν : Fin 1 × (Circle × ℂ) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, IsOpenEmbedding ν ∧
      ν '' {p | p.2.2 = 0} = Knot.SphereTube.greatCircle.carrier ∧
      ν '' {p | ‖p.2.2‖ < 1} = (Knot.SphereTube.tube 0).openTube :=
  exists_openTubes_of_tube (Knot.SphereTube.tube 0)

end Manifold3
