/-
The multiplicities of the fibration of type (1, 2) of the 3-sphere.
-/
import Canon.Lemmas.FurtherTheory.FibreMultiplicity
import Canon.Lemmas.Manifold3.SeifertInvariants.SphereOneTwo

/-!
# The multiplicities of the fibration of type (1, 2) of the 3-sphere

The core of a fibred solid torus is one fibre, so the tubes around the exceptional fibre `u = 0`
have multiplicity 2 and all the others multiplicity 1.  The solid tori are given by their
parametrisations, so that the result serves for every variant of the notion of a fibred tube.
-/

open Set Metric
open scoped Topology

namespace FurtherNotions

open Manifold3 Manifold3.SphereOneTwo

/-- The core of a fibred solid torus is the fibre of each of its points. -/
theorem image_core_eq_fibre {M : Type*} [TopologicalSpace M] {S : SeifertFibration M}
    {T : D2 × Circle → M} {p : ℤ} {α : ℕ} (hα : 0 < α)
    (hc : Setoid.comap T S.fibres = fibredSolidTorus p (α : ℤ))
    (hT : ∀ x y, S.fibres x y → x ∈ range T → y ∈ range T) {x : M}
    (hx : x ∈ T '' {a | (a.1 : ℂ) = 0}) : T '' {a | (a.1 : ℂ) = 0} = {y | S.fibres x y} := by
  obtain ⟨⟨z, w⟩, hz, rfl⟩ := hx
  obtain rfl : z = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext hz
  have h : ∀ b, S.fibres (T _) (T b) ↔ (b.1 : ℂ) = 0 := fun b =>
    (show Setoid.comap T S.fibres (_, w) b ↔ _ by rw [hc]).trans
      (fibredSolidTorus_rel_core (Int.natCast_ne_zero.2 hα.ne') w b)
  ext y
  refine ⟨?_, fun hy => ?_⟩
  · rintro ⟨b, hb, rfl⟩
    exact (h b).2 hb
  · obtain ⟨b, rfl⟩ := hT _ y hy (mem_range_self _)
    exact ⟨b, (h b).1 hy, rfl⟩

/-- In the fibration of type `(1, 2)` of the 3-sphere a fibred solid torus has multiplicity 1, or
its multiplicity is 2 and its core is the circle `u = 0`. -/
theorem multiplicity_sphereOneTwo {T : D2 × Circle → S3} {p : ℤ} {α : ℕ}
    (hemb : Topology.IsClosedEmbedding T) (hp : IsCoprime p (α : ℤ)) (hα : 0 < α)
    (hc : Setoid.comap T fibration.fibres = fibredSolidTorus p (α : ℤ))
    (hT : ∀ x y, fibration.fibres x y → x ∈ range T → y ∈ range T)
    (hn : range T ∈ 𝓝ˢ (T '' {a | (a.1 : ℂ) = 0})) :
    α = 1 ∨ α = 2 ∧ T '' {a | (a.1 : ℂ) = 0} = {x | u x = 0} := by
  have hx : T (⟨0, mem_closedBall_self zero_le_one⟩, 1) ∈ T '' {a | (a.1 : ℂ) = 0} := ⟨_, rfl, rfl⟩
  have hcore := image_core_eq_fibre hα hc hT hx
  by_cases hu : u (T (⟨0, mem_closedBall_self zero_le_one⟩, 1)) = 0
  · have h := image_core_eq_fibre two_pos comap_singularMap mem_range_singularMap_of_rel
      (mem_core_singularMap.2 hu)
    refine Or.inr ⟨(SeifertFibration.multiplicity_unique isClosedEmbedding_singularMap hemb
      isCoprime_one_left.neg_left hp comap_singularMap hc hn (h.trans hcore.symm)).symm,
      hcore.trans (h.symm.trans (Set.ext fun _ => mem_core_singularMap))⟩
  · have h := image_core_eq_fibre one_pos (comap_regularMap _ one_pos)
      (mem_range_regularMap_of_rel _ 1) (mem_core_regularMap hu)
    exact Or.inl (SeifertFibration.multiplicity_unique (isClosedEmbedding_regularMap _ one_pos) hemb
      isCoprime_one_right hp (comap_regularMap _ one_pos) hc hn (h.trans hcore.symm)).symm

end FurtherNotions
