/-
The components of the boundary of the thickened torus.
-/
import Canon.Lemmas.TopManifold.Boundary
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# The ends of the thickened torus

* `Manifold3.ThickenedTorusEnds.connectedComponentIn_boundary_thickenedTorus`: the components of
  the boundary of `T² × [0, 1]` are the two ends.
* `Manifold3.ThickenedTorusEnds.endHomeomorph`: each end is a torus.
-/

namespace Manifold3

open Set Topology TopManifold

noncomputable section

namespace ThickenedTorusEnds

/-- The ends of the thickened torus are the components of its boundary. -/
theorem connectedComponentIn_boundary_thickenedTorus (q : Circle × Circle) {a : unitInterval}
    (ha : a = 0 ∨ a = 1) :
    connectedComponentIn (boundary 3 ((Circle × Circle) × unitInterval)) (q, a) = {p : (Circle ×
        Circle) × unitInterval | p.2 = a} := by
  have hsub : {p : (Circle × Circle) × unitInterval | p.2 = a} ⊆ boundary 3 ((Circle × Circle) ×
      unitInterval) := by
    rintro p (rfl : p.2 = a)
    rw [boundary_torus_prod_unitInterval]
    exact ha
  have hmem : (q, a) ∈ boundary 3 ((Circle × Circle) × unitInterval) := hsub rfl
  refine Subset.antisymm ?_ ?_
  · have hc := (isPreconnected_connectedComponentIn (F := boundary 3 ((Circle × Circle) ×
      unitInterval)) (x := (q, a))).image _
      ((continuous_subtype_val.comp continuous_snd).continuousOn : ContinuousOn
        (fun p : ((Circle × Circle) × unitInterval) => (p.2 : ℝ)) _)
    intro p hp
    have hp' := connectedComponentIn_subset _ _ hp
    rw [boundary_torus_prod_unitInterval] at hp'
    by_contra hne
    have hval : ((p.2 : ℝ) = 0 ∧ (a : ℝ) = 1) ∨ ((p.2 : ℝ) = 1 ∧ (a : ℝ) = 0) := by
      rcases ha with rfl | rfl <;> rcases hp' with h | h
      · exact absurd h hne
      · exact Or.inr ⟨by rw [h]; rfl, rfl⟩
      · exact Or.inl ⟨by rw [h]; rfl, rfl⟩
      · exact absurd h hne
    have hp'' := mem_image_of_mem (fun p : ((Circle × Circle) × unitInterval) => (p.2 : ℝ)) hp
    have hq := mem_image_of_mem (fun p : ((Circle × Circle) × unitInterval) => (p.2 : ℝ))
        (mem_connectedComponentIn hmem)
    have hhalf : (1 / 2 : ℝ) ∈ (fun p : ((Circle × Circle) × unitInterval) => (p.2 : ℝ)) ''
        connectedComponentIn (boundary 3 ((Circle × Circle) × unitInterval)) (q, a) := by
      rcases hval with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hc.Icc_subset hp'' hq ⟨by simp only [h1]; norm_num, by simp only [h2]; norm_num⟩
      · exact hc.Icc_subset hq hp'' ⟨by simp only [h2]; norm_num, by simp only [h1]; norm_num⟩
    obtain ⟨r, hr, hr2⟩ := hhalf
    have hr' := connectedComponentIn_subset _ _ hr
    rw [boundary_torus_prod_unitInterval] at hr'
    rcases hr' with h | h <;> simp [h] at hr2
  · have himg : {p : (Circle × Circle) × unitInterval | p.2 = a} = range fun r : Circle × Circle
      => (r, a) := by
      ext p
      exact ⟨fun h => ⟨p.1, Prod.ext rfl (Eq.symm h)⟩, by rintro ⟨r, rfl⟩; rfl⟩
    refine IsPreconnected.subset_connectedComponentIn ?_ rfl hsub
    rw [himg]
    exact (isConnected_range (by fun_prop)).isPreconnected

/-- An end of the thickened torus is a torus. -/
def endHomeomorph (a : unitInterval) : {p : (Circle × Circle) × unitInterval | p.2 = a} ≃ₜ Circle
    × Circle where
  toFun p := p.1.1
  invFun q := ⟨(q, a), rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl p.2.symm)
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end ThickenedTorusEnds

end

end Manifold3
