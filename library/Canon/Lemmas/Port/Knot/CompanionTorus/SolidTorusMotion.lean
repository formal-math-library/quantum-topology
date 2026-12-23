import Canon.Lemmas.Port.Manifold.Disc
import Canon.Lemmas.Port.Manifold.Isotopy
import Canon.Lemmas.Port.Manifold.SolidTorus.Extension

/-!
# Motions of the solid torus

Three isotopies of the solid torus to the identity: a translation in each disc, which carries the
core to the graph of any map of the circle into the open disc; a shrink along the radii, which
halves a given smaller solid torus; and an isotopy of the torus spread over a collar of the
boundary.

## Main results

* `Port.areAmbientIsotopic_core_graph`
* `Port.exists_areIsotopic_halve`
* `Port.exists_areIsotopic_collarMotion`
-/

noncomputable section

open Set Metric Topology Function
open scoped unitInterval

namespace Port

open Manifold.CollaredDisc (direction coe_direction)

/-- A continuous family of bijections of a compact Hausdorff space that starts at the identity
ends at a homeomorphism isotopic to the identity. -/
theorem exists_areIsotopic_of_bijective {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {G : I × X → X} (hG : Continuous G) (hb : ∀ t, Bijective fun x => G (t, x))
    (h0 : ∀ x, G (0, x) = x) :
    ∃ h : X ≃ₜ X, AreIsotopic (Homeomorph.refl X) h ∧ ∀ x, h x = G (1, x) := by
  let m : I × X → I × X := fun p => (p.1, G p)
  have hm : Bijective m := by
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · obtain ⟨t, x⟩ := p
      obtain ⟨t', y⟩ := q
      obtain ⟨rfl, h2⟩ := Prod.mk.inj h
      rw [(hb t).1 h2]
    · obtain ⟨x, hx⟩ := (hb q.1).2 q.2
      exact ⟨(q.1, x), Prod.ext rfl hx⟩
  let F : I × X ≃ₜ I × X :=
    (continuous_fst.prodMk hG).homeoOfEquivCompactToT2 (f := Equiv.ofBijective m hm)
  let h : X ≃ₜ X := (hG.comp (Continuous.prodMk_right (1 : I))).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (hb 1))
  exact ⟨h, ⟨F, fun p => rfl, fun x => Prod.ext rfl (h0 x), fun x => rfl⟩, fun x => rfl⟩

namespace SolidTorus

/-- The polar radius of a point of the solid torus. -/
def radius (p : SolidTorus) : I :=
  ⟨‖(p.2 : ℂ)‖, norm_nonneg _, mem_closedBall_zero_iff.1 p.2.2⟩

end SolidTorus

open SolidTorus

end Port

end
