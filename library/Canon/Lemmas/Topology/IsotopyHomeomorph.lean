/-
Isotopies carried by a homeomorphism.
-/
import Canon.Topology.IsotopyClasses

/-!
# Isotopies and homeomorphisms

A homeomorphism of two spaces carries isotopies through a group of self-homeomorphisms of the one to
isotopies through a group of the other.

## Main results

* `Homeomorph.IsotopicThrough.conj_homeomorph`.
-/

/-- Isotopies through a group are carried by a homeomorphism. -/
theorem Homeomorph.IsotopicThrough.conj_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {G : Subgroup (X ≃ₜ X)} {G' : Subgroup (Y ≃ₜ Y)} (e : X ≃ₜ Y)
    (hG : ∀ k ∈ G, e.symm.trans (k.trans e) ∈ G') {f g : X ≃ₜ X}
    (h : Homeomorph.IsotopicThrough G f g) :
    Homeomorph.IsotopicThrough G' (e.symm.trans (f.trans e)) (e.symm.trans (g.trans e)) := by
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 h
  refine Homeomorph.isotopicThrough_iff.2 ⟨⟨fun p => e (F (p.1, e.symm p.2)), by fun_prop⟩,
    fun y => by simp [h0], fun y => by simp [h1], fun t => ?_⟩
  obtain ⟨k, hk, hkF⟩ := hF t
  exact ⟨_, hG k hk, fun y => by simp [hkF]⟩
