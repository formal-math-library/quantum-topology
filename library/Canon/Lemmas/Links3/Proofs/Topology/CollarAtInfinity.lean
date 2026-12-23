/-
Ends of a space as openly embedded cylinders.
-/
import Canon.Lemmas.CassonGordon.Model.EndGluing
import Canon.Published3.Topology.CollarAtInfinity

/-!
# Collars at infinity

The ends `CassonGordon.IsCylinderEnd` along which the proofs glue spaces are the official collars at
infinity.

## Main results

* `Published3.Links.CollarAtInfinity.isCylinderEnd_iff`
-/

open Set

namespace Published3.Links.CollarAtInfinity

variable {L M : Type} [TopologicalSpace L] [TopologicalSpace M]

/-- **Collars at infinity.**  A map is an end in the proofs exactly when it is a collar at
infinity. -/
theorem isCylinderEnd_iff (e : L × ℝ → M) :
    CassonGordon.IsCylinderEnd e ↔ IsCollarAtInfinity e := by
  have h : ∀ S : Set ℝ, (univ : Set L) ×ˢ S = {p | p.2 ∈ S} := fun S => by
    ext
    simp
  exact ⟨fun he => ⟨he.1, fun t => h (Ici t) ▸ he.2 t, fun t => h (Ioi t) ▸ he.3 t⟩,
    fun he => ⟨he.1, fun t => (h (Ici t)).symm ▸ he.2 t, fun t => (h (Ioi t)).symm ▸ he.3 t⟩⟩

end Published3.Links.CollarAtInfinity
