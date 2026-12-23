import Canon.Lemmas.Links3.Proofs.Seifert.SeifertGroup
import Canon.Manifold3.SeifertInvariants.Proofs.Spherical

/-!
# The group of a Seifert symbol

`NormalSurfaces.SeifertClass.HasGroup I G` says that the group `G` has the standard presentation
with the invariants of the symbol `I`, the pairs being listed in some order. This is the official
group `Published3.Seifert.SeifertGroup`.

## Main result

* `Published3.Links.SeifertPresentation.hasGroup_iff`: the two presentations are of one group.
-/

open NormalSurfaces.SeifertClass

namespace Published3.Links.SeifertPresentation

/-- **The group of a symbol** is the official group of a Seifert fibre space with its invariants. -/
theorem hasGroup_iff {I : Manifold3.SeifertSymbol} {G : Type*} [Group G] :
    HasGroup I G ↔ ∃ (r : ℕ) (p : Fin r → ℕ × ℤ), I.pairs = Finset.univ.val.map p ∧
      Nonempty (Seifert.SeifertGroup I.orientableBase I.genus I.b p ≃* G) := by
  constructor
  · rintro ⟨r, α, β, hp, ⟨f⟩⟩
    exact ⟨r, fun i => (α i, β i), hp, ⟨(seifertGroupEquiv ..).symm.trans f⟩⟩
  · rintro ⟨r, p, hp, ⟨f⟩⟩
    exact ⟨r, fun i => (p i).1, fun i => (p i).2, hp, ⟨(seifertGroupEquiv ..).trans f⟩⟩

end Published3.Links.SeifertPresentation
