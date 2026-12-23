import Canon.Lemmas.NormalSurfaces.Cocycle.Cover
import Canon.Published3.PiecewiseLinear.CocycleCover

/-!
# Edge cocycles of glued tetrahedra

`NormalSurfaces.IsEdgeCocycle` and `Published3.IsEdgeCocycle` are the same condition on the values
of a cochain on the oriented edges of glued tetrahedra, and so are the two notions of a coboundary.
The coverings that belong to a cocycle are glued from the same copies of the tetrahedra in the same
way, with the same projection and the same deck translations.
-/

open NormalSurfaces

namespace Published3.Links.EdgeCocycle

variable {τ : Type} {g : TetrahedralGluing τ}

/-- The cocycles are the same. -/
theorem isEdgeCocycle_iff {A : Type*} [AddCommGroup A] {c : τ → Fin 4 → Fin 4 → A} :
    NormalSurfaces.IsEdgeCocycle g c ↔ Published3.IsEdgeCocycle g c :=
  ⟨fun h => ⟨h.add, h.glued⟩, fun h => ⟨h.add_eq, h.glue_eq⟩⟩

/-- The coboundaries are the same. -/
theorem isExactCocycle_iff {A : Type*} [AddCommGroup A] {c : τ → Fin 4 → Fin 4 → A} :
    NormalSurfaces.IsExactCocycle g c ↔ Published3.IsExactCocycle g c :=
  Iff.rfl

variable {A : Type} [AddCommGroup A] {c : τ → Fin 4 → Fin 4 → A}
  (hc : NormalSurfaces.IsEdgeCocycle g c)

/-- The coverings are the same gluings of tetrahedra. -/
theorem cover_eq : hc.cover = (isEdgeCocycle_iff.1 hc).cover :=
  rfl

/-- The projections of the coverings are the same. -/
theorem proj_eq : hc.proj = (isEdgeCocycle_iff.1 hc).proj :=
  rfl

/-- The deck translations are the same. -/
theorem translate_eq (b : A) : hc.translate b = (isEdgeCocycle_iff.1 hc).translate b :=
  rfl

/-- The actions by deck translations are the same, the group being written multiplicatively in one
of them. -/
theorem deckAction_eq (b : Multiplicative A) (x : hc.cover.space) :
    hc.deckAction.smul b x = (isEdgeCocycle_iff.1 hc).deckAction.vadd b.toAdd x :=
  rfl

end Published3.Links.EdgeCocycle
