/-
Bands between a trace curve and its twin.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.Translate
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.BandRegluing

/-!
# Bands

A band of a trace of the lift is a set of regions, whole patches, bounded by the trace curve and
the twin curve, on opposite sides of twins, that is one piece from an end to the twin and whose
translates have no end inside it and have its sides where they share an end.

## Main definitions

* `NormalSurfaces.Haken.Naming.IsTraceBand`: a band of a trace of the lift.

This file contains auxiliary definitions only.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken.Naming

variable {τ G : Type} [Group G] {g : TetrahedralGluing τ} {κ : τ × Fin 4 → G}
  {x : τ × Fin 10 → ℕ} {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)}

/-- A band of the trace `p`: regions that end at the curves of `p` and of its twin. -/
structure IsTraceBand (N : Naming g hx) (hκ : ∀ f, κ f * κ (g.partner f) = 1)
    (p : CellFlag (liftCoordinates G x) × ℕ) (U : CellFlag (liftCoordinates G x) × ℕ → Bool) :
    Prop where
  /-- A patch is in the band as a whole. -/
  patch : ∀ a b, (N.lift hκ).patchSetoid a b → U a = U b
  /-- It ends at the two curves alone. -/
  jump : ∀ a, (N.lift hκ).IsTrace a.1 a.2 → (jumpsIn U a ↔
    (N.lift hκ).traceSetoid p a ∨ (N.lift hκ).traceSetoid ((N.lift hκ).twin p) a)
  /-- Twins have it on opposite sides. -/
  fold : ∀ a j, (N.lift hκ).IsTrace a.1 a.2 → jumpsIn U a → U (traceSide a j) = true →
    U (traceSide ((N.lift hκ).twin a) (!j)) = true
  /-- No translate of a trace inside is an end. -/
  inner : ∀ h a, (N.lift hκ).IsTrace a.1 a.2 → ¬ jumpsIn U a → U a = true →
    ¬ jumpsIn U (translateRegion h a)
  /-- Where translates share an end they have one side. -/
  same : ∀ h a j, (N.lift hκ).IsTrace a.1 a.2 → jumpsIn U a → jumpsIn U (translateRegion h a) →
    U (traceSide (translateRegion h a) j) = U (traceSide a j)
  /-- It is one piece from an end to the twin. -/
  connected : ∀ a j, (N.lift hκ).IsTrace a.1 a.2 → jumpsIn U a → U (traceSide a j) = true →
    (N.lift hκ).bandSetoid U (traceSide a j) (traceSide ((N.lift hκ).twin a) (!j))

end NormalSurfaces.Haken.Naming
