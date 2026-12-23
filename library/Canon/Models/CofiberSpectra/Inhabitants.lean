import Canon.Models.CofiberSpectra.NaiveMaps
import Canon.Models.CofiberSpectra.SmashCurry

namespace CofiberSpectra

open CategoryTheory

universe u

/-- The naive suspension map of a suspension spectrum, built as a colimit of level maps. -/
noncomputable def naiveSuspMap {X : TopSpectrum.{u}} (S : SuspSpectrum X) (k : ℤ) :
    NaiveSuspMap S k where
  hom := SuspSquare.naiveSuspHom S k
  hom_levelClass := SuspSquare.naiveSuspHom_levelClass S k

/-- The naive loop isomorphism of a loop spectrum, with its inverse written out. -/
noncomputable def naiveLoopMap {X : TopSpectrum.{u}} (L : LoopSpectrum X) (k : ℤ) :
    NaiveLoopMap L k where
  iso := LoopSquare.naiveLoopIso L k
  iso_hom_levelClass := LoopSquare.naiveLoopHom_levelClass L k

/-- The simplicial exponential law, built by hand from the pushout property of the smash. -/
noncomputable def smashCurryLaw (X K Z : PointedSSet.{u}) : SmashCurryLaw X K Z where
  equiv := SimplicialSmashCurry.smashCurryEquiv X K Z
  equiv_apply := SimplicialSmashCurry.smashCurryEquiv_apply

/-- The structure of naive suspension maps says what the naive suspension statement says. -/
theorem naiveSuspStatement_iff : NaiveSuspStatement.{u} ↔
    ∀ (X : TopSpectrum.{u}) (S : SuspSpectrum X) (k : ℤ), Nonempty (NaiveSuspMap S k) :=
  ⟨fun h X S k => let ⟨φ, hφ⟩ := h X S k; ⟨⟨φ, hφ⟩⟩,
    fun h X S k => let ⟨m⟩ := h X S k; ⟨m.hom, m.hom_levelClass⟩⟩

/-- The structure of naive loop maps says what the naive loop statement says. -/
theorem naiveLoopStatement_iff : NaiveLoopStatement.{u} ↔
    ∀ (X : TopSpectrum.{u}) (L : LoopSpectrum X) (k : ℤ), Nonempty (NaiveLoopMap L k) :=
  ⟨fun h X L k => let ⟨α, hα⟩ := h X L k; ⟨⟨α, hα⟩⟩,
    fun h X L k => let ⟨m⟩ := h X L k; ⟨m.iso, m.iso_hom_levelClass⟩⟩

/-- The structure of exponential laws says what the simplicial statement (0.2) says. -/
theorem simplicialSmashCurryStatement_iff : SimplicialSmashCurryStatement.{u} ↔
    ∀ X K Z : PointedSSet.{u}, Nonempty (SmashCurryLaw X K Z) :=
  ⟨fun h X K Z => let ⟨a, ha⟩ := h X K Z; ⟨⟨a, ha⟩⟩,
    fun h X K Z => let ⟨m⟩ := h X K Z; ⟨m.equiv, m.equiv_apply⟩⟩

end CofiberSpectra
