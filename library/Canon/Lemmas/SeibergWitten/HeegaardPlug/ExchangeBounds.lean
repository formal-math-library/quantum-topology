/-
The bounds of the strip beside which two copies of the plug are exchanged.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugExchange

/-!
# The bounds of the strip of an exchange

Two copies of the plug and of a wide strip are exchanged. The exchange reads the ends of the strip
and the places of its barriers, but not its bounds.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsExchange.of_bounds`: **other bounds.**
-/

open FloerAnalysis Manifold FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.VortexSurface UniformSpace
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {s : FineScale w d} {Z : StripSize g} {G G' : ExactField o}
  {m : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ} {V V' : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] {Q : DataPath M V}
  {Q' : DataPath M V'} {v : V} {v' : V'} {β : (Q.datum v).ZeroTerm} {β' : (Q'.datum v').ZeroTerm}
  {J C : Copies (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection (Q.datum v).pairs))
      (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection (Q'.datum v').pairs)) →L[ℝ]
    Copies (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection (Q.datum v).pairs))
      (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection (Q'.datum v').pairs))}

/-- **An exchange does not depend on the bounds** of the strip. -/
theorem AlignedField.IsExchange.of_bounds {b : StripBounds}
    (h : N.IsExchange s { Z with toStripBounds := b } G G' m β β' J C) :
    N.IsExchange s Z G G' m β β' J C :=
  h.imp' (fun h => ⟨h.exists_isStripExchange, h.lt, h.sine₁_eq_zero, h.areCores, h.isSmooth,
    h.isSmooth', h.eq⟩) fun _ h => h

end SeibergWitten.HeegaardPlug
