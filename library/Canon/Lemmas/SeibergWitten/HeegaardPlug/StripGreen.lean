/-
The operators on a strip beside which two copies of the plug are exchanged.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugExchange

/-!
# The operators on the strip of an exchange

Two copies of the plug and of a wide strip are exchanged. Then the strip is not empty, and the Green
operators on it do not depend on the time.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsExchange.isStatic_green`: **they are static.**
-/

open FloerAnalysis Manifold FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.VortexSurface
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

/-- **The operators on the strip of an exchange are static.** -/
theorem AlignedField.IsExchange.isStatic_green {J C} (h : N.IsExchange s Z G G' m β β' J C) :
    IsStatic (1 / Z.c) Z.green :=
  IsStatic.dilatedOperator ⟨intervalInverse Z.α Z.β, isSymmetric_intervalInverse h.1.lt subset_rfl,
    isCompactOperator_intervalInverse .., injective_intervalInverse h.1.lt, (one_smul ℝ _).symm⟩
      Z.c_pos

end SeibergWitten.HeegaardPlug
