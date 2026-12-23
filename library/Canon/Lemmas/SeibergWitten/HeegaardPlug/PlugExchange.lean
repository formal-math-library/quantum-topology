/-
The complex structure which exchanges two copies of the plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeSides
import Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedSides

/-!
# The exchange of two copies of the plug

Two copies of a manifold with aligned handles, and of the wide strip, are exchanged near the rays of
the handles. The cores of different handles may be mixed by a matrix. We say which complex structure
belongs to this exchange.

## Main definitions

* `SeibergWitten.HeegaardPlug.AlignedField.IsExchange`: **the complex structure.**
-/

open FloerAnalysis Manifold FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.VortexSurface UniformSpace
open scoped ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {V V' : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']

/-- **The exchange of two copies of the plug**, with the data `Q` at `z` and `Q'` at `z'`, and of
two copies of the strip `Z`. The own fields are turned by the directions of `G` and `G'`, and the
matrix `m` mixes the cores of the handles. The complex structure `J` commutes with the equations up
to the term `C`. -/
def IsExchange (N : AlignedField F A H P ν ε δ μ B) (s : FineScale w d) (Z : StripSize g)
    (G G' : ExactField o) (m : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) {Q : DataPath M V}
    {Q' : DataPath M V'} {z : V} {z' : V'} (β : (Q.datum z).ZeroTerm) (β' : (Q'.datum z').ZeroTerm)
    (J C : Copies (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection (Q.datum z).pairs))
        (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection (Q'.datum z').pairs)) →L[ℝ]
      Copies (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection (Q.datum z).pairs))
        (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection (Q'.datum z').pairs))) : Prop :=
  ∃ h : ExchangeSide.AreSides (Q.datum z) (Q'.datum z') Z
      (fun e i j => m (edgeHandle i e) (edgeHandle j e))
        (N.exchangeSide s m (-1) G 0 0) (N.exchangeSide s m 1 G' 0 0),
    J = h.exchange ∧
      IsCopiesStructure Z.green (-(Q.datum z).green β) Z.green (-(Q'.datum z').green β') J C

end SeibergWitten.HeegaardPlug.AlignedField
