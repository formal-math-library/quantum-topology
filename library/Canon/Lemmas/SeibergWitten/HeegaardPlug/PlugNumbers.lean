/-
Heegaard diagrams whose plugs show the numbers of holomorphic discs.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Classes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscCounts
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineLabels
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugTime
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Variant

/-!
# The numbers of discs in all plugs

The complexes of the monopoles in a plug show the numbers of holomorphic discs of its Heegaard
diagram, for the labels of all fine fields.  Modulo two this needs no signs.  Over the integers it
depends on the orientations of the discs.

## Main definition

* `SeibergWitten.HeegaardPlug.HasPlugCounts`
-/

open Filter FloerAnalysis HeegaardFloer Manifold MonopoleFloer Set
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o}

/-- The monopoles in all plugs over the diagram `E` show the numbers of its discs in the ring `R`,
with the signs of the system of orientations `or`, if their direction is standard on all handles. -/
def HasPlugCounts (or : E.Orientations) (s : Manifold.VectorFieldClass (𝓡 3) Y) (R : Type*)
    [CommRing R] : Prop :=
  ∀ {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ} {thin : ℕ → Set (E.Surface × ℝ)}
    {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {w : ℝ} {A : ℕ → Set Y}
    {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
    {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ a : ℝ}
    {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
    {m : Y → Fin 3 → ℝ}, IsPlugDiagram E.upper E.lower c T → c.symm 0 = E.basepoint →
    IsThinning F → (F 0).HasTime → (∀ n, (F n).HasClasses E.upperBody E.lowerBody) →
    (∀ t, (F 0).density ((F 0).short (t, 0)) = 1) →
    (∀ x, (F 0).field x ≠ 0 → 0 < (F 0).density x) →
    (∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2) →
    (∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) → 0 < w →
    IsAligning F w A P ν ε δ δ₀ → (∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1) →
    L ≤ T → a < L → (∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a) →
    (∀ (x : E.spinGenerators s) (i : ℕ), (F 0).action x.1.1 + i ≠ a) →
    ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m → (∀ y, m y ⬝ᵥ m y = 1) →
    (HoldsForFineFields F w A P ν ε δ fun _ N => ∀ j, ∀ y ∈ (N.handle j).target,
      m y = ![-1, 0, 0]) →
    HoldsForLabels F w A P ν ε δ a x' m fun n Q r G₀ G N d lab => Even N →
      HasOfficialCounts (A := fun x : E.spinGenerators s => (F n).action x.1.1) or R Q.opposite r
        (r • G₀.field) (fun x => r • (G x).field) d lab a

end SeibergWitten.HeegaardPlug
