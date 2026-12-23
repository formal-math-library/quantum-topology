/-
Sequences of solutions for one field of the plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelSequence

/-!
# Solutions for one field

We look at solutions for larger and larger multiples of one field of the plug. In a closed set
behind the pages the field may be changed, and it may even move there. The zeros of the solutions
tend to holomorphic curves over the pages, outside the plug and near the short orbit.

## Main definitions

* `SeibergWitten.HeegaardPlug.IsFieldSequence F A ε D P`: these sequences.
* `SeibergWitten.HeegaardPlug.HasFieldLimit P F ε N B E`: their limits.
-/

open Complex HeegaardFloer Manifold Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

/-- The paths of the sequence `P` solve the equations of the field `F` of the plug off the closed
set `A`, which lies behind the pages. These end at the times `1 + ε` and `2 - ε`. -/
structure IsFieldSequence (F : PlugField o ι a b c thin T L) (A : Set M) (ε D : ℝ)
    (P : PathSequence o) : Prop where
  isClosed : IsClosed A
  handles_subset : F.handles ⊆ A
  disjoint : Disjoint A (F.back.target ∪ F.short.image F.short.radius)
  isProductAt (q : S × ℝ) (hq : q ∈ F.page.source) (ht : q.2 ∈ Ioo (1 + ε) (2 - ε)) :
    F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q
  field_eq (n : ℕ) : P.field n = F.toExactField
  isPathOn (n : ℕ) (S : ℝ) : LargeField.IsPathOn (P.field n).isFrame
    (fun x => (P.field n).vector (P.direction x) x) (P.field n).field 0 (P.strength n) D S Aᶜ
    (P.path n)
  isBoundedAt (x : M) (hx : x ∉ A) : P.IsBoundedAt x

/-- The zeros of the spinors tend to the holomorphic curves `N` over the pages, `B` outside the
plug, and `E` near the short orbit. -/
structure HasFieldLimit [IsManifold 𝓘(ℂ) ω S] (P : PathSequence o)
    (F : PlugField o ι a b c thin T L) (ε : ℝ) (N : ℂ → S → ℕ∞) (B E : ℂ → ℂ → ℕ∞) : Prop where
  page (q : ℂ × S) (hq : q.2 ≠ c.symm 0) (h : q.1.re ∈ Ioo ε (1 - ε)) : P.TendstoAt F.pageMap N q
  back (q : ℂ × ℂ) (hq : (q.2, 2 - q.1.re) ∈ F.back.source) : P.TendstoAt F.backMap B q
  short (q : ℂ × ℂ) (hq : ‖q.2‖ < F.short.radius) : P.TendstoAt F.tubeMap E q

end SeibergWitten.HeegaardPlug
