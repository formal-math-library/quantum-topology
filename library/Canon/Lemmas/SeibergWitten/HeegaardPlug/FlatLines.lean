/-
The lines behind the pages of an aligned field run through the flat balls about the zeros.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedField

/-!
# Lines in flat balls

Behind the pages of an aligned field the lines run through the flat balls about the zeros of the
plug, until they come to the handles.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.HasFlatLines`
-/

open Complex Manifold Metric Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- The lines behind the pages run through the flat balls `f`, at the distances `R ≤ r` from the
axes, and they are outside the smaller balls until they come to the necks. -/
def AlignedField.HasFlatLines (N : AlignedField F A H P ν ε δ μ B) (ρ r : ℝ)
    (f : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M) : Prop :=
  ∀ j, ∀ p ∈ lineDomain δ μ (-δ) (N.delay j), ∃ R ∈ Ioc 0 r, |p.1.im| < r * R ^ 2 ∧
    N.line j p = f j (flatPoint (zeroSign j) ρ w R p.1) ∧
    ∀ l > 0, ρ ^ 2 * l ^ 3 = μ ^ 2 → ∀ s, 0 ≤ s → H.radius s ≤ B → p.2 ≤ N.delay j - μ * s →
      l * H.radius s ≤ R

/-- Larger distances from the axes. -/
theorem AlignedField.HasFlatLines.mono {N : AlignedField F A H P ν ε δ μ B} {ρ r r' : ℝ}
    {f : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M} (h : N.HasFlatLines ρ r f)
    (hr : r ≤ r') : N.HasFlatLines ρ r' f := fun j p hp => by
  obtain ⟨R, hR, h1, h2⟩ := h j p hp
  exact ⟨R, ⟨hR.1, hR.2.trans hr⟩, h1.trans_le (mul_le_mul_of_nonneg_right hr (sq_nonneg R)), h2⟩

end SeibergWitten.HeegaardPlug
