/-
Lines in a plug whose explicit pairs are equal.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugLines

/-!
# Equal pairs near an exchange

Where two copies of a manifold exchange their fields, the explicit pairs of all lines in a plug are
given by one pair. So the pairs of two lines are equal on an open set around the exchange, and they
are at rest there.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.AgreesInExchange.eq_of_mem_exchangeRoom`,
  `SeibergWitten.HeegaardPlug.AlignedField.PlugLine.eq_of_mem_exchangeRoom`: **equal pairs.**
-/

open Manifold SeibergWitten.VortexSurface Set
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d}

/-- **Near the exchange the pairs are equal**, and at rest, if the spinors have the same directions
at the zeros. -/
theorem AlignedField.AgreesInExchange.eq_of_mem_exchangeRoom
    {E : Bool → (Fin 3 → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3) → ℍ[ℝ] × ℍ[ℝ]} {n n' : M → Fin 3 → ℝ}
    {A₁ φ₁ A₂ φ₂ : ℝ → ℝ → M → ℍ[ℝ]} (h : N.AgreesInExchange s E n A₁ φ₁)
    (h' : N.AgreesInExchange s E n' A₂ φ₂) (hn : ∀ j, n' (N.handle j 0) = n (N.handle j 0)) {y : M}
    (hy : y ∈ N.exchangeRoom s) (ρ t t' : ℝ) : A₁ ρ t y = A₂ ρ t' y ∧ φ₁ ρ t y = φ₂ ρ t' y := by
  have h1 : N.roomCutoff s y = 1 := interior_subset (s := {y | N.roomCutoff s y = 1}) hy
  obtain ⟨j, p, hp, -, rfl⟩ := N.exists_of_roomCutoff_ne_zero s (h1 ▸ one_ne_zero)
  rw [N.roomCutoff_handle s j hp] at h1
  exact Prod.ext_iff.1 ((h j p h1 ρ t).trans (hn j ▸ (h' j p h1 ρ t').symm))

/-- **Near the exchange the explicit pairs of two lines are equal**, at any two times. -/
theorem AlignedField.PlugLine.eq_of_mem_exchangeRoom [T2Space M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] {Z Z' : StripSize g} {f : ℂ → ℝ}
    {e e' : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
    {u u' : (y : M) → TangentSpace (𝓡 3) y} (Λ : N.PlugLine s Z f he u)
    (Λ' : N.PlugLine s Z' f he' u')
    (h : ∀ j, direction he' u' (N.handle j 0) = direction he u (N.handle j 0)) {y : M}
    (hy : y ∈ N.exchangeRoom s) (ρ t t' : ℝ) :
    Λ.start.A ρ t y = Λ'.start.A ρ t' y ∧ Λ.start.φ ρ t y = Λ'.start.φ ρ t' y :=
  Λ.agreesInExchange.eq_of_mem_exchangeRoom Λ'.agreesInExchange h hy ρ t t'

end SeibergWitten.HeegaardPlug
