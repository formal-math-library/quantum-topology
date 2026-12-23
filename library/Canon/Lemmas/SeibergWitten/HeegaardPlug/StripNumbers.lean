/-
The numbers of the wide strips of a fine field are determined.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripScales

/-!
# The numbers of a wide strip are determined

A fine field with a scale determines the numbers of its wide strips, except for their bounds.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsStripSize.exists_eq`
-/

open SeibergWitten.VortexSurface
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {s : FineScale w d} {Z Z' : StripSize g}

/-- **The numbers of the wide strip are determined**, except for the bounds. -/
theorem AlignedField.IsStripSize.exists_eq (h : N.IsStripSize s Z) (h' : N.IsStripSize s Z') :
    ∃ b : StripBounds, Z' = { Z with toStripBounds := b } := by
  refine ⟨Z'.toStripBounds, ?_⟩
  have h1 := h.two_mul_h.trans h'.two_mul_h.symm
  have h2 := h.M_eq.trans h'.M_eq.symm
  have h3 := h.K₁_eq.trans h'.K₁_eq.symm
  have h4 := h.c_eq.trans h'.c_eq.symm
  have h5 := h.r_eq.trans h'.r_eq.symm
  have h6 := h.α_eq.trans h'.α_eq.symm
  have h7 : Z.β = Z'.β := by rw [h.β_eq, h'.β_eq, h6]
  have h8 := h.p_eq.trans h'.p_eq.symm
  have h9 := h.p₁_eq.trans h'.p₁_eq.symm
  have h10 := h.q_eq.trans h'.q_eq.symm
  have h11 := h.q'_eq.trans h'.q'_eq.symm
  cases Z
  cases Z'
  simp_all

end SeibergWitten.HeegaardPlug
