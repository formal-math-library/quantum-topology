/-
Exact maps and exact isotopies of the regular fibres of a holomorphic map.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.ExactIsotopy
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.FlowExact
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.FlowPath

/-!
# Exact maps and exact isotopies

On a regular fibre of a holomorphic map the symplectic form is the differential of the Liouville
form.  So a diffeomorphism that changes the Liouville form by the differential of a function is a
symplectomorphism, and an isotopy of compact Lagrangian submanifolds along which the Liouville form
stays exact is the restriction of a Hamiltonian isotopy.

## Main results

* `EmbeddedKahler.isExactSymplectomorphism_iff`: exact symplectomorphisms.
* `EmbeddedKahler.IsCompactExactLagrangian.areHamiltonianIsotopic_iff`: isotopic submanifolds.
-/

open FurtherTheory.SymplecticKhovanov Set
open scoped ContDiff

namespace EmbeddedKahler

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {G : E → W}
  {Y L L' : Set E}

/-- **Exact symplectomorphisms** of a regular fibre are the diffeomorphisms `f` for which `f*θ - θ`
is the differential of a function, where `θ` is the Liouville form. -/
theorem isExactSymplectomorphism_iff (hY : SeidelSmith.IsRegularFibre G Y) {f : E → E} :
    IsExactSymplectomorphism Y f ↔
      (ContDiffOn ℝ ∞ f Y ∧ ∃ g : E → E, ContDiffOn ℝ ∞ g Y ∧ MapsTo f Y Y ∧ MapsTo g Y Y ∧
        InvOn g f Y Y) ∧
      ∃ k : E → ℝ, ContDiffOn ℝ ∞ k Y ∧ ∀ y ∈ Y, ∀ v ∈ tangent Y y,
        liouvilleForm (f y) (fderivWithin ℝ f Y y v) - liouvilleForm y v =
          fderivWithin ℝ k Y y v := by
  refine ⟨fun h => ?_, fun ⟨⟨hf, g, hg, hfY, hgY, hi⟩, k, hk, hθ⟩ =>
    hY.isExactSymplectomorphism_of_exact hf hg hk hfY hgY hi hθ⟩
  obtain ⟨g, hi, hg⟩ := h.exists_inverse
  refine ⟨⟨h.contDiffOn, g, hg, h.bijOn.mapsTo, fun y hy => ?_, hi⟩, h.exists_primitive⟩
  obtain ⟨z, hz, rfl⟩ := h.bijOn.surjOn hy
  rwa [hi.1 hz]

/-- **Exact isotopies are Hamiltonian.**  In a regular fibre a compact exact Lagrangian submanifold
is Hamiltonian isotopic to a subset exactly when it can be moved there through such submanifolds. -/
theorem IsCompactExactLagrangian.areHamiltonianIsotopic_iff (hL : IsCompactExactLagrangian Y L)
    (hY : SeidelSmith.IsRegularFibre G Y) :
    AreHamiltonianIsotopic Y L L' ↔ ∃ (d : ℕ) (f : ℝ → E → E),
      IsExactPath d (fun _ => Y) L f ∧ f 1 '' L = L' := by
  refine ⟨fun h => ?_, fun ⟨d, f, hf, hL'⟩ => hL' ▸ hY.areHamiltonianIsotopic_of_isExactPath hf⟩
  obtain ⟨d, hd, -⟩ := hL.exists_isSubmanifold
  obtain ⟨k, hk, hθ⟩ := hL.exists_primitive
  exact ⟨d, hY.exists_isExactPath hL.isCompact hd hk hθ h⟩

end EmbeddedKahler
