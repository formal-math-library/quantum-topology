/-
The gluing of symplectic varieties and that of the Hamiltonian Poisson schemes underlying them.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Gluing
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.ReducedComposite
import Canon.Lemmas.Supplements.Hamiltonian.SymplecticComposite

/-!
# Gluing varieties and gluing schemes

Holomorphic symplectic varieties are glued through the reduced zero fibre of the moment map of the
glued group, affine Hamiltonian Poisson schemes through the zero fibre itself.

## Main results

* `Supplements.Hamiltonian.isGluingAlong_underlying_iff`: the two agree when the components of the
  moment map generate a radical ideal.
-/

open HamiltonianAlgebra

namespace Supplements.Hamiltonian

variable {G : ComplexAlgebraicGroup} {α β γ : Type}

/-- **The two gluings agree when the zero fibre is reduced.**  Let `Z` be the gluing of two
holomorphic symplectic varieties `X` and `Y` along a factor of each, and let the components of the
moment map of the diagonal `G` generate a radical ideal.  Then the gluings of the Hamiltonian
Poisson schemes underlying `X` and `Y` are those isomorphic to the one underlying `Z`. -/
theorem isGluingAlong_underlying_iff {X : HamiltonianAlgebra (fun _ : α ↦ G) True}
    {Y : HamiltonianAlgebra (fun _ : β ↦ G) True} {Z : HamiltonianAlgebra (fun _ : γ ↦ G) True}
    {i : α} {j : β} {e : {a // a ≠ i} ⊕ {b // b ≠ j} ≃ γ} (h : X.IsGluingAlong Y Z i j e)
    (hI : (momentIdeal (X.underlying.reindex (factorLast i)).split
      (Y.underlying.reindex ((Equiv.sumComm _ _).trans (factorLast j))).split).IsRadical)
    {Z' : HamiltonianAlgebra fun _ : γ ↦ G} :
    X.underlying.IsGluingAlong Y.underlying Z' i j e ↔ Z.underlying.Isomorphic Z' := by
  have h₁ : X.underlying.IsGluingAlong Y.underlying Z.underlying i j e :=
    isGluingAlong_iff.2 ((isReducedComposite_iff_isComposite hI _).1
      (isSymplecticComposite_underlying (isGluingAlong_symplectic_iff.1 h)))
  have hr {ι : Type} {K : ι → ComplexAlgebraicGroup} (W : HamiltonianAlgebra K) : W.Isomorphic W :=
    isomorphic_iff.2 ⟨.refl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  refine ⟨fun h₂ ↦ IsGluingAlong.isomorphic (hr _) (hr _) h₁ h₂, fun h₂ ↦ isGluingAlong_iff.2 ?_⟩
  have h₃ := (isReducedComposite_iff_isComposite hI _).2 (isGluingAlong_iff.1 h₁)
  rw [← underlying_eq (X.underlying.reindex _).split,
    ← underlying_eq (Y.underlying.reindex _).split,
    ← underlying_eq (Z.underlying.reindex e).split] at h₃
  obtain ⟨π, hπ⟩ := FurtherNotions.Hamiltonian.isReducedComposite_iff.1 h₃
  have h₄ := isSymplecticComposite_underlying (isSymplecticComposite_congr (hr _) (hr _)
    (h₂.reindex_split e) (isSymplecticComposite_iff.2 ⟨π, hπ, fun h ↦ h.elim⟩))
  rw [underlying_eq, underlying_eq, underlying_eq] at h₄
  exact (isReducedComposite_iff_isComposite hI _).1 h₄

end Supplements.Hamiltonian
