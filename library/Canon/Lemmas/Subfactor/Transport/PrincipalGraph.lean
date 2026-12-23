import Canon.Subfactor.Conjugacy
import Canon.Subfactor.FactorPrincipalGraph
import Canon.Lemmas.Subfactor.Transport.Hyperfinite

/-!
# Principal graphs along conjugacies of subfactors

A principal graph of a subfactor is one of every conjugate subfactor, and a subfactor of a
hyperfinite factor of type II₁ gives one with the same principal graph in every other such factor.

* `VonNeumannAlgebra.IsPrincipalGraph.of_areConjugate`,
  `VonNeumannAlgebra.IsPrincipalGraph.exists_of_isHyperfiniteB`: the two statements.
-/

namespace VonNeumannAlgebra

open Subfactor

universe u₁ u₂ v

variable {H : Type u₁} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type u₂} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N M : VonNeumannAlgebra H} {V : Type v} {Γ : PointedGraph V}

/-- A principal graph of a subfactor is a principal graph of a conjugate subfactor. -/
theorem IsPrincipalGraph.of_areConjugate {P Q : VonNeumannAlgebra K}
    (h : IsPrincipalGraph N M Γ) (hc : AreConjugate N M P Q) (hQ : Q.IsIIOneFactor)
    (hPQ : P ≤ Q) : IsPrincipalGraph P Q Γ := by
  obtain ⟨θ, hθ⟩ := hc
  obtain ⟨hN, hM, hNM, hind, hg⟩ := h
  exact ⟨isIIOneFactor_of_starAlgEquiv hQ θ hNM hPQ hθ hN, hQ, hPQ,
    (jonesIndex_eq_of_starAlgEquiv hM hQ θ hNM hPQ hθ hN).trans_ne hind,
    (isPrincipalGraph_comap_iff_of_starAlgEquiv θ hθ Γ).mpr hg⟩

/-- A subfactor of a hyperfinite factor of type II₁ gives, in every hyperfinite factor of type II₁,
a conjugate subfactor, with the same principal graph. -/
theorem IsPrincipalGraph.exists_of_isHyperfiniteB (h : IsPrincipalGraph N M Γ)
    (hyp : M.IsHyperfiniteB) (R : VonNeumannAlgebra K) (hR : R.IsIIOneFactor)
    (hypR : R.IsHyperfiniteB) :
    ∃ P, AreConjugate N M P R ∧ IsPrincipalGraph P R Γ := by
  obtain ⟨φ⟩ := nonempty_starAlgEquiv_of_isHyperfinite h.2.1 hyp hR hypR
  obtain ⟨P, hP, hφ⟩ := exists_vonNeumannAlgebra_map h.2.1 hR φ h.2.2.1
  exact ⟨P, ⟨φ, hφ⟩, h.of_areConjugate ⟨φ, hφ⟩ hR hP⟩

end VonNeumannAlgebra
