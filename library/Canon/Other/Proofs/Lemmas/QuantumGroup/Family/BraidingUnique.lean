import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.Braided

/-!
# An R-matrix braiding is fixed by its Cartan part

An R-matrix braiding sends a weight vector killed by every `E i`, tensored with a weight vector, to
the Cartan part times the flipped vector. Over a domain in which the parameter is no root of unity,
or without simple roots, these values fix it.

## Main results

* `Canon.WeightRepresentation.IsRMatrixBraiding.apply_singular`
* `Canon.WeightRepresentation.IsRMatrixBraiding.eq_of_apply_singular`
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace Canon.WeightRepresentation

universe u v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  {S : Type u} [CommRing S] {q : Sˣ} {κ : X → X → Sˣ} {V W : WeightRepresentation R q}
  {c d : tensor V W ⟶ tensor W V}

/-- On a vector killed by every `E i` an R-matrix braiding is the flip times its Cartan part. -/
theorem IsRMatrixBraiding.apply_singular (hc : IsRMatrixBraiding κ c) {μ ν : X} {u : V.space}
    (hu : u ∈ V.weightSpace μ) (hE : ∀ i, V.E i u = 0) {y : W.space}
    (hy : y ∈ W.weightSpace ν) :
    c.toLinearMap (u ⊗ₜ[S] y) = (κ μ ν : S) • (y ⊗ₜ[S] u) := by
  obtain ⟨θ, hθ, hs⟩ := hc.exists_series
  exact hs.apply_singular hθ.1 hu hE hy

/-- An R-matrix braiding equals a morphism with the same values on the vectors killed by every
`E i`, if the parameter is no root of unity as soon as there is a simple root. -/
theorem IsRMatrixBraiding.eq_of_apply_singular [IsDomain S] (hc : IsRMatrixBraiding κ c)
    (hD : D.IsFiniteType) (hq : Nonempty I → ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
    (hd : ∀ μ, ∀ u ∈ V.weightSpace μ, (∀ i, V.E i u = 0) → ∀ ν, ∀ y ∈ W.weightSpace ν,
      d.toLinearMap (u ⊗ₜ[S] y) = (κ μ ν : S) • (y ⊗ₜ[S] u)) :
    c = d := by
  rcases isEmpty_or_nonempty I with h | h
  · exact hom_ext (V.ext_tensor W fun μ ν u hu y hy => by
      rw [hc.apply_singular hu (fun i => isEmptyElim i) hy,
        hd μ u hu (fun i => isEmptyElim i) ν y hy])
  · exact hom_ext_singular hD (hq h) fun μ u hu hE ν y hy => by
      rw [hc.apply_singular hu hE hy, hd μ u hu hE ν y hy]

end Canon.WeightRepresentation

end
