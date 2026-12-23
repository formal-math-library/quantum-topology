/-
The multiplicities of the representations `V_k` in a representation of `U_h(sl₂)`.
-/
import Canon.Lemmas.RepresentationRing.ClebschGordan
import Canon.RepresentationTheory.QuantumGroup.SlTwo.RepresentationRing.Multiplicities

/-!
# The multiplicities of a tensor product

We read the multiplicities of the representations `V_k` off from an isomorphism with a finite
product, and find those of `V_m ⊗ V_n`.

## Main results

* `ComparisonTheorems.RepresentationRing.isIsomorphic_directSum_iff`: two forms of a direct sum.
* `ComparisonTheorems.RepresentationRing.isIsomorphic_directSum_of_equiv`: the multiplicities of a
  product.
* `ComparisonTheorems.RepresentationRing.isIsomorphic_tensor_irrep`: the Clebsch–Gordan rule.
-/

open PowerSeries QuantumSl2

open scoped DirectSum

noncomputable section

namespace ComparisonTheorems.RepresentationRing

/-- The direct sum of the representations `V_k ^ c k` is that of the underlying modules. -/
theorem isIsomorphic_directSum_iff {V : FinRep} {c : ℕ →₀ ℕ} :
    IsIsomorphic V (directSum irrep c) ↔ Nonempty (V ≃ₗ[Uh] ⨁ k, (Fin (c k) → irrep k)) :=
  let Θ := (directSumEquivPi Uh (fun k => irrep k) c).trans
    (LinearEquiv.piCurry Uh fun (k : c.support) (_ : Fin (c k)) => irrep k)
  ⟨fun ⟨Φ⟩ => ⟨Φ.trans Θ.symm⟩, fun ⟨Φ⟩ => ⟨Φ.trans Θ⟩⟩

/-- The multiplicities of a finite product of modules `V_k`. -/
theorem isIsomorphic_directSum_of_equiv {V : FinRep} {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (Φ : V ≃ₗ[Uh] ((i : ι) → irrep (d i))) :
    IsIsomorphic V (directSum irrep (∑ i, .single (d i) 1)) := by
  classical
  obtain ⟨c, hc, ⟨Θ⟩⟩ := exists_pi_equiv_directSum Uh (fun k => irrep k) d
  obtain rfl : c = ∑ i, .single (d i) 1 := Finsupp.ext fun k => by
    rw [hc, Finsupp.finsetSum_apply, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ => (Finsupp.single_apply).symm
  exact isIsomorphic_directSum_iff.2 ⟨Φ.trans Θ⟩

/-- **The Clebsch–Gordan multiplicities**: `V_m ⊗ V_n` is the direct sum of `V_|m - n|`,
`V_(|m - n| + 2)`, …, `V_(m + n)`. -/
theorem isIsomorphic_tensor_irrep (m n : ℕ) :
    IsIsomorphic (tensor (irrep m) (irrep n)) (directSum irrep
      (∑ j ∈ Finset.range (min m n + 1), .single (Nat.dist m n + 2 * j) 1)) := by
  obtain ⟨Φ⟩ := clebschGordan m n
  rw [Finset.sum_range]
  exact isIsomorphic_directSum_of_equiv (Φ.trans (DirectSum.linearEquivFunOnFintype Uh _ _))

end ComparisonTheorems.RepresentationRing

end
