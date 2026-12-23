/-
The free algebra modulo the quantum Serre relations of a braiding.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.PositivePart.Quotient
import Canon.Lemmas.Links3.Proofs.Nichols.BraidedAdjoint
import Canon.Published3.Nichols.SerreAlgebra

/-!
# The quantum Serre relations of a braiding

The proofs on pointed Hopf algebras divide a free algebra by strings of the braided adjoint action,
with any lengths `e i j`.  This is the official algebra with the quantum Serre relations, for the
matrix `a` with `e i j = 1 - a i j`.

## Main results

* `Published3.Links.SerreQuotient.exists_algEquiv`
-/

open GarsideBaxter.FiniteGeneration.Pointed

namespace Published3.Links.SerreQuotient

/-- **The free algebra modulo the Serre elements** is the official one, with the same generators.
Any lengths `e` of the strings occur, for the matrix `1 - e`. -/
theorem exists_algEquiv {k ι : Type*} [Field k] (q : ι → ι → kˣ) {e : ι → ι → ℕ} {a : Matrix ι ι ℤ}
    (he : ∀ i j, i ≠ j → e i j = (1 - a i j).toNat) :
    ∃ φ : SerreQuotient (fun i j => (q i j : k)) e ≃ₐ[k] Nichols.SerreAlgebra q a,
      ∀ i, φ (serreMk _ _ (FreeAlgebra.ι k i)) = Nichols.SerreAlgebra.x q a i := by
  have key : ∀ r, r = Nichols.SerreRelation q a → ∃ φ : RingQuot r ≃ₐ[k] Nichols.SerreAlgebra q a,
      ∀ i, φ (RingQuot.mkAlgHom k r (FreeAlgebra.ι k i)) = Nichols.SerreAlgebra.x q a i := by
    rintro _ rfl
    exact ⟨AlgEquiv.refl, fun _ => rfl⟩
  refine key _ (funext₂ fun s t => propext (exists₂_congr fun i j => and_congr_right fun hij => ?_))
  rw [BraidedAdjoint.adString_eq, he i j hij]

end Published3.Links.SerreQuotient
