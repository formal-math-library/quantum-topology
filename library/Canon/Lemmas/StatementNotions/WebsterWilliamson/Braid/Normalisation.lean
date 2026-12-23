import Canon.Lemmas.Soergel.Singular.Uncoloured
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Braid.WeightHomology

/-!
# The weight parts of a closed braid in the normalisation of Elias and Hogancamp

The cohomology of the weight parts of a closed braid is the triply graded homology of the Rouquier
complex of Elias and Hogancamp for the word with its letters inverted.

## Main results

* `WebsterWilliamson.OpenBraid.nonempty_closure_homology_equiv_HHH`.
-/

open CategoryTheory Soergel
open WebsterWilliamson.FrobeniusSheaf

noncomputable section

namespace WebsterWilliamson.OpenBraid

attribute [local instance] StatementNotions.EndofunctorCoalgebra.abelian
  StatementNotions.EndofunctorCoalgebra.enoughInjectives HasDerivedCategory.standard

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- Triply graded homology in the normalisation of Elias and Hogancamp. -/
theorem nonempty_equiv_HHH_flipLetters {H : ModuleCat.{0} ℂ} {k q c p j : ℤ}
    (h : Nonempty (H ≃ₗ[ℂ] tripleHomology (rouquierEK ℂ n w) k q c)) (hj : n - k = j)
    (hp : q + Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w))) = p + 2 * j) :
    Nonempty (H ≃ₗ[ℂ] HHH (rouquierEH ℂ n (flipLetters w)) p j c) := by
  set e := Multiplicative.toAdd
    (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w))) with he
  obtain ⟨φ⟩ := h
  have h₁ := HHH.equivTripleHomology (rouquierEK ℂ n w) (p - e) j c
  rw [show (n : ℤ) - j = k by linarith, show p - e + 2 * j = q by linarith] at h₁
  obtain ⟨h₂⟩ := (Singular.htpyEquiv_rouquierEK_shift w).homotopyEquivalent.nonempty_linearEquiv_HHH
    (k := ℂ) (p - e) j c
  have h₃ := Crossing.HHH_shift_nonempty_linearEquiv (rouquierEH ℂ n (flipLetters w)) (-e) 0
    (p - e) j c
  rw [sub_zero, sub_neg_eq_add, sub_add_cancel] at h₃
  exact h₃.map (φ.trans (h₁.symm.trans h₂)).trans

variable {L : List (InvariantClosed (TopCat.ofHom (frobenius (w := w))) × Bool)}
  (hL : L.map (fun Z ↦ (Z.1.1, Z.2)) = letters w)
  (h : TopCat.ofHom (ClosedBraid.frobenius (w := w)) ≫ TopCat.ofHom ClosedBraid.cut =
    TopCat.ofHom ClosedBraid.cut ≫ TopCat.ofHom frobenius) {t i p j : ℤ} (c : ℤ)

include hL

/-- **The cohomology of the weight parts** for the closed braid, in the normalisation of Elias and
Hogancamp. -/
theorem nonempty_closure_homology_equiv_HHH (hj : n + t - i = j) (hp : i - w.length - 2 * n = p) :
    Nonempty ((((hypercohomology _ t ⋙ weightPart i).mapHomologicalComplex _).obj
      ((localComplex L).obj ((directImage _ h).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj (constant _))))).homology c ≃ₗ[ℂ]
          HHH (rouquierEH ℂ n (flipLetters w)) p j c) :=
  nonempty_equiv_HHH_flipLetters (nonempty_closure_homology_equiv hL h rfl rfl c) (by linarith)
    (by linarith)

end WebsterWilliamson.OpenBraid
