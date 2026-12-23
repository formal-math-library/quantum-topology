/-
Naturality of the connecting map of the Mayer–Vietoris sequence of a square of spaces, in terms
of elements.
-/
import Canon.Lemmas.SingularHomology.DoubleMayerVietoris

/-!
# Naturality of the Mayer–Vietoris connecting map in terms of elements

For a Mayer–Vietoris square of topological spaces (`SingularHomology.IsMayerVietorisSquare`)
and a coefficient module `R` over a ring `S`, the exactness of the Mayer–Vietoris sequence of
singular homology with coefficients in `R` is stated in terms of homology classes in
`Canon.Lemmas.SingularHomology.DoubleMayerVietoris`
(`SingularHomology.IsMayerVietorisSquare.δ_apply_eq_zero_iff`, `exists_δ_apply_eq_iff`,
`map_eq_map_iff`, `exists_map_sub_map_eq`).  This file adds the naturality of the connecting
map in the same terms.

## Main results

* `SingularHomology.IsMayerVietorisSquare.δ_apply_map_apply`: the connecting map commutes with
  the maps induced by a morphism of squares.
-/

open CategoryTheory AlgebraicTopology

namespace SingularHomology

namespace IsMayerVietorisSquare

variable {S : Type} [Ring S] (R : ModuleCat.{0} S)
variable {P A B Y : TopCat.{0}} {a : P ⟶ A} {b : P ⟶ B} {ja : A ⟶ Y} {jb : B ⟶ Y}

/-- **Naturality of the connecting map of the Mayer–Vietoris sequence**, in terms of elements:
the connecting maps of two Mayer–Vietoris squares commute with the maps induced by a morphism
between the squares. -/
theorem δ_apply_map_apply {P' A' B' Y' : TopCat.{0}} {a' : P' ⟶ A'} {b' : P' ⟶ B'}
    {ja' : A' ⟶ Y'} {jb' : B' ⟶ Y'} (h : IsMayerVietorisSquare a b ja jb)
    (h' : IsMayerVietorisSquare a' b' ja' jb') (fP : P ⟶ P') (fA : A ⟶ A') (fB : B ⟶ B')
    (fY : Y ⟶ Y') (ha : a ≫ fA = fP ≫ a') (hb : b ≫ fB = fP ≫ b')
    (hja : ja ≫ fY = fA ≫ ja') (hjb : jb ≫ fY = fB ≫ jb') (n : ℕ)
    (x : ((singularHomologyFunctor (ModuleCat.{0} S) (n + 1)).obj R).obj Y) :
    (h'.δ R n).hom ((((singularHomologyFunctor (ModuleCat.{0} S) (n + 1)).obj R).map fY).hom x) =
      (((singularHomologyFunctor (ModuleCat.{0} S) n).obj R).map fP).hom ((h.δ R n).hom x) := by
  have h1 := congrArg (fun φ => φ.hom x) (h.δ_naturality R h' fP fA fB fY ha hb hja hjb n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
  exact h1.symm

end IsMayerVietorisSquare

end SingularHomology
