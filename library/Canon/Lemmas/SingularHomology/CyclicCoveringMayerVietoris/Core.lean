/-
Definitions and first lemmas: Mayer–Vietoris for preimages in an infinite cyclic covering.
-/
import Canon.Lemmas.SingularHomology.CyclicCoveringMayerVietoris.Basic

/-!
# Mayer–Vietoris for preimages in an infinite cyclic covering: definitions and first lemmas

## Main definitions

* `SingularHomology.IsMayerVietorisSquare.δ`: the connecting morphism
  `H_(n+1)(Y) ⟶ H_n(P)` of such a square.

## Main results

* `SingularHomology.IsMayerVietorisSquare.δ_naturality`: the connecting morphism is natural in
  morphisms of squares.
-/

universe w v u

open CategoryTheory Limits Simplicial Opposite AlgebraicTopology

namespace SingularHomology

section Square

variable {P A B Y : TopCat.{w}}

namespace IsMayerVietorisSquare

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
variable {a : P ⟶ A} {b : P ⟶ B} {ja : A ⟶ Y} {jb : B ⟶ Y}

/-- The connecting morphism of the Mayer–Vietoris sequence of a Mayer–Vietoris square: from
the singular homology of the space in degree `n + 1` to the singular homology of the
intersection in degree `n`. -/
noncomputable def δ (h : IsMayerVietorisSquare a b ja jb) (n : ℕ) :
    ((singularHomologyFunctor C (n + 1)).obj R).obj Y ⟶
      ((singularHomologyFunctor C n).obj R).obj P :=
  h.sδ R n

/-- The difference of the maps from the homology of the two pieces to the homology of the
space, followed by the connecting morphism, is zero. -/
theorem desc_comp_δ (h : IsMayerVietorisSquare a b ja jb) (n : ℕ) :
    biprod.desc (((singularHomologyFunctor C (n + 1)).obj R).map ja)
        (-((singularHomologyFunctor C (n + 1)).obj R).map jb) ≫ h.δ R n = 0 :=
  h.sdesc_comp_δ R n

/-- **Mayer–Vietoris sequence** of a Mayer–Vietoris square, exactness at the homology of the
space: `H_(n+1)(A) ⊞ H_(n+1)(B) ⟶ H_(n+1)(Y) ⟶ H_n(P)`. -/
theorem exact₃ (h : IsMayerVietorisSquare a b ja jb) (n : ℕ) :
    (ShortComplex.mk _ _ (h.desc_comp_δ R n)).Exact :=
  h.sexact₃ R n

section Naturality

variable {P' A' B' Y' : TopCat.{w}} {a' : P' ⟶ A'} {b' : P' ⟶ B'} {ja' : A' ⟶ Y'}
  {jb' : B' ⟶ Y'}

/-- **Naturality of the connecting morphism of the Mayer–Vietoris sequence**: a morphism of
Mayer–Vietoris squares of topological spaces commutes with the connecting morphisms. -/
theorem δ_naturality (h : IsMayerVietorisSquare a b ja jb)
    (h' : IsMayerVietorisSquare a' b' ja' jb') (fP : P ⟶ P') (fA : A ⟶ A') (fB : B ⟶ B')
    (fY : Y ⟶ Y') (ha : a ≫ fA = fP ≫ a') (hb : b ≫ fB = fP ≫ b')
    (hja : ja ≫ fY = fA ≫ ja') (hjb : jb ≫ fY = fB ≫ jb') (n : ℕ) :
    h.δ R n ≫ ((singularHomologyFunctor C n).obj R).map fP =
      ((singularHomologyFunctor C (n + 1)).obj R).map fY ≫ h'.δ R n :=
  h.sδ_naturality R h' fP fA fB fY ha hb hja hjb n

end Naturality

end IsMayerVietorisSquare

end Square

end SingularHomology
