/-
The Deligne tensor product with its two factors exchanged.
-/
import Canon.TensorCat.DeligneTensor
import Mathlib.CategoryTheory.Functor.Currying

/-!
# The Deligne tensor product with its two factors exchanged

If `T : M × N → P` exhibits `P` as a Deligne tensor product of `M` and `N`, then the functor
`(n, m) ↦ T (m, n)` exhibits `P` as a Deligne tensor product of `N` and `M`
(`TensorCat.IsDeligneTensorProduct.flip`). The reason is that the exchange of the two
variables is an equivalence between the categories of right exact bilinear functors
(`TensorCat.flipBilinear_isEquivalence`).
-/

namespace TensorCat

open CategoryTheory

universe w v u

variable {k : Type w} [Field k]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

/-- A right exact bilinear functor with its two variables exchanged is right exact
bilinear. -/
theorem IsRightExactBilinear.flip {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]
    {F : M ⥤ N ⥤ L} (hF : IsRightExactBilinear k F) : IsRightExactBilinear k F.flip :=
  ⟨hF.2, hF.1⟩

variable (k M N) in
/-- The exchange of the two variables, `F ↦ F.flip`, as a functor between the categories of
right exact bilinear functors. -/
def flipBilinear (L : Type u) [Category.{v} L] [Preadditive L] [Linear k L] :
    (rightExactBilinear k M N L).FullSubcategory ⥤
      (rightExactBilinear k N M L).FullSubcategory :=
  (rightExactBilinear k N M L).lift ((rightExactBilinear k M N L).ι ⋙ flipFunctor M N L)
    fun F => F.property.flip

variable (k M N) in
/-- The exchange of the two variables is an equivalence between the categories of right exact
bilinear functors. -/
theorem flipBilinear_isEquivalence (L : Type u) [Category.{v} L] [Preadditive L]
    [Linear k L] : (flipBilinear k M N L).IsEquivalence := by
  have : (flipFunctor M N L).IsEquivalence :=
    (Functor.flipping (C := M) (D := N) (E := L)).isEquivalence_functor
  exact
    { faithful := Functor.Faithful.of_comp_iso (ObjectProperty.liftCompιIso _ _ _)
      full := Functor.Full.of_comp_faithful_iso (ObjectProperty.liftCompιIso _ _ _)
      essSurj := ⟨fun F => ⟨⟨F.obj.flip, F.property.flip⟩,
        ⟨ObjectProperty.isoMk _ (Iso.refl _)⟩⟩⟩ }

/-- Composition with `T` with its two variables exchanged is composition with `T` followed
by the exchange of the two variables. -/
def postcompBilinearFlipIso (T : M ⥤ N ⥤ P) (hT : IsRightExactBilinear k T) (L : Type u)
    [Category.{v} L] [Preadditive L] [Linear k L] :
    postcompBilinear k L T.flip hT.flip ≅ postcompBilinear k L T hT ⋙ flipBilinear k M N L :=
  NatIso.ofComponents (fun H => ObjectProperty.isoMk _ (Iso.refl _)) fun {H H'} θ => by
    apply ObjectProperty.hom_ext
    ext n m
    change θ.hom.app ((T.obj m).obj n) ≫ 𝟙 _ = 𝟙 _ ≫ θ.hom.app ((T.obj m).obj n)
    rw [Category.comp_id, Category.id_comp]

/-- The Deligne tensor product is symmetric in its two factors: if `T : M × N → P` is
universal among the right exact bilinear functors out of `M × N`, then `(n, m) ↦ T (m, n)` is
universal among those out of `N × M`. -/
theorem IsDeligneTensorProduct.flip {T : M ⥤ N ⥤ P} (h : IsDeligneTensorProduct k T) :
    IsDeligneTensorProduct k T.flip where
  isRightExactBilinear := h.isRightExactBilinear.flip
  abelian := h.abelian
  isEquivalence L _ _ _ := by
    have := h.isEquivalence L
    have := flipBilinear_isEquivalence k M N L
    exact Functor.isEquivalence_of_iso
      (postcompBilinearFlipIso T h.isRightExactBilinear L).symm

end TensorCat
