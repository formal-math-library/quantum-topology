import Canon.Lemmas.TensorCat.Dual.ProductSwap
import Canon.TensorCat.TC.Subcategory

/-!
# Duals on both sides in a fully dualizable sub-3-category

A symmetric monoidal 3-category has duals for objects when every object has a left and a right
dual. `TensorCat.SubThreeCat.IsFullyDualizable` asks for a dual on one side; since the 3-category is
symmetric, it is a dual on the other side as well, with the same evaluation and coevaluation.

* `FinTensorCat.Duality.symm`: a duality between `C` and `D` is one between `D` and `C`.
* `SubThreeCat.isFullyDualizable_iff_twoSided`: a sub-3-category is fully dualizable exactly when
  its objects have duals on both sides and its 1- and 2-morphisms have adjoints on both sides.
-/

namespace TensorCat

open CategoryTheory

universe w

variable {k : Type w} [Field k]

/-- A duality between `C` and `D` is a duality between `D` and `C`, with the same evaluation and
coevaluation, the factors of the products exchanged. -/
noncomputable def FinTensorCat.Duality.symm {C D : FinTensorCat.{w, w, w + 1} k}
    (d : Duality C D) : Duality D C where
  prod := d.prod
  prodPresentation := d.prodPresentation.swap
  prod' := d.prod'
  prodPresentation' := d.prodPresentation'.swap
  ev := d.ev
  coev := d.coev
  zigzag := by
    obtain ⟨W, T, T', U, U', I, J, Z, hT, hU, hU', ⟨eI⟩, ⟨eJ⟩, hZ, eZ⟩ := d.zigzag'
    exact ⟨W, T'.swap, T.swap, U'.swap, U.swap, I, J, Z, hT.swap, hU'.swap, hU.swap,
      ⟨eI.swap⟩, ⟨eJ.swap⟩, hZ, eZ⟩
  zigzag' := by
    obtain ⟨W, T, T', U, U', I, J, Z, hT, hU, hU', ⟨eI⟩, ⟨eJ⟩, hZ, eZ⟩ := d.zigzag
    exact ⟨W, T'.swap, T.swap, U'.swap, U.swap, I, J, Z, hT.swap, hU'.swap, hU.swap,
      ⟨eI.swap⟩, ⟨eJ.swap⟩, hZ, eZ⟩

/-- **A sub-3-category is fully dualizable exactly when every object has a dual on each side and
every 1-morphism and every 2-morphism has an adjoint on each side**, all in the sub-3-category. -/
theorem SubThreeCat.isFullyDualizable_iff_twoSided (S : SubThreeCat k) :
    S.IsFullyDualizable ↔
      (∀ C, S.obj C →
        (∃ (D : _) (d : FinTensorCat.Duality C D), S.obj D ∧ S.one d.ev ∧ S.one d.coev) ∧
          ∃ (D : _) (d : FinTensorCat.Duality D C), S.obj D ∧ S.one d.ev ∧ S.one d.coev) ∧
        (∀ (A B) (M : FinBimodCat k A B), S.one M →
          (∃ (N : FinBimodCat k B A) (a : FinBimodCat.Adjunction M N),
              S.one N ∧ S.two a.unit ∧ S.two a.counit) ∧
            ∃ (N : FinBimodCat k B A) (a : FinBimodCat.Adjunction N M),
              S.one N ∧ S.two a.unit ∧ S.two a.counit) ∧
          ∀ (A B) (M N : FinBimodCat k A B) (f : M ⟶ N), S.two f →
            (∃ (g : N ⟶ M) (a : Bicategory.Adjunction f g),
                S.two g ∧ S.three a.unit ∧ S.three a.counit) ∧
              ∃ (g : N ⟶ M) (a : Bicategory.Adjunction g f),
                S.two g ∧ S.three a.unit ∧ S.three a.counit := by
  refine and_congr ⟨fun h C hC => ⟨h C hC, ?_⟩, fun h C hC => (h C hC).1⟩ Iff.rfl
  obtain ⟨D, d, hD, hev, hcoev⟩ := h C hC
  exact ⟨D, d.symm, hD, hev, hcoev⟩

end TensorCat
