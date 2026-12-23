/-
The values of the two trees of pants from values determined up to scalars.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.GluedValue

/-!
# The associator on values of the trees of pants

Values on the pieces of the two trees of pants found up to nonzero scalars, such as tree values of
bands, with which the cell `α` acts as the associator, give values of the tree with the right pair
glued first that send glued pieces to composites and on which `α` is the associator.

## Main results

* `exists_rightTreeValues_alpha`: **the values of the right tree, with `α` the associator.**
* `alpha_of_exists_rightTreeValues`: in a spanned system they are the only such values.
-/

open CategoryTheory Bicategory MonoidalCategory BordismPresentation
open scoped CategoryTheory.Prod

universe w v v' u' u

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

variable {k : Type w} [Field k] {C : Type u'} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  {I : Type u} (z : I → C)
  {S : PieceSystem.{v'} I k CylinderCell.{u}}
  (Φ : ∀ i j y : I, S.space RibbonGen₁.m (i, j) y →ₗ[k]
    (𝟙_ C ⟶ z y ⊗ ((HasRightDual.rightDual (z i) : C) ⊗ (HasRightDual.rightDual (z j) : C))))

/-- **The values of the right tree, with `α` the associator**, from values `T` and `T'` of the
right and the left tree that are the composites up to the scalars `c` and `c'`. -/
theorem exists_rightTreeValues_alpha :
    let W : I → C := fun x => (HasRightDual.rightDual (z x) : C)
    ∀ (c c' : I → I → I → I → k), (∀ i j l y, c i j l y ≠ 0) → (∀ i j l y, c' i j l y ≠ 0) →
    ∀ (T : ∀ i j l y : I, S.space ((RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor
        RibbonGen₁.m)).comp RibbonGen₁.a) ((i, j), l) y →ₗ[k]
          (𝟙_ C ⟶ z y ⊗ (W i ⊗ (W j ⊗ W l))))
      (T' : ∀ i j l y : I, S.space (RibbonGen₁.m.comp (RibbonGen₁.m.tensor
        (RibbonGen₁.one RibbonGen₁.A))) ((i, j), l) y →ₗ[k]
          (𝟙_ C ⟶ z y ⊗ ((W i ⊗ W j) ⊗ W l))),
      (∀ (i j l x y : I) (v : S.space RibbonGen₁.m (j, l) x) (w : S.space RibbonGen₁.m (i, x) y),
        T i j l y (S.glue (RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor
              RibbonGen₁.m)) RibbonGen₁.a ((i, j), l) (i, (j, l)) y
            (S.symVec (.assoc RibbonGen₁.A RibbonGen₁.A RibbonGen₁.A) ((i, j), l))
            (S.glue RibbonGen₁.m ((RibbonGen₁.one RibbonGen₁.A).tensor RibbonGen₁.m) (i, (j, l))
              (i, x) y
              (S.union (RibbonGen₁.one RibbonGen₁.A) RibbonGen₁.m i i (j, l) x
                (S.symVec (.id RibbonGen₁.A) i) v) w)) =
          c i j l y • (Φ i x y w ≫ z y ◁ (W i ◁ bendEquiv k (z x) (W j ⊗ W l) (Φ j l x v)))) →
      (∀ (i j l x y : I) (v : S.space RibbonGen₁.m (i, j) x) (w : S.space RibbonGen₁.m (x, l) y),
        T' i j l y (S.glue RibbonGen₁.m (RibbonGen₁.m.tensor (RibbonGen₁.one RibbonGen₁.A))
            ((i, j), l) (x, l) y
            (S.union RibbonGen₁.m (RibbonGen₁.one RibbonGen₁.A) (i, j) x l l v
              (S.symVec (.id RibbonGen₁.A) l)) w) =
          c' i j l y • (Φ x l y w ≫ z y ◁ (bendEquiv k (z x) (W i ⊗ W j) (Φ i j x v) ▷ W l))) →
      (∀ (i j l y : I) (u : S.space (RibbonGen₁.m.comp (RibbonGen₁.m.tensor
          (RibbonGen₁.one RibbonGen₁.A))) ((i, j), l) y),
        c' i j l y • T i j l y
            (S.act (Paragraph.ofGen (G₂ := CylinderCell.{u}) ⟨.alpha, .alpha⟩) ((i, j), l) y u) =
          c i j l y • (T' i j l y u ≫ z y ◁ (α_ (W i) (W j) (W l)).hom)) →
    ∃ R : ∀ i j l y : I, S.space ((RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor
        RibbonGen₁.m)).comp RibbonGen₁.a) ((i, j), l) y →ₗ[k]
          (𝟙_ C ⟶ z y ⊗ (W i ⊗ (W j ⊗ W l))),
      (∀ (i j l x y : I) (v : S.space RibbonGen₁.m (j, l) x) (w : S.space RibbonGen₁.m (i, x) y),
        R i j l y (S.glue (RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor
              RibbonGen₁.m)) RibbonGen₁.a ((i, j), l) (i, (j, l)) y
            (S.symVec (.assoc RibbonGen₁.A RibbonGen₁.A RibbonGen₁.A) ((i, j), l))
            (S.glue RibbonGen₁.m ((RibbonGen₁.one RibbonGen₁.A).tensor RibbonGen₁.m) (i, (j, l))
              (i, x) y
              (S.union (RibbonGen₁.one RibbonGen₁.A) RibbonGen₁.m i i (j, l) x
                (S.symVec (.id RibbonGen₁.A) i) v) w)) =
          Φ i x y w ≫ z y ◁ (W i ◁ bendEquiv k (z x) (W j ⊗ W l) (Φ j l x v))) ∧
      ∀ (i j l x y : I) (v : S.space RibbonGen₁.m (i, j) x) (w : S.space RibbonGen₁.m (x, l) y),
        R i j l y (S.act (Paragraph.ofGen (G₂ := CylinderCell.{u}) ⟨.alpha, .alpha⟩) ((i, j), l) y
            (S.glue RibbonGen₁.m (RibbonGen₁.m.tensor (RibbonGen₁.one RibbonGen₁.A)) ((i, j), l)
              (x, l) y
              (S.union RibbonGen₁.m (RibbonGen₁.one RibbonGen₁.A) (i, j) x l l v
                (S.symVec (.id RibbonGen₁.A) l)) w)) =
          Φ x l y w ≫ z y ◁ (bendEquiv k (z x) (W i ⊗ W j) (Φ i j x v) ▷ W l ≫
            (α_ (W i) (W j) (W l)).hom) := by
  intro W c c' hc hc' T T' hT hT' hα
  refine ⟨fun i j l y => (c i j l y)⁻¹ • T i j l y, fun i j l x y v w => ?_,
    fun i j l x y v w => ?_⟩
  · rw [LinearMap.smul_apply, hT, smul_smul, inv_mul_cancel₀ (hc i j l y), one_smul]
  · have h := hα i j l y
      (S.glue RibbonGen₁.m (RibbonGen₁.m.tensor (RibbonGen₁.one RibbonGen₁.A)) ((i, j), l)
        (x, l) y (S.union RibbonGen₁.m (RibbonGen₁.one RibbonGen₁.A) (i, j) x l l v
          (S.symVec (.id RibbonGen₁.A) l)) w)
    rw [hT', Linear.smul_comp, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      smul_comm (c i j l y)] at h
    rw [LinearMap.smul_apply, smul_right_injective _ (hc' i j l y) h, smul_smul,
      inv_mul_cancel₀ (hc i j l y), one_smul]

/-- In a spanned system, if some values of the right tree are the composites and have `α` as the
associator, so do all values of the right tree that are the composites. -/
theorem alpha_of_exists_rightTreeValues (hS : S.IsSpanned) :
    let W : I → C := fun x => (HasRightDual.rightDual (z x) : C)
    (∃ R : ∀ i j l y : I, S.space ((RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor
        RibbonGen₁.m)).comp RibbonGen₁.a) ((i, j), l) y →ₗ[k]
          (𝟙_ C ⟶ z y ⊗ (W i ⊗ (W j ⊗ W l))),
      (∀ (i j l x y : I) (v : S.space RibbonGen₁.m (j, l) x) (w : S.space RibbonGen₁.m (i, x) y),
        R i j l y (S.glue (RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor
              RibbonGen₁.m)) RibbonGen₁.a ((i, j), l) (i, (j, l)) y
            (S.symVec (.assoc RibbonGen₁.A RibbonGen₁.A RibbonGen₁.A) ((i, j), l))
            (S.glue RibbonGen₁.m ((RibbonGen₁.one RibbonGen₁.A).tensor RibbonGen₁.m) (i, (j, l))
              (i, x) y
              (S.union (RibbonGen₁.one RibbonGen₁.A) RibbonGen₁.m i i (j, l) x
                (S.symVec (.id RibbonGen₁.A) i) v) w)) =
          Φ i x y w ≫ z y ◁ (W i ◁ bendEquiv k (z x) (W j ⊗ W l) (Φ j l x v))) ∧
      ∀ (i j l x y : I) (v : S.space RibbonGen₁.m (i, j) x) (w : S.space RibbonGen₁.m (x, l) y),
        R i j l y (S.act (Paragraph.ofGen (G₂ := CylinderCell.{u}) ⟨.alpha, .alpha⟩) ((i, j), l) y
            (S.glue RibbonGen₁.m (RibbonGen₁.m.tensor (RibbonGen₁.one RibbonGen₁.A)) ((i, j), l)
              (x, l) y
              (S.union RibbonGen₁.m (RibbonGen₁.one RibbonGen₁.A) (i, j) x l l v
                (S.symVec (.id RibbonGen₁.A) l)) w)) =
          Φ x l y w ≫ z y ◁ (bendEquiv k (z x) (W i ⊗ W j) (Φ i j x v) ▷ W l ≫
            (α_ (W i) (W j) (W l)).hom)) →
    ∀ R : ∀ i j l y : I, S.space ((RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor
        RibbonGen₁.m)).comp RibbonGen₁.a) ((i, j), l) y →ₗ[k]
          (𝟙_ C ⟶ z y ⊗ (W i ⊗ (W j ⊗ W l))),
      (∀ (i j l x y : I) (v : S.space RibbonGen₁.m (j, l) x) (w : S.space RibbonGen₁.m (i, x) y),
        R i j l y (S.glue (RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor
              RibbonGen₁.m)) RibbonGen₁.a ((i, j), l) (i, (j, l)) y
            (S.symVec (.assoc RibbonGen₁.A RibbonGen₁.A RibbonGen₁.A) ((i, j), l))
            (S.glue RibbonGen₁.m ((RibbonGen₁.one RibbonGen₁.A).tensor RibbonGen₁.m) (i, (j, l))
              (i, x) y
              (S.union (RibbonGen₁.one RibbonGen₁.A) RibbonGen₁.m i i (j, l) x
                (S.symVec (.id RibbonGen₁.A) i) v) w)) =
          Φ i x y w ≫ z y ◁ (W i ◁ bendEquiv k (z x) (W j ⊗ W l) (Φ j l x v))) →
      ∀ (i j l x y : I) (v : S.space RibbonGen₁.m (i, j) x) (w : S.space RibbonGen₁.m (x, l) y),
        R i j l y (S.act (Paragraph.ofGen (G₂ := CylinderCell.{u}) ⟨.alpha, .alpha⟩) ((i, j), l) y
            (S.glue RibbonGen₁.m (RibbonGen₁.m.tensor (RibbonGen₁.one RibbonGen₁.A)) ((i, j), l)
              (x, l) y
              (S.union RibbonGen₁.m (RibbonGen₁.one RibbonGen₁.A) (i, j) x l l v
                (S.symVec (.id RibbonGen₁.A) l)) w)) =
          Φ x l y w ≫ z y ◁ (bendEquiv k (z x) (W i ⊗ W j) (Φ i j x v) ▷ W l ≫
            (α_ (W i) (W j) (W l)).hom) := by
  rintro W ⟨R₀, h₀, hα⟩ R hR i j l x y v w
  rw [show R i j l y = R₀ i j l y from rightTreeValues_unique hS fun x' v' w' =>
    (hR i j l x' y v' w').trans (h₀ i j l x' y v' w').symm]
  exact hα i j l x y v w

end ShortProofs.TuraevViroExtended.Pieces

end
