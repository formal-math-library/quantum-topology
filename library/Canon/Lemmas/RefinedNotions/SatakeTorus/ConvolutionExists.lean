import Canon.Lemmas.RefinedNotions.SatakeTorus.Exchange
import Canon.Lemmas.StatementNotions.SatakeTorus.FusionUnique

/-!
# The monoidal structure carried from the stalks is convolution

The equivalence with stalks makes the Satake category on the affine Grassmannian of a torus a
monoidal category.  Its tensor products are the convolution products `A ⋆ B = m_!(A ⊠̃ B)`, its
associativity constraint takes `(a ⋆ b) ⋆ c` to `a ⋆ (b ⋆ c)`, and the constraint of fusion takes
`a ⋆ b` to `b ⋆ a`.

## Main results

* `RefinedNotions.SatakeTorus.exists_products`: the tensor products are convolution products.
* `RefinedNotions.SatakeTorus.exists_convolutionStructure`: the monoidal structure is a convolution.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory LanglandsStatement
open LanglandsSatake.Torus StatementNotions.SatakeTorus

namespace RefinedNotions.SatakeTorus

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (M : Type u) [AddCommGroup M]
  [Module.Free ℤ M] [Module.Finite ℤ M]

/-- **The tensor products carried from the stalks are convolution products**, functorially.  The
associativity constraint takes `(a ⋆ b) ⋆ c` to `a ⋆ (b ⋆ c)`, and for every smooth connected curve
the constraint of fusion takes `a ⋆ b` to `b ⋆ a`. -/
theorem exists_products :
    letI := convolutionMonoidal k M
    letI : MonoidalCategory (TorusDModule k M) := Monoidal.transport (dModuleEquivalence k M).symm
    ∃ product : ∀ A B : TorusDModule k M, ConvolutionProduct A B (A ⊗ B),
      (∀ {A A' B B' : TorusDModule k M} (φ : A ⟶ A') (ψ : B ⟶ B') {R : CommAlgCat.{u} k}
        {g : LoopGroup k (AddMonoidAlgebra k M) (Red R)}
        {x y z : (loopQuotient k (AddMonoidAlgebra k M)).obj (Red R)}
        {p : (twistedSquare k (AddMonoidAlgebra k M)).obj (Red R)} (h : IsTwistedClass g x y z p)
        (a : A.crystal.value R x) (b : B.crystal.value R y),
        Crystal.valueMap (φ ⊗ₘ ψ).1 R z ((product A B).mul h a b) =
          (product A' B').mul h (Crystal.valueMap φ.1 R x a) (Crystal.valueMap ψ.1 R y b)) ∧
      (∀ (A B C : TorusDModule k M) {R : CommAlgCat.{u} k}
        {g g' : LoopGroup k (AddMonoidAlgebra k M) (Red R)}
        {x y w xy yw xyw : (loopQuotient k (AddMonoidAlgebra k M)).obj (Red R)}
        {p p' q q' : (twistedSquare k (AddMonoidAlgebra k M)).obj (Red R)}
        (h : IsTwistedClass g x y xy p) (h' : IsTwistedClass (g * g') xy w xyw p')
        (j : IsTwistedClass g' y w yw q) (j' : IsTwistedClass g x yw xyw q')
        (a : A.crystal.value R x) (b : B.crystal.value R y) (c : C.crystal.value R w),
        Crystal.valueMap (α_ A B C).hom.1 R xyw
            ((product (A ⊗ B) C).mul h' ((product A B).mul h a b) c) =
          (product A (B ⊗ C)).mul j' a ((product B C).mul j b c)) ∧
      ∀ (X : Over (Spec (CommRingCat.of k))) [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
        [ConnectedSpace X.left] {A B : TorusDModule k M} {R : CommAlgCat.{u} k}
        {g g' : LoopGroup k (AddMonoidAlgebra k M) (Red R)}
        {x y z : (loopQuotient k (AddMonoidAlgebra k M)).obj (Red R)}
        {p p' : (twistedSquare k (AddMonoidAlgebra k M)).obj (Red R)} (h : IsTwistedClass g x y z p)
        (h' : IsTwistedClass g' y x z p') (a : A.crystal.value R x) (b : B.crystal.value R y),
        Crystal.valueMap ((dModuleEquivalence k M).inverse.map
            (fusionConstraint X ((dModuleEquivalence k M).functor.obj A)
              ((dModuleEquivalence k M).functor.obj B)).hom).1 R z ((product A B).mul h a b) =
          (product B A).mul h' b a :=
  let hs {A B : TorusDModule k M} (φ : A ⟶ B) := funext fun y => stalksDModuleIso_naturality φ y
  let c := convolutionOfStalks (dModuleEquivalence k M) stalksDModuleIso hs
  ⟨c.product, c.natural, c.mul_assoc, fun X _ _ _ _ _ _ _ _ _ _ _ _ _ h h' a b => by
      rw [← eq_fusionConstraint X ((isTorusFusion_iff_map_comp.1
        (isTorusFusion_plainConvolutionSymmetric k M)) _ _)]
      exact valueMap_exchangeBack_mul (dModuleEquivalence k M) stalksDModuleIso
        (fun φ => funext fun y => stalksDModuleIso_naturality φ y) h h' a b⟩

/-- **The monoidal structure carried from the stalks is a convolution.** -/
theorem exists_convolutionStructure :
    letI := convolutionMonoidal k M
    ∃ c : ConvolutionStructure k M,
      c.toMonoidalCategory = Monoidal.transport (dModuleEquivalence k M).symm :=
  ⟨convolutionOfStalks (dModuleEquivalence k M) stalksDModuleIso fun φ =>
    funext fun y => stalksDModuleIso_naturality φ y, rfl⟩

variable {k M} in
/-- A convolution, with its monoidal structure written in another way. -/
def withMonoidal (c : ConvolutionStructure k M) {m : MonoidalCategory (TorusDModule k M)}
    (h : c.toMonoidalCategory = m) : ConvolutionStructure k M where
  toMonoidalCategory := m
  product := h ▸ c.product
  natural := by subst h; exact c.natural
  mul_assoc := by subst h; exact c.mul_assoc

end RefinedNotions.SatakeTorus

end
