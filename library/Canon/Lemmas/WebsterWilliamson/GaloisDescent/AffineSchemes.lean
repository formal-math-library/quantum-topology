import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SchemeCharts
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SchemeSmall

/-!
# Affine schemes over a quotient stack

A smooth scheme of finite type over a quotient stack `S` over `k`, or over an extension `F` of `k`,
is an affine scheme over `S`. A morphism of affine schemes over `S` need not be linear over `F`.

## Main definitions

* `WebsterWilliamson.QuotientStack.AffineScheme S`: the affine schemes over `S`.
* `WebsterWilliamson.QuotientStack.LisseEtale.toAffine S F`,
  `WebsterWilliamson.QuotientStack.Chart.toAffine S F`: the affine schemes of the lisse-étale site
  and of the charts.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k]

/-- An affine scheme over a quotient stack: an algebra with a point of the space. -/
structure AffineScheme (S : QuotientStack k) : Type 1 where
  /-- The algebra of functions on the scheme. -/
  ring : CommAlgCat.{0} k
  /-- The map from the scheme to the space. -/
  point : S.Points ring

variable {S : QuotientStack k}

namespace AffineScheme

/-- A morphism of affine schemes over a quotient stack: a map of functions and an isomorphism of the
maps to the quotient stack. -/
@[ext]
structure Hom (X Y : AffineScheme S) : Type where
  /-- The map of functions. -/
  algHom : Y.ring →ₐ[k] X.ring
  /-- The element of the group that relates the two maps to the space. -/
  translation : S.Group X.ring
  translation_smul : translation • X.point = mapPoint algHom Y.point

instance : Category (AffineScheme S) where
  Hom := Hom
  id X := ⟨AlgHom.id k _, 1, (one_smul _ _).trans (mapPoint_id _).symm⟩
  comp f g := ⟨f.algHom.comp g.algHom, mapGroup f.algHom g.translation * f.translation, by
    rw [mul_smul, f.translation_smul, ← mapPoint_smul, g.translation_smul, mapPoint_comp]⟩
  id_comp f := Hom.ext (AlgHom.comp_id _) ((congrArg (· * _) (mapGroup_id _)).trans (mul_one _))
  comp_id f := Hom.ext (AlgHom.id_comp _) ((congrArg (· * _) (map_one _)).trans (one_mul _))
  assoc f g h := Hom.ext (AlgHom.comp_assoc ..) <| by
    change mapGroup (f.algHom.comp g.algHom) _ * (_ * _) = mapGroup _ (_ * _) * _
    rw [mapGroup_comp, map_mul, mul_assoc]

variable {X Y Z : AffineScheme S}

@[ext]
theorem hom_ext {f g : X ⟶ Y} (h : f.algHom = g.algHom) (h' : f.translation = g.translation) :
    f = g :=
  Hom.ext h h'

@[simp]
theorem algHom_id : (𝟙 X : X ⟶ X).algHom = AlgHom.id k _ := rfl

@[simp]
theorem translation_id : (𝟙 X : X ⟶ X).translation = 1 := rfl

@[simp]
theorem algHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).algHom = f.algHom.comp g.algHom := rfl

@[simp]
theorem translation_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).translation = mapGroup f.algHom g.translation * f.translation := rfl

end AffineScheme

variable (S)

/-- The affine schemes of the lisse-étale site over an extension of the base field. -/
@[simps]
def LisseEtale.toAffine (F : Type) [Field F] [Algebra k F] [Algebra.IsSeparable k F] :
    LisseEtale S F ⥤ AffineScheme S where
  obj p := ⟨p.ring, p.point⟩
  map f := ⟨f.algHom, f.translation, f.translation_smul⟩

/-- Over the base field, the lisse-étale site is a full subcategory of the affine schemes. -/
def LisseEtale.fullyFaithfulToAffine : (toAffine S k).FullyFaithful where
  preimage f := .mk f.algHom (Subsingleton.elim _ _) f.translation f.translation_smul

instance : (LisseEtale.toAffine S k).Full := (LisseEtale.fullyFaithfulToAffine S).full

instance : (LisseEtale.toAffine S k).Faithful := (LisseEtale.fullyFaithfulToAffine S).faithful

/-- The affine schemes of the charts. -/
@[simps]
def Chart.toAffine [Fintype k] (F : Type) [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] :
    Chart S F ⥤ AffineScheme S where
  obj p := ⟨.of k p.ring, p.point⟩
  map f := ⟨f.algHom, f.translation, f.translation_smul⟩

end WebsterWilliamson.QuotientStack
