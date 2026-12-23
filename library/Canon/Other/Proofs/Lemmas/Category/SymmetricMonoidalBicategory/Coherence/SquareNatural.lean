import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Compatible
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ExchangeCubes

/-!
# Squares of structure 1-morphisms and their inverses

The squares of the associator and the unitors and their mates are compatible with the units and
counits of these equivalences, and tensor products of compatible squares are compatible along
inverse cells. With the cubes of the structure squares, a cell built from coherence cells is
natural as soon as each of its parts is: naturality is proved one cell at a time from the source,
the squares in between being inferred.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {a a' b b' c c' d d' : M}

/-- The squares of an associator and of its inverse are compatible with the unit. -/
theorem isCompatible_associator_unit (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    BicatSquare.IsCompatible (BicatSquare.id (tensorHom (tensorHom f g) h))
      (BicatSquare.paste (associatorNat f g h) (associatorInvNat f g h))
      (associator a b c).unit (associator a' b' c').unit := by
  simpa using (BicatSquare.isCompatible_paste_mate (associatorNat f g h)).symm

/-- The squares of an associator and of its inverse are compatible with the counit. -/
theorem isCompatible_associator_counit (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    BicatSquare.IsCompatible (BicatSquare.paste (associatorInvNat f g h) (associatorNat f g h))
      (BicatSquare.id (tensorHom f (tensorHom g h))) (associator a b c).counit
      (associator a' b' c').counit :=
  BicatSquare.isCompatible_mate_paste (associatorNat f g h)

/-- The squares of a left unitor and of its inverse are compatible with the unit. -/
theorem isCompatible_leftUnitor_unit (h : c ⟶ c') :
    BicatSquare.IsCompatible (BicatSquare.id (tensorHom (𝟙 unit) h))
      (BicatSquare.paste (leftUnitorNat h) (leftUnitorNat h).mate) (leftUnitor c).unit
      (leftUnitor c').unit := by
  simpa using (BicatSquare.isCompatible_paste_mate (leftUnitorNat h)).symm

/-- The squares of a left unitor and of its inverse are compatible with the counit. -/
theorem isCompatible_leftUnitor_counit (h : c ⟶ c') :
    BicatSquare.IsCompatible (BicatSquare.paste (leftUnitorNat h).mate (leftUnitorNat h))
      (BicatSquare.id h) (leftUnitor c).counit (leftUnitor c').counit :=
  BicatSquare.isCompatible_mate_paste (leftUnitorNat h)

/-- The squares of a right unitor and of its inverse are compatible with the counit. -/
theorem isCompatible_rightUnitor_counit (h : c ⟶ c') :
    BicatSquare.IsCompatible (BicatSquare.paste (rightUnitorNat h).mate (rightUnitorNat h))
      (BicatSquare.id (tensorHom h (𝟙 unit))) (rightUnitor c).counit (rightUnitor c').counit :=
  BicatSquare.isCompatible_mate_paste (rightUnitorNat h)

/-- Compatibility along an inverse tensor product of cells. -/
theorem isCompatible_tensorIso_symm {u u₁ : a ⟶ b} {v v₁ : a' ⟶ b'} {f : a ⟶ a'} {g : b ⟶ b'}
    {u' u₁' : c ⟶ d} {v' v₁' : c' ⟶ d'} {f' : c ⟶ c'} {g' : d ⟶ d'}
    {s : BicatSquare u v f g} {s₁ : BicatSquare u₁ v₁ f g} {t : BicatSquare u' v' f' g'}
    {t₁ : BicatSquare u₁' v₁' f' g'} {p : u₁ ≅ u} {q : v₁ ≅ v} {p' : u₁' ≅ u'} {q' : v₁' ≅ v'}
    (hs : BicatSquare.IsCompatible s s₁ p.symm q.symm)
    (ht : BicatSquare.IsCompatible t t₁ p'.symm q'.symm) :
    BicatSquare.IsCompatible (BicatSquare.tensor s t) (BicatSquare.tensor s₁ t₁)
      (tensorIso p p').symm (tensorIso q q').symm :=
  hs.tensor ht

end Canon.SymmetricMonoidalBicategoryData
