import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.FamilyBoxesPoint
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.FamilyBoxesTuples
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ToFamilies
import Canon.Other.Proofs.Lemmas.HigherCategory.FactorizationHomology.OneSmash

/-!
# Pieces of a bordism over interior cut boxes as tuples

For a framed bordism over the point, the tuples of pieces over interior cut boxes are the tuples
of the open pieces of its framed manifold, naturally in the boxes and over the identification
`⟨1⟩ ∧ X = X` of finite pointed sets.

## Main definitions

* `Canon.Bordism.CutBoxes.piecesIso`: the natural isomorphism.
-/

open CategoryTheory Opposite Set

namespace Canon

/-- A member equal to another is an open part of it. -/
theorem FramedMember.isOpenPart_of_eq {n : ℕ} {a : SimplexCategory} {T T' : FramedMember n a}
    (h : T = T') : T.IsOpenPart (𝟙 a) T' := by
  subst h
  exact FramedMember.IsOpenPart.refl T

/-- Tuples over `⟨1⟩ ∧ I` and over `I` with the same members are isomorphic. -/
noncomputable def FamilyTuple.oneSmashIso {n : ℕ} {a : SimplexCategory} {I : SegalGamma}
    {t : Fin (SegalGamma.smash.obj (SegalGamma.mk 1, I)).card → FramedMember n a}
    {t' : Fin I.card → FramedMember n a} {h : ∀ i, (t i).HasTransports}
    {h' : ∀ i, (t' i).HasTransports}
    (e : ∀ i, t i = t' (Fin.cast (Nat.one_mul _) i)) :
    (⟨a, SegalGamma.smash.obj (SegalGamma.mk 1, I), t, h⟩ : FamilyTuple n) ≅
      ⟨a, I, t', h'⟩ where
  hom :=
    { simplexMap := 𝟙 a
      map := SegalGamma.oneSmash I
      isOpenPart := fun i j hij ↦ by
        obtain rfl := Option.some.inj hij
        exact FramedMember.isOpenPart_of_eq (e i)
      disjoint := fun i i' j hne hi hi' ↦ absurd
        (Fin.cast_injective _ ((Option.some.inj hi).trans (Option.some.inj hi').symm)) hne }
  inv :=
    { simplexMap := 𝟙 a
      map := SegalGamma.oneSmashInv I
      isOpenPart := fun i j hij ↦ by
        obtain rfl := Option.some.inj hij
        exact FramedMember.isOpenPart_of_eq (e (Fin.cast (Nat.one_mul _).symm i)).symm
      disjoint := fun i i' j hne hi hi' ↦ absurd
        (Fin.cast_injective _ ((Option.some.inj hi).trans (Option.some.inj hi').symm)) hne }
  hom_inv_id := FamilyTuple.Hom.ext (Category.comp_id _) (SegalGamma.oneSmash_inv I)
  inv_hom_id := FamilyTuple.Hom.ext (Category.comp_id _) (SegalGamma.oneSmashInv_oneSmash I)

namespace Bordism.CutBoxes

variable {n : ℕ} {k : MultiSimplex n}
  (b : StructuredFamily (framingStructure n) (SegalGamma.mk 1).card (fun i ↦ (k i).len)
    (SimplexCategory.mk 0))

/-- A framed piece over interior cut boxes is the member over the point of the piece of the framed
manifold. -/
theorem framedMember_toFamilyBoxes
    (X : (IsInterior (k := k) (I := b.family.intervals)).FullSubcategory)
    (β : Fin (1 * ∏ i, (X.obj.index i).len)) :
    FamilyBoxes.framedMember b (𝟙 (SegalGamma.mk 1))
        ((toFamilyBoxes k b.family.intervals).obj X) β =
      (b.family.isBordismFamily_total.thickenedManifold b.str).openMember
        (((pieces (b.family.isBordismFamily_total.thickenedManifold b.str) k
          b.family.intervals).obj X.obj).member (Fin.cast (Nat.one_mul _) β)) := by
  have key : ∀ {T T' : FramedMember n (SimplexCategory.mk 0)}, T.carrier = T'.carrier →
      HEq T.framing T'.framing → T = T' := by
    rintro ⟨c, _, ψ⟩ ⟨c', _, ψ'⟩ (rfl : c = c') h
    obtain rfl := eq_of_heq h
    rfl
  exact key (member_toFamilyBoxes b X β) (memberFraming_toFamilyBoxes b X β)

/-- The pieces of a family over interior cut boxes, at the single label. -/
noncomputable def interiorPieces :
    (IsInterior (k := k) (I := b.family.intervals)).FullSubcategory ⥤ FamilyTuple n :=
  (toFamilyBoxes k b.family.intervals).prod'
    ((Functor.const _).obj (Under.mk (𝟙 (SegalGamma.mk 1)))) ⋙ FamilyBoxes.pieces b

/-- The identification of the pieces over one family of interior cut boxes. -/
noncomputable def piecesAppIso
    (X : (IsInterior (k := k) (I := b.family.intervals)).FullSubcategory) :
    (interiorPieces b).obj X ≅ OpenTuple.familyTuple
      ((pieces (b.family.isBordismFamily_total.thickenedManifold b.str) k
        b.family.intervals).obj X.obj) :=
  FamilyTuple.oneSmashIso (framedMember_toFamilyBoxes b X)

/-- Pieces over interior cut boxes are the open pieces of the framed manifold. -/
noncomputable def piecesIso :
    interiorPieces b ≅ ObjectProperty.ι _ ⋙
      pieces (b.family.isBordismFamily_total.thickenedManifold b.str) k b.family.intervals ⋙
        OpenTuple.toFamilyTuple _ :=
  NatIso.ofComponents (piecesAppIso b) fun f ↦
    FamilyTuple.Hom.ext rfl (SegalGamma.oneSmash_naturality
      ((SegalGamma.ofSimplices n).map f.hom.1.op))

/-- The identification of pieces lies over the identification `⟨1⟩ ∧ X = X`. -/
theorem piecesIso_hom_app_map
    (X : (IsInterior (k := k) (I := b.family.intervals)).FullSubcategory) :
    ((piecesIso b).hom.app X).map = SegalGamma.oneSmash _ :=
  rfl

end Bordism.CutBoxes

end Canon
