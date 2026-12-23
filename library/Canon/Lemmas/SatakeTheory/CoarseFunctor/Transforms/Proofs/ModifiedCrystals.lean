import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.MetCovectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.RelativeLifting

/-!
# Crystals given by modifications

A crystal `P` on the product of a prestack `Z` and a scheme `Γ` may be given, locally, by a crystal
`K` on `Γ` and the inverse image of a crystal `N` on another prestack under modifications of the
points of `Z`.

## Main definitions

* `SatakeTheory.Transforms.IsModified`: the local structure of `P`.
* `SatakeTheory.Transforms.LocalModification`: the same over an open part of the scheme.
* `SatakeTheory.Transforms.IsCompatible`: covectors that agree under modifications.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Pretriangulated SSet InfinityCat DerivedGeometry
  DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open AlgebraicGeometry (Spec Scheme IsProper IsIntegral)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k]

section Definitions

variable {W X Y E B : ClassicalPrestack k}

/-- The restriction of crystals to a point of a prestack that maps to theirs. -/
abbrev atPoint (F : W.toBasedCategory ⥤ᵇ X.toBasedCategory) (w : W.obj) :
    Crystals X ⥤ Crystals (schemePoints (pointSpec w)) :=
  Crystals.pull ((pointFunctor W (𝟙 (pointSpec w))).comp F)

variable {A : Type u} [CommRing A] [Algebra k A] {N : Crystals B} {P : Crystals E}

/-- **Crystals that are locally given by modifications**.  The points of `W` are points of `E` with
a modification of their first component, of type given by the second one; `r` forgets the
modification, `t` is the second component and `q` the result. -/
structure IsModified (r : W.toBasedCategory ⥤ᵇ E.toBasedCategory)
    (t : E.toBasedCategory ⥤ᵇ Y.toBasedCategory) (q : W.toBasedCategory ⥤ᵇ B.toBasedCategory)
    (K : Crystals Y) (ν : A →ₐ[k] End N) (π : A →ₐ[k] End P) : Prop where
  isFormallySmooth : IsFormallySmooth (prodLift q (r.comp t))
  isDetermined : IsDetermined q r
  exists_iso (e : E.obj) (_ : Algebra.FiniteType k (E.p.obj e)) (p : PrimeSpectrum (E.p.obj e)) :
    ∃ (w : W.obj) (f : e ⟶ r.obj w), (E.p.map f).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (E.p.map f).hom.toRingHom) ∧
      ∃ i : (atPoint r w).obj P ≅ (atPoint (r.comp t) w).obj K ⊗ (atPoint q w).obj N,
        ∀ a, mapAction (atPoint r w) π a ≫ i.hom =
          i.hom ≫ tensorAction _ (mapAction (atPoint q w) ν) a

/-- An open part of a scheme over the field. -/
abbrev openPart {Γ : Over (Spec (.of k))} (U : Γ.left.Opens) : Over (Spec (.of k)) :=
  Over.mk (U.ι ≫ Γ.hom)

/-- The inclusion of an open part. -/
abbrev openPartι {Γ : Over (Spec (.of k))} (U : Γ.left.Opens) : openPart U ⟶ Γ :=
  Over.homMk U.ι

/-- The restriction of crystals on a scheme to an open part. -/
abbrev openPull {Γ : Over (Spec (.of k))} (U : Γ.left.Opens) :
    Crystals (schemePoints Γ) ⥤ Crystals (schemePoints (openPart U)) :=
  Crystals.pull (schemeMap (openPartι U))

variable {Z : ClassicalPrestack k}

/-- **A description by modifications over an open part of the types** of a crystal on a product. -/
structure LocalModification {Γ : Over (Spec (.of k))} (s : E.toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (t : E.toBasedCategory ⥤ᵇ (schemePoints Γ).toBasedCategory) (ν : A →ₐ[k] End N)
    (π : A →ₐ[k] End P) (U : Γ.left.Opens) (K : Crystals (schemePoints (openPart U))) where
  /-- The part of the product over the open set. -/
  part : ClassicalPrestack k
  /-- Its points with a modification. -/
  points : ClassicalPrestack k
  /-- The inclusion of the part. -/
  inclusion : part.toBasedCategory ⥤ᵇ E.toBasedCategory
  /-- The types of points of the part. -/
  type : part.toBasedCategory ⥤ᵇ (schemePoints (openPart U)).toBasedCategory
  isProduct : IsProduct (inclusion.comp s) type
  inclusion_comp : inclusion.comp t = type.comp (schemeMap (openPartι U))
  /-- The map that forgets the modification. -/
  forget : points.toBasedCategory ⥤ᵇ part.toBasedCategory
  /-- The result of the modification. -/
  result : points.toBasedCategory ⥤ᵇ B.toBasedCategory
  isModified : IsModified forget type result K ν (mapAction (Crystals.pull inclusion) π)

namespace LocalModification

variable {Γ : Over (Spec (.of k))} {s : E.toBasedCategory ⥤ᵇ Z.toBasedCategory}
  {t : E.toBasedCategory ⥤ᵇ (schemePoints Γ).toBasedCategory} {ν : A →ₐ[k] End N}
  {π : A →ₐ[k] End P} {U : Γ.left.Opens} {K : Crystals (schemePoints (openPart U))}
  (M : LocalModification s t ν π U K)

/-- The point that is modified. -/
abbrev base : M.points.toBasedCategory ⥤ᵇ Z.toBasedCategory :=
  M.forget.comp (M.inclusion.comp s)

/-- The type of a modification. -/
abbrev kind : M.points.toBasedCategory ⥤ᵇ (schemePoints (openPart U)).toBasedCategory :=
  M.forget.comp M.type

end LocalModification

variable (p : W.toBasedCategory ⥤ᵇ Z.toBasedCategory)
  (g : W.toBasedCategory ⥤ᵇ Y.toBasedCategory) (q : W.toBasedCategory ⥤ᵇ B.toBasedCategory)

/-- A covector at the image of a point agrees with a covector at another image on the deformations
of the point with a constant image in `Y`. -/
def IsCompatible {x : Z.obj} (ξ : Covector x) {w : W.obj} (m : x ⟶ p.obj w)
    (ν : Covector (q.obj w)) : Prop :=
  ∃ ξ' : Covector (p.obj w), ξ.IsExtension m ξ' ∧ ∀ ⦃y : W.obj⦄ (f : y ⟶ w)
    (j : g.obj w ⟶ g.obj y) (D : tangentVectors (W.p.map f).hom), j ≫ g.map f = 𝟙 _ →
      (∀ a, D.1 (algebraIso g y ((Y.p.map j).hom a)) = 0) →
        (ν.pullback q).toFun f D = (ξ'.pullback p).toFun f D

/-- The character of an algebra at an image of a point whose other image lies over a point with a
character. -/
def imageCharacter {x : Z.obj} (χ : A →ₐ[k] Z.p.obj x) {w : W.obj} (m : x ⟶ p.obj w) :
    A →ₐ[k] B.p.obj (q.obj w) :=
  (algebraIso q w).symm.toAlgHom.comp (pointCharacter p χ m)

variable (B) in
/-- Smooth charts reach all points. -/
def HasCharts : Prop :=
  ∃ (Λ : Type (u + 1)) (c : Λ → B.obj), (∀ l, B.HasInfinitesimalLifting (c l) ∧
    Algebra.Smooth k (B.p.obj (c l))) ∧ ∀ b, B.IsLocallyReached RingHom.Smooth c b

end Definitions

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

section Covectors

variable {W Z E B Y : ClassicalPrestack k} (p : W.toBasedCategory ⥤ᵇ Z.toBasedCategory)
  (g : W.toBasedCategory ⥤ᵇ Y.toBasedCategory) (q : W.toBasedCategory ⥤ᵇ B.toBasedCategory)
  {A : Type u} [CommRing A] [Algebra k A] {N : Crystals B} (ν : A →ₐ[k] End N) {x : Z.obj}
  (χ : A →ₐ[k] Z.p.obj x) (ξ : Covector x) (w : W.obj)

/-- A crystal has a characteristic covector at the image of a point over an algebraically closed
field that is compatible with a given one. -/
def IsCompatiblePoint : Prop :=
  ∃ (m : x ⟶ p.obj w) (h : IsField (B.p.obj (q.obj w)))
    (_ : letI := h.toField; IsAlgClosed (B.p.obj (q.obj w))) (_ : IsDomain (B.p.obj (q.obj w)))
    (η : Covector (q.obj w)), IsCompatible p g q ξ m η ∧
      Crystals.IsCharacteristic ν (imageCharacter p q χ m) η

variable {w} in
/-- A crystal has a characteristic covector at the image of a point over an algebraically closed
field that has the same pullback as a given one. -/
def IsEqualPoint (m : x ⟶ p.obj w) : Prop :=
  ∃ (h : IsField (B.p.obj (q.obj w))) (_ : letI := h.toField; IsAlgClosed (B.p.obj (q.obj w)))
    (_ : IsDomain (B.p.obj (q.obj w))) (η : Covector (q.obj w)) (ξ' : Covector (p.obj w)),
    ξ.IsExtension m ξ' ∧ η.pullback q = ξ'.pullback p ∧
      Crystals.IsCharacteristic ν (imageCharacter p q χ m) η

end Covectors

end SatakeTheory.Transforms

end
