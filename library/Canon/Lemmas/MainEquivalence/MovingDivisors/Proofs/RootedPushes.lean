import Canon.Lemmas.MainEquivalence.Covectors.Isomorphisms
import Canon.Lemmas.MainEquivalence.MovingDivisors.FamilyProduct
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.LabelledPairs
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PushedPairs
import Canon.Lemmas.StatementNotions.InducedBundle.AffineGroup

/-!
# Bundles with a push and a square root

Let the bundles for `P` have canonical square roots of a line at the bundles for `G` that they
induce. A bundle of a type with a push to a fixed bundle, over `S`, then gives a pair of bundles
that agree off the zeros of the section, with a square root at the first one.

## Main definitions

* `MainEquivalence.rootPoint`: a square root over `S`.
* `MainEquivalence.pairOfArrow`: the pair of an arrow.
* `MainEquivalence.rootOfType`: the canonical root at a bundle of a given type.
* `MainEquivalence.TypePush.SectionMap.rootedPair`: the pair of a bundle with a push.

## Main result

* `MainEquivalence.TypePush.SectionMap.nonempty_rootedPair_iso`: it is the pair of the push.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsSpectral DerivedGeometry LanglandsStatement
open LanglandsTheory.BunPicard (inducedFunctor)
open DerivedGeometry.ClassicalPrestack SatakeTheory.MainEquivalence

namespace MainEquivalence

section Root

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {H : Type u} [CommRing H] [HopfAlgebra k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {S : CommAlgCat.{u} k}

/-- A bundle with a square root, over an affine scheme. -/
def rootPoint (Q : (squareRootGerbe L).obj) (f : S ⟶ (squareRootGerbe L).p.obj Q) :
    (squareRootGerbe (lineOver L S)).obj where
  point := ⟨Q.point, ⟨_, f⟩, Iso.refl _, IsHomLift.id rfl⟩
  root := Q.root
  invertible := Q.invertible
  square := Q.square
  square_surjective := Q.square_surjective

end Root

section Arrow

variable {k : Type u} [Field k] {Y B : ClassicalPrestack k}
  {τ : Y.toBasedCategory ⥤ᵇ B.toBasedCategory} {b₀ : B.obj}

/-- A point with an arrow from `b₀` to its image, as a pair of points. -/
def pairOfArrow (y : Y.obj) (β : b₀ ⟶ τ.obj y) : (fiberProduct τ (pointsTo b₀)).obj :=
  let q : (sliceBase b₀).obj := ⟨τ.obj y, β⟩
  have h : B.p.IsHomLift (𝟙 (B.p.obj (τ.obj y))) ((sliceToPointsProj b₀).app q) :=
    (sliceToPointsProj b₀).isHomLift' q
  { fst := y
    snd := (sliceToPoints b₀).obj q
    iso := (@asIso _ _ _ _ _ (isIso_of_isHomLift_id h)).symm
    isHomLift := @isHomLift_inv _ _ _ _ _ (τ.w_obj y).symm _ _ _ (isIso_of_isHomLift_id h) h }

/-- Maps of points that respect the arrows are maps of pairs. -/
def pairOfArrowMap {y y' : Y.obj} {β : b₀ ⟶ τ.obj y} {β' : b₀ ⟶ τ.obj y'} (m : y ⟶ y')
    (h : β ≫ τ.map m = β') : pairOfArrow y β ⟶ pairOfArrow y' β' :=
  let q : (sliceBase b₀).obj := ⟨τ.obj y, β⟩
  let q' : (sliceBase b₀).obj := ⟨τ.obj y', β'⟩
  let f : q ⟶ q' := ⟨τ.map m, h⟩
  ⟨m, (sliceToPoints b₀).map f, comp_inv_of_comp_eq
    (isIso_of_isHomLift_id ((sliceToPointsProj b₀).isHomLift' _))
    (isIso_of_isHomLift_id ((sliceToPointsProj b₀).isHomLift' _))
    ((sliceToPointsProj b₀).naturality f)⟩

end Arrow

/-- Restriction respects composites with identities. -/
theorem PartialBundle.restrictionMap_id_comp {k : CommRingCat.{u}} {X G U : Over (Spec k)}
    [GrpObj G] {S : CommAlgCat.{u} k} {p : U ⟶ (algSpec k).obj (op S)} {v : U ⟶ X}
    {b b' : BunPoint X G} (m : b ⟶ b') {f f₁ : S ⟶ b.algebra} {f' : S ⟶ b'.algebra}
    (h : f ≫ 𝟙 b.algebra = f₁) (h' : f₁ ≫ m.map = f') (h'' : f ≫ m.map = f') :
    restrictionMap (p := p) v (𝟙 b) h ≫ restrictionMap v m h' = restrictionMap v m h'' := by
  refine (restrictionMap_comp (p := p) v (𝟙 b) m h h' ?_).symm.trans ?_
  · rwa [Category.id_comp]
  · congr 1

section Pushes

variable {k : Type u} [Field k] {X P M : Over (Spec (CommRingCat.of k))}
  [GrpObj P] [GrpObj M] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom]
  [LocallyOfFinitePresentation M.hom] {c : Contraction P} {c' : Contraction M} {V V₀ : BunPoint X M}
  {t : TypePush c' V V₀} {S : CommAlgCat.{u} k}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
  (r : t.SectionMap s) {E₀ : BundlesOfType X π V₀} {j : P ⟶ hopfGroup k H} [IsMonHom j]
  {g : E₀.right.algebra ⟶ S}
  (hg : ∀ {E : BundlesOfType X π V} (p : t.Push c E E₀), g ≫ r.base ≫ E.hom.map = p.base)

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

variable {L : StackLine (bunStack X (hopfGroup k H))}
  {R : BunPoint X P ⥤ (squareRootGerbe L).obj}
  (i : R ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X j)
  (z : (t.pushPrestack c E₀).obj)

section Types

variable (f : S ⟶ V.algebra) (E : BundlesOfType X π V)

/-- If the type lies over `S`, the functions on `S` go to those of the canonical root at a
bundle. -/
def rootMapOfType : S ⟶ (squareRootGerbe L).p.obj (R.obj E.right) :=
  f ≫ E.hom.map ≫ (i.inv.app E.right).map

/-- The canonical root at a bundle whose type lies over `S`. -/
def rootOfType : (squareRootGerbe (lineOver L S)).obj :=
  rootPoint (R.obj E.right) (rootMapOfType i f E)

end Types

/-- The functions on `S` go to those of the canonical root at a bundle. -/
abbrev TypePush.SectionMap.rootMap (E : BundlesOfType X π V) :
    S ⟶ (squareRootGerbe L).p.obj (R.obj E.right) :=
  rootMapOfType i r.base E

/-- The canonical root at a bundle of a given type, over `S`. -/
abbrev TypePush.SectionMap.root (E : BundlesOfType X π V) :
    (squareRootGerbe (lineOver L S)).obj :=
  rootOfType i r.base E

/-- **The pair of a bundle with a push**, with the canonical root at the first bundle. -/
def TypePush.SectionMap.rootedPair :
    (fiberProduct (restrictRoots L s.partToBase s.partToCurve)
      (pointsTo (Z := partialBundles s.partToBase (hopfGroup k H))
        (s.partBundle ((inducedFunctor X j).obj E₀.right) g))).obj :=
  pairOfArrow (r.root i z.1) (z.2.inducedArrow r j (hg z.2) ≫
    PartialBundle.restrictionMap (p := s.partToBase) s.partToCurve (i.inv.app z.1.right)
      ((Category.assoc _ _ _).trans (Category.comp_id _).symm))

/-- The map of functions from `S` to the family of pairs. -/
theorem TypePush.SectionMap.fromBase_rootedPair :
    fromBase (fiberProductSnd _ _) (r.rootedPair hg i z) = r.rootMap i z.1 :=
  Category.comp_id _

/-- The bundle over `S` goes to that of the root. -/
def TypePush.SectionMap.toRoot : (r.toBundlesOver j).obj z ⟶
    (squareRootGerbeProj (lineOver L S)).obj (r.root i z.1) :=
  { fst := i.inv.app z.1.right
    snd := ⟨(i.inv.app z.1.right).map, show (r.base ≫ z.1.hom.map) ≫ _ = _ from
      Category.assoc _ _ _⟩
    w := (Category.comp_id _).trans (Category.id_comp _).symm }

/-- It is the pair of the bundle, without the root. -/
theorem TypePush.SectionMap.nonempty_rootedPair_iso :
    Nonempty ((r.pushedPairs j hg).obj z ≅ (mapFirst (squareRootGerbeProj _)
      (restrictBundles s.partToBase _ s.partToCurve) _).obj (r.rootedPair hg i z)) := by
  have h : (z.2.inducedArrow r j (hg z.2) ≫ PartialBundle.restrictionMap (p := s.partToBase)
      s.partToCurve (𝟙 _) rfl) ≫ (restrictBundles s.partToBase (hopfGroup k H) s.partToCurve).map
        (r.toRoot (L := L) i z) = z.2.inducedArrow r j (hg z.2) ≫
          PartialBundle.restrictionMap (p := s.partToBase) s.partToCurve (i.inv.app z.1.right)
            ((Category.assoc _ _ _).trans (Category.comp_id _).symm) := by
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (PartialBundle.restrictionMap_id_comp _ _ _ _))
  let f := pairOfArrowMap (τ := restrictBundles s.partToBase (hopfGroup k H) s.partToCurve) _ h
  let E : BundlesOfType X π V := z.1
  have : IsIso ((fiberProduct _ _).p.map f) :=
    ((bunStack X (hopfGroup k H)).p.mapIso (i.symm.app E.right)).isIso_hom
  exact ⟨@asIso _ _ _ _ f (ClassicalPrestack.isIso_of_isIso_map f)⟩

end Pushes

end MainEquivalence
