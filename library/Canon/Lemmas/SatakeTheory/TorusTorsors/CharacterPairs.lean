import Canon.ClassicalLanglands.Curve.CanonicalBundle
import Canon.ClassicalLanglands.Curve.RiemannRoch
import Canon.ClassicalLanglands.Pinning
import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing
import Canon.Lemmas.SatakeTheory.TorusTorsors.Frames

/-!
# Torus bundles with maps of the simple roots

A character of the bundles of the unipotent radical of a Borel subgroup with fixed torus bundle is
given by maps from the lines of the simple roots to the canonical bundle. Such a pair may be
twisted by a divisor with values in the cocharacters.

## Main definitions

* `LanglandsStatement.CharacterPair`: a torus bundle with maps of the simple roots.
* `LanglandsStatement.CharacterPair.IsRegularAt`: the maps have no zero at a point.
* `LanglandsStatement.CharacterPair.IsTwist`: twists by divisors.
* `LanglandsStatement.CharacterPair.IsDeep`: the lines of the positive roots have no sections.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra
open AlgebraicGeometry.SplitTorus

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : Pinning k H X)
  (C : Over (Spec (CommRingCat.of k)))

/-- A torus bundle with maps from the lines of the simple roots to the canonical bundle. -/
structure CharacterPair [IsSmoothProjectiveCurve C.hom] where
  /-- The torus bundle. -/
  torsor : SchemeTorsor P.toBorelTorus.torusGroup C
  /-- The maps of the simple roots. -/
  map (α : P.simpleRoots) :
    torsor.associatedBundle (FDComod.character k α.1) ⟶ Scheme.canonicalBundle C.hom

namespace CharacterPair

variable {P C} [IsSmoothProjectiveCurve C.hom] (w w' : CharacterPair P C)

/-- The maps of a pair are not zero. -/
def IsGeneric : Prop :=
  ∀ α, w.map α ≠ 0

/-- The lines of the positive roots have no sections. -/
def IsDeep : Prop :=
  ∀ β ∈ P.positiveRoots, ∀ s : Γ(w.torsor.associatedBundle (FDComod.character k β), ⊤), s = 0

/-- The maps of a pair are isomorphisms near a point. -/
def IsRegularAt (x : C.left) : Prop :=
  ∀ α : P.simpleRoots, ∃ (U : C.left.Opens) (_ : x ∈ U)
    (s : Γ(w.torsor.associatedBundle (FDComod.character k α.1), U)),
      (Scheme.canonicalBundle C.hom).IsTrivializingSection ((w.map α).app U s)

/-- The pair `w'` is the twist of `w` by a divisor `D` with values in the cocharacters: the torus
bundles have rational sections that are matched by the maps, and whose divisors differ by `D`. -/
def IsTwist (D : (testScheme (.of k k) ⟶ C) →₀ (X →+ ℤ)) : Prop :=
  haveI := StatementNotions.isIntegral_of_curve C.hom
  haveI := StatementNotions.isLocallyNoetherian_of_curve C.hom
  ∃ (U : C.left.Opens) (_ : Nonempty U) (σ : openOver U ⟶ w.torsor.tot)
    (hσ : σ ≫ w.torsor.proj = openι U) (σ' : openOver U ⟶ w'.torsor.tot)
    (hσ' : σ' ≫ w'.torsor.proj = openι U),
    (∀ α : P.simpleRoots, (w.map α).app U (sectionFrame w.torsor hσ α.1) =
      (w'.map α).app U (sectionFrame w'.torsor hσ' α.1)) ∧
    ∀ (χ : X) (p : testScheme (.of k k) ⟶ C),
      (w'.torsor.associatedBundle (FDComod.character k χ)).orderAt
          (sectionFrame w'.torsor hσ' χ) (p.left (IsLocalRing.closedPoint k)) =
        (w.torsor.associatedBundle (FDComod.character k χ)).orderAt
          (sectionFrame w.torsor hσ χ) (p.left (IsLocalRing.closedPoint k)) + D p χ

end CharacterPair

end LanglandsStatement

end
