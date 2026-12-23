import Canon.Lemmas.LanglandsSpectral.HK.Proofs.FiniteSlice
import Canon.Lemmas.MainEquivalence.MovingDivisors.PairsOver
import Canon.Lemmas.MainEquivalence.Push.PartArrows
import Canon.MainEquivalence.ZerosOfSection

/-!
# Modifications of a bundle at the zeros of a section

Let `s` be a section of a line over a family `S`. The modifications of a bundle over `S` at the zeros
of `s` are the bundles with an isomorphism on the part where `s` has no zeros.

## Main definitions

* `MainEquivalence.SectionOfLine.HasDegree`: sections with finitely many zeros.
* `MainEquivalence.SectionOfLine.modifications`: the modifications of a bundle.
* `MainEquivalence.modificationMap`: the map from a modification to the bundle.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsSpectral DerivedGeometry
open AlgebraicGeometry.SchemeTorsor (MapOver)
open DerivedGeometry.ClassicalPrestack SatakeTheory.MainEquivalence

namespace MainEquivalence

variable {k : Type u} [Field k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {S : CommAlgCat.{u} k} {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))}
  (s : SectionOfLine ℓ)

/-- **The section has `m` zeros** on all geometric fibres of the family. -/
def SectionOfLine.HasDegree (m : ℕ) : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
    (y : (algSpec (.of k)).obj (op (.of k K)) ⟶ (algSpec (.of k)).obj (op S)),
      ∃ x : Fin m → (_ ⟶ X), (s.pullback (X ◁ y)).HasZeros x

/-- **The modifications of a bundle** at the zeros of a section: bundles over algebras over `S` with
an isomorphism where the section has no zeros. -/
abbrev SectionOfLine.modifications (E : BunPoint X G) (g : E.algebra ⟶ S) : ClassicalPrestack k :=
  fiberProduct (restrictBundles s.partToBase G s.partToCurve)
    (pointsTo (Z := partialBundles s.partToBase G) (s.partBundle E g))

variable {s} {E : BunPoint X G} {g : E.algebra ⟶ S} (a : (s.modifications E g).obj)

/-- The map of algebras under a modification. -/
def modificationBase : S ⟶ a.fst.fst.algebra :=
  a.fst.snd.2 ≫ a.fst.iso.inv

/-- A modification as an arrow between bundles on the part. -/
def modificationArrow : s.partBundle E g ⟶
    PartialBundle.restriction s.partToCurve a.fst.fst (modificationBase a) :=
  pointLiftHom (Z := partialBundles s.partToBase G) (s.partBundle E g) a.snd ≫ a.iso.inv

/-- **The map from a modification to the bundle**, where the section has no zeros. -/
def modificationMap :
    MapOver (s.partMap (modificationBase a) ≫
        X ◁ (algSpec (.of k)).map (g ≫ modificationBase a).op)
      (a.fst.fst.torsor.pullback (s.partMap (modificationBase a))) E.torsor :=
  (modificationArrow a).torsor.compOver (s.partBundleFst E g) (by
    obtain ⟨m, h, n⟩ := modificationArrow a
    obtain rfl : m = modificationBase a := (Category.id_comp m).symm.trans h
    exact s.familyPullbackMap_partMap h)

end MainEquivalence

end
