import Canon.Lemmas.ClassicalLanglands.BunUnipotent.BorelPoints
import Canon.Lemmas.MainEquivalence.Centre.DeterminantLine
import Canon.Lemmas.MainEquivalence.Centre.Proofs.HalfTwistedCentre
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.LanglandsDatum
import Canon.MainEquivalence.FixedPart
import Canon.MainEquivalence.PinnedCentre

/-!
# The parts of the vacuum object for the characters of the centre

The centre of a pinned group acts on the crystals on the stack of bundles.  If it is finite, the
vacuum object is the sum of the parts on which it acts by a character.

## Main definitions

* `SatakeTheory.MainEquivalence.centreMap`: the centre, as a subgroup.
* `SatakeTheory.MainEquivalence.LanglandsDatum.centreAction`: the action of the centre.
* `SatakeTheory.MainEquivalence.LanglandsDatum.vacuumPart`: the part of a character.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet InfinityCat DerivedGeometry LanglandsStatement
  ClassicalLanglands DerivedGeometry.Prestack MonoidalCategory HopfAlgebra
  AlgebraicGeometry.SchemeTorsor
open scoped MonObj

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k]
  {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- The centre of a pinned group: its characters are those of the torus modulo roots. -/
abbrev centre (P : Pinning k H Λ) : Over (Spec (CommRingCat.of k)) :=
  hopfGroup k (AddMonoidAlgebra k (Λ ⧸ AddSubgroup.closure P.simpleRoots))

/-- The inclusion of the centre. -/
abbrev centreMap (P : Pinning k H Λ) : centre P ⟶ hopfGroup k H :=
  algHomEquivSpec (P.centreHom : H →ₐ[k] _)

instance (P : Pinning k H Λ) : IsMonHom (centreMap P) :=
  BorelTorus.isMonHom_algHomEquivSpec _

variable [CharZero k] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}

namespace LanglandsDatum

variable (D : LanglandsDatum X P Pd) (hP : IsCentralPoint (centreMap P))

/-- The action of the centre on crystals. -/
abbrev centreAction : (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ centre P) →* CatCenter D.Crystals :=
  centralAction hP fun z => bunCentre_mem_lineStabiliser hP z D.isDetLine

/-- The part of the vacuum object on which the centre acts by the character `α`. -/
abbrev vacuumPart [Finite (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ centre P)]
    (α : (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ centre P) →* kˣ) : D.Crystals :=
  (isotypicPart (D.centreAction hP) α).obj D.vacuum

end LanglandsDatum

end SatakeTheory.MainEquivalence

end
