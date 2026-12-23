import Canon.Lemmas.Supplements.WebsterWilliamson.CrossingClasses
import Canon.Lemmas.Supplements.WebsterWilliamson.GeneratedDirectImages
import Canon.Lemmas.Supplements.WebsterWilliamson.GeneratedExtensions
import Canon.StatementNotions.WebsterWilliamson.Adic.ConstructibleComplex

/-!
# Extensions of the constant sheaf from the big Bruhat cells of some crossings

Let `j` be the inclusion of the open substack where the matrices of some crossings of a labelled
diagram lie in the big Bruhat cells, and `j'` the inclusion of any open substack. Deligne's
finiteness theorem holds for the constant `ℓ`-adic sheaf `O`: the complex `j'_! j'^* j_* O` is
constructible.

## Main result

* `Supplements.WebsterWilliamson.constructibleComplex_openExtension`
-/

open CategoryTheory DerivedCategory WebsterWilliamson LabelledDiagram QuotientStack

namespace Supplements.WebsterWilliamson

variable {D : LabelledDiagram} {k : Type} [Field k] {s : Set D.Crossing}
  {U U' : OpenPart (diagramStack D k)}
  (hU : ∀ (A : Type) [CommRing A] [Algebra k A] (x : (diagramStack D k).Points A),
    x ∈ U.1 A ↔ ∀ c ∈ s, IsUnit (minor c x))

include hU

attribute [local instance] Fintype.ofFinite in
/-- The open substack where some minors are units is the one where their product is a unit. -/
theorem openPart_crossingFunction : (crossingFunction k s).openPart = U :=
  Subtype.ext (funext fun A ↦ funext fun _ ↦ funext fun _ ↦ SetLike.ext fun x ↦
    IsUnit.prod_univ_iff.trans (Subtype.forall.trans (hU A x).symm))

/-- **Constructibility**: the constant sheaf on the open substack where the minors of some crossings
are units, extended by the derived direct image and then by zero from an open substack. -/
theorem constructibleComplex_openExtension [Fintype k] (F : Type) [Field F] [Algebra k F]
    [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
    (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) [FiniteDimensional ℚ_[ℓ] E] :
    Adic.constructibleComplex _ F E ((Adic.extensionByZero F E U').obj
      ((Adic.restriction F E U').mapDerivedPlus.obj ((Adic.directImage F E U).obj
        ((Plus.singleFunctor _ 0).obj (Adic.constantSheaf _ F E))))) := by
  obtain rfl := openPart_crossingFunction hU
  obtain ⟨J⟩ := StatementNotions.EtaleCohomology.exists_unitsResolution k
  obtain ⟨b, hb⟩ := exists_isZero_crossingClasses s F (isUnit_natCard k ℓ).unit J
  exact triangEnvelope_adicExtension U' (triangEnvelope_directImage F E rfl
    (constructibleSheaf_crossingCycles s F _ J)
      (fun n m ↦ constructibleSheaf_crossingClasses s F _ J m n) hb)

end Supplements.WebsterWilliamson
