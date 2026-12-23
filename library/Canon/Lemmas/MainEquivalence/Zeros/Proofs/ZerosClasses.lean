import Canon.Lemmas.MainEquivalence.Zeros.Proofs.UniversalZeros
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.ZerosMap
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.EntryRestriction

/-!
# Classes of crystals at the zeros of a section of a line

A class of crystals on the stack of lines has an inverse image on a scheme with a line. If a section
of the line has zeros there, it is the inverse image from the tuples of points of the curve. So it
is a product over the zeros if the class is a product at the lines of divisors.

## Main definition and results

* `MainEquivalence.restrictClass`: the inverse image on the scheme of a line.
* `MainEquivalence.SectionOfLine.HasZeros.pullbackClass_eq`: the inverse image at the zeros.
* `MainEquivalence.SectionOfLine.HasZeros.pullbackClass_eq_prod`: products over the zeros.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands
open LanglandsTheory.BunPicard LanglandsSpectral SatakeTheory.Tori DerivedGeometry
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (SheafClasses pullbackClass exists_sheafClass_eq
  pullbackClass_sheafClass pullbackClass_pullbackClass sheafClass_eq_iff isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor (chartToScheme areNaturallyEquivalent_chartToScheme)
open DerivedGeometry.ReductionPoint (schemePointsPrestack)

namespace MainEquivalence

variable {k : Type u} [Field k] {X T : Over (Spec (CommRingCat.of k))} {ι : Type u}

/-- The points of a tuple that a scheme parametrises. -/
theorem tupleMap_entryPoint (y : ι → (T ⟶ X)) (i : ι) :
    tupleMap y ≫ entryPoint X i = (Prestack.schemeDeRham k).map (y i) := by
  rw [tupleMap, Category.assoc, stackTuples_entryPoint]
  exact (deRhamMap_comp' _ _).symm

variable [CharZero k]

/-- Classes along two composites that agree on a class. -/
theorem pullbackClass_of_square {A B C D E : Prestack k} {f : A ⟶ B} {g : B ⟶ C} {q : A ⟶ C}
    (h : f ≫ g = q) {u : C ⟶ E} {v : B ⟶ E} {c : SheafClasses E}
    (hc : pullbackClass g (pullbackClass u c) = pullbackClass v c) {t : A ⟶ D} {d : D ⟶ E}
    (h' : t ≫ d = f ≫ v) :
    pullbackClass q (pullbackClass u c) = pullbackClass t (pullbackClass d c) := by
  subst h
  rw [← pullbackClass_pullbackClass f, hc, pullbackClass_pullbackClass, ← h',
    pullbackClass_pullbackClass]

/-- The map from the scheme of a point to a prestack. -/
abbrev pointSchemeMap (V : ClassicalPrestack k) (b : V.obj) :
    (schemePointsPrestack (pointSpec b)).deRham ⟶ V.deRham :=
  deRhamMap (pointFunctor V (𝟙 (pointSpec b)))

/-- Classes of crystals on the chart of a point come from the scheme of the point. -/
theorem pullbackClass_chartToScheme (V : ClassicalPrestack k) (b : V.obj)
    (c : SheafClasses V.deRham) :
    pullbackClass (deRhamMap (chartToScheme V b)) (pullbackClass (pointSchemeMap V b) c) =
      pullbackClass (deRhamMap (elementsProj V (coyoneda.obj (op b)))) c := by
  have := fun Y : Prestack k => (isStableCategory_qcoh Y).quasicategory
  obtain ⟨x, rfl⟩ := exists_sheafClass_eq c
  rw [pullbackClass_sheafClass, pullbackClass_sheafClass, pullbackClass_sheafClass]
  obtain ⟨α⟩ := (areNaturallyEquivalent_chartToScheme V b).nonempty_iso_hoFunctor
  exact sheafClass_eq_iff.2 ⟨α.app (SSet.hoObj x)⟩

/-- The restriction of classes of crystals on the stack of lines to a line. -/
abbrev restrictClass (ℓ : BunPoint X (lineUnits k)) :
    SheafClasses (bunStack X (lineUnits k)).deRham →*
      SheafClasses (LanglandsStatement.schemeDeRham ((algSpec (.of k)).obj (op ℓ.algebra))) :=
  pullbackClass (pointSchemeMap (bunStack X (lineUnits k)) ℓ)

variable [Fintype ι] [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
  {ℓ v : BunPoint X (lineUnits k)} (m : ℓ ⟶ v) {s : SectionOfLine v.torsor}
  {b : T ⟶ (algSpec (.of k)).obj (op v.algebra)} {y : ι → (T ⟶ X)}
  (hy : (s.pullback (X ◁ b)).HasZeros y)

include hy

/-- **Classes of crystals at the zeros of a section** of a line. -/
theorem SectionOfLine.HasZeros.pullbackClass_eq
    (c : SheafClasses (bunStack X (lineUnits k)).deRham) :
    pullbackClass ((Prestack.schemeDeRham k).map (b ≫ (algSpec (.of k)).map m.map.op))
        (restrictClass ℓ c) =
      pullbackClass (tupleMap y) (pullbackClass (divisorOfTuple X ι) c) := by
  have h : zerosChart (ι := fun _ : Unit => ι) (j := ()) (zerosMap hy m) ≫
      deRhamMap (chartToScheme (bunStack X (lineUnits k)) ℓ) =
        (Prestack.schemeDeRham k).map (b ≫ (algSpec (.of k)).map m.map.op) :=
    (deRhamMap_comp' _ _).symm.trans (congrArg deRhamMap (zerosMap_comp_chartMap hy))
  have h' := tupleMap_comp_divisorOfTuple (ι := fun _ : Unit => ι) (j := ())
    (zerosMap_comp_elementsProj hy (m := m))
  have hc := pullbackClass_chartToScheme (bunStack X (lineUnits k)) ℓ c
  have h₀ := pullbackClass_of_square h hc h'
  exact h₀

/-- **Products over the zeros of a section**, for a class that is a product at the lines of
divisors. -/
theorem SectionOfLine.HasZeros.pullbackClass_eq_prod
    {c : SheafClasses (bunStack X (lineUnits k)).deRham}
    {l : SheafClasses (LanglandsStatement.schemeDeRham X)}
    (hc : pullbackClass (divisorOfTuple X ι) c = ∏ i, pullbackClass (entryPoint X i) l) :
    pullbackClass ((Prestack.schemeDeRham k).map (b ≫ (algSpec (.of k)).map m.map.op))
        (restrictClass ℓ c) =
      ∏ i, pullbackClass ((Prestack.schemeDeRham k).map (y i)) l := by
  rw [hy.pullbackClass_eq m, hc, map_prod]
  exact Finset.prod_congr rfl fun i _ => (pullbackClass_pullbackClass _ _ _).trans
    (congrArg (fun f => pullbackClass f l) (tupleMap_entryPoint y i))

end MainEquivalence

end
