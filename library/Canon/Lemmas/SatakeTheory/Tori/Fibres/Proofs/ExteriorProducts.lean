import Canon.Lemmas.SatakeTheory.HeckeAssembly.TensorPairs
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.EvaluationFibres
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.HeckeAction

/-!
# Crystals that act by exterior products

Let the modules with `n + 1` labels of a family over the operators of Hecke actions be sheaves on
local systems with tuples of points.  A crystal on the tuples, as a Hecke colour, acts on the
modules that come from sheaves on local systems.  We say that it acts by exterior products if the
value is the exterior product of the two sheaves, naturally in both.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main definitions and results

* `SatakeTheory.ActsByExteriorProducts`: the property.
* `SatakeTheory.ActsByExteriorProducts.exists_isPair`: the products come from objects with colours.
* `SatakeTheory.actsByExteriorProducts_spectralFamily`: the spectral family.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement
  SSet InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsTheory.ModuleLabels (fromTupleSheaves)
open LanglandsStatement.HeckeActionOperad (algebraPart moduleObject)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {X : Over (Spec (CommRingCat.of k))} {W : Prestack k} {A : SSet.{u + 1}}
  {Q : A ⟶ nerve HeckeActionOperad.{u + 1}} {colours : A ⟶ representationFamily X W}

/-- **Crystals on the tuples act by exterior products** on the modules that come from sheaves on
local systems, where `D` gives the modules of sheaves on local systems with tuples. -/
def ActsByExteriorProducts
    (hcol : colours ≫ representationFamily.proj X W = Q ≫ nerveMap algebraPart) {n : ℕ}
    (D : (QCoh (localSystemsWithTuples X W (Labels.{u} n)) : SSet.{u + 1}) ⟶
      fibre Q (nerveEquiv.symm (moduleObject (n + 1)))) : Prop :=
  ∀ ⦃K : SSet.{u + 1}⦄ (V : K ⟶ (QCoh (tuplesDeRham X (Labels.{u} n)) : SSet.{u + 1}))
    (M : K ⟶ (QCoh (localSystems X W) : SSet.{u + 1}))
    {g : K ⟶ (fibre Q (nerveEquiv.symm (ModuleFibre.withModule (wholeObj.{u} n) (n + 1))) :
      SSet.{u + 1})},
    IsPair hcol (ModuleFibre.forgetColours (wholeObj n) (n + 1))
      ((V ≫ underlyingPullback (spreadProj X W (Labels n))) ≫ fromSpreadSheaves X W n)
      ((M ≫ underlyingPullback (forgetTuple X W (Labels n))) ≫ D) g →
    ∀ {hq : IsCoCartesianFamily (moduleFamilyProj k)} {T},
      (qcohMonoidal hq (localSystemsWithTuples X W (Labels.{u} n))).IsTensorProduct T →
      Carries Q (ModuleFibre.colourAction n id) g
        ((lift (V ≫ underlyingPullback (prod.snd (localSystems X W) (tuplesDeRham X (Labels n))))
          (M ≫ underlyingPullback (forgetTuple X W (Labels n))) ≫ T) ≫ D)

/-- **Families of crystals beside modules**: every crystal and every sheaf on local systems come
from one object with a colour, naturally in both. -/
theorem ActsByExteriorProducts.exists_isPair
    {hcol : colours ≫ representationFamily.proj X W = Q ≫ nerveMap algebraPart} {n : ℕ}
    {D : (QCoh (localSystemsWithTuples X W (Labels.{u} n)) : SSet.{u + 1}) ⟶
      fibre Q (nerveEquiv.symm (moduleObject (n + 1)))} (h : ActsByExteriorProducts hcol D)
    (hQ : IsCoCartesianFibration Q)
    (hid : LanglandsTheory.IdentifiesFibre hcol (ModuleFibre.forgetColours (wholeObj n) (n + 1)))
    {K : SSet.{u + 1}} (V : K ⟶ (QCoh (tuplesDeRham X (Labels.{u} n)) : SSet.{u + 1}))
    (M : K ⟶ (QCoh (localSystems X W) : SSet.{u + 1}))
    {hq : IsCoCartesianFamily (moduleFamilyProj k)} {T}
    (hT : (qcohMonoidal hq (localSystemsWithTuples X W (Labels.{u} n))).IsTensorProduct T) :
    ∃ g : K ⟶ (fibre Q (nerveEquiv.symm (ModuleFibre.withModule (wholeObj.{u} n) (n + 1))) :
        SSet.{u + 1}),
      IsPair hcol (ModuleFibre.forgetColours (wholeObj n) (n + 1))
        ((V ≫ underlyingPullback (spreadProj X W (Labels n))) ≫ fromSpreadSheaves X W n)
        ((M ≫ underlyingPullback (forgetTuple X W (Labels n))) ≫ D) g ∧
      Carries Q (ModuleFibre.colourAction n id) g
        ((lift (V ≫ underlyingPullback (prod.snd (localSystems X W) (tuplesDeRham X (Labels n))))
          (M ≫ underlyingPullback (forgetTuple X W (Labels n))) ≫ T) ≫ D) := by
  obtain ⟨g, hg⟩ := SatakeTheory.exists_isPair hcol hQ
    (LanglandsSpectral.isCoCartesianFibration_representationFamily X W).1 hid
    ((V ≫ underlyingPullback (spreadProj X W (Labels n))) ≫ fromSpreadSheaves X W n)
    ((M ≫ underlyingPullback (forgetTuple X W (Labels n))) ≫ D)
  exact ⟨g, hg, h V M hg hT⟩

variable (X W) in
/-- **In the spectral family crystals on the tuples act by exterior products.** -/
theorem actsByExteriorProducts_spectralFamily (n : ℕ) : ActsByExteriorProducts
    (spectralFamily.keepColours_proj X W) (fromTupleSheaves X W (n + 1)) := by
  intro K V M g hg hq T hT
  obtain ⟨x, pr, t, h⟩ := exists_isPointwiseTensorOf_pair hT (areNaturallyEquivalent_refl (lift
    (V ≫ underlyingPullback (prod.snd (localSystems X W) (tuplesDeRham X (Labels n))))
      (M ≫ underlyingPullback (forgetTuple X W (Labels n))) ≫ T))
  refine carries_colourAction hg (x := x) (pr := pr) (u := t) ?_
  have e : restrictToPoints X W (id : Fin (n + 1) → Fin (n + 1)) ≫ spreadProj X W (Labels n) =
      prod.snd (localSystems X W) (tuplesDeRham X (Labels n)) :=
    (congrArg (fun f => (f ≫ restrictToTuple X W (Labels n)) ≫ _) (tupleChange_id X W)).trans
      ((congrArg (· ≫ _) (Category.id_comp _)).trans (Tori.restrictToTuple_comp_spreadProj X W _))
  rw [Category.assoc, ← Prestack.underlyingPullback_comp, e]
  exact h

end SatakeTheory

end
