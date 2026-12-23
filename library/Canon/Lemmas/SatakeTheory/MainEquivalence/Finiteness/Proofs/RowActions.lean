import Canon.Lemmas.CategoryTheory.Triangulated.LinearTruncations
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ColourSections
import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.Proofs.DirectImage
import Canon.Lemmas.SatakeTheory.MainEquivalence.Finiteness.Proofs.ExteriorSums

/-!
# Functions on a scheme and direct images over it

Functions on `S` act on the sheaves on `S × Y`.  On a direct image of a structure sheaf they act as
their pullbacks do, and on its powers and their summands.

## Main definitions and results

* `SatakeTheory.MainEquivalence.unitFunctions` and `SatakeTheory.MainEquivalence.prodFunctions`
* `SatakeTheory.MainEquivalence.prodFunctions_sheaf`: direct images.
* `SatakeTheory.MainEquivalence.comp_scalar_comp`: summands of their powers.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet MonoidalCategory InfinityCat
  InfinityCat.Operators DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral.RankOne
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.MainEquivalence

open CoarseFunctor

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftPullback
  isTriangulated_pullbackColourMap linearColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) {S T Y : Prestack k} {R : Type u} [CommRing R]
  [Algebra k R]

/-- Functions as endomorphisms of the unit of the monoidal category of sheaves. -/
def unitFunctions (f : R →ₐ[k] End (unitObject S)) : R →ₐ[k] End (𝟙_ (ColoursQCoh hm S)) :=
  { (colourFunction hm S).toRingHom.comp f.toRingHom with
    commutes' := fun c => by
      have h : f (algebraMap k R c) = c • 𝟙 (unitObject S) :=
        (f.commutes c).trans (Algebra.algebraMap_eq_smul_one (A := End (unitObject S)) c)
      have h' : algebraMap k (End (𝟙_ (ColoursQCoh hm S))) c = c • 𝟙 _ :=
        Algebra.algebraMap_eq_smul_one (A := End (𝟙_ (ColoursQCoh hm S))) c
      rw [h']
      refine (congrArg (colourFunction hm S) h).trans ?_
      change (unitColour hm S).inv ≫ (toColours hm S).map (c • 𝟙 _) ≫ (unitColour hm S).hom = _
      rw [Functor.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp, Linear.comp_smul]
      simp }

theorem unitFunctions_apply (f : R →ₐ[k] End (unitObject S)) (r : R) :
    unitFunctions hm f r = colourFunction hm S (f r) :=
  rfl

variable (f : R →ₐ[k] End (unitObject S))

/-- Functions on `S` act on the sheaves on `S × Y`. -/
def prodFunctions (E : StableHomotopy (isStableCategory_qcoh (prod S Y))) : R →ₐ[k] End E :=
  letI := linearProd Y (unitFunctions hm f)
  haveI := isScalarTower_linearProd Y (unitFunctions hm f) ((toColours hm _).obj E)
    ((toColours hm _).obj E)
  haveI : IsScalarTower k R (End ((toColours hm (prod S Y)).obj E)) := this
  (AlgEquiv.ofBijective ((toColours hm (prod S Y)).mapEndAlgHom E)
    ⟨(toColours hm _).map_injective, (toColours hm _).map_surjective⟩).symm.toAlgHom.comp
      (IsScalarTower.toAlgHom k R (End ((toColours hm (prod S Y)).obj E)))

theorem map_prodFunctions (E : StableHomotopy (isStableCategory_qcoh (prod S Y))) (r : R) :
    letI := linearProd Y (unitFunctions hm f)
    (toColours hm _).map (prodFunctions hm f E r).asHom = r • 𝟙 _ := by
  let := linearProd Y (unitFunctions hm f)
  have h : (toColours hm (prod S Y)).mapEndAlgHom (k := k) E (prodFunctions hm f E r) =
      algebraMap R (End ((toColours hm (prod S Y)).obj E)) r :=
    (AlgEquiv.ofBijective ((toColours hm (prod S Y)).mapEndAlgHom E)
      ⟨(toColours hm _).map_injective, (toColours hm _).map_surjective⟩).apply_symm_apply _
  exact h.trans (Algebra.algebraMap_eq_smul_one (A := End ((toColours hm (prod S Y)).obj E)) r)

/-- Functions on `S` commute with maps of sheaves. -/
theorem prodFunctions_comp {E E' : StableHomotopy (isStableCategory_qcoh (prod S Y))} (g : E ⟶ E')
    (r : R) : (prodFunctions hm f E r).asHom ≫ g = g ≫ (prodFunctions hm f E' r).asHom := by
  let := linearProd Y (unitFunctions hm f)
  refine (toColours hm _).map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, map_prodFunctions, map_prodFunctions, Linear.comp_smul,
    Linear.smul_comp, Category.comp_id, Category.id_comp]

variable {p : T ⟶ prod S Y} (D : DirectImage p)

/-- Pullbacks of functions, in the monoidal category of sheaves. -/
theorem colourFunction_pullFunction_comp (q : prod S Y ⟶ S) (κ : End (unitObject S)) :
    colourFunction hm T (pullFunction (p ≫ q) κ) = mapUnit (pullbackColourMap hm p)
      (mapUnit (pullbackColourMap hm q) (colourFunction hm S κ)) :=
  (colourFunction_pullFunction hm (p ≫ q) κ).trans
    (mapUnit_mapUnit _ (pullbackColourMapOfEq hm rfl).inv _).symm

/-- Functions act on direct images as their pullbacks, in the monoidal category of sheaves. -/
theorem map_scalar_pullFunction (r : R) :
    letI := linearProd Y (unitFunctions hm f)
    (toColours hm _).map (D.scalar (pullFunction (p ≫ prod.fst S Y) (f r))).asHom = r • 𝟙 _ := by
  let := linearProd Y (unitFunctions hm f)
  obtain ⟨x, hx⟩ := (toColours hm _).map_surjective (r • 𝟙 ((toColours hm _).obj D.sheaf))
  let κ := pullFunction (p ≫ prod.fst S Y) (f r)
  let a := mapUnit (pullbackColourMap hm (prod.fst S Y)) (unitFunctions hm f r)
  let b := mapUnit (pullbackColourMap hm p) a
  have hb : unitScalar b ((toColours hm T).obj (unitObject T)) = (toColours hm T).map κ := by
    have h : b = (unitColour hm T).inv ≫ (toColours hm T).map κ ≫ (unitColour hm T).hom :=
      (colourFunction_pullFunction_comp hm (prod.fst S Y) (f r)).symm
    rw [unitScalar_of_iso (unitColour hm T), h]
    simp
  have hx' : (toColours hm _).map x = unitScalar a _ :=
    hx.trans (Category.comp_id (unitScalar a ((toColours hm _).obj D.sheaf)))
  have h : (D.scalar κ).asHom = x := D.hom_ext (by
    refine (D.map_scalar _).trans ((toColours hm T).map_injective ?_)
    have h₁ := (toColoursPull hm p).hom.naturality x
    have h₂ : (toColours hm T).map ((hoPull p).map x) = unitScalar b _ := by
      rw [← cancel_mono ((toColoursPull hm p).hom.app _)]
      refine h₁.trans ?_
      refine (congrArg (_ ≫ (pullbackColourMap hm p).map ·) hx').trans ?_
      rw [map_unitScalar]
      exact comp_unitScalar b _
    rw [Functor.map_comp, Functor.map_comp, h₂, ← comp_unitScalar, hb])
  rw [h, hx]

/-- **Functions on direct images**: a function on `S` acts as its pullback. -/
theorem prodFunctions_sheaf (r : R) :
    prodFunctions hm f D.sheaf r = D.scalar (pullFunction (p ≫ prod.fst S Y) (f r)) :=
  (toColours hm _).map_injective
    ((map_prodFunctions hm f _ r).trans (map_scalar_pullFunction hm f D r).symm)

/-- **Functions on summands of powers** of direct images: a function on `S` acts as its pullback. -/
theorem comp_scalar_comp {n : ℕ} {E : StableHomotopy (isStableCategory_qcoh (prod S Y))}
    {ι : E ⟶ ⨁ fun _ : Fin n => D.sheaf} {π : (⨁ fun _ : Fin n => D.sheaf) ⟶ E}
    (h : ι ≫ π = 𝟙 E) (r : R) : ι ≫ biproduct.map (fun _ =>
      (D.scalar (pullFunction (p ≫ prod.fst S Y) (f r))).asHom) ≫ π =
        (prodFunctions hm f E r).asHom := by
  have h₁ : ι ≫ biproduct.map (fun _ => (D.scalar (pullFunction (p ≫ prod.fst S Y) (f r))).asHom) =
      (prodFunctions hm f E r).asHom ≫ ι := biproduct.hom_ext _ _ fun j => by
    rw [Category.assoc, biproduct.map_π, ← prodFunctions_sheaf hm f D r, ← Category.assoc,
      ← prodFunctions_comp hm f, Category.assoc]
  rw [reassoc_of% h₁, h, Category.comp_id]

end SatakeTheory.MainEquivalence

end
