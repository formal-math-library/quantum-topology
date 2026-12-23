import Canon.Lemmas.MainEquivalence.Commutators.Proofs.GysinOperators
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.ProductCommutators
import Canon.Lemmas.MainEquivalence.Local.EquivalentCategories
import Canon.Lemmas.MainEquivalence.Local.Proofs.DiagonalArrow
import Canon.Lemmas.MainEquivalence.Local.Proofs.SpreadColours
import Canon.Lemmas.SatakeTheory.Existence.Duals.AddedValues

/-!
# Sheaves as colours

Sheaves are equivalent to their colours.  So crystals on pairs of points, sheaves on the spread
prestack and joins with a representation can be read in either way.

## Main results

* `SatakeTheory.MainEquivalence.toColours_comp_colour`: sheaves on the spread prestack.
* `SatakeTheory.MainEquivalence.exists_attach_of_comp_eq`: joins.
* `SatakeTheory.MainEquivalence.IsDiagonalClass.nonempty_iso`: the class of the diagonal.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  SSet LanglandsTheory InfinityCat FactorisationOperad LanglandsSpectral SatakeTheory.OneLabelFunctor
open DerivedGeometry hiding unitObject
open DerivedGeometry.Prestack
open InfinityCat.SegalFibration (mapHo_comp)
open LanglandsTheory.RanTuples (Labels wholeObj)
open SatakeTheory.CoarseFunctor (hoPull unitObject toColours_comp_sheafColour)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- Values joined after the objects of a functor `L`, for a functor `H` that is `L` after an
equivalence. -/
theorem exists_attach_of_comp_eq {𝒮 𝒦 𝒴 C : Type*} [Category* 𝒮] [Category* 𝒦] [Category* 𝒴]
    [Category* C] [MonoidalCategory C] {K : 𝒮 ⥤ 𝒦} [K.IsEquivalence] {L : 𝒦 ⥤ 𝒴} {H : 𝒮 ⥤ 𝒴}
    (h : K ⋙ L = H) {P : 𝒴 ⥤ FactorisationOperad.{u}} {Y Z : FactorisationOperad.{u}} {f : Y ⟶ Z}
    (hL : ∀ {x y : 𝒦} (a : x ⟶ y), P.IsHomLift (𝟙 Z) (L.map a)) {R : OneLabelFunctor C P}
    {hP : HasTuples P} {V : C} {T : 𝒦 ⥤ 𝒦} {i : ∀ J, R.add hP (L.obj J) V ⟶ L.obj (T.obj J)}
    (hi : ∀ J, P.IsStronglyCocartesian f (i J)) (hn : ∀ ⦃J J' : 𝒦⦄ (t : J ⟶ J'),
      R.addMap hP (L.map t) (𝟙 V) ≫ i J' = i J ≫ L.map (T.map t)) :
    ∃ i' : ∀ J, R.add hP (H.obj J) V ⟶ H.obj (K.inv.obj (T.obj (K.obj J))),
      (∀ J, P.IsStronglyCocartesian f (i' J)) ∧ ∀ ⦃J J' : 𝒮⦄ (t : J ⟶ J'),
        R.addMap hP (H.map t) (𝟙 V) ≫ i' J' = i' J ≫ H.map (K.inv.map (T.map (K.map t))) := by
  subst h
  let c (x : 𝒦) : x ≅ K.obj (K.inv.obj x) := K.asEquivalence.counitIso.symm.app x
  have hc {x y : 𝒦} (a : x ⟶ y) : a ≫ (c y).hom = (c x).hom ≫ K.map (K.inv.map a) :=
    K.asEquivalence.counitIso.inv.naturality a
  refine ⟨fun J => i (K.obj J) ≫ L.map (c _).hom, fun J => isStronglyCocartesian_comp (hi _)
    (have := hL (c (T.obj (K.obj J))).hom; .of_isIso P (𝟙 Z) _) (Category.comp_id f).symm,
    fun J J' t => ?_⟩
  have h := hn (K.map t)
  simp only [Functor.comp_map]
  rw [reassoc_of% h, ← L.map_comp, hc, L.map_comp, Category.assoc]

attribute [local instance] quasicategory_dgAlgebra

variable {k : Type u} [Field k] [CharZero k]

instance (Y : Prestack k) : (toColours Y).IsEquivalence :=
  Operators.isEquivalence_underlyingToColours _

/-- Inverse images of sheaves given as colours. -/
theorem nonempty_hoPull_inv_iso {Y Z : Prestack k} (f : Y ⟶ Z) {B : sheafColours Z}
    {C : StableHomotopy (isStableCategory_qcoh Y)}
    (b : (colourPullback f).obj B ≅ (toColours Y).obj C) :
    Nonempty ((hoPull f).obj ((toColours Z).inv.obj B) ≅ C) :=
  nonempty_obj_inv_iso (CoarseFunctor.toColoursPull (isCoCartesianFamily_moduleFamilyProj k) f) b

variable {X : Over (Spec (CommRingCat.of k))}

/-- On the diagonal, the crystal of a diagonal class is a shift of the structure sheaf. -/
theorem IsDiagonalClass.nonempty_iso {T : sheafColours (tuplesDeRham X (Labels.{u} 1))}
    {ℓ L : sheafColours (point k)} {τ : 𝟙_ _ ⟶ T} {χ : T ⟶ (constantColour _).obj ℓ}
    {h : 𝟙_ _ ⟶ (constantColour (tuplesDeRham X (Labels.{u} 0))).obj L} {c : ℓ ⟶ L}
    (hτ : IsDiagonalClass τ χ h c) {n : ℤ}
    (i : Nonempty (ℓ ≅ (toColours _).obj ((unitObject (point k))⟦n⟧)))
    {T₀ : StableHomotopy (isStableCategory_qcoh _)} (v : (toColours _).obj T₀ ≅ T) :
    Nonempty ((hoPull (tuplesDiagonal X joinTwo)).obj T₀ ≅ (unitObject _)⟦n⟧) := by
  obtain ⟨i⟩ := i
  have := hτ.isIso_onDiagonal
  obtain ⟨s⟩ := nonempty_hoPull_unitObject_shift (toPoint (tuplesDeRham X (Labels.{u} 0))) n
  let hm := isCoCartesianFamily_moduleFamilyProj k
  exact ⟨(toColours _).preimageIso ((CoarseFunctor.toColoursPull hm _).app T₀ ≪≫
    (onDiagonal X).mapIso v ≪≫ asIso ((onDiagonal X).map χ) ≪≫
      eqToIso (colourPullback_constantColour _ ℓ) ≪≫ (constantColour _).mapIso i ≪≫
        ((CoarseFunctor.toColoursPull hm _).app _).symm ≪≫ (toColours _).mapIso s)⟩

variable {BG : Prestack k} [InnerFibration (representationFamily.proj X BG)]
  [IsSmoothProjectiveCurve X.hom]

/-- The colours of sheaves on the spread prestack. -/
theorem toColours_comp_colour (hr : IsCoCartesianFibration (representationFamily.proj X BG))
    (n : ℕ) : toColours (spreadPrestack X BG (Labels.{u} n)) ⋙ (spreadReading X BG).colour n =
      hoSpread X BG n ⋙ (spectralRealisation hr).incl (wholeObj.{u} n) :=
  (toColours_comp_sheafColour X BG _ n).trans (mapHo_comp _ _)

end SatakeTheory.MainEquivalence

end
