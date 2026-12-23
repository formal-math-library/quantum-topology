import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.ConstantArrows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.UnitAgreement

/-!
# Values of a corepresenting arrow at crystals

Let crystals on the tuples of points of a curve act on the modules of two categories, compatibly
with a functor, and let an arrow `u` corepresent this functor.  The value of `u` at a crystal
corepresents the functor between the values, if arrows from the values at the shifts of the unit are
given by arrows of modules.

## Main results

* `SatakeTheory.CoarseFunctor.bijective_values_of_iso`: values at isomorphic crystals.
* `SatakeTheory.CoarseFunctor.bijective_values_of_units`: all crystals.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory SSet InfinityCat InfinityCat.Operators
  AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral LanglandsSpectral.RankOne
open scoped CategoryTheory.Prod

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours

section

variable {T C D B E : Type*} [Category* T] [Category* C] [Category* D]
  [Category* B] [Category* E] {R : T × C ⥤ D} {R' : T × B ⥤ E} {Φ : C ⥤ B} {Φ' : D ⥤ E}

/-- The values of an arrow at isomorphic objects corepresent together. -/
theorem bijective_values_of_iso (l : R ⋙ Φ' ≅ (𝟭 T).prod Φ ⋙ R') {A : C} {O : B} (u : O ⟶ Φ.obj A)
    {N N' : T} (e : N ≅ N') {F : D} (h : Function.Bijective fun g : R.obj (N, A) ⟶ F =>
      R'.map (𝟙 N ×ₘ u) ≫ l.inv.app (N, A) ≫ Φ'.map g) :
    Function.Bijective fun g : R.obj (N', A) ⟶ F =>
      R'.map (𝟙 N' ×ₘ u) ≫ l.inv.app (N', A) ≫ Φ'.map g := by
  let a : R.obj (N, A) ≅ R.obj (N', A) := R.mapIso (e.prod (.refl A))
  let b : R'.obj (N, O) ≅ R'.obj (N', O) := R'.mapIso (e.prod (.refl O))
  convert b.homFromEquiv.bijective.comp (h.comp a.symm.homFromEquiv.bijective) using 2 with g
  have hl : l.inv.app (N, A) ≫ Φ'.map a.hom = R'.map (e.hom ×ₘ 𝟙 _) ≫ l.inv.app (N', A) :=
    (l.inv.naturality (e.hom ×ₘ 𝟙 A)).symm.trans (by simp)
  have hu : R'.map (𝟙 N ×ₘ u) ≫ R'.map (e.hom ×ₘ 𝟙 _) = b.hom ≫ R'.map (𝟙 N' ×ₘ u) := by
    simp only [b, Functor.mapIso_hom, ← R'.map_comp]
    exact congrArg R'.map (Prod.ext (by simp) (by simp))
  change _ = b.inv ≫ R'.map _ ≫ l.inv.app _ ≫ Φ'.map (a.hom ≫ g)
  rw [Φ'.map_comp, reassoc_of% hl, reassoc_of% hu, b.inv_hom_id_assoc]

end

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **The values of a corepresenting arrow at crystals** on the tuples of points corepresent, if
arrows of values at the shifts of the unit are given by arrows of modules. -/
theorem bijective_values_of_units {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    [IsProper X.hom] {J : Type u} [Finite J] (x : point k ⟶ tuplesDeRham X J)
    {T V C D B E : Type*} [Category* T] [Category* V] [Category* C] [Category* D] [Category* B]
    [Category* E] {R : V × C ⥤ D} {R' : V × B ⥤ E} {Φ : C ⥤ B} {Φ' : D ⥤ E}
    (l : R ⋙ Φ' ≅ (𝟭 V).prod Φ ⋙ R') {A : C} {O : B} {u : O ⟶ Φ.obj A}
    (hu : ∀ y, Function.Bijective fun h : A ⟶ y => u ≫ Φ.map h)
    {U : ColoursQCoh hm (tuplesDeRham X J) ⥤ T} [U.EssSurj] {W : T ⥤ V} {F : D}
    (hR : ∀ n : ℤ, ∃ y, Nonempty ((U.prod (𝟭 _) ⋙ W.prod (𝟭 _) ⋙ R).obj
        ((pullbackColourMap hm (toPoint _)).obj ((𝟙_ (ColoursQCoh hm (point k)))⟦n⟧), y) ≅ F) ∧
      HasConstants (pullbackColourMap hm (toPoint _)) (U.prod (𝟭 _) ⋙ W.prod (𝟭 _) ⋙ R) A
        ((𝟙_ _)⟦n⟧) y)
    (hR' : ∀ (n : ℤ) y, HasConstants (pullbackColourMap hm (toPoint _))
      (U.prod (𝟭 _) ⋙ W.prod (𝟭 _) ⋙ R') O ((𝟙_ _)⟦n⟧) y) (N : T) :
    Function.Bijective fun g : R.obj (W.obj N, A) ⟶ F =>
      R'.map (𝟙 (W.obj N) ×ₘ u) ≫ l.inv.app (W.obj N, A) ≫ Φ'.map g := by
  let l' : (U.prod (𝟭 C) ⋙ W.prod (𝟭 C) ⋙ R) ⋙ Φ' ≅
      (𝟭 _).prod Φ ⋙ U.prod (𝟭 B) ⋙ W.prod (𝟭 B) ⋙ R' :=
    Functor.isoWhiskerLeft (U.prod (𝟭 C) ⋙ W.prod (𝟭 C)) l
  have h := bijective_of_hasConstants l' hu hR (fun n y => hR' n (Φ.obj y))
    (isIso_of_agrees_on_units X J x) (U.objPreimage N)
  refine bijective_values_of_iso l u (W.mapIso (U.objObjPreimageIso N)) ?_
  have id : 𝟙 (W.obj (U.obj (U.objPreimage N))) ×ₘ u =
      (U.prod (𝟭 B) ⋙ W.prod (𝟭 B)).map (𝟙 (U.objPreimage N) ×ₘ u) :=
    Prod.ext ((U ⋙ W).map_id _).symm rfl
  exact id ▸ h

end SatakeTheory.CoarseFunctor

end
