import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.Proofs.ConvolvedColours

/-!
# Restriction of the colours of sheaves

Let objects over colours with labels be read as tuples of sheaves.  Then the maps from the colours
of sheaves to those of their pullbacks along maps of labels are cocartesian, natural in the sheaf
and functorial in the labels.

See more: Beilinson–Drinfeld, *Chiral algebras*, Section 3.4.

## Main results

* `SatakeTheory.CoarseFunctor.SheafReading.isStronglyCocartesian_restrictHom`: they are cocartesian.
* `SatakeTheory.CoarseFunctor.SheafReading.restrictHom_naturality`: they are natural.
* `SatakeTheory.CoarseFunctor.SheafReading.restrictHom_comp`: they are functorial.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  InfinityCat InfinityCat.Operators LanglandsSpectral.RankOne
open CategoryTheory.Functor (BaseChange)
open LanglandsTheory.RanTuples (Labels wholeObj)

noncomputable section

namespace SatakeTheory.CoarseFunctor.SheafReading

open NewLabels

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*}
  [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} (R : SheafReading hm X W P O)

/-- Maps to the colour of a sheaf are determined by their bases and readings. -/
theorem hom_ext {n : ℕ} {x : BaseChange (CommonLabels.forget (Fin (n + 1))) P}
    {A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))} {φ ψ : x ⟶ (R.point n).obj A}
    (h : φ.base = ψ.base) (h' : (R.read n).map φ = (R.read n).map ψ) : φ = ψ :=
  (R.existsUnique_hom ψ.base (R.isHomLift_read ψ)).unique ⟨h, h'⟩ ⟨rfl, rfl⟩

variable {Q Q' Q'' : NewLabels.{u + 1} 0} (s : Q ⟶ Q') (s' : Q' ⟶ Q'')

/-- The base of the restriction. -/
theorem base_restrictHom (A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} Q.card))) :
    (R.restrictHom s A).base = CommonLabels.ofMap s :=
  (R.existsUnique_restrict s A).choose_spec.1.1

/-- The reading of the restriction. -/
theorem read_restrictHom (A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} Q.card))) :
    (R.read Q'.card).map (R.restrictHom s A) =
      eqToHom ((R.read_relabel_point _ A).trans (R.read_point _).symm) :=
  (R.existsUnique_restrict s A).choose_spec.1.2

/-- The colours of a sheaf and of its pullbacks are natural in the sheaf. -/
theorem restrictHom_naturality {A B : ColoursQCoh hm (spreadPrestack X W (Labels.{u} Q.card))}
    (f : A ⟶ B) : (R.colour Q.card).map f ≫ (R.restrictHom s B).total =
      (R.restrictHom s A).total ≫ (R.colour Q'.card).map ((sheafRelabel (Hom.label s)).map f) := by
  have h : (relabelObjects (Hom.label s)).map ((R.point Q.card).map f) ≫ R.restrictHom s B =
      R.restrictHom s A ≫ (R.point Q'.card).map ((sheafRelabel (Hom.label s)).map f) := by
    refine R.hom_ext ?_ ?_
    · refine (Category.id_comp _).trans ((R.base_restrictHom s B).trans ?_)
      exact ((Category.comp_id _).trans (R.base_restrictHom s A)).symm
    · rw [Functor.map_comp, Functor.map_comp, read_restrictHom, read_restrictHom, read_relabel_map,
        read_map_point]
      simp
  exact congrArg BaseChange.Hom.total h

/-- The colour of a pullback is the restriction of the colour. -/
theorem isStronglyCocartesian_restrictHom
    (A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} Q.card))) :
    P.IsStronglyCocartesian (NewLabels.colour.map s) (R.restrictHom s A).total := by
  have h := R.isStronglyCocartesian_of_read (φ := R.restrictHom s A)
    (R.read_restrictHom s A ▸ isUniversalArrow_of_isIso _)
  rw [R.base_restrictHom] at h
  exact h

/-- Pullbacks of pullbacks are pullbacks. -/
theorem sheafRelabel_comp (A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} Q.card))) :
    (sheafRelabel (Hom.label s')).obj ((sheafRelabel (Hom.label s)).obj A) =
      (sheafRelabel (Hom.label (s ≫ s'))).obj A :=
  Functor.congr_obj (pullbackColourMap_comp hm (spreadDiagonal_comp X W _ _).symm) A

/-- Restriction is functorial in the labels. -/
theorem restrictHom_comp (A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} Q.card))) :
    (R.restrictHom s A).total ≫ (R.restrictHom s' _).total ≫
      (R.colour Q''.card).map (eqToHom (sheafRelabel_comp s s' A)) =
        (R.restrictHom (s ≫ s') A).total := by
  have h : (relabelObjects (Hom.label s')).map (R.restrictHom s A) ≫ R.restrictHom s' _ ≫
      (R.point Q''.card).map (eqToHom (sheafRelabel_comp s s' A)) = R.restrictHom (s ≫ s') A := by
    refine R.hom_ext ?_ (Eq.trans ?_ (R.read_restrictHom (s ≫ s') A).symm)
    · refine (congrArg₂ (fun f g => (CommonLabels.relabel (Hom.label s')).map f ≫ g ≫ 𝟙 _)
        (R.base_restrictHom s A) (R.base_restrictHom s' _)).trans
          (Eq.trans ?_ (R.base_restrictHom (s ≫ s') A).symm)
      exact Subtype.ext ((congrArg (_ ≫ ·) (Category.comp_id _)).trans
        (NewLabels.colour.map_comp s s').symm)
    · have e := Functor.congr_hom (R.relabel_read (Hom.label s')) (R.restrictHom s A)
      rw [Functor.comp_map] at e
      rw [Functor.map_comp, Functor.map_comp, read_restrictHom, e, Functor.comp_map,
        read_restrictHom, eqToHom_map, eqToHom_map, eqToHom_map]
      simp only [eqToHom_trans]
      rfl
  exact congrArg BaseChange.Hom.total h

end SatakeTheory.CoarseFunctor.SheafReading

end
