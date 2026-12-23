import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.TranslatedKernels
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.WhittakerCrystals
import Canon.Lemmas.SatakeTheory.ModuleFibre.CutTransport

/-!
# Families times the affine line

A map from the spectrum of an algebra to a prestack in groupoids, times the affine line, is a map
from the spectrum of the polynomials over the algebra.

## Main definitions and results

* `SatakeTheory.MainEquivalence.spectrumMap`: maps of spectra.
* `SatakeTheory.MainEquivalence.timesLine`: the spectrum of an algebra, times the affine line, as the
  spectrum of the polynomials.
* `SatakeTheory.MainEquivalence.nonempty_timesLine_iso`: pullback along a product with the line.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap ofFunctor ofFunctorMap prodLift)
open scoped Polynomial

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- The map of spectra of a map of algebras. -/
@[reducible] def spectrumMap {k : Type u} [CommRing k] {A B : Type u} [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] (f : A →ₐ[k] B) :
    (ofFunctor (coyoneda.obj (op (CommAlgCat.of k B)))).toBasedCategory ⥤ᵇ
      (ofFunctor (coyoneda.obj (op (CommAlgCat.of k A)))).toBasedCategory :=
  ofFunctorMap (coyoneda.map (CommAlgCat.ofHom f).op)

variable {k : Type u} [Field k]

/-- Functions after maps of spectra. -/
theorem spectrumMap_comp_functionMap {A B : Type u} [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] (f : A →ₐ[k] B) (a : A) :
    (spectrumMap f).comp (functionMap (A := .of k A) a) = functionMap (A := .of k B) (f a) :=
  congrArg ofFunctorMap
    (coyonedaEquiv_symm_map (F := forget (CommAlgCat.{u} k)) (CommAlgCat.ofHom f) a).symm

section Points

variable {Z T : ClassicalPrestack k}

/-- Maps to a prestack without automorphisms are isomorphic when their values are. -/
theorem nonempty_natTrans_of_faithful [T.p.Faithful] {F G : Z.toBasedCategory ⥤ᵇ T.toBasedCategory}
    (h : ∀ z, ∃ f : F.obj z ⟶ G.obj z, T.p.IsHomLift (𝟙 (Z.p.obj z)) f) : Nonempty (F ⟶ G) := by
  choose f hf using h
  refine ⟨{ app := f, naturality := fun a b φ => T.p.map_injective ?_, isHomLift' := hf }⟩
  have h1 := fun z => IsHomLift.fac' T.p (𝟙 (Z.p.obj z)) (f z)
  have hF := Functor.congr_hom F.w φ
  have hG := Functor.congr_hom G.w φ
  simp only [Functor.comp_map] at hF hG
  rw [T.p.map_comp, T.p.map_comp, h1, h1, hF, hG]
  simp

/-- The coordinate on the affine line at a point of a product. -/
def lineCoord (P : (Z.prod (affineLine k)).obj) : Z.p.obj P.fst :=
  (eqToHom P.base_eq).hom (affineLine.coord k P.snd)

/-- Maps of points of a product keep the coordinate on the affine line. -/
theorem map_lineCoord {P Q : (Z.prod (affineLine k)).obj} (m : P ⟶ Q) :
    (Z.p.map m.fst).hom (lineCoord P) = lineCoord Q := by
  have := ClassicalPrestack.FiberProductPoint.isHomLift_snd m
  have e : eqToHom P.base_eq ≫ Z.p.map m.fst =
      (affineLine k).p.map m.snd ≫ eqToHom Q.base_eq := by
    rw [IsHomLift.fac' (affineLine k).p (Z.p.map m.fst) m.snd, Category.assoc, Category.assoc,
      eqToHom_trans, eqToHom_refl, Category.comp_id]
  exact congr($(congrArg CommAlgCat.Hom.hom e) (affineLine.coord k P.snd)).trans
    (congrArg (eqToHom Q.base_eq).hom m.snd.2)

end Points

/-- The product of the spectrum of an algebra with the affine line maps to the spectrum of the
polynomials. -/
def timesLine (A : Type u) [CommRing A] [Algebra k A] :
    ((ofFunctor (coyoneda.obj (op (.of k A)))).prod (affineLine k)).toBasedCategory ⥤ᵇ
      (ofFunctor (coyoneda.obj (op (CommAlgCat.of k A[X])))).toBasedCategory where
  toFunctor :=
    { obj := fun P => ⟨P.fst.1, CommAlgCat.ofHom (Polynomial.eval₂AlgHom P.fst.2.hom
        (lineCoord P) fun _ => Commute.all _ _)⟩
      map := fun {P Q} m => ⟨m.fst.1, by
        have h : P.fst.2 ≫ m.fst.1 = Q.fst.2 := m.fst.2
        refine CommAlgCat.hom_ext (Polynomial.algHom_ext' (AlgHom.ext fun a => ?_) ?_)
        · refine (congrArg m.fst.1.hom (Polynomial.eval₂_C _ _)).trans
            (Eq.trans ?_ (Polynomial.eval₂_C _ _).symm)
          exact congr($(congrArg CommAlgCat.Hom.hom h) a)
        · exact (congrArg m.fst.1.hom (Polynomial.eval₂_X _ _)).trans
            ((map_lineCoord m).trans (Polynomial.eval₂_X _ _).symm)⟩
      map_id := fun P => rfl
      map_comp := fun _ _ => rfl }
  w := rfl

variable {A : Type u} [CommRing A] [Algebra k A]

/-- The first factor of a product with the affine line. -/
theorem nonempty_timesLine_fst : Nonempty (prodFst _ (affineLine k) ⟶
    (timesLine A).comp (spectrumMap (Polynomial.CAlgHom : A →ₐ[k] A[X]))) :=
  have : (ofFunctor (coyoneda.obj (op (CommAlgCat.of k A)))).p.Faithful :=
    inferInstanceAs (CategoryOfElements.π _).Faithful
  nonempty_natTrans_of_faithful fun P => ⟨CategoryOfElements.homMk _ _ (𝟙 P.fst.1) (by
    refine CommAlgCat.hom_ext (AlgHom.ext fun a => ?_)
    exact (Polynomial.eval₂_C _ _).symm), IsHomLift.of_fac' _ _ _ rfl rfl
      ((Category.id_comp _).trans (Category.id_comp _)).symm⟩

/-- The coordinate of a product with the affine line. -/
theorem nonempty_timesLine_snd : Nonempty (prodSnd _ (affineLine k) ⟶
    (timesLine A).comp (functionMap (A := .of k A[X]) (Polynomial.X : A[X]))) :=
  have : (affineLine k).p.Faithful := inferInstanceAs (CategoryOfElements.π _).Faithful
  nonempty_natTrans_of_faithful fun P => ⟨CategoryOfElements.homMk _ _ (eqToHom P.base_eq)
    (Polynomial.eval₂_X _ _).symm, IsHomLift.of_fac' _ _ _ P.base_eq rfl
      ((congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans (Category.comp_id _)).symm⟩

/-- **The product of a family over an algebra with the affine line** is a family over the
polynomials. -/
theorem nonempty_timesLine_iso [CharZero k] {T : ClassicalPrestack k}
    (Φ : (ofFunctor (coyoneda.obj (op (CommAlgCat.of k A)))).toBasedCategory ⥤ᵇ T.toBasedCategory) :
    Nonempty (colourPullback (deRhamMap ((timesMap Φ (affineLine k)).comp
        (prodLift (prodSnd T (affineLine k)) (prodFst T (affineLine k))))) ≅
      colourPullback (deRhamMap ((timesLine A).comp (prodLift
        (functionMap (A := .of k A[X]) Polynomial.X)
          ((spectrumMap Polynomial.CAlgHom).comp Φ))))) := by
  obtain ⟨α₁⟩ := nonempty_timesLine_fst (k := k) (A := A)
  obtain ⟨α₂⟩ := nonempty_timesLine_snd (k := k) (A := A)
  exact nonempty_colourPullback_iso (ModuleFibre.prodLiftMap α₂ (BasedCategory.whiskerRight α₁ Φ))

end SatakeTheory.MainEquivalence
