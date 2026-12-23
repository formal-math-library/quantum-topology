import Canon.Lemmas.LanglandsStatement.RankOne.JacobianTransport.TorsorLineClass
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.TorsorPointFunctor
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Rigidified.TorsorOfLine

/-!
# The points at which a line class of a scheme is trivial

The points of a scheme over algebras at which a line class pulls back to the trivial class form a
subfunctor, and every point has one of them over an étale faithfully flat algebra over it.

## Main definitions

* `LanglandsSpectral.RankOne.trivialPoints`: the subfunctor.

## Main results

* `LanglandsSpectral.RankOne.exists_hom_trivialPoints`: it covers.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace AlgebraicGeometry
  SatakeTheory.RankOne.AlgebraicGeometry
open Opposite DerivedGeometry
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {Y Y' : Over (Spec (CommRingCat.of k))}

open AlgebraicGeometry.Scheme.LineClass (along)

/-- A torsor of the multiplicative group with a point over a map has trivial class along it. -/
theorem along_mk_characterLine_eq_one_of_point (P : SchemeTorsor (multiplicativeGroup k) Y)
    (f : Y' ⟶ Y) (p : Y' ⟶ P.tot) (hp : p ≫ P.proj = f) :
    along f (Scheme.LineClass.mk _ P.isInvertible_characterLine) = 1 := by
  refine (P.mk_characterLine_pullback f).symm.trans ?_
  let s : Y' ⟶ (P.pullback f).tot :=
    (P.isPullback_pullbackFst f).lift p (𝟙 Y') (hp.trans (Category.id_comp f).symm)
  let σ : openOver (⊤ : Y'.left.Opens) ⟶ (P.pullback f).tot := openι ⊤ ≫ s
  have hσ : σ ≫ (P.pullback f).proj = openι ⊤ := by
    simp only [σ, s, Category.assoc]
    erw [IsPullback.lift_snd, Category.comp_id]
  obtain ⟨z, hz, -⟩ := SchemeTorsor.existsUnique_lineValue_section σ hσ (le_refl ⊤) 1
  exact Scheme.LineClass.mk_eq_one_iff.2
    (SchemeTorsor.isGenerator_of_lineValue_eq_one σ hσ hz).exists_iso_unit.nonempty

variable (a : Y.left.LineClass)

/-- The points at which a line class is trivial. -/
def trivialPoints : Subfunctor ((Scheme.schemePoints (CommRingCat.of k)).obj Y) where
  obj R := {x | along (show (algSpec (CommRingCat.of k)).obj (op R) ⟶ Y from x) a = 1}
  map {R S} g x hx := by
    change along ((algSpec (CommRingCat.of k)).map g.op ≫ _) a = 1
    rw [← Scheme.LineClass.along_along, show along _ a = 1 from hx, Scheme.LineClass.along_one]

/-- The inclusion of the points at which the class is trivial, on prestacks in groupoids. -/
abbrev trivialPointsMap :
    (ClassicalPrestack.ofFunctor (trivialPoints a).toFunctor).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.ofFunctor
        ((Scheme.schemePoints (CommRingCat.of k)).obj Y)).toBasedCategory :=
  ClassicalPrestack.ofFunctorMap (trivialPoints a).ι

/-- It is full. -/
theorem full_trivialPointsMap : (trivialPointsMap a).toFunctor.Full :=
  ⟨fun {_ _} g => ⟨⟨g.1, Subtype.ext g.2⟩, Subtype.ext rfl⟩⟩

/-- It is faithful. -/
theorem faithful_trivialPointsMap : (trivialPointsMap a).toFunctor.Faithful :=
  ⟨fun {_ _} _ _ h => Subtype.ext (congrArg (fun e => e.val) h :)⟩

/-- **Every point has a trivialising étale faithfully flat algebra.** -/
theorem exists_hom_trivialPoints [Infinite k] [Algebra.Smooth k (LaurentPolynomial k)]
    (y : (ClassicalPrestack.ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj Y)).obj) :
    ∃ (x : (ClassicalPrestack.ofFunctor (trivialPoints a).toFunctor).obj)
      (m : y ⟶ (trivialPointsMap a).toFunctor.obj x),
      ((ClassicalPrestack.ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj Y)).p.map
          m).hom.toRingHom.Etale ∧
        ((ClassicalPrestack.ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj Y)).p.map
          m).hom.toRingHom.FaithfullyFlat := by
  obtain ⟨N, hN, rfl⟩ := Scheme.LineClass.mk_surjective a
  obtain ⟨P, ⟨i⟩⟩ := SchemeTorsor.exists_characterLine_iso hN
  have hP : Scheme.LineClass.mk _ P.isInvertible_characterLine = Scheme.LineClass.mk N hN :=
    Scheme.LineClass.mk_eq_mk_iff.2 ⟨i⟩
  let r := pointRestriction P y
  let U := r.torsor
  have := U.isTorsor.faithfullyFlat
  have : Algebra.Smooth y.1 U.A := U.isTorsor.smooth
  obtain ⟨S, _, _, hE, hF, ⟨x⟩⟩ := Algebra.Smooth.exists_etale_faithfullyFlat_algHom k (R := y.1)
    (A := U.A) PrimeSpectrum.comap_surjective_of_faithfullyFlat
  let _ : Algebra k S := ((algebraMap y.1 S).comp (algebraMap k y.1)).toAlgebra
  have : IsScalarTower k y.1 S := .of_algebraMap_eq fun _ ↦ rfl
  let f := IsScalarTower.toAlgHom k y.1 S
  have hxf : (x.restrictScalars k).comp (IsScalarTower.toAlgHom k y.1 U.A) = f :=
    AlgHom.ext fun b => x.commutes b
  refine ⟨⟨CommAlgCat.of k S, ⟨algHomEquivSpec f ≫ affinePoint y, ?_⟩⟩,
    ⟨CommAlgCat.ofHom f, rfl⟩, ?_, ?_⟩
  · change along (algHomEquivSpec f ≫ affinePoint y) _ = 1
    rw [← hP]
    refine along_mk_characterLine_eq_one_of_point P _
      (algHomEquivSpec (x.restrictScalars k) ≫ r.point) ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) r.point_proj).trans ?_)
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ affinePoint y) ?_)
    exact (algHomEquivSpec_comp _ _).symm.trans (congrArg algHomEquivSpec hxf)
  · exact (RingHom.etale_algebraMap.2 hE : (algebraMap y.1 S).Etale)
  · exact (RingHom.faithfullyFlat_algebraMap_iff.2 hF : (algebraMap y.1 S).FaithfullyFlat)

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
