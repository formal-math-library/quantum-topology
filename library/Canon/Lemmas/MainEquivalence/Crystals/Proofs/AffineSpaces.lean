import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Geometry.FreeExtension
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.FieldHomotopies
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.LocalPoints

/-!
# Inverse images of crystals on affine spaces

Let a prestack in groupoids have a map from an affine space over an algebra.  Suppose points of the
affine space over one point of the base have isomorphic images, over affine lines with algebraically
closed fields as coefficients.  Then inverse images of crystals along the map come from the base.
The homotopy multiplies the coordinates.

## Main definitions

* `SatakeTheory.MainEquivalence.scaling`: the homotopy.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_hoPull_iso_of_polynomials`
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement
open DerivedGeometry.ClassicalPrestack (deRhamMap elementsPrestack)
open DerivedGeometry.ReductionPoint (schemePointsPrestack)
open SatakeTheory.CoarseFunctor (hoPull)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {τ R : Type u} [CommRing R] [Algebra k R]

section Algebras

variable {B : Type u} [CommRing B] [Algebra k B]

variable (k τ R) in
/-- The coefficients of polynomials. -/
abbrev coefficientHom : R →ₐ[k] MvPolynomial τ R := IsScalarTower.toAlgHom k R (MvPolynomial τ R)

/-- A point of an affine space with coordinates multiplied by a function. -/
def scaledHom (φ : MvPolynomial τ R →ₐ[k] B) (b : B) : MvPolynomial τ R →ₐ[k] B :=
  MvPolynomial.aevalTower (φ.comp (coefficientHom k τ R)) fun j => b * φ (.X j)

theorem comp_scaledHom {B' : Type u} [CommRing B'] [Algebra k B'] (ψ : B →ₐ[k] B')
    (φ : MvPolynomial τ R →ₐ[k] B) (b : B) :
    ψ.comp (scaledHom φ b) = scaledHom (ψ.comp φ) (ψ b) :=
  MvPolynomial.algHom_ext' (by ext; simp [scaledHom]) fun _ => by simp [scaledHom]

theorem scaledHom_comp (φ : MvPolynomial τ R →ₐ[k] B) (b : B) :
    (scaledHom φ b).comp (coefficientHom k τ R) = φ.comp (coefficientHom k τ R) := by
  ext
  simp [scaledHom]

theorem scaledHom_one (φ : MvPolynomial τ R →ₐ[k] B) : scaledHom φ 1 = φ :=
  MvPolynomial.algHom_ext' (by ext; simp [scaledHom]) fun _ => by simp [scaledHom]

theorem scaledHom_zero (φ : MvPolynomial τ R →ₐ[k] B) : scaledHom φ 0 =
    φ.comp ((coefficientHom k τ R).comp (MvPolynomial.aevalTower (AlgHom.id k R) 0)) :=
  MvPolynomial.algHom_ext' (by ext; simp [scaledHom]) fun _ => by simp [scaledHom]

end Algebras

section Points

variable (k τ R) in
/-- The affine space over an algebra. -/
abbrev polynomialSpec : Over (Spec (CommRingCat.of k)) :=
  testScheme (CommAlgCat.of k (MvPolynomial τ R))

variable (k τ R) in
/-- Its projection to the base. -/
abbrev polynomialProj : polynomialSpec k τ R ⟶ testScheme (CommAlgCat.of k R) :=
  testHom (CommAlgCat.ofHom (coefficientHom k τ R))

variable (k τ R) in
/-- Its zero section. -/
abbrev polynomialZero : testScheme (CommAlgCat.of k R) ⟶ polynomialSpec k τ R :=
  testHom (CommAlgCat.ofHom (MvPolynomial.aevalTower (AlgHom.id k R) 0))

variable {B : CommAlgCat.{u} k} (z : testScheme B ⟶ polynomialSpec k τ R) (b : B)

/-- A point of the affine space with coordinates multiplied by a function. -/
abbrev scaledPoint : testScheme B ⟶ polynomialSpec k τ R :=
  algHomEquivSpec (scaledHom (algHomEquivSpec.symm z) b)

/-- It lies over the same point of the base. -/
theorem scaledPoint_comp : scaledPoint z b ≫ polynomialProj k τ R = z ≫ polynomialProj k τ R :=
  (algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec (scaledHom_comp _ _)).trans
    ((algHomEquivSpec_comp _ _).trans
      (congrArg (· ≫ polynomialProj k τ R) (Equiv.apply_symm_apply _ z))))

theorem testHom_scaledPoint {B' : CommAlgCat.{u} k} (g : B ⟶ B') :
    testHom g ≫ scaledPoint z b = scaledPoint (testHom g ≫ z) (g.hom b) := by
  have h : algHomEquivSpec.symm (testHom g ≫ z) = g.hom.comp (algHomEquivSpec.symm z) :=
    (Equiv.symm_apply_eq _).2 ((algHomEquivSpec_comp _ _).trans
      (congrArg (testHom g ≫ ·) (Equiv.apply_symm_apply _ z))).symm
  exact (algHomEquivSpec_comp g.hom _).symm.trans (congrArg algHomEquivSpec
    ((comp_scaledHom _ _ _).trans (congrArg (scaledHom · _) h.symm)))

variable (k τ R) in
/-- **The homotopy that multiplies the coordinates.** -/
def scaling : (elementsPrestack (schemePointsPrestack (polynomialSpec k τ R))
      ((schemePointsPrestack (polynomialSpec k τ R)).p ⋙
        forget (CommAlgCat.{u} k))).toBasedCategory ⥤ᵇ
    (schemePointsPrestack (polynomialSpec k τ R)).toBasedCategory where
  obj x := ⟨x.1.1, scaledPoint x.1.2 x.2⟩
  map {x _} m := ⟨m.1.1, (testHom_scaledPoint x.1.2 x.2 m.1.1).trans
    (congrArg₂ scaledPoint m.1.2 m.2)⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

variable (k τ R) in
/-- The homotopy at a constant. -/
def constantScaling (c : k) : (Scheme.schemePoints (.of k)).obj (polynomialSpec k τ R) ⟶
    (Scheme.schemePoints (.of k)).obj (polynomialSpec k τ R) where
  app B := TypeCat.ofHom fun z => scaledPoint z (algebraMap k B c)
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun z =>
    ((testHom_scaledPoint z _ g).trans (congrArg (scaledPoint _) (g.hom.commutes c))).symm

theorem constantScaling_one : constantScaling k τ R 1 = 𝟙 _ :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun z =>
    (congrArg (scaledPoint z) (map_one _)).trans
      ((congrArg algHomEquivSpec (scaledHom_one _)).trans (Equiv.apply_symm_apply _ z)))

theorem constantScaling_zero : constantScaling k τ R 0 =
    (Scheme.schemePoints (.of k)).map (polynomialProj k τ R ≫ polynomialZero k τ R) :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun z =>
    (congrArg (scaledPoint z) (map_zero _)).trans ((congrArg algHomEquivSpec
      (scaledHom_zero _)).trans ((algHomEquivSpec_comp _ _).trans
        (congrArg₂ (· ≫ ·) (Equiv.apply_symm_apply _ z) (algHomEquivSpec_comp _ _)))))

/-- Every point of an affine scheme is an image of the universal one. -/
theorem exists_hom_schemePoint {A : CommAlgCat.{u} k}
    (t : (schemePointsPrestack (testScheme A)).obj) :
    ∃ v : (schemePointsPrestack (testScheme A)).obj, Nonempty (v ⟶ t) ∧
      (schemePointsPrestack (testScheme A)).p.obj v = A := by
  let z : testScheme t.1 ⟶ testScheme A := t.2
  have h : testHom (CommAlgCat.ofHom (algHomEquivSpec.symm z)) = z :=
    Equiv.apply_symm_apply algHomEquivSpec z
  exact ⟨⟨A, 𝟙 (testScheme A)⟩, ⟨⟨_, (Category.comp_id _).trans h⟩⟩, rfl⟩

end Points

variable [CharZero k] {W : ClassicalPrestack k}

/-- **Inverse images of crystals on an affine space come from its base** if the images of points
over one point of the base are isomorphic over affine lines. -/
theorem nonempty_hoPull_iso_of_polynomials [Finite τ] [Algebra.FiniteType k R]
    (F : (schemePointsPrestack (polynomialSpec k τ R)).toBasedCategory ⥤ᵇ W.toBasedCategory)
    (hF : ∀ {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K] {B : CommAlgCat.{u} k}
      (_ : B ≅ .of k (MvPolynomial (Fin 1) K)) (z z' : testScheme B ⟶ polynomialSpec k τ R),
        z ≫ polynomialProj k τ R = z' ≫ polynomialProj k τ R →
          ∃ φ : F.obj ⟨B, z⟩ ⟶ F.obj ⟨B, z'⟩, W.p.IsHomLift (𝟙 B) φ) :
    Nonempty (hoPull (deRhamMap F) ≅ (hoPull (deRhamMap F) ⋙
      schemeInverse (polynomialZero k τ R)) ⋙ schemeInverse (polynomialProj k τ R)) := by
  let T := schemePointsPrestack (polynomialSpec k τ R)
  have hT (t : T.obj) (_ : IsReduced (T.p.obj t)) :
      ∃ v : T.obj, Nonempty (v ⟶ t) ∧ Algebra.FiniteType k (T.p.obj v) := by
    obtain ⟨v, hv, e⟩ := exists_hom_schemePoint t
    refine ⟨v, hv, ?_⟩
    rw [e]
    exact Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  obtain ⟨i⟩ := nonempty_sheafPullback_elementsConstant_iso hT ((scaling k τ R).comp F)
    fun {K} _ _ _ {t t'} m i x hx => by
      have hj : BunUnipotent.IsFreeExtension (i.inv ≫ T.p.map m) (fun _ : Fin 1 => x) :=
        fun C g y => by
          obtain ⟨h, ⟨h₁, h₂⟩, h₃⟩ := hx C (i.hom ≫ g) y
          exact ⟨h, ⟨by simp [h₁], h₂⟩, fun h' hh' => h₃ h' ⟨by simp [← hh'.1], hh'.2⟩⟩
      obtain ⟨r, -⟩ := hj.exists_iso_mvPolynomial
      exact hF r.symm _ _ ((scaledPoint_comp t'.2 x).trans (scaledPoint_comp t'.2 0).symm)
  have h (c : k) : pullbackCrystals F ⋙ CoarseFunctor.Joint.inverse (constantScaling k τ R c) =
      Prestack.sheafPullback (deRhamMap ((elementsConstant T c).comp ((scaling k τ R).comp F))) :=
    pullbackCrystals_comp rfl
  have h₁ : CoarseFunctor.Joint.inverse (constantScaling k τ R 1) = 𝟭 _ := by
    rw [constantScaling_one]
    exact pullbackCrystals_eq_id rfl
  have h₀ : CoarseFunctor.Joint.inverse (constantScaling k τ R 0) = _ :=
    (congrArg CoarseFunctor.Joint.inverse constantScaling_zero).trans (schemeInverse_comp _ _)
  exact ⟨(Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ (eqToIso h₁.symm) ≪≫
    eqToIso (h 1) ≪≫ i ≪≫ eqToIso (h 0).symm ≪≫ Functor.isoWhiskerLeft _ (eqToIso h₀) ≪≫
      (Functor.associator _ _ _).symm⟩

end SatakeTheory.MainEquivalence

end
