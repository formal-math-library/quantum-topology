import Canon.Lemmas.CategoryTheory.Bicategory.GrothendieckVertical
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.UnitAutomorphisms
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.TimesGmAtlas

/-!
# Automorphisms of the points of the atlas `W ⟶ W × B𝔾ₘ`

The projection of `W × B𝔾ₘ` to `W` undoes the atlas, and the automorphisms over `R` of the image
of an `R`-point of `W` are the units of `R`, the `R`-points of `Spec k[T, T⁻¹]`.

## Main definitions and results

* `LanglandsStatement.RankOne.timesGmProj W`, `schemeToTimesGm_comp_timesGmProj`.
* `LanglandsStatement.RankOne.gmSpec k`, `gmPointsEquiv`.
* `LanglandsStatement.RankOne.autSchemeToTimesGmEquiv`,
  `autSchemeToTimesGmEquiv_natural`.
-/

universe u

open CategoryTheory AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry Opposite DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry ClassicalLanglands
open scoped CategoryTheory.Bicategory LaurentPolynomial

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.ClassicalPrestack

open _root_.DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] (F : LocallyDiscrete (CommAlgCat.{u} k) ⥤ᵖ Cat.{u, u + 1})
  (hF : ∀ R, IsGroupoid (F.obj R))

/-- The automorphisms over an algebra of a point of a pseudofunctor are those in the fibre. -/
def ofPseudofunctorVerticalEquiv (x : (ofPseudofunctor F hF).obj) :
    {g : x ⟶ x // (ofPseudofunctor F hF).p.map g = 𝟙 _} ≃ (x.fiber ⟶ x.fiber) :=
  Pseudofunctor.Grothendieck.verticalEndEquiv (F := F) x

/-- Automorphisms over algebras that commute with a morphism commute in the fibre. -/
theorem ofPseudofunctorVerticalEquiv_comm {x y : (ofPseudofunctor F hF).obj} (h : x ⟶ y)
    (g : x ⟶ x) (hg : (ofPseudofunctor F hF).p.map g = 𝟙 _) (g' : y ⟶ y)
    (hg' : (ofPseudofunctor F hF).p.map g' = 𝟙 _) (eq : h ≫ g' = g ≫ h) :
    h.fiber ≫ ofPseudofunctorVerticalEquiv F hF y ⟨g', hg'⟩ =
      (F.map h.base.toLoc).toFunctor.map (ofPseudofunctorVerticalEquiv F hF x ⟨g, hg⟩) ≫
        h.fiber :=
  Pseudofunctor.Grothendieck.verticalEndEquiv_comm (F := F) h ⟨g, hg⟩ ⟨g', hg'⟩ eq

end SatakeTheory.RankOne.DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.RankOne.LanglandsStatement.RankOne

variable {k : CommRingCat.{u}}

/-- The projection `W × B𝔾ₘ ⟶ W`: forgetting the line bundle. -/
def timesGmProj (W : Over (Spec k)) :
    (schemeTimesGm W).toBasedCategory ⥤ᵇ (schemePrestack W).toBasedCategory where
  toFunctor :=
    { obj x := ⟨x.base, timesGmPoint x⟩
      map m := ⟨m.base, Discrete.eq_of_hom m.fiber.1⟩
      map_id _ := CategoryOfElements.ext _ _ _ rfl
      map_comp _ _ := CategoryOfElements.ext _ _ _ rfl }
  w := rfl

/-- **The projection undoes the atlas.** -/
theorem schemeToTimesGm_comp_timesGmProj (W : Over (Spec k)) :
    (schemeToTimesGm W).toFunctor ⋙ (timesGmProj W).toFunctor =
      CategoryTheory.Functor.id (schemePrestack W).obj := by
  have h : ∀ z : (schemePrestack W).obj,
      (timesGmProj W).obj ((schemeToTimesGm W).obj z) = z := fun ⟨R, x⟩ =>
    congrArg (Sigma.mk R) (Category.comp_id (show (algSpec k).obj (op R) ⟶ W from x))
  refine CategoryTheory.Functor.ext h fun ⟨R, x⟩ ⟨S, y⟩ ⟨f, hf⟩ =>
    (CategoryOfElements.π _).map_injective ?_
  refine Eq.trans ?_ ((Functor.map_comp (CategoryOfElements.π _) _ _).trans
    (congrArg₂ (· ≫ ·) (eqToHom_map (CategoryOfElements.π _) (h ⟨R, x⟩))
      ((Functor.map_comp (CategoryOfElements.π _) _ _).trans
        (congrArg (_ ≫ ·) (eqToHom_map (CategoryOfElements.π _) (h ⟨S, y⟩).symm))))).symm
  exact Eq.trans (b := f) rfl
    ((Category.id_comp f).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id f).symm))

variable (k) in
/-- The multiplicative group `Spec k[T, T⁻¹]`. -/
abbrev gmSpec : Over (Spec k) :=
  (algSpec k).obj (op (CommAlgCat.of k k[T;T⁻¹]))

/-- The generator of `k[T, T⁻¹]` as a unit. -/
def laurentUnit (R : Type u) [CommRing R] : R[T;T⁻¹]ˣ :=
  ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1), by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero], by
    rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]⟩

/-- A map out of `k[T, T⁻¹]` is determined by the image of `T`, any unit. -/
theorem bijective_map_laurentUnit (S R : Type u) [CommRing S] [CommRing R] [Algebra S R] :
    Function.Bijective fun φ : S[T;T⁻¹] →ₐ[S] R =>
      Units.map φ.toRingHom.toMonoidHom (laurentUnit S) := by
  refine ⟨fun φ ψ h => AddMonoidAlgebra.algHom_ext (fun n => ?_) (Subsingleton.elim _ _),
    fun r => ?_⟩
  · have hn : ∀ χ : S[T;T⁻¹] →ₐ[S] R, χ (LaurentPolynomial.T n) =
        ((Units.map χ.toRingHom.toMonoidHom (laurentUnit S)) ^ n : Rˣ) := fun χ => by
      rw [← map_zpow]
      refine congrArg χ ?_
      induction n with
      | zero => simp
      | succ m hm =>
        rw [zpow_add_one, Units.val_mul, ← hm, LaurentPolynomial.T_add]
        rfl
      | pred m hm =>
        rw [zpow_sub_one, Units.val_mul, ← hm, sub_eq_add_neg, LaurentPolynomial.T_add]
        rfl
    exact (hn φ).trans ((congrArg (fun u : Rˣ => ((u ^ n : Rˣ) : R)) h).trans (hn ψ).symm)
  · refine ⟨AddMonoidAlgebra.lift S R ℤ ((Units.coeHom R).comp (zpowersHom Rˣ r)),
      Units.ext ?_⟩
    change AddMonoidAlgebra.lift S R ℤ _ (LaurentPolynomial.T 1) = r
    rw [LaurentPolynomial.T, AddMonoidAlgebra.lift_single]
    simp

/-- The points of `Spec k[T, T⁻¹]` are the units. -/
def gmPointsEquiv (R : CommAlgCat.{u} k) :
    ((Scheme.schemePoints k).obj (gmSpec k)).obj R ≃ Rˣ :=
  ((algSpec.fullyFaithful (R := k)).homEquiv.symm.trans
    ((Quiver.Hom.opEquiv.symm).trans ConcreteCategory.homEquiv)).trans
      (Equiv.ofBijective _ (bijective_map_laurentUnit k R))

/-- The units of the points are natural. -/
theorem gmPointsEquiv_map {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (p : ((Scheme.schemePoints k).obj (gmSpec k)).obj R) :
    gmPointsEquiv S (((Scheme.schemePoints k).obj (gmSpec k)).map f p) =
      Units.map f.hom.toRingHom.toMonoidHom (gmPointsEquiv R p) := by
  obtain ⟨φ, rfl⟩ := (algSpec.fullyFaithful (R := k)).homEquiv.surjective p
  have h : ((Scheme.schemePoints k).obj (gmSpec k)).map f
      ((algSpec.fullyFaithful (R := k)).homEquiv φ) =
        (algSpec.fullyFaithful (R := k)).homEquiv (f.op ≫ φ) :=
    ((algSpec k).map_comp f.op φ).symm
  rw [h]
  refine Units.ext ?_
  change ((algSpec.fullyFaithful (R := k)).homEquiv.symm
      ((algSpec.fullyFaithful (R := k)).homEquiv (f.op ≫ φ))).unop.hom (LaurentPolynomial.T 1) =
    f.hom (((algSpec.fullyFaithful (R := k)).homEquiv.symm
      ((algSpec.fullyFaithful (R := k)).homEquiv φ)).unop.hom (LaurentPolynomial.T 1))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

/-- The invertible functions on `Spec R` are the units of `R`. -/
def functionUnitsEquiv (R : CommAlgCat.{u} k) : Γ(((algSpec k).obj (op R)).left, ⊤)ˣ ≃ Rˣ :=
  (Units.mapEquiv (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.toMulEquiv).toEquiv

/-- Pulled back functions are images under the map of algebras. -/
theorem functionUnitsEquiv_map {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (c : Γ(((algSpec k).obj (op R)).left, ⊤)ˣ) :
    functionUnitsEquiv S (Units.map ((algSpec k).map f.op).left.appTop.hom.toMonoidHom c) =
      Units.map f.hom.toRingHom.toMonoidHom (functionUnitsEquiv R c) :=
  Units.ext (ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f.hom.toRingHom)) c.1)

/-- The endomorphisms in the fibre of a point of `W × B𝔾ₘ` are the automorphisms of its line
bundle. -/
def fibreEndEquiv {W : Over (Spec k)} (x : (schemeTimesGm W).obj) :
    (x.fiber ⟶ x.fiber) ≃ ((timesGmBundle x).1 ≅ (timesGmBundle x).1) where
  toFun φ := (ObjectProperty.ι _).mapIso φ.2.iso
  invFun θ := (𝟙 _, ⟨ObjectProperty.isoMk _ θ⟩)
  left_inv _ := Prod.ext (Subsingleton.elim _ _) (CoreHom.ext rfl)
  right_inv _ := Iso.ext rfl

variable {W : Over (Spec k)}

/-- The automorphisms over an algebra of a point are those in the fibre. -/
def timesGmVerticalEquiv (x : (schemeTimesGm W).obj) :
    {g : x ⟶ x // (schemeTimesGm W).p.map g = 𝟙 _} ≃ (x.fiber ⟶ x.fiber) :=
  ClassicalPrestack.ofPseudofunctorVerticalEquiv (schemeTimesGmPoints W)
    (isGroupoid_schemeTimesGmPoints W) x

/-- **The automorphisms over `R` of the image of an `R`-point of `W` are the units of `R`.** -/
def autSchemeToTimesGmEquiv (W : Over (Spec k)) (z : (schemePrestack W).obj) :
    {g : (schemeToTimesGm W).obj z ⟶ (schemeToTimesGm W).obj z //
        (schemeTimesGm W).p.map g = 𝟙 _} ≃
      ((Scheme.schemePoints k).obj (gmSpec k)).obj ((schemePrestack W).p.obj z) :=
  (timesGmVerticalEquiv ((schemeToTimesGm W).obj z)).trans ((fibreEndEquiv _).trans
    ((Scheme.Modules.trivialisationScalar (Scheme.Modules.pullbackUnitIso z.2.left)).trans
      ((functionUnitsEquiv z.1).trans (gmPointsEquiv z.1).symm)))

/-- The automorphisms of line bundles of commuting endomorphisms in the fibres commute with the
comparison of the bundles. -/
theorem pullback_fibreEndEquiv_comp {x y : (schemeTimesGm W).obj} (h : x ⟶ y)
    (φ : x.fiber ⟶ x.fiber) (ψ : y.fiber ⟶ y.fiber)
    (hc : h.fiber ≫ ψ = ((schemeTimesGmPoints W).map h.base.toLoc).toFunctor.map φ ≫ h.fiber) :
    (Scheme.Modules.pullback ((algSpec k).map h.base.op).left).map (fibreEndEquiv x φ).hom ≫
        ((ObjectProperty.ι _).mapIso h.fiber.2.iso).hom =
      ((ObjectProperty.ι _).mapIso h.fiber.2.iso).hom ≫ (fibreEndEquiv y ψ).hom :=
  (congrArg (fun t => t.2.iso.hom.hom) hc).symm

/-- Automorphisms over algebras that commute with a morphism commute in the fibre. -/
theorem timesGmVerticalEquiv_comm {x y : (schemeTimesGm W).obj} (h : x ⟶ y)
    (g : x ⟶ x) (hg : (schemeTimesGm W).p.map g = 𝟙 _) (g' : y ⟶ y)
    (hg' : (schemeTimesGm W).p.map g' = 𝟙 _) (eq : h ≫ g' = g ≫ h) :
    h.fiber ≫ timesGmVerticalEquiv y ⟨g', hg'⟩ =
      ((schemeTimesGmPoints W).map h.base.toLoc).toFunctor.map (timesGmVerticalEquiv x ⟨g, hg⟩) ≫
        h.fiber :=
  ClassicalPrestack.ofPseudofunctorVerticalEquiv_comm (schemeTimesGmPoints W)
    (isGroupoid_schemeTimesGmPoints W) h g hg g' hg' eq

/-- **The units of the automorphisms are natural.** -/
theorem autSchemeToTimesGmEquiv_natural (W : Over (Spec k)) {z w : (schemePrestack W).obj}
    (m : z ⟶ w)
    (g : (schemeToTimesGm W).obj z ⟶ (schemeToTimesGm W).obj z)
    (hg : (schemeTimesGm W).p.map g = 𝟙 _)
    (g' : (schemeToTimesGm W).obj w ⟶ (schemeToTimesGm W).obj w)
    (hg' : (schemeTimesGm W).p.map g' = 𝟙 _)
    (h : (schemeToTimesGm W).map m ≫ g' = g ≫ (schemeToTimesGm W).map m) :
    autSchemeToTimesGmEquiv W w ⟨g', hg'⟩ = ((Scheme.schemePoints k).obj (gmSpec k)).map
      ((schemePrestack W).p.map m) (autSchemeToTimesGmEquiv W z ⟨g, hg⟩) := by
  have hc := timesGmVerticalEquiv_comm ((schemeToTimesGm W).map m) g hg g' hg' h
  have key := Scheme.Modules.trivialisationScalar_pullback
    ((algSpec k).map ((schemeToTimesGm W).map m).base.op).left
    (Scheme.Modules.pullbackUnitIso z.2.left) (Scheme.Modules.pullbackUnitIso w.2.left)
    ((ObjectProperty.ι _).mapIso ((schemeToTimesGm W).map m).fiber.2.iso)
    _ _ (pullback_fibreEndEquiv_comp ((schemeToTimesGm W).map m) _ _ hc)
  apply (gmPointsEquiv w.1).injective
  refine (Equiv.apply_symm_apply _ _).trans (Eq.trans ?_ (gmPointsEquiv_map m.1 _).symm)
  refine ((congrArg (functionUnitsEquiv w.1) key).trans (functionUnitsEquiv_map m.1 _)).trans
    (congrArg _ ?_)
  exact ((gmPointsEquiv z.1).apply_symm_apply _).symm

end SatakeTheory.RankOne.LanglandsStatement.RankOne

end
