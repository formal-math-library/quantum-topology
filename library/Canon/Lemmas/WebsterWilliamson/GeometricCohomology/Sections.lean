import Canon.Lemmas.Supplements.WebsterWilliamson.LimitCohomology.FiniteSections
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedOperator
import Canon.Lemmas.WebsterWilliamson.GeometricCohomology.GlobalSections
import Mathlib.Algebra.Category.ModuleCat.Ulift

/-!
# The cohomology of a Weil sheaf over the algebraic closure

Let `S` be a quotient stack over a finite field, and `F` an algebraic closure of this field. A Weil
sheaf on `S` is a sheaf on the base change of `S` to `F` with an isomorphism with its inverse image
under the Frobenius automorphism. Its cohomology is that of the sheaf on the base change. The
geometric Frobenius automorphism acts on it as the inverse image under the Frobenius automorphism,
followed by the isomorphism.

## Main definitions

* `WebsterWilliamson.geometricCohomology S F R j`: the cohomology of sheaves on the base change.
* `WebsterWilliamson.geometricPullback S F R j`: its inverse image under the Frobenius automorphism.

## Main result

* `WebsterWilliamson.WeilModule.exists_derivedSections_iso`
-/

open CategoryTheory Limits Opposite DerivedCategory

noncomputable section

universe w

namespace WebsterWilliamson

open QuotientStack StatementNotions.WebsterWilliamson

section Sections

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (R : Type) [CommRing R]

instance : HasLimitsOfShape (LisseEtale S F)ᵒᵖ (ModuleCat.{0} R) :=
  hasLimitsOfShape_of_essentiallySmall.{0, 0} _ _

/-- The global sections of sheaves on the base change of a quotient stack. -/
def geometricSections : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R) ⥤ ModuleCat.{1} R :=
  Sheaf.Γ _ _ ⋙ ModuleCat.uliftFunctor.{1} R

instance : (geometricSections S F R).Additive :=
  have : (Sheaf.Γ (lisseEtaleTopology S F) (ModuleCat.{0} R)).Additive :=
    (constantSheafΓAdj _ _).right_adjoint_additive
  inferInstanceAs (_ ⋙ _).Additive

/-- The inverse image of global sections under the Frobenius automorphism. -/
def sectionsPullback : geometricSections S F R ⟶
    frobeniusSheafPullback S F R ⋙ geometricSections S F R :=
  Functor.whiskerRight (globalPullback _) _

namespace WeilModule

/-- The isomorphism of a Weil sheaf with its inverse image under the Frobenius automorphism. -/
def structureMap : forget S F R ⋙ frobeniusSheafPullback S F R ⟶ forget S F R where
  app V := V.obj.str
  naturality _ _ f := f.hom.h

/-- The global sections of a Weil sheaf are those of the underlying sheaf. -/
def ofGeometricSections : forget S F R ⋙ geometricSections S F R ⟶
    sections S F R ⋙ forget₂ (Rep.{1} R (Multiplicative ℤ)) (ModuleCat.{1} R) where
  app V := ModuleCat.ofHom
    { toFun x := ⟨fun _ p ↦ ((forget S F R).obj V).ΓRes p x.down,
        fun _ _ _ f ↦ congr($(((forget S F R).obj V).ΓRes_map f) x.down), fun _ _ _ _ ↦ rfl⟩
      map_add' _ _ := Subtype.ext (funext₂ fun _ _ ↦ map_add _ _ _)
      map_smul' _ _ := Subtype.ext (funext₂ fun _ _ ↦ map_smul _ _ _) }
  naturality V W f := by
    ext x
    exact Subtype.ext (funext₂ fun _ p ↦
      congr($(Sheaf.ΓRes_naturality ((forget S F R).map f) p) x.down))

instance : IsIso (ofGeometricSections S F R) := by
  have (V : WeilModule S F R) : IsIso ((ofGeometricSections S F R).app V) := by
    refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun x y h ↦ ULift.ext _ _ ?_, fun s ↦ ?_⟩
    · exact (existsUnique_ΓRes_eq ((forget S F R).obj V) _ fun _ _ f ↦
        congr($(((forget S F R).obj V).ΓRes_map f) y.down)).unique
          (fun p ↦ congr($(h).1 (op 0) p)) fun _ ↦ rfl
    · obtain ⟨x, hx, -⟩ := existsUnique_ΓRes_eq ((forget S F R).obj V) (s.1 (op 0)) (s.2.1 (op 0))
      exact ⟨⟨x⟩, Subtype.ext (funext₂ fun m p ↦
        (hx p).trans (s.2.2 (homOfLE m.unop.zero_le).op p).symm)⟩
  exact NatIso.isIso_of_isIso_app _

/-- The action of an element of a monoid on the modules of its representations. -/
def actionMap {G : Type*} [Monoid G] (g : G) :
    forget₂ (Rep.{w} R G) (ModuleCat.{w} R) ⟶ forget₂ (Rep.{w} R G) (ModuleCat.{w} R) where
  app M := ModuleCat.ofHom (M.ρ g)
  naturality _ _ f := ModuleCat.hom_ext (f.hom.isIntertwining' g).symm

variable {S F R} in
/-- The geometric Frobenius automorphism of the global sections of a Weil sheaf. -/
theorem ofGeometricSections_app_comp (V : WeilModule S F R) :
    (ofGeometricSections S F R).app V ≫ (actionMap R (.ofAdd 1)).app ((sections S F R).obj V) =
      ((sectionsPullback S F R).app V.obj.a ≫ (geometricSections S F R).map V.obj.str) ≫
        (ofGeometricSections S F R).app V := by
  ext x
  refine (Weil.globalSections.representation_generator _).trans
    (Subtype.ext (funext₂ fun _ p ↦ ?_))
  have h := globalPullback_app_comp_ΓRes (K := lisseEtaleTopology S F)
    (LisseEtale.conj (FiniteField.frobeniusAlgEquivOfAlgebraic k F).symm) V.obj.a p
  exact (congrArg (V.obj.str.hom.app p) congr($h x.down)).symm.trans
    congr($(Sheaf.ΓRes_naturality V.obj.str p) _).symm

end WeilModule

end Sections

open WeilModule

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] (R : Type) [CommRing R]
  [HasDerivedCategory.{w} (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R))] (j : ℤ)

/-- The cohomology of sheaves on the base change of a quotient stack. -/
def geometricCohomology :
    Plus (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)) ⥤ ModuleCat.{1} R :=
  letI := HasDerivedCategory.standard (ModuleCat.{1} R)
  (geometricSections S F R).rightDerivedFunctorPlus ⋙ Plus.homologyFunctor _ j

/-- The inverse image of cohomology classes under the Frobenius automorphism. -/
def geometricPullback : geometricCohomology S F R j ⟶
    (frobeniusSheafPullback S F R).mapDerivedPlus ⋙ geometricCohomology S F R j :=
  letI := HasDerivedCategory.standard (ModuleCat.{1} R)
  Functor.whiskerRight (derivedPrecomp (sectionsPullback S F R)) (Plus.homologyFunctor _ j)

variable {S F R j} in
/-- The cohomology of a Weil sheaf is that of the underlying sheaf over the algebraic closure. The
geometric Frobenius automorphism takes the inverse image under the Frobenius automorphism and
applies the isomorphism of the Weil sheaf with its inverse image. -/
theorem WeilModule.exists_derivedSections_iso :
    ∃ i : derivedSections S F R j ⋙ forget₂ (Rep.{1} R (Multiplicative ℤ)) (ModuleCat.{1} R) ≅
        (forget S F R).mapDerivedPlus ⋙ geometricCohomology S F R j,
      ∀ K x, i.hom.app K (((derivedSections S F R j).obj K).ρ (.ofAdd 1) x) =
        (geometricCohomology S F R j).map
          ((((forget S F R).mapDerivedPlusComp (frobeniusSheafPullback S F R)).inv ≫
            NatTrans.mapDerivedPlus (structureMap S F R)).app K)
          ((geometricPullback S F R j).app _ (i.hom.app K x)) := by
  have : (forget S F R).PreservesInjectiveObjects := ⟨injective_forget_obj⟩
  let _ := HasDerivedCategory.standard (Rep.{1} R (Multiplicative ℤ))
  let _ := HasDerivedCategory.standard (ModuleCat.{1} R)
  let U := forget S F R
  let V := forget₂ (Rep.{1} R (Multiplicative ℤ)) (ModuleCat.{1} R)
  let i : sections S F R ⋙ V ≅ U ⋙ geometricSections S F R :=
    (asIso (ofGeometricSections S F R)).symm
  let σ : V ⟶ V := actionMap R (.ofAdd 1)
  have := comp_preservesFiniteLimits U (frobeniusSheafPullback S F R)
  have := comp_preservesFiniteColimits U (frobeniusSheafPullback S F R)
  refine ⟨Functor.isoWhiskerLeft (sections S F R).rightDerivedFunctorPlus
      (V.mapDerivedPlusHomologyIso j).symm ≪≫
    Functor.isoWhiskerRight (derivedSquareIso U V i) (Plus.homologyFunctor _ j), fun K x ↦ ?_⟩
  have h (W : WeilModule S F R) : σ.app ((sections S F R).obj W) ≫ i.hom.app W =
      i.hom.app W ≫ (sectionsPullback S F R).app (U.obj W) ≫
        (geometricSections S F R).map ((structureMap S F R).app W) :=
    (Iso.eq_comp_inv (i.app W)).1 (((Iso.inv_comp_eq (i.app W)).1
      (ofGeometricSections_app_comp W)).trans (Category.assoc _ _ _).symm)
  have h₁ := map_mapDerivedPlus_comp_homologyIso V σ j
    ((sections S F R).rightDerivedFunctorPlus.obj K)
  have h₂ := congrArg (Plus.homologyFunctor (ModuleCat.{1} R) j).map
    (mapDerivedPlus_comp_derivedSquareIso U V i (sectionsPullback S F R) (structureMap S F R) σ h K)
  have key {W Y Z T : ModuleCat.{1} R} (e : Y ≅ W) {s : W ⟶ W} {t : Y ⟶ Y} {q : Y ⟶ Z} {a : Z ⟶ T}
      {b : T ⟶ Z} (h₁ : t ≫ e.hom = e.hom ≫ s) (h₂ : t ≫ q = q ≫ a ≫ b) :
      s ≫ e.inv ≫ q = (e.inv ≫ q) ≫ a ≫ b := by
    rw [Category.assoc, ← h₂, Iso.eq_inv_comp, ← reassoc_of% h₁, Iso.hom_inv_id_assoc]
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp] at h₂
  exact congr($(key ((V.mapDerivedPlusHomologyIso j).app _) h₁ h₂) x)

end WebsterWilliamson
