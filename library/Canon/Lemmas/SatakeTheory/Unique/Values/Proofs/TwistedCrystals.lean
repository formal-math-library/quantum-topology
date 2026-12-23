import Canon.Lemmas.LanglandsSatake.ExternalProduct.ClosedPush
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ExternalFactors
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.ExteriorDetection
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.NegatedProducts
import Canon.Lemmas.SatakeTheory.Unique.OpenModules.RightAdjoint
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.OpenTwists
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.VanishingProducts

/-!
# Products of negated crystals with D-modules on the base

The products of a crystal with D-modules on the base have the products of the classes, so they are
negated when the crystal is, and vanish where it does.  External products with a fixed D-module have
a right adjoint, and those with the intersection cohomology of a level vanish off the level.

## Main results

* `SatakeTheory.isLeftAdjoint_externalRight`: the right adjoint.
* `SatakeTheory.sheafClass_moduleTwists_obj`: the classes.
* `SatakeTheory.negatedCrystalsOff_moduleTwists`: negated crystals with supports.
* `SatakeTheory.OpenWindow.dModulesOff_externalRight`: supports of external products.
-/

noncomputable section

universe w u

open CategoryTheory Limits Opposite SSet InfinityCat AlgebraicGeometry DerivedGeometry HopfAlgebra
  LanglandsTheory LanglandsSatake LanglandsStatement
open DerivedCategory (singleFunctor)
open DerivedGeometry.ClassicalPrestack (deRhamMap hoCentre_app_eq_neg_iff)
open DerivedGeometry.Prestack (QCoh SheafClasses pullbackClass qcohHo sheafClass sheafPullback
  exists_sheafClass_eq)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open SatakeTheory.OneLabel (ambientSmooth)

namespace SatakeTheory

/-- A functor to a full subcategory is a left adjoint when it is one to the category. -/
theorem isLeftAdjoint_of_comp_ι {C D : Type*} [Category* C] [Category* D] {Q : ObjectProperty D}
    {G : C ⥤ Q.FullSubcategory} {G' : C ⥤ D} (e : G' ≅ G ⋙ Q.ι) [G'.IsLeftAdjoint] :
    G.IsLeftAdjoint :=
  ((Adjunction.ofIsLeftAdjoint G').restrictFullyFaithful (iC := 𝟭 _) (iD := Q.ι)
    (Functor.FullyFaithful.id _) Q.fullyFaithfulι (L := G) (R := Q.ι ⋙ G'.rightAdjoint)
      ((Functor.leftUnitor _).trans e) (Functor.rightUnitor _).symm).isLeftAdjoint

/-- A functor of two variables on full subcategories, with the second argument fixed. -/
theorem nonempty_restrictBifunctor_flip_comp_ι_iso {A B D : Type*} [Category* A] [Category* B]
    [Category* D] {P : ObjectProperty A} {Q : ObjectProperty B} {R : ObjectProperty D}
    {F : A ⥤ B ⥤ D} (h : ∀ M N, P M → Q N → R ((F.obj M).obj N)) (N : Q.FullSubcategory) :
    Nonempty ((restrictBifunctor P Q h).flip.obj N ⋙ R.ι ≅ P.ι ⋙ F.flip.obj N.obj) :=
  ⟨NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm⟩

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  preadditiveCrystals

variable {k : Type u} [Field k] [CharZero k]

section Adjoint

variable {X Y : (smoothSeparatedFiniteType k).FullSubcategory} (N : DModule Y.obj)

/-- The module of an external product. -/
theorem nonempty_externalRight_comp_ι_iso :
    Nonempty (externalRight (X := X) N ⋙ ObjectProperty.ι _ ≅
      ObjectProperty.ι _ ⋙ (externalProduct X.obj Y.obj).flip.obj N.obj) :=
  nonempty_restrictBifunctor_flip_comp_ι_iso (P := isQuasicoherentDModule X.obj)
    (Q := isQuasicoherentDModule Y.obj)
    (fun _ _ => isQuasicoherentDModule_externalProduct X.obj Y.obj) N

/-- **The external product with a D-module has a right adjoint.** -/
theorem isLeftAdjoint_externalRight : (externalRight (X := X) N).IsLeftAdjoint := by
  have : QuasiCompact X.obj.hom := X.property.2.2
  have : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
  have : CompactSpace X.obj.left := QuasiCompact.compactSpace_of_compactSpace X.obj.hom
  have : AlgebraicGeometry.IsNoetherian X.obj.left := { }
  have := isLeftAdjoint_externalProduct_flip (X := X.obj) N.obj
  exact isLeftAdjoint_of_comp_ι (nonempty_externalRight_comp_ι_iso N).some.symm

end Adjoint

section Base

variable {P : ClassicalPrestack k} {β : P.baseCenter} {X : Over (Spec (CommRingCat.of k))}
  (f : P.toBasedCategory ⥤ᵇ (schemePrestack X).toBasedCategory)

omit [CharZero k] in
/-- Changes of points that are trivial on the algebras go to identities of points of a scheme. -/
theorem map_baseCenter_eq_id (a : P.obj) : f.map (β.1.app a) = 𝟙 _ := by
  have : (schemePrestack X).p.Faithful := inferInstanceAs (CategoryOfElements.π _).Faithful
  refine (schemePrestack X).p.map_injective
    ((CategoryTheory.Functor.congr_hom f.w (β.1.app a)).trans ?_)
  rw [show P.p.map (β.1.app a) = 𝟙 _ from β.2 a]
  simp

end Base

variable {X : (smoothSeparatedFiniteType k).FullSubcategory}
  [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})} {m : ℤ} (M : DModule X.obj)

omit [∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
  HasDerivedCategory.{w} (DModule X.obj)] in
/-- The classes of the pullbacks of a family of sheaves, multiplied by a class. -/
theorem sheafClass_comp_twist_obj {C : Type*} [Category* C] {P Q : Prestack k}
    {A : C ⥤ hoFunctor.obj (QCoh P : SSet.{u + 1})} {f : Q ⟶ P} {c : SheafClasses Q}
    {T : C ⥤ qcohHo.obj (op Q)}
    (h : Nonempty (T ≅ A ⋙ sheafPullback f ⋙ Tori.tensorClass c)) {M : C} {a : SheafClasses P}
    (ha : sheafClass (A.obj M).as.as = a) :
    sheafClass (T.obj M).as.as = pullbackClass f a * c := by
  obtain ⟨e⟩ := h
  obtain ⟨x, hx⟩ := exists_sheafClass_eq (sheafClass ((sheafPullback f).obj (A.obj M)).as.as * c)
  exact (sheafClass_as_eq_iff.2 ⟨e.app M⟩).trans ((sheafClass_as_eq_iff.2
    (Tori.nonempty_tensorClass_obj_iso hx)).trans (hx.trans (ha ▸ congrArg (· * c)
      (pullbackClass_as f (A.obj M)).symm)))

/-- **The class of a product with a D-module on the base.** -/
theorem sheafClass_moduleTwists_obj {P : Prestack k} (g : P ⟶ (schemePrestack X.obj).deRham)
    (c : SheafClasses P) : sheafClass ((moduleTwists E g c m).obj M).as.as =
      pullbackClass g (dModuleClass E M m) * c := by
  have h : sheafClass ((singleFunctor _ m ⋙ E X).obj M).as.as = dModuleClass E M m := by
    rw [Functor.comp_obj, sheafClass_obj_eq_dModuleClass]
  have e : Nonempty (moduleTwists E g c m ≅
      (singleFunctor _ m ⋙ E X) ⋙ sheafPullback g ⋙ Tori.tensorClass c) := ⟨Iso.refl _⟩
  exact sheafClass_comp_twist_obj (P := (schemePrestack X.obj).deRham) e h

/-- **Products of a negated crystal with D-modules on the base** are negated, and vanish where the
crystal does. -/
theorem negatedCrystalsOff_moduleTwists {P : ClassicalPrestack k} {β : P.baseCenter}
    (hβ : β * β = 1) (f : P.toBasedCategory ⥤ᵇ (schemePrestack X.obj).toBasedCategory)
    {J : HoCrystals P} {O : Set P.obj} (hJ : negatedCrystalsOff (P.hoCentre β) O J) :
    negatedCrystalsOff (P.hoCentre β) O
      ((moduleTwists E (deRhamMap f) (sheafClass J.as.as) m).obj M) := by
  have h := sheafClass_moduleTwists_obj (E := E) (m := m) M (deRhamMap f) (sheafClass J.as.as)
  obtain ⟨K, hK⟩ := exists_sheafClass_eq (dModuleClass E M m)
  rw [← hK] at h
  refine ⟨(hoCentre_app_eq_neg_iff P β hβ _).2 (Tori.isNegatedBy_mul β hβ f (map_baseCenter_eq_id f)
    ((hoCentre_app_eq_neg_iff P β hβ J.as.as).1 hJ.1) K (h.trans (mul_comm _ _))), ?_⟩
  exact Kashiwara.mem_zeroCrystals_of_forall_homologyVanishes _ fun y hy =>
    valueVanishes_of_sheafClass_eq_mul h (homologyVanishes_of_mem_zeroCrystals hJ.2 hy)

namespace OpenWindow

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {hV : IsAffineOpen V} {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ}
  {σ : MatrixRealisation k H}

omit [∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
  HasDerivedCategory.{w} (DModule X.obj)] in
/-- **External products with the intersection cohomology of a level** vanish off the level. -/
theorem dModulesOff_externalRight (hH : IsReductive k H) {l : Λ →+ ℤ} (hl : T.IsDominant l) {N : ℕ}
    {I : DModule (ambientSmooth σ N).obj} (hI : σ.IsIntersectionCohomology T N l I.obj)
    (M : DModule (openSmooth hV).obj) :
    dModulesOff (openAmbientSmooth V σ N hV) (openCompl V σ N) ((externalRight I).obj M) := by
  have h := dModulesOff_externalDModule (M := M) (N := I) (U := ⊥)
    (dModulesOff_iff_isZeroOn.2 (isZeroOn_bot _)) (dModulesOff_intersectionCohomology hH T σ hl hI)
  have h' : openCompl V σ N ≤ (prod.snd : openAmbient V σ N ⟶ σ.latticeAmbient N k).left ⁻¹ᵁ
      ⟨(σ.schubertVariety T N l)ᶜ, isClosed_closure.isOpen_compl⟩ := fun z hz hz' =>
    hz (closure_mono (show σ.levelPoints N _ ⊆ σ.levelPoints N Set.univ from
      Set.image_mono fun _ hg => ⟨hg.1, trivial⟩) hz')
  exact fun W hW hWU => h W hW ((hWU.trans h').trans le_sup_right)

end OpenWindow

end SatakeTheory

end
