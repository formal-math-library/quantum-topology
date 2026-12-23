import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.RegularRepresentation
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.RepresentationEquivalence
import Canon.Lemmas.InfinityCat.Rigid.ExtendedEvaluation
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.DeterminedAt
import Canon.Lemmas.SatakeTheory.Unique.Proofs.RepresentationSheaf

/-!
# The sheaf of the regular representation

Maps into the sheaf of the regular representation on a classifying stack are maps of the pullbacks
to the trivial torsor into the structure sheaf.  These pullbacks are sums of structure sheaves, so
they have the same maps into the structure sheaf over any prestack with constant functions.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, proof of
Proposition 3.21.

## Main results

* `SatakeTheory.exists_universal_regular`: maps into the sheaf of the regular representation.
* `SatakeTheory.bijective_pullback_value`: maps into the structure sheaf over other prestacks.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.TrivialTorsors
  DerivedGeometry.ComoduleTuple DerivedGeometry.PerfectStacks LanglandsSpectral
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

section Universal

variable {S Q C M : Type*} [Category* S] [Category* Q] [Category* C] [Category* M] {F : S ⥤ Q}
  {L : Q ⥤ C} {E : C ⥤ M} {v : S ⥤ M}

/-- Universal arrows out of values are read through equivalences. -/
theorem exists_universal_of_value [F.IsEquivalence] [E.IsEquivalence] (θ : F ⋙ L ⋙ E ≅ v) {a : S}
    {T : M} (κ : v.obj a ⟶ T) (hκ : ∀ x, Function.Bijective fun f : x ⟶ a => v.map f ≫ κ) {N : C}
    (i : T ≅ E.obj N) : ∃ α : L.obj (F.obj a) ⟶ N, ∀ x,
      Function.Bijective fun f : x ⟶ F.obj a => L.map f ≫ α := by
  let α : L.obj (F.obj a) ⟶ N := E.preimage (θ.hom.app a ≫ κ ≫ i.hom)
  have key : ∀ x, Function.Bijective fun f : F.obj x ⟶ F.obj a => L.map f ≫ α := fun x => by
    refine (Function.Bijective.of_comp_iff _
      (Functor.FullyFaithful.ofFullyFaithful F).homEquiv.bijective).1 ?_
    refine (Function.Bijective.of_comp_iff'
      (Functor.FullyFaithful.ofFullyFaithful E).homEquiv.bijective _).1 ?_
    refine (congrArg Function.Bijective (funext fun f => ?_)).mpr
      (((θ.app x).symm.homFromEquiv.trans i.homToEquiv).bijective.comp (hκ x))
    have hθ := θ.hom.naturality_assoc f (κ ≫ i.hom)
    simp [α, ← hθ]
  refine ⟨α, fun x => ?_⟩
  obtain ⟨y, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := F) x
  refine (Function.Bijective.of_comp_iff _ e.symm.homFromEquiv.symm.bijective).1 ?_
  refine (congrArg Function.Bijective (funext fun f => ?_)).mpr
    ((L.mapIso e).homFromEquiv.bijective.comp (key y))
  simp

/-- A functor that keeps a sum is bijective on the maps out of it if it is on those out of the
members. -/
theorem bijective_map_of_isColimit_cofan {J : Type*} {X : J → C} {Z Y : C} {c : ∀ j, X j ⟶ Z}
    (hc : IsColimit (Cofan.mk Z c)) (F : C ⥤ M) [PreservesColimitsOfShape (Discrete J) F]
    (h : ∀ j, Function.Bijective (F.map : (X j ⟶ Y) → _)) :
    Function.Bijective (F.map : (Z ⟶ Y) → _) := by
  let hF := isColimitMapCoconeCofanMkEquiv F _ _ (isColimitOfPreserves F hc)
  refine ⟨fun f g e => Cofan.IsColimit.hom_ext hc _ _ fun j => (h j).1 ?_, fun φ => ?_⟩
  · rw [F.map_comp, F.map_comp, e]
  · choose f hf using fun j => (h j).2 (F.map (c j) ≫ φ)
    refine ⟨Cofan.IsColimit.desc hc f, Cofan.IsColimit.hom_ext hF _ _ fun j => ?_⟩
    refine ((F.map_comp (c j) _).symm.trans ?_).trans (hf j)
    exact congrArg F.map (Cofan.IsColimit.fac hc f j)

end Universal

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {W : Prestack k} {η : classifyingPoints k H ⟶ W.obj}
  {G : (sections k H : SSet.{u + 1}) ⟶ (QCohTensor W : SSet.{u + 1})}
  (hG : IsSymMonFunctor (sectionsProj k H) (qcohProj W) G)

/-- A representation with underlying space the field goes to the structure sheaf. -/
theorem exists_representationClass_iso_unit : ∃ V : Comod.{u, u, u} k H,
    Nonempty ((Comod.forget k H).obj V ≅ ModuleCat.of k k) ∧ Nonempty
      ((representationClass k H (InfinityCat.underlyingMap G hG.1)).obj V ≅ Tori.unitSheaf W) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨V, h, ⟨e⟩⟩ :=
    exists_iso_unit_representationColours (D := sheafTensor W) (isSymMonFunctor_toSections_comp hG)
  obtain ⟨i⟩ := Operators.nonempty_objColour_iso_unit (C := sheafTensor W)
    ((isUnitVertex_structureSheaf W).isUnitObject
      (isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) W))
  have : (toSheafColours W).IsEquivalence :=
    Operators.isEquivalence_underlyingToColours (sheafTensor W)
  exact ⟨V, h, ⟨(toSheafColours W).preimageIso
    ((representationColoursIso (D := sheafTensor W) hG).app V ≪≫ e ≪≫ i.symm)⟩⟩

/-- The complex of a representation in degree zero. -/
def representationPointIso (V : Comod.{u, u, u} k H) :
    ((Comod.forget k H).mapHomologicalComplex _).obj
        ((toCochainFunctor k H).obj ((representationPoint k H).obj V)) ≅
      (HomologicalComplex.single (ModuleCat.{u} k) (ComplexShape.up ℤ) 0).obj
        ((Comod.forget k H).obj V) :=
  ((Comod.forget k H).mapHomologicalComplex _).mapIso
      ((toCochainFunctor k H).asEquivalence.counitIso.app _) ≪≫
    (HomologicalComplex.singleMapHomologicalComplex (Comod.forget k H) (ComplexShape.up ℤ) 0).app V

variable {π : point k ⟶ W} (hπ : IsTrivialTorsorPoint k H η π)
  {s : nerve (TrivialTorsors k H) ⟶ (dgPoints W : SSet.{u + 1})}
  (hs : IsResolvedLift (nerveMap (toBase k H)) η.left s)
  (hGR : AreNaturallyEquivalentOver (sectionsProj k H)
    (G ≫ coCartesianSectionsRestrictTo (moduleFamilyProj k) s hs.restrict_eq) (𝟙 _))
include hπ hGR

/-- **The value at the trivial torsor** of the sheaf of a section is the value of the section. -/
theorem exists_pullback_value_iso : ∃ Ev : (QCoh (point k) : SSet.{u + 1}) ⟶
      underlying (modProj (algebraVertex (resolvedGround k))), InfinityCat.IsEquivalence Ev ∧
    Nonempty ((hoFunctor.map (InfinityCat.underlyingMap G hG.1)).toFunctor ⋙ sheafPullback π ⋙
        (hoFunctor.map Ev).toFunctor ≅
      mapHomotopyCategory ((truncation 2).map (sectionsValueUnderlying k H))) := by
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFibration_moduleFamilyProj k
  obtain ⟨B, hBa, hB, hBe, -⟩ := exists_originComparison k H
  let Ev := evaluation (point k) (groundPoint k) ≫ B
  have hE : InfinityCat.IsEquivalence (evaluation (point k) (groundPoint k)) :=
    isEquivalence_evaluation_of_isStronglyInitial hM _
      ((isStronglyInitial_dgPoint_iff (point k) trivialFibrations_point (groundPoint k)).1
        (isStronglyInitial_groundSemifree k))
  have hEv : Ev ≫ modProj (algebraVertex (resolvedGround k)) = qcohProj (point k) :=
    (Category.assoc _ _ _).trans ((congrArg (evaluation (point k) (groundPoint k) ≫ ·) hB.1).trans
      (evaluation_proj (point k) (groundPoint k)))
  have hR := (isSymmetricMonoidal_modProj (resolvedGround k)).isCoCartesianFibration
  have hQ := (isSymmetricMonoidal_qcoh (point k)).isCoCartesianFibration
  have := hR.1
  have := hQ.1
  have := (isSymmetricMonoidal_sectionsProj k H).isCoCartesianFibration.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have hval : AreNaturallyEquivalentOver (modProj (algebraVertex (resolvedGround k)))
      (G ≫ Prestack.pullback π ≫ Ev) (sectionsValue k H) := by
    have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_left G
      (areNaturallyEquivalentOver_pullback_sectionsValue (isEquivalence_toAnimated (k := k)) hπ hs.1
        hs.areNaturallyEquivalent hBa hB)
    have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_right (sectionsValue k H)
      (sectionsValue_proj k H) hGR
    rw [Category.id_comp] at h₂
    exact CatTransfer.areNaturallyEquivalentOver_trans hR h₁ h₂
  refine ⟨InfinityCat.fibreMap Ev hEv (NFin.pt 1),
    ((hE.comp hBe).isEquivalenceOver hQ hR hEv).isEquivalence_fibreMap _, ?_⟩
  have hfac : InfinityCat.underlyingMap G hG.1 ≫ underlyingPullback π ≫
      InfinityCat.fibreMap Ev hEv (NFin.pt 1) =
      InfinityCat.fibreMap (G ≫ Prestack.pullback π ≫ Ev)
        (by rw [Category.assoc, Category.assoc, hEv, pullback_proj, hG.1]) (NFin.pt 1) := by
    rw [← cancel_mono (fibre (modProj (algebraVertex (resolvedGround k))) (NFin.pt 1)).ι]
    simp only [Category.assoc, Straightening.fibreMap_ι]
    rfl
  have hho : AreNaturallyEquivalent (InfinityCat.underlyingMap G hG.1 ≫ underlyingPullback π ≫
      InfinityCat.fibreMap Ev hEv (NFin.pt 1)) (sectionsValueUnderlying k H) :=
    hfac ▸ hval.fibreMap (NFin.pt 1)
  have : Quasicategory (underlying (sectionsProj k H) : SSet.{u + 1}) := quasicategory_fibre _ _
  have : Quasicategory (underlying (modProj (algebraVertex (resolvedGround k))) : SSet.{u + 1}) :=
    quasicategory_fibre _ _
  obtain ⟨θ₀⟩ := hho.nonempty_iso_hoFunctor
  exact ⟨eqToIso ((congrArg (fun φ => (hoFunctor.map (InfinityCat.underlyingMap G hG.1)).toFunctor ⋙
    Cat.Hom.toFunctor φ) (hoFunctor.map_comp _ _)).symm.trans
      (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm) ≪≫ θ₀⟩

/-- The sheaves of representations with isomorphic underlying spaces have isomorphic pullbacks. -/
theorem nonempty_pullback_representationClass_iso {V V' : Comod.{u, u, u} k H}
    (e : (Comod.forget k H).obj V ≅ (Comod.forget k H).obj V') :
    Nonempty ((sheafPullback π).obj
        ((representationClass k H (InfinityCat.underlyingMap G hG.1)).obj V) ≅
      (sheafPullback π).obj
        ((representationClass k H (InfinityCat.underlyingMap G hG.1)).obj V')) := by
  obtain ⟨Ev, hEv, ⟨θ⟩⟩ := exists_pullback_value_iso hG hπ hs hGR
  have : (hoFunctor.map Ev).toFunctor.IsEquivalence := isEquivalence_hoFunctor_map hEv
  obtain ⟨τ⟩ := nonempty_iso_value_of_underlying (representationPointIso V ≪≫
    (HomologicalComplex.single (ModuleCat.{u} k) (ComplexShape.up ℤ) 0).mapIso e ≪≫
      (representationPointIso V').symm)
  exact ⟨(hoFunctor.map Ev).toFunctor.preimageIso (θ.app _ ≪≫ τ ≪≫ (θ.app _).symm)⟩

variable (hGe : InfinityCat.IsEquivalence (InfinityCat.underlyingMap G hG.1))
include hGe

/-- **Maps into the sheaf of the regular representation** are maps of pullbacks into the structure
sheaf. -/
theorem exists_universal_regular : ∃ α : (sheafPullback π).obj
      ((representationClass k H (InfinityCat.underlyingMap G hG.1)).obj
        ((Comod.cofree k H).obj (ModuleCat.of k k))) ⟶ Tori.unitSheaf (point k),
    ∀ M, Function.Bijective fun f : M ⟶ (representationClass k H
      (InfinityCat.underlyingMap G hG.1)).obj ((Comod.cofree k H).obj (ModuleCat.of k k)) =>
        (sheafPullback π).map f ≫ α := by
  obtain ⟨Ev, hEv, ⟨θ⟩⟩ := exists_pullback_value_iso hG hπ hs hGR
  let E : qcohHo.obj (op (point k)) ⥤ _ := (hoFunctor.map Ev).toFunctor
  let F : _ ⥤ qcohHo.obj (op W) := (hoFunctor.map (InfinityCat.underlyingMap G hG.1)).toFunctor
  have : E.IsEquivalence := isEquivalence_hoFunctor_map hEv
  have : F.IsEquivalence := isEquivalence_hoFunctor_map hGe
  obtain ⟨V₁, ⟨e₀⟩, ⟨e₁⟩⟩ := exists_representationClass_iso_unit hG
  let K := HomologicalComplex.single (ModuleCat.{u} k) (ComplexShape.up ℤ) 0
  obtain ⟨M, N, ε, hε, hd, hN, hbij, θM, ρ, -⟩ :=
    ComoduleComplex.exists_cofreeComplex (H := H) (K.obj (ModuleCat.of k k))
  obtain ⟨κ, -, hκ⟩ := Comod.exists_counitValueHom hN ε hε hd hbij
  let r : (representationPoint k H).obj ((Comod.cofree k H).obj (ModuleCat.of k k)) ≅
      ComoduleTuple.point M :=
    (toCochainFunctor k H).preimageIso ((toCochainFunctor k H).asEquivalence.counitIso.app _ ≪≫
      ((HomologicalComplex.singleMapHomologicalComplex (Comod.cofree k H)
        (ComplexShape.up ℤ) 0).app _).symm ≪≫ θM.symm)
  obtain ⟨τ⟩ := nonempty_iso_value_of_underlying (X := ComoduleTuple.point N)
    (ρ ≪≫ K.mapIso e₀.symm ≪≫ (representationPointIso V₁).symm)
  obtain ⟨α, hα⟩ := exists_universal_of_value (F := F) (E := E) θ κ hκ
    (N := Tori.unitSheaf (point k)) (τ ≪≫ (θ.app _).symm ≪≫ E.mapIso
      ((sheafPullback π).mapIso e₁ ≪≫ eqToIso (Tori.sheafPullback_unitSheaf π)))
  let i := F.mapIso ((toSectionsHo k H).mapIso r)
  refine ⟨(sheafPullback π).map i.hom ≫ α, fun M => ?_⟩
  refine (congrArg Function.Bijective (funext fun f => ?_)).mpr
    ((hα M).comp i.homToEquiv.bijective)
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ α) ((sheafPullback π).map_comp f i.hom).symm)

/-- **Pullback from the point** is bijective on the maps from the values of the sheaves of
representations to the structure sheaf if it is on endomorphisms of the structure sheaf. -/
theorem bijective_pullback_value [Algebra.FiniteType k H] {K : Prestack k}
    (hK : Function.Bijective ((sheafPullback (toPoint K)).map :
      (Tori.unitSheaf (point k) ⟶ Tori.unitSheaf (point k)) → _)) (V : Comod.{u, u, u} k H) :
    Function.Bijective ((sheafPullback (toPoint K)).map : ((sheafPullback π).obj
      ((representationClass k H (InfinityCat.underlyingMap G hG.1)).obj V) ⟶
        Tori.unitSheaf (point k)) → _) := by
  let := HasDerivedCategory.standard (Comod.{u, u, u} k H)
  let := HasDerivedCategory.standard (ModuleCat.{u} k)
  obtain ⟨Φ, hΦ, ⟨i⟩⟩ := exists_derived_sections_equivalence k H
  obtain ⟨V₁, ⟨e₀⟩, ⟨e₁⟩⟩ := exists_representationClass_iso_unit hG
  let I := Module.Free.ChooseBasisIndex k V.carrier
  let Ψ : Comod.{u, u, u} k H ⥤ qcohHo.obj (op W) :=
    representationClass k H (InfinityCat.underlyingMap G hG.1)
  have : PreservesColimitsOfShape (Discrete I) Ψ :=
    preservesColimitsOfShape_representationClass i hGe I
  have : PreservesColimitsOfShape (Discrete I) (sheafPullback π) :=
    preservesCoproducts_hoFunctor_underlyingPullback π I
  have : PreservesColimitsOfShape (Discrete I) (sheafPullback (toPoint K)) :=
    preservesCoproducts_hoFunctor_underlyingPullback (toPoint K) I
  have e : (Comod.forget k H).obj V ≅ (Comod.forget k H).obj (∐ fun _ : I => V₁) := by
    classical
    exact ((Module.Free.chooseBasis k V.carrier).repr ≪≫ₗ finsuppLequivDFinsupp k).toModuleIso ≪≫
      (ModuleCat.coprodIsoDirectSum fun _ : I => ModuleCat.of k k).symm ≪≫
        Sigma.mapIso (fun _ => e₀.symm) ≪≫ (PreservesCoproduct.iso (Comod.forget k H) _).symm
  obtain ⟨j⟩ := nonempty_pullback_representationClass_iso hG hπ hs hGR e
  exact Operators.bijective_map_of_iso (sheafPullback (toPoint K)) j (Iso.refl _)
    (bijective_map_of_isColimit_cofan (isColimitMapCoconeCofanMkEquiv (Ψ ⋙ sheafPullback π)
      _ _ (isColimitOfPreserves (Ψ ⋙ sheafPullback π) (coproductIsCoproduct fun _ : I => V₁)))
        (sheafPullback (toPoint K)) fun _ => Operators.bijective_map_of_iso _
          ((sheafPullback π).mapIso e₁ ≪≫ eqToIso (Tori.sheafPullback_unitSheaf π)) (Iso.refl _) hK)

end SatakeTheory
