import Canon.ClassicalLanglands.FormalDiscAtPoint
import Canon.Lemmas.LanglandsTheory.RepresentationObject.FieldValues
import Canon.Lemmas.LanglandsSpectral.RK1.PointDeRham
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.AffinePowers
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.OpenCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.OperatorPowers
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.PowerOperators

/-!
# Charts of the powers of a curve read crystals

The tuples of points of a smooth scheme with entries in the members of an affine cover are charts of
all tuples.  The sections of sheaves over these charts read the degrees of the t-structure of
connective sheaves, and they are maps from the power of the crystal of differential operators.

## Main results

* `SatakeTheory.CoarseFunctor.nonempty_operatorPower_iso`: the power of the crystal of operators.
* `SatakeTheory.CoarseFunctor.exists_comp_powerChart_eq`: constant tuples lie in the charts.
* `SatakeTheory.CoarseFunctor.exists_powerCharts`: the charts.
-/

universe w v₁ v₂ u₁ u₂ u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne AlgebraicGeometry.BeilinsonDrinfeld
  Opposite Simplicial SSet Triangulated
open DerivedCategory (singleFunctor)
open ClassicalLanglands hiding schemePrestack
open LanglandsTheory.FieldValues (deRhamVertex deRhamVertex_injective exists_deRhamVertex_eq)
open LanglandsTheory.RanTuples (Labels)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory openDeRham schemePrestack
  smooth_of_fullSubcategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section ExteriorPowers

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] (F : TensorPullback 𝒜)
  {W Z E : S} {I : Type*} {q : I → (Z ⟶ E)} {q' : I → (W ⟶ E)}

/-- **Pullbacks of exterior powers** are exterior powers. -/
theorem nonempty_map_exteriorPower_iso {g : W ⟶ Z} (h : ∀ j, g ≫ q j = q' j) (C : 𝒜 E)
    (l : List I) :
    Nonempty ((F.map g).obj (exteriorPower F q C l) ≅ exteriorPower F q' C l) := by
  obtain ⟨a⟩ := nonempty_exteriorProduct_comp_iso (fun j => F.map (q j)) (F.map g) l
  obtain ⟨b⟩ := nonempty_exteriorProduct_iso (fun j => ⟨F.comp (h j)⟩) l
  exact ⟨(a ≪≫ b).app _⟩

end ExteriorPowers

section Points

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- **Maps to the de Rham prestack of a power** are determined by their coordinates. -/
theorem schemeDeRham_power_hom_ext {ι : Type u} [Finite ι] {T : Prestack k}
    {f g : T ⟶ (schemeDeRham k).obj (power X ι)}
    (h : ∀ i, f ≫ (schemeDeRham k).map (coord (𝟙 _) i) =
      g ≫ (schemeDeRham k).map (coord (𝟙 _) i)) : f = g := by
  have hp : Hom.points f ≫ ((schemeDeRham k).obj (power X ι)).proj =
      Hom.points g ≫ ((schemeDeRham k).obj (power X ι)).proj :=
    (Hom.points_proj f).trans (Hom.points_proj g).symm
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    ((isDiscreteLeftFibration_functorDeRham _).hom_ext hp fun v => ?_))
  obtain ⟨y, hy⟩ := exists_deRhamVertex_eq ((Hom.points f).app _ v) rfl
  obtain ⟨z, hz⟩ := exists_deRhamVertex_eq ((Hom.points g).app _ v)
    (ConcreteCategory.congr_hom (NatTrans.congr_app hp (op ⦋0⦌)) v).symm
  refine hy.trans ((congrArg (deRhamVertex _) (power_hom_ext fun i => ?_)).trans hz.symm)
  let F := (Hom.points ((schemeDeRham k).map (coord (𝟙 (power X ι)) i))).app (op ⦋0⦌)
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Hom.points (h i)) (op ⦋0⦌)) v
  have e' : y ≫ coord (𝟙 (power X ι)) i = z ≫ coord (𝟙 (power X ι)) i :=
    deRhamVertex_injective _ ((congrArg F hy).symm.trans (e.trans (congrArg F hz)))
  rwa [← coord_comp, ← coord_comp, Category.comp_id, Category.comp_id] at e'

/-- **Constant tuples lie in the charts** with entries in neighbourhoods of the point. -/
theorem exists_comp_powerChart_eq {x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {b : ℕ}
    {U : Fin (b + 1) → X.left.Opens} (hU : ∀ a, ratPointImage x₀ ∈ U a)
    {z₁ : point k ⟶ (schemePrestack X).deRham} (hz₁ : toPoint _ ≫ z₁ = (schemeDeRham k).map x₀)
    {z : point k ⟶ tuplesDeRham X (Labels.{u} b)} (hz : ∀ a, z ≫ tupleEntry a = z₁) :
    ∃ y, y ≫ powerChart U = z := by
  let p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X (Labels.{u} b) := tuple fun _ => x₀
  have hp (i) : p ≫ coord (𝟙 _) i = x₀ :=
    (coord_comp _ _ _).symm.trans ((congrArg (coord · i) (Category.comp_id p)).trans
      (coord_tuple _ i))
  obtain ⟨q, hq, -⟩ := openOver_lift (powerOpen U) p (by
    rintro _ ⟨t, rfl⟩
    obtain rfl : t = IsLocalRing.closedPoint k := @Subsingleton.elim (PrimeSpectrum k) _ _ _
    rw [powerOpen, TopologicalSpace.Opens.coe_iInf]
    refine Set.mem_iInter.2 fun a => ?_
    have h := hU a
    rw [← hp ⟨a⟩] at h
    exact h)
  have : IsIso (toPoint ((schemeDeRham k).obj (Over.mk (𝟙 (Spec (CommRingCat.of k)))))) := by
    have := isIso_proj_schemeDeRham_point k
    let e : (schemeDeRham k).obj (Over.mk (𝟙 (Spec (CommRingCat.of k)))) ≅ point k :=
      ObjectProperty.isoMk _ (Over.isoMk (@asIso _ _ _ _ _ this) (Category.comp_id _))
    exact inferInstanceAs (IsIso e.hom)
  have h : toPoint _ ≫ z ≫ (tuplesPowerIso X _).hom = (schemeDeRham k).map p :=
    schemeDeRham_power_hom_ext fun i => (Category.assoc _ _ _).trans ((congrArg (toPoint _ ≫ ·)
      ((Category.assoc _ _ _).trans (hz i.down))).trans (hz₁.trans ((congrArg _ (hp i)).symm.trans
        ((schemeDeRham k).map_comp _ _))))
  have h₁ : (schemeDeRham k).map q ≫ openDeRham (powerOpen U) = (schemeDeRham k).map p :=
    ((schemeDeRham k).map_comp _ _).symm.trans (congrArg _ hq)
  have h₂ : (toPoint _ ≫ z ≫ (tuplesPowerIso X _).hom) ≫ (tuplesPowerIso X _).inv =
      toPoint ((schemeDeRham k).obj (Over.mk (𝟙 (Spec (CommRingCat.of k))))) ≫ z :=
    (Category.assoc _ _ _).trans (congrArg (toPoint _ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (z ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id z))))
  refine ⟨inv (toPoint _) ≫ (schemeDeRham k).map q, (Category.assoc _ _ _).trans
    ((IsIso.inv_comp_eq _).2 ?_)⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (h₁.trans h.symm)).trans h₂)

end Points

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  preadditiveColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  [∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}
  (hE : ExtendsReductionPoints E) (hE' : TakesExternalProducts E)
  {X Y : (smoothSeparatedFiniteType k).FullSubcategory} {b : ℕ}
  {pr : Fin (b + 1) → (Y.obj ⟶ X.obj)} (hY : IsLimit (Fan.mk Y.obj pr))

include hE hE'

section

include hY

/-- Powers of the crystal of operators are the crystal of operators on a power, as colours. -/
theorem nonempty_exteriorPower_operatorModule_iso {C : ColoursQCoh hm (schemePrestack X.obj).deRham}
    (e : C ≅ (toColours hm _).obj ((E X).obj ((singleFunctor _ 0).obj (operatorModule X.obj)))) :
    Nonempty (exteriorPower (colourPullbacks hm) (fun a => (schemeDeRham k).map (pr a)) C
        (List.finRange (b + 1)) ≅
      (toColours hm _).obj ((E Y).obj ((singleFunctor _ 0).obj (operatorModule Y.obj)))) := by
  obtain ⟨-, -, hloc, -⟩ := exists_monoidal_isCrystalComparison.{w} k
  have h := isTensorOfCrystals_iff.1 (isTensorOfCrystals_operatorModule hE' hloc
    (fun g => hE.nonempty_pullback_iso g) (L := fun _ => X) hY)
  refine CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (Eq.trans ?_
    (h.symm.trans (toSkeleton_eq_dModuleClass _ _).symm))
  rw [Fin.prod_univ_def]
  refine (toSkeleton_exteriorProduct_obj _ _ _).trans
    (congrArg List.prod (List.map_congr_left fun i _ => ?_))
  exact (Tori.toSkeleton_colourPullback _ _).trans (congrArg (pullCrystalClass (pr i))
    ((CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨e⟩).trans (toSkeleton_eq_dModuleClass _ _)))

/-- **Powers of the crystal of operators** are the crystal of operators on a power. -/
theorem nonempty_operatorPower_iso (f : tuplesDeRham X.obj (Labels.{u} b) ≅
      (schemePrestack Y.obj).deRham)
    (hf : ∀ a, f.inv ≫ tupleEntry a = (schemeDeRham k).map (pr a))
    {x : point k ⟶ (schemePrestack X.obj).deRham} {D : PoleVectors (pullbackColourMap hm x)}
    (hD : Nonempty (D.obj 0 ≅ (toColours hm _).obj
      ((E X).obj ((singleFunctor _ 0).obj (operatorModule X.obj))))) :
    Nonempty ((hoPull f.inv).obj (operatorPower D 0 b) ≅
      (E Y).obj ((singleFunctor _ 0).obj (operatorModule Y.obj))) := by
  obtain ⟨e⟩ := nonempty_map_exteriorPower_iso (colourPullbacks hm) hf (D.obj 0)
    (List.finRange (b + 1))
  obtain ⟨e'⟩ := nonempty_exteriorPower_operatorModule_iso hE hE' hY hD.some
  exact ⟨(toColours hm _).preimageIso ((toColoursPull hm f.inv).app _ ≪≫
    (pullbackColourMap hm f.inv).mapIso ((toColours hm _).objObjPreimageIso _) ≪≫ e ≪≫ e')⟩

end

/-- **Charts of the tuples of points**: the sections over them read the degrees of sheaves, and they
are the maps from the power of the crystal of operators. -/
theorem exists_powerCharts {J : Type*} {V : J → X.obj.left.Opens} (hV : ∀ j, IsAffineOpen (V j))
    (hcov : ∀ x, ∃ j, x ∈ V j) {x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X.obj}
    (hx₀ : ∀ j, ratPointImage x₀ ∈ V j) {z₁ : point k ⟶ (schemePrestack X.obj).deRham}
    (hz₁ : toPoint _ ≫ z₁ = (schemeDeRham k).map x₀)
    {D : PoleVectors (pullbackColourMap hm z₁)} (hD : Nonempty (D.obj 0 ≅ (toColours hm _).obj
      ((E X).obj ((singleFunctor _ 0).obj (operatorModule X.obj)))))
    {z : point k ⟶ tuplesDeRham X.obj (Labels.{u} b)} (hz : ∀ a, z ≫ tupleEntry a = z₁)
    {t : TStructure (StableHomotopy (isStableCategory_qcoh (tuplesDeRham X.obj (Labels.{u} b))))}
    (ht : ∀ Z, t.le 0 Z ↔ connectiveHo _ Z) :
    ∃ (U : (Fin (b + 1) → J) → Prestack k)
      (e : ∀ i, U i ⟶ (schemePrestack (openOver (powerOpen fun a => V (i a)))).deRham)
      (y : ∀ i : Fin (b + 1) → J, point k ⟶
        (schemePrestack (openOver (powerOpen fun a => V (i a)))).deRham)
      (a : ∀ i, unitObject (U i) ⟶ (hoPull (e i)).obj
        ((hoPull (powerChart fun a => V (i a))).obj (operatorPower D 0 b))),
      (∀ i, y i ≫ powerChart (fun a => V (i a)) = z) ∧
      ReadsDegrees t (fun i => chartSections (e i ≫ powerChart fun a => V (i a))) ∧
      (∀ (i : Fin (b + 1) → J) K, Function.Bijective fun v :
        (hoPull (powerChart fun a => V (i a))).obj (operatorPower D 0 b) ⟶ K =>
          a i ≫ (hoPull (e i)).map v) ∧
      ∀ i : Fin (b + 1) → J, ∃ (R : _ ⥤ _) (_ : hoPull (powerChart fun a => V (i a)) ⊣ R),
        R.Full ∧ R.Faithful := by
  let ι := Labels.{u} b
  have hX := X.property
  let Y : (smoothSeparatedFiniteType k).FullSubcategory := ⟨power X.obj ι,
    have : MorphismProperty.IsMultiplicative @Smooth := { id_mem := fun _ => inferInstance }
    ⟨property_power_hom @Smooth hX.1 ι, property_power_hom @IsSeparated hX.2.1 ι,
      property_power_hom @QuasiCompact hX.2.2 ι⟩⟩
  let pr (a : Fin (b + 1)) : Y.obj ⟶ X.obj := coord (𝟙 (power X.obj ι)) ⟨a⟩
  have hpr {T : Over (Spec (CommRingCat.of k))} (g : T ⟶ power X.obj ι) (a) :
      g ≫ pr a = coord g ⟨a⟩ :=
    (coord_comp _ _ _).symm.trans (congrArg (coord · _) (Category.comp_id g))
  have hY : IsLimit (Fan.mk Y.obj pr) := Fan.IsLimit.mk _ (fun s => tuple fun a => s.proj a.down)
    (fun s a => (hpr _ a).trans (coord_tuple _ _)) fun s m hm => power_hom_ext fun a =>
      (hpr m a.down).symm.trans ((hm a.down).trans (coord_tuple (fun a => s.proj a.down) a).symm)
  let f : tuplesDeRham X.obj ι ≅ (schemePrestack Y.obj).deRham := tuplesPowerIso X.obj ι
  have hf (a) : f.inv ≫ tupleEntry a = (schemeDeRham k).map (pr a) := Iso.inv_hom_id_assoc f _
  have hP := nonempty_operatorPower_iso hE hE' hY f hf hD
  choose y hy using fun i : Fin (b + 1) → J =>
    exists_comp_powerChart_eq (U := fun a => V (i a)) (fun a => hx₀ (i a)) hz₁ hz
  choose j hj using hcov
  obtain ⟨U, e, a, h⟩ := hE.exists_openCharts Y (W := fun i : Fin (b + 1) → J =>
    powerOpen fun a => V (i a)) (fun i => isAffineOpen_powerOpen fun a => hV (i a)) (fun x =>
      ⟨fun a => j ((pr a).left x), (Set.ext_iff.1 (TopologicalSpace.Opens.coe_iInf _) _).2
        (Set.mem_iInter.2 fun a => hj _)⟩) f ht hP
  exact ⟨U, e, y, a, hy, h⟩

end SatakeTheory.CoarseFunctor

end
