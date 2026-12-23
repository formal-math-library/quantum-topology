import Canon.Bridge.Proofs.DerivedGeometry.ModuleCyclicFibre
import Canon.Lemmas.DerivedGeometry.ProperPushforward.UnitClass
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SheafPointHomology
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.HomClasses
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.UnitValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.TwoVariables

/-!
# Homology at dg points on the triangulated category of sheaves

Homology in degree zero of the values of quasi-coherent sheaves at dg points is a functor of the
point and of an object of the triangulated category of sheaves.  It is additive in the sheaf, and
that of a pullback is the homology at the image of the point.  At a strongly initial dg point, such
as the one that classifies an affine prestack, the structure sheaf corepresents it.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.pointHomology`: the functor of two variables.
* `SatakeTheory.CoarseFunctor.unitElement`: the class of one in the structure sheaf.
* `SatakeTheory.CoarseFunctor.pointHomology_pullback`: pullbacks.
* `SatakeTheory.CoarseFunctor.bijective_map_unitElement`: strongly initial points.
-/

universe v₁ v₂ v₃ v₄ v₅ u u₁ u₂ u₃ u₄ u₅

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat
open DerivedGeometry DerivedGeometry.Prestack SSet LanglandsTheory
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace CategoryTheory.Functor

/-- If two functors of pairs agree along a functor of each variable, so do the functors of two
variables. -/
theorem comp_curry_obj {A : Type u₁} [Category.{v₁} A] {A' : Type u₂} [Category.{v₂} A']
    {B : Type u₃} [Category.{v₃} B] {B' : Type u₄} [Category.{v₄} B'] {D : Type u₅}
    [Category.{v₅} D] {F : A' ⥤ A} {P : B ⥤ B'} {H : A × B ⥤ D} {H' : A' × B' ⥤ D}
    (h : F.prod (𝟭 B) ⋙ H = (𝟭 A').prod P ⋙ H') :
    F ⋙ curry.obj H = curry.obj H' ⋙ (whiskeringLeft B B' D).obj P := by
  have h₁ : F ⋙ curry.obj H = curry.obj (F.prod (𝟭 B) ⋙ H) :=
    Functor.ext (fun a => Functor.ext (fun b => rfl) (by simp)) fun a a' f => by
      ext
      simp
  have h₂ : curry.obj ((𝟭 A').prod P ⋙ H') = curry.obj H' ⋙ (whiskeringLeft B B' D).obj P :=
    Functor.ext (fun a => Functor.ext (fun b => rfl) (by simp)) fun a a' f => by
      ext
      simp
  rw [h₁, h, h₂]

/-- If a functor to modules is corepresented by an object with some element, it is so with every
element that freely generates the value at the object. -/
theorem bijective_map_of_bijective_smul {A : Type u₁} [CommRing A] {C : Type u₂}
    [Category.{v₁} C] (V : C ⥤ ModuleCat.{u₁} A) {O : C} {x₀ e : V.obj O}
    (hx : ∀ K, Function.Bijective fun x : O ⟶ K => V.map x x₀)
    (he : Function.Bijective fun a : A => a • e) (K : C) :
    Function.Bijective fun x : O ⟶ K => V.map x e := by
  obtain ⟨c, hc⟩ := he.2 x₀
  obtain ⟨f, hf⟩ := (hx O).2 e
  obtain ⟨d, hd⟩ := he.2 (V.map f e)
  dsimp only at hc hf hd
  have h : ∀ {K} (x : O ⟶ K), V.map x x₀ = c • V.map x e := fun x => by
    rw [← hc, _root_.map_smul]
  have hcd : d * c = 1 := he.1 (by
    dsimp only
    rw [one_smul, mul_comm, mul_smul, hd, ← h, hf])
  refine ⟨fun x y hxy => (hx K).1 ?_, fun m => ?_⟩
  · dsimp only at hxy ⊢
    rw [h, h, hxy]
  · obtain ⟨x, hx'⟩ := (hx K).2 (c • m)
    dsimp only at hx'
    refine ⟨x, ?_⟩
    dsimp only
    rw [← one_smul A (V.map x e), ← hcd, mul_smul, ← h, hx', smul_smul, hcd, one_smul]

/-- A functor to modules whose groups are those of a corepresentable functor along a fully faithful
functor is corepresented by an object, with some element, if its value there corepresents. -/
theorem exists_bijective_map_of_homEquiv {A : Type u₁} [CommRing A] {C : Type u₂} [Category.{v₁} C]
    {M : Type u₃} [Category.{v₂} M] {B : Type u₄} [Category.{v₃} B] (P : C ⥤ M) [P.Full]
    [P.Faithful] (V : C ⥤ ModuleCat.{u₁} A) {W : M ⥤ B} {F : B ⥤ AddCommGrpCat.{u₁}}
    (α : (P ⋙ W) ⋙ F ≅ V ⋙ forget₂ _ _) {U : M} {ω : ∀ N, (W ⋙ F).obj N → (U ⟶ N)}
    (hω : ∀ N, Function.Bijective (ω N))
    (h : ∀ {N N' : M} (f : N ⟶ N') a, ω N' ((W ⋙ F).map f a) = ω N a ≫ f) {O : C}
    (β : U ≅ P.obj O) :
    ∃ x₀ : V.obj O, ∀ K, Function.Bijective fun x : O ⟶ K => V.map x x₀ := by
  obtain ⟨u₀, hu⟩ := (hω _).2 β.hom
  refine ⟨α.hom.app O u₀, fun K => ?_⟩
  have e (x : O ⟶ K) : V.map x (α.hom.app O u₀) = α.hom.app K ((W ⋙ F).map (P.map x) u₀) :=
    (ConcreteCategory.congr_hom (α.hom.naturality x) u₀).symm
  have e' : (ω _ ∘ fun x : O ⟶ K => (W ⋙ F).map (P.map x) u₀) = fun x => β.hom ≫ P.map x :=
    funext fun x => by rw [Function.comp_apply, h, hu]
  refine (funext e : _ = _) ▸ (ConcreteCategory.bijective_of_isIso (α.hom.app K)).comp ?_
  exact ((hω (P.obj K)).of_comp_iff' _).1 (e' ▸ β.symm.homFromEquiv.bijective.comp
    (Functor.FullyFaithful.ofFullyFaithful P).homEquiv.bijective)

end CategoryTheory.Functor

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}

variable (Y) in
/-- Homology in degree zero of sheaves at dg points, as a functor of two variables. -/
def pointHomology : ((truncation 2).obj (dgPoints Y : SSet.{u + 1})).HomotopyCategory ⥤
    StableHomotopy (isStableCategory_qcoh Y) ⥤ RingModule k :=
  Functor.curry.obj (sheafHomology Y)

/-- The homology of one sheaf, as a functor of the point. -/
theorem flip_pointHomology_hoObj (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    (pointHomology Y).flip.obj (hoObj F) = sheafPointHomology F := by
  have h₀ : sheafSingle F = lift (𝟙 _) (SSet.const F) ≫ qcohSingle Y := by
    rw [← cancel_mono (singleModules k).ι, Category.assoc, qcohSingle_ι, sheafSingle,
      Subcomplex.lift_ι, sectionMap_eq]
    rfl
  have h : mapHomotopyCategory ((truncation 2).map (sheafSingle F)) =
      mapHomotopyCategory ((truncation 2).map
          (lift (𝟙 (dgPoints Y : SSet.{u + 1})) (SSet.const F))) ⋙
        mapHomotopyCategory ((truncation 2).map (qcohSingle Y)) := by
    rw [h₀]
    exact congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)
  have h' : mapHomotopyCategory ((truncation 2).map (𝟙 (dgPoints Y : SSet.{u + 1}))) = 𝟭 _ :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_id _)
  rw [sheafPointHomology, h, mapHomotopyCategory_lift, mapHomotopyCategory_const, h']
  rfl

/-- The homology of an object, as a functor of the point. -/
theorem flip_pointHomology_obj (K : StableHomotopy (isStableCategory_qcoh Y)) :
    (pointHomology Y).flip.obj K = sheafPointHomology K.as.as :=
  flip_pointHomology_hoObj K.as.as

/-- The class of one in the homology of the structure sheaf. -/
def unitElement (v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    (((pointHomology Y).obj (HomotopyCategory.mk v)).obj (unitObject Y)).module :=
  structureOne Y v

/-- Maps of dg points keep the class of one. -/
theorem unitElement_map {v v' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (E : SSet.Edge v v') :
    (((pointHomology Y).map (HomotopyCategory.homMk E.toTruncated)).app (unitObject Y)).map
      (unitElement v) = unitElement v' :=
  structureOne_map Y E

/-- **The class of one is a unit** of the homology at a dg point. -/
theorem hasUnit_unitElement (v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    RingModule.HasUnit ((pointHomology Y).obj (HomotopyCategory.mk v)) (unitElement v) := by
  have hR := algebra_eq_pointAlgebra Y v
  refine ⟨fun x y m => ?_, fun {K L} x => ?_, bijective_smul_structureOne Y v⟩
  · have hC := isStableCategory_qcoh Y
    have := hC.quasicategory
    let := hoPreadditive hC
    let := suspensionHasShift hC
    have := hasZeroObject_hoFunctor hC.exists_zero
    have := additive_shiftFunctor_hoFunctor hC
    let := cofiberPretriangulated hC (suspensionShiftIso hC)
    have := isHomological_valueHomology hR (suspensionShiftIso hC) hC fun _ => Iff.rfl
    exact congrArg (fun f => f m) ((valueHomologyGroup hR).map_add (f := x) (g := y))
  · exact ⟨_, ((eqToHom_comp_iff _ _ _).1 (homologyAt_map_ring hR x)).trans (eqToHom_trans _ _)⟩

section Pullback

variable {Y' : Prestack k} (g : Y' ⟶ Y)

/-- **Homology of pullbacks** is the homology at the image of the point. -/
theorem pointHomology_pullback (v : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌) :
    (pointHomology Y).obj (HomotopyCategory.mk ((dgPointsMap g).app (op ⦋0⦌) v)) =
      hoPull g ⋙ (pointHomology Y').obj (HomotopyCategory.mk v) := by
  have h : mapHomotopyCategory ((truncation 2).map (dgPointsMap g)) ⋙ pointHomology Y =
      pointHomology Y' ⋙ (Functor.whiskeringLeft _ _ _).obj (hoPull g) :=
    Functor.comp_curry_obj (prod_sheafHomology_pullback g 0)
  exact Functor.congr_obj h (HomotopyCategory.mk v)

/-- The class of one at the image of a point. -/
theorem unitElement_pullback (v : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌)
    (e : ((pointHomology Y).obj (HomotopyCategory.mk ((dgPointsMap g).app (op ⦋0⦌) v))).obj
        (unitObject Y) =
      ((pointHomology Y').obj (HomotopyCategory.mk v)).obj (unitObject Y')) :
    (eqToHom e).map (unitElement ((dgPointsMap g).app (op ⦋0⦌) v)) = unitElement v := by
  refine SemifreePair.map_eqToHom_one (ofVertex_structureSheaf (algebra_eq_pointAlgebra Y _))
    (ofVertex_structureSheaf (algebra_eq_pointAlgebra Y' v)) _ (congrArg SemifreePair.ofVertex ?_)
  refine (congrArg (fun φ => φ.app (op ⦋0⦌) (v, structureSheaf Y))
    (whiskerLeft_qcohSingle g)).symm.trans ?_
  exact congrArg (fun o => (qcohSingle Y').app (op ⦋0⦌) (v, o))
    (underlyingPullback_structureSheaf g)

end Pullback

section StronglyInitial

variable {v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hv : IsStronglyInitial v)

include hv

/-- At a strongly initial point some element of the homology of the structure sheaf corepresents
the homology. -/
theorem exists_bijective_valueHomology {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : (dgPoints.algebra Y).app _ v = algebraVertex R) :
    ∃ x₀ : (valueHomology hR).obj (hoObj (structureSheaf Y)),
      ∀ K : hoFunctor.obj (QCoh Y : SSet.{u + 1}), Function.Bijective
        fun x : (hoObj (structureSheaf Y) : hoFunctor.obj (QCoh Y : SSet.{u + 1})) ⟶ K =>
          (valueHomology hR).map x x₀ := by
  have := (isStableCategory_qcoh Y).quasicategory
  have := quasicategory_moduleCategory R
  obtain ⟨_, _, _, _, _, -, -, -⟩ :=
    InfinityFoundations.exists_isTriangulated_hoFunctor (moduleCategory R)
      (isStableCategory_moduleCategory R)
  obtain ⟨ω, hω⟩ := exists_moduleHomologyHo_homEquiv (R := R)
  let P := (hoFunctor.map (pointValue hR)).toFunctor
  have : P.IsEquivalence := isEquivalence_hoFunctor_map
    (isEquivalence_pointValue (isCoCartesianFibration_moduleFamilyProj k) hR hv)
  have hO : (pointValue hR).app _ (structureSheaf Y) =
      moduleObject R (SemifreeModule.unit R.1.obj) := by
    have h := (ofVertex_qcohSingle hR (structureSheaf Y)).symm.trans (ofVertex_structureSheaf hR)
    rw [← moduleObject_moduleOf ((pointValue hR).app _ (structureSheaf Y)),
      eq_of_heq (SemifreePair.mk.inj h).2]
  obtain ⟨i⟩ := nonempty_unit_iso_shift_zero (R := R)
  let β : unitShiftObj R 0 ≅ P.obj (hoObj (structureSheaf Y)) :=
    i ≪≫ eqToIso (congrArg hoObj hO.symm)
  exact P.exists_bijective_map_of_homEquiv (valueHomology hR) (valueHomologyGroupIso hR)
    (fun N => (ω N).bijective) hω β

/-- **At a strongly initial point the structure sheaf with the class of one corepresents the
homology.** -/
theorem bijective_map_unitElement (K : StableHomotopy (isStableCategory_qcoh Y)) :
    Function.Bijective fun x : unitObject Y ⟶ K =>
      (((pointHomology Y).obj (HomotopyCategory.mk v)).map x).map (unitElement v) := by
  have hR := algebra_eq_pointAlgebra Y v
  obtain ⟨x₀, hx⟩ := exists_bijective_valueHomology hv hR
  let ρ := eqToHom (sheafHomology_ring hR (HomotopyCategory.mk (structureSheaf Y))).symm
  have he : Function.Bijective fun a : (pointAlgebra Y v).1.zeroHomology =>
      a • (show (valueHomology hR).obj (hoObj (structureSheaf Y)) from unitElement v) :=
    (hasUnit_unitElement v).bijective_smul.comp (ConcreteCategory.bijective_of_isIso ρ)
  exact (valueHomology hR).bijective_map_of_bijective_smul hx he K

end StronglyInitial

end SatakeTheory.CoarseFunctor

end
