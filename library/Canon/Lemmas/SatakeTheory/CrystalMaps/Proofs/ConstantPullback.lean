import Canon.Lemmas.InfinityCat.Operators.Proofs.DualisableMaps
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.UnitObject
import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ColourInstances
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Point
import Canon.Lemmas.SatakeTheory.CrystalMaps.ArrowHomotopies
import Canon.Lemmas.SatakeTheory.CrystalMaps.ConstantUnit
import Canon.Lemmas.SatakeTheory.CrystalMaps.OrthogonalSums
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ProductPullback
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.DeterminedAt
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.SectionCoproducts

/-!
# Pullback to a product with a prestack whose functions are constant

Let pullback from the point to `Y` be bijective on the maps from connective sheaves to the structure
sheaf, as it is when `Y` is determined at a point, and let pushforward to the point preserve
colimits.  The sections of the structure sheaf of `Y` are then the field and a sum of its
desuspensions.  So pullback from `W` to `W × Y` is bijective on the maps from the left orthogonal of
a class of sheaves closed under sums and loops to the class.

## Main results

* `SatakeTheory.bijective_sheafPullback_toPoint_of_isDeterminedAt`: constant functions.
* `SatakeTheory.bijective_sheafPullback_prodFst`: pullback to the product.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory InfinityCat DerivedGeometry
  DerivedGeometry.Prestack InfinityFoundations InfinityCat.SymmetricMonoidalInfinityCategory
  InfinityCat.Operators LanglandsSpectral LanglandsSpectral.RankOne LanglandsTheory
open CategoryTheory.Triangulated (CompactThick.factorsFiniteSums)

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k]

/-- **Functions on a prestack determined at a point are constant.** -/
theorem bijective_sheafPullback_toPoint_of_isDeterminedAt {Y : Prestack k} {x : point k ⟶ Y}
    (h : Tori.IsDeterminedAt Y fun _ : Unit => x) {A : qcohHo.obj (op (point k))}
    (hA : connectiveHo (point k) A) :
    Function.Bijective ((sheafPullback (toPoint Y)).map : (A ⟶ Tori.unitSheaf (point k)) → _) := by
  have hx : sheafPullback (toPoint Y) ⋙ sheafPullback x = 𝟭 _ := by
    rw [← sheafPullback_comp, toPoint_ext (x ≫ toPoint Y) (𝟙 _), sheafPullback_id]
  refine ⟨fun a b hab => Arrow.mk_injective _ _ ((arrowMk_map_of_eq hx a).symm.trans
    ((congrArg (fun f => Arrow.mk ((sheafPullback x).map f)) hab).trans (arrowMk_map_of_eq hx b))),
    fun φ => ?_⟩
  obtain ⟨g, hg⟩ := exists_arrowMk_map_eq (𝟭 _) Function.surjective_id (congrArg (·.obj A) hx)
    (congrArg (·.obj (Tori.unitSheaf (point k))) hx) ((sheafPullback x).map φ)
  exact ⟨g, h.eq_of_iso (eqToIso (Tori.sheafPullback_unitSheaf _)) (connectiveHo_pullback _ hA)
    fun _ => Arrow.mk_injective _ _ ((arrowMk_map_of_eq hx g).trans hg)⟩

/-- The suspensions of the structure sheaf are connective. -/
theorem connectiveHo_shift_structureSheaf {Z : Prestack k}
    [HasShift (hoFunctor.obj (QCoh Z : SSet.{u + 1})) ℤ]
    (ψ : SuspensionIso (QCoh Z : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj (QCoh Z : SSet.{u + 1})) (1 : ℤ))) {n : ℤ} (hn : 0 ≤ n) :
    connectiveHo Z ((shiftFunctor (hoFunctor.obj (QCoh Z : SSet.{u + 1})) n).obj
      (hoObj (structureSheaf Z))) := fun y a m hm =>
  (homologyVanishes_valueTuple_shift_iff ψ (hoObj (structureSheaf Z)) y n m).2
    (homologyVanishes_structureSheaf_of_neg Z y (by lia)) a

attribute [local instance] quasicategory_underlyingSSet_qcohMonoidal preadditive_hoQCoh
  hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh pretriangulated_hoQCoh

variable [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)}

variable (hq) in
/-- **The structure sheaf of the point** is a compact generator with the field as endomorphisms and
without arrows between different shifts. -/
theorem exists_scalars_structureSheaf_point :
    ∃ O : hoFunctor.obj (underlyingSSet (qcohMonoidal hq (point k))),
      O = hoObj (structureSheaf (point k)) ∧
      LocallySmall.{u} (hoFunctor.obj (underlyingSSet (qcohMonoidal hq (point k)))) ∧
      (∃ ρ : k →+* End O, Function.Bijective ρ) ∧ CompactThick.factorsFiniteSums.{u} _ O ∧
      (∀ X, (∀ (n : ℤ) (f : O⟦n⟧ ⟶ X), f = 0) → IsZero X) ∧
      ∀ a b : ℤ, a ≠ b → ∀ f : O⟦a⟧ ⟶ O⟦b⟧, f = 0 := by
  have hi : IsStronglyInitial (groundPoint k) :=
    (isStronglyInitial_dgPoint_iff (point k) trivialFibrations_point (groundPoint k)).1
      (isStronglyInitial_groundSemifree k)
  have ha : (dgPoints.algebra (point k)).app _ (groundPoint k) = algebraVertex (groundSemifree k) :=
    rfl
  have hU : HasUnitValue ha (hoObj (structureSheaf (point k))) :=
    ⟨eqToIso (congrArg SSet.hoObj (pointValue_structureSheaf ha)) ≪≫ unitShiftZeroIso⟩
  have hd : ∀ n : ℤ, n ≠ 0 → Subsingleton ((groundAlgebra k).homologyModule n) :=
    (LanglandsStatement.isSmoothIntegral_ground k).1
  let i₁ : HasShift (hoFunctor.obj (QCoh (point k) : SSet.{u + 1})) ℤ :=
    hasShift_hoQCoh hq (point k)
  let i₂ : Preadditive (qcohHo.obj (op (point k))) := preadditive_hoQCoh hq (point k)
  let i₃ : Preadditive (hoFunctor.obj (QCoh (point k) : SSet.{u + 1})) := i₂
  have i₄ := hasZeroObject_hoQCoh hq (point k)
  have i₅ := additive_shift_hoQCoh hq (point k)
  let i₆ := pretriangulated_hoQCoh hq (point k)
  obtain ⟨ε⟩ := id hU
  exact ⟨_, rfl, locallySmall_qcohHo_of_isStronglyInitial ha hi,
    ⟨(scalarHom ha hi _).comp
      (LanglandsStatement.zeroHomologyGroundEquiv k).symm.toRingEquiv.toRingHom,
        (bijective_scalarHom ha hi hU).comp (AlgEquiv.bijective _)⟩,
    factorsFiniteSums_of_hasUnitValue ha hi hU,
    fun X hX => @isZero_of_forall_shift_hom_eq_zero_of_iso _ _ _ _ _ _ i₁ i₃ i₄ i₅ i₆
      (suspensionHoQCoh hq (point k)) (fun _ => Iff.rfl) ha hi _ _ ε hX,
    @eq_zero_of_shifts_of_iso _ _ _ _ _ _ i₁ i₃ i₅ (suspensionHoQCoh hq (point k)) ha hi _ hU hd⟩

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftLeftColours isTriangulatedLeftColours
  commShiftPullback isTriangulated_pullbackColourMap

variable {Y : Prestack k}
  {G : underlyingQCat (qcohMonoidal hq Y) ⟶ underlyingQCat (qcohMonoidal hq (point k))}
  (a : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (point k))
    (D := qcohMonoidal hq Y) (isSymMonFunctor_pullback hq (toPoint Y))) G)
  (hG : SSet.PreservesSmallColimits.{u} G.hom)
  (hY : ∀ A, connectiveHo (point k) A →
    Function.Bijective ((sheafPullback (toPoint Y)).map : (A ⟶ Tori.unitSheaf (point k)) → _))
  {W : Prestack k} {𝒩 : Set ((QCoh W : SSet.{u + 1}) _⦋0⦌)}
  (hsum : ∀ (J : Type u) (N : J → (QCoh W : SSet.{u + 1}) _⦋0⦌)
    (N' : (QCoh W : SSet.{u + 1}) _⦋0⦌), (∀ j, N j ∈ 𝒩) →
      (∃ c : ∀ j, hoObj (N j) ⟶ hoObj N', Nonempty (IsColimit (Cofan.mk (hoObj N') c))) → N' ∈ 𝒩)
  (hloop : ∀ N N', N ∈ 𝒩 → InfinityCat.IsSuspension _ N' N → N' ∈ 𝒩)
  {M N : (QCoh W : SSet.{u + 1}) _⦋0⦌} (hM : M ∈ leftOrthogonal _ 𝒩) (hN : N ∈ 𝒩)

include a hG hY hsum hloop hM hN

/-- **Pullback to a product with a prestack whose functions are constant.** -/
theorem bijective_sheafPullback_prodFst :
    Function.Bijective ((sheafPullback (prod.fst W Y)).map :
      ((hoObj M : qcohHo.obj (op W)) ⟶ hoObj N) → _) := by
  have (Z : Prestack k) : (hoToColours hq Z).IsEquivalence :=
    isEquivalence_underlyingToColours (qcohMonoidal hq Z)
  let E := hoToColours hq (point k)
  let L := hoToColours hq W
  let P := pullbackColourMap hq (toPoint W)
  have := isLeftAdjoint_colourFunctor (C := qcohMonoidal hq (point k)) (D := qcohMonoidal hq Y)
    (isSymMonFunctor_pullback hq (toPoint Y)) a
  refine (Functor.bijective_map_iff_of_square (L := L) (L' := hoToColours hq (prod W Y))
    (underlyingToColoursIso (C := qcohMonoidal hq W) (D := qcohMonoidal hq (prod W Y))
      (isSymMonFunctor_pullback hq (prod.fst W Y))).symm (hoObj M) (hoObj N)).2
    (bijective_pullbackColourMap_prodFst a hG (CategoryTheory.Adjunction.ofIsLeftAdjoint
      (pullbackColourMap hq (toPoint Y))) ?_)
  obtain ⟨O, hO, _, ⟨ρ, hρ⟩, hc, hgen, hsh⟩ := exists_scalars_structureSheaf_point hq
  obtain ⟨e⟩ : Nonempty (E.obj O ≅ 𝟙_ _) := hO ▸ nonempty_objColour_iso_unit
    (C := qcohMonoidal hq (point k)) ((isUnitVertex_structureSheaf (point k)).isUnitObject
      (isSymmetricMonoidal_qcohProj hq (point k)))
  let : E.CommShift ℤ := (chosenColours hq (point k)).commShift
  have : E.IsTriangulated := (chosenColours hq (point k)).isTriangulated
  let : L.CommShift ℤ := (chosenColours hq W).commShift
  have : HasCoproducts.{u} (hoFunctor.obj (underlyingSSet (qcohMonoidal hq (point k)))) :=
    DiscreteDiagram.hasCoproducts.{u, u + 1} (isCocomplete_qcoh (point k))
  refine bijective_comp_map_unit_of_desuspensions _ hρ hc hgen hsh E e (fun n hn => ?_)
    (T := P ⋙ tensorLeft (L.obj (hoObj N))) (fun J => ?_) fun J n hn X i ⟨hi⟩ f => ?_
  · have hA := @connectiveHo_shift_structureSheaf _ _ _ (point k) (hasShift_hoQCoh hq _)
      (suspensionHoQCoh hq _) n hn
    subst hO
    exact ((Functor.bijective_map_iff_of_square (L := E) (L' := hoToColours hq Y)
      (underlyingToColoursIso (C := qcohMonoidal hq (point k)) (D := qcohMonoidal hq Y)
        (isSymMonFunctor_pullback hq (toPoint Y))).symm _ _).1 (hY _ hA)).comp
          ⟨E.map_injective, E.map_surjective⟩
  · have := Tori.preservesCoproducts_pullbackColourMap (hq := hq) (toPoint W) J
    have := Tori.preservesCoproducts_tensorLeft (L.obj (hoObj N)) J
    infer_instance
  · have := subsingleton_hom_of_isColimit_desuspensions_of_isEquivalence
      (C := underlyingSSet (qcohMonoidal hq W)) hloop hN (suspensionHoQCoh hq W)
      (isStableCategory_qcoh W) L (hsum J) hM
      ((ρ_ _).symm ≪≫ whiskerLeftIso _ (Functor.Monoidal.εIso P)) hn hi
    exact Subsingleton.elim _ _

end SatakeTheory

end
