import Canon.Lemmas.DerivedGeometry.RanContractible.PullbackRestriction
import Canon.Lemmas.InfinityCat.MarkedDescent.ArrowsRestriction
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.ContractibleSections
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts

/-!
# Spaces of maps of sheaves along a contraction

The maps of the pullbacks of two sheaves along a map of prestacks are the sections, over the map of
dg points, of the left fibration of arrows between the two sheaves.  So their space is contractible
as soon as it is after pullback to a prestack onto which the source contracts.

## Main definitions and results

* `SatakeTheory.sheafArrows`: the arrows between two sheaves;
* `SatakeTheory.trivialFibrations_toUnit_mapOver_sheafArrows_iff`: their sections;
* `SatakeTheory.trivialFibrations_toUnit_mapSpace_of_contraction`: the contraction.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  DerivedGeometry
open InfinityCat InfinityCat.MarkedPair DerivedGeometry.Prestack

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {S X Y : Prestack k}

/-- The arrows between two sheaves. -/
abbrev sheafArrows (a b : (QCoh S : SSet.{u + 1}) _⦋0⦌) : Over (dgPoints S : SSet.{u + 1}) :=
  Over.mk (sectionArrows.proj (moduleFamilyProj k)
    (sectionsAt.value (moduleFamilyProj k) (dgPoints.algebra S ▷ NFin.{u + 1}) (NFin.pt 1) a)
    (sectionsAt.value (moduleFamilyProj k) (dgPoints.algebra S ▷ NFin.{u + 1}) (NFin.pt 1) b))

theorem leftFibrations_sheafArrows (a b : (QCoh S : SSet.{u + 1}) _⦋0⦌) :
    SSet.leftFibrations (sheafArrows a b).hom :=
  sectionArrows.leftFibrations_proj (isCoCartesianFibration_moduleFamilyProj k)
    ((sectionsAt.value_comp _).trans (sectionsAt.value_comp _).symm)
    (sectionsAt.isCoCartesianEdge_value a) (sectionsAt.isCoCartesianEdge_value b)

/-- The maps of the pullbacks are the sections of the arrows. -/
theorem trivialFibrations_toUnit_mapOver_sheafArrows_iff (p : X ⟶ S)
    (a b : (QCoh S : SSet.{u + 1}) _⦋0⦌) :
    SSet.trivialFibrations (toUnit (mapOver (dgPointsMap p) (sheafArrows a b).hom)) ↔
      SSet.trivialFibrations (toUnit ((QCoh X : SSet.{u + 1}).mapSpace
        ((underlyingPullback p).app _ a) ((underlyingPullback p).app _ b))) := by
  have hR := RanContractible.whiskerLeft_underlyingPullback_family p
  obtain ⟨φ, -⟩ := sectionsAt.exists_mapSpaceIso (dgPointsMap p) _ _
    (sectionsAt.value_app_of_whiskerLeft_family hR a)
    (sectionsAt.value_app_of_whiskerLeft_family hR b)
  have h := MorphismProperty.cancel_left_of_respectsIso
    (MorphismProperty.monomorphisms SSet.{u + 1}).rlp φ.hom (toUnit _)
  rw [toUnit_unique (φ.hom ≫ toUnit _) (toUnit _)] at h
  exact h.symm

/-- Where pullback is an equivalence on a space of maps, the arrows are local. -/
theorem isLocalAlong_sheafArrows (c : Y ⟶ X) (p : X ⟶ S) (a b : (QCoh S : SSet.{u + 1}) _⦋0⦌)
    (h : InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap (underlyingPullback c)
      ((underlyingPullback p).app _ a) ((underlyingPullback p).app _ b))) :
    IsLocalAlong (Over.homMk (dgPointsMap c) :
      Over.mk (dgPointsMap c ≫ dgPointsMap p) ⟶ Over.mk (dgPointsMap p)) (sheafArrows a b) := by
  have hR := RanContractible.whiskerLeft_underlyingPullback_family p
  have hR' := RanContractible.whiskerLeft_underlyingPullback_family c
  have hv (x) := sectionsAt.value_app_of_whiskerLeft_family hR x
  have hv' (x) := sectionsAt.value_app_of_whiskerLeft_family hR' x
  obtain ⟨φ, hφ⟩ := sectionsAt.exists_mapSpaceIso (dgPointsMap p) _ _ (hv a) (hv b)
  obtain ⟨ψ, hψ⟩ := sectionsAt.exists_mapSpaceIso (dgPointsMap c ≫ dgPointsMap p) _ _
    ((hv' _).trans ((congrArg (dgPointsMap c ≫ ·) (hv a)).trans (Category.assoc _ _ _).symm))
    ((hv' _).trans ((congrArg (dgPointsMap c ≫ ·) (hv b)).trans (Category.assoc _ _ _).symm))
  have hsq := InfinityCat.sectionsAt.mapSpaceMap_comp_precomp
    (rfl : dgPointsMap c ≫ dgPointsMap p = _) hR' φ
    (by simpa only [Category.id_comp] using hφ (𝟙 _)) ψ (hψ _)
  have hp := leftFibrations_sheafArrows a b
  have (T : Over (dgPoints S : SSet.{u + 1})) : KanComplex (mapOver T.hom (sheafArrows a b).hom) :=
    hp.kanComplex_mapOver _
  exact (isLocalAlong_iff_isEquivalence_precomp _ _).2 ((isEquivalence_iff_isWeakEquivalence _).2
    (IsHomotopyEquivalence.isWeakEquivalence (IsHomotopyEquivalence.of_arrow_iso h φ ψ hsq)))

/-- **Spaces of maps of sheaves along a contraction.**  Let `h` be a homotopy over `S` from a map
that factors through `Y` to the identity of `X`, such that pullback along the projection `c` of the
cylinder is an equivalence on the space of maps.  If the space of maps of the pullbacks to `Y` is
contractible, so is that of the pullbacks to `X`. -/
theorem trivialFibrations_toUnit_mapSpace_of_contraction {X₁ : Prestack k} (p : X ⟶ S) {c : X₁ ⟶ X}
    {e₀ e₁ : X ⟶ X₁} (he₀ : e₀ ≫ c = 𝟙 X) (he₁ : e₁ ≫ c = 𝟙 X) {h : X₁ ⟶ X} (h₁ : e₁ ≫ h = 𝟙 X)
    {j : X ⟶ Y} {r : Y ⟶ X} (h₀ : e₀ ≫ h = j ≫ r) (hh : h ≫ p = c ≫ p)
    (a b : (QCoh S : SSet.{u + 1}) _⦋0⦌)
    (hc : InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap (underlyingPullback c)
      ((underlyingPullback p).app _ a) ((underlyingPullback p).app _ b)))
    (hY : SSet.trivialFibrations (toUnit ((QCoh Y : SSet.{u + 1}).mapSpace
      ((underlyingPullback (r ≫ p)).app _ a) ((underlyingPullback (r ≫ p)).app _ b)))) :
    SSet.trivialFibrations (toUnit ((QCoh X : SSet.{u + 1}).mapSpace
      ((underlyingPullback p).app _ a) ((underlyingPullback p).app _ b))) := by
  rw [← trivialFibrations_toUnit_mapOver_sheafArrows_iff] at hY ⊢
  have hm {U V V' : Prestack k} {f : U ⟶ V} {g : V ⟶ V'} {i : U ⟶ V'} (H : f ≫ g = i) :
      dgPointsMap f ≫ dgPointsMap g = dgPointsMap i :=
    (dgPointsMap_comp f g).symm.trans (congrArg dgPointsMap H)
  have he {e : X ⟶ X₁} (he : e ≫ c = 𝟙 X) :
      dgPointsMap e ≫ dgPointsMap c ≫ dgPointsMap p = dgPointsMap p := by
    rw [← Category.assoc, hm he, dgPointsMap_id, Category.id_comp]
  exact trivialFibrations_toUnit_of_contraction (leftFibrations_sheafArrows a b)
    (T := Over.mk (dgPointsMap p)) (T₁ := Over.mk (dgPointsMap c ≫ dgPointsMap p))
    (T' := Over.mk (dgPointsMap (r ≫ p))) (isLocalAlong_sheafArrows c p a b hc)
    (e₀ := Over.homMk (dgPointsMap e₀) (he he₀)) (e₁ := Over.homMk (dgPointsMap e₁) (he he₁))
    (h := Over.homMk (dgPointsMap h) ((hm hh).trans (dgPointsMap_comp c p)))
    (j := Over.homMk (dgPointsMap j) (hm (by rw [← reassoc_of% h₀, hh, reassoc_of% he₀])))
    (r := Over.homMk (dgPointsMap r) (hm rfl))
    (Over.OverMorphism.ext ((hm he₀).trans (dgPointsMap_id X)))
    (Over.OverMorphism.ext ((hm he₁).trans (dgPointsMap_id X)))
    (Over.OverMorphism.ext ((hm h₁).trans (dgPointsMap_id X)))
    (Over.OverMorphism.ext ((hm h₀).trans (dgPointsMap_comp j r))) hY

end SatakeTheory

end
