import Canon.Lemmas.HigherCat.EquivariantHomotopy
import Canon.Lemmas.InfinityCat.KanPairExtension

/-!
# Components of spaces of maps

The path components of the simplicial set of maps are the homotopy classes of maps.

## Main definitions

* `Supplements.TheorySpaces.toComponent`: the component of a homotopy class.

## Main results

* `Supplements.TheorySpaces.bijective_toComponent`: the bijection.
* `Supplements.TheorySpaces.mapπ₀_ihomEvalAt`: its values at a vertex of the source.
* `Supplements.TheorySpaces.mk_eq_mk_iff_of_point`: maps from the point.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace Supplements.TheorySpaces

variable {K X : SSet.{u}}

/-- The component of the simplicial set of maps that a homotopy class of maps gives. -/
def toComponent : HomotopyClass K X → SSet.π₀ ((ihom K).obj X) :=
  Quot.lift (fun F => SSet.π₀.mk (InfinityCat.mapVertex F)) fun F G ⟨H⟩ => by
    have h₁ : ((ihom K).obj X).δ 1 (InfinityCat.mapSimplex H.h) = InfinityCat.mapVertex F := by
      rw [InfinityCat.δ_one_mapSimplex, H.h₀]
    have h₀ : ((ihom K).obj X).δ 0 (InfinityCat.mapSimplex H.h) = InfinityCat.mapVertex G := by
      rw [InfinityCat.δ_zero_mapSimplex, H.h₁]
    rw [← h₁, ← h₀]
    exact SSet.π₀.sound (SSet.Edge.mk' _)

/-- The component of the class of a map is the component of the map. -/
theorem toComponent_mk (F : K ⟶ X) :
    toComponent (HomotopyClass.mk F) = SSet.π₀.mk (InfinityCat.mapVertex F) := rfl

/-- **Components of the space of maps** are homotopy classes of maps. -/
theorem bijective_toComponent : Function.Bijective (toComponent (K := K) (X := X)) := by
  let e := (Equiv.ofBijective _ (InfinityCat.mapVertex_bijective (X := K) (W := X))).symm
  have he (F : K ⟶ X) : e (InfinityCat.mapVertex F) = F := Equiv.ofBijective_symm_apply_apply _ _ _
  have hf ⦃v w : ((ihom K).obj X) _⦋0⦌⦄ (d : SSet.Edge v w) :
      HomotopyClass.mk (e v) = HomotopyClass.mk (e w) := by
    obtain ⟨m, hm⟩ := InfinityCat.mapSimplex_surjective d.edge
    have hv : ((ihom K).obj X).δ 1 d.edge = v := d.src_eq
    have hw : ((ihom K).obj X).δ 0 d.edge = w := d.tgt_eq
    rw [← hm, InfinityCat.δ_one_mapSimplex] at hv
    rw [← hm, InfinityCat.δ_zero_mapSimplex] at hw
    rw [← hv, ← hw, he, he]
    refine HomotopyClass.mk_eq_of_homotopy { h := m, rel := ?_ }
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx
  refine Function.bijective_iff_has_inverse.2
    ⟨SSet.π₀.lift (fun v => HomotopyClass.mk (e v)) hf, fun c => ?_, fun c => ?_⟩
  · obtain ⟨F, rfl⟩ := HomotopyClass.mk_surjective c
    rw [toComponent_mk, SSet.π₀.lift_mk, he]
  · obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective c
    obtain ⟨F, rfl⟩ := InfinityCat.mapVertex_bijective.2 v
    rw [SSet.π₀.lift_mk, he, toComponent_mk]

/-- The value of a class at a vertex of the source. -/
theorem mapπ₀_ihomEvalAt (F : K ⟶ X) (v : K _⦋0⦌) :
    SSet.mapπ₀ (ihomEvalAt K X v) (toComponent (HomotopyClass.mk F)) =
      SSet.π₀.mk (F.app _ v) := by
  rw [toComponent_mk]
  exact congrArg SSet.π₀.mk (ihomEvalAt_ofNatTrans F v)

/-- The constant maps, as classes. -/
theorem mapπ₀_ihomConstMap (x : X _⦋0⦌) : SSet.mapπ₀ (ihomConstMap K X) (SSet.π₀.mk x) =
    toComponent (HomotopyClass.mk (SSet.const x)) :=
  congrArg SSet.π₀.mk (ihomConstMap_app_vertex K X x)

/-- Maps from the point are homotopic if their values are in one component. -/
theorem mk_eq_mk_iff_of_point {F G : Δ[0] ⟶ X} (v : (Δ[0] : SSet.{u}) _⦋0⦌) :
    HomotopyClass.mk F = HomotopyClass.mk G ↔
      SSet.π₀.mk (F.app _ v) = SSet.π₀.mk (G.app _ v) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← mapπ₀_ihomEvalAt F v, h, mapπ₀_ihomEvalAt]
  · have e (F : Δ[0] ⟶ X) : F = SSet.const (F.app _ v) := by
      refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_const]
      exact congrArg (F.app _)
        (SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))
    rw [e F, e G]
    refine bijective_toComponent.1 ?_
    rw [← mapπ₀_ihomConstMap, ← mapπ₀_ihomConstMap, h]

end Supplements.TheorySpaces
