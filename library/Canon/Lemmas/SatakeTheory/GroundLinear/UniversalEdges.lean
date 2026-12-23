import Canon.Lemmas.InfinityCat.HomotopyIndex
import Canon.Lemmas.SatakeTheory.GroundLinear.Universal

/-!
# The coCartesian edges of the operator category of an action

Over a field the edges of the nerve of the operator category that are coCartesian over pointed
finite sets are the universal maps.

## Main results

* `SatakeTheory.ActionTuple.isUniversalMap_of_isCoCartesianEdge`
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat DerivedGeometry

namespace SatakeTheory.ActionTuple

section Edges

variable {k : Type u} [CommRing k] {A : Type u} [Ring A] [Algebra k A] {X Y : ActionTuple k A}

/-- The morphism of positions of an edge of the nerve. -/
theorem arrowBelow_toNFin_edgeMk (φ : X ⟶ Y) :
    arrowBelow (D := FinPtd.{u + 1}) (toNFin k A) (nerve.edgeMk φ) = (toFinPtd k A).map φ :=
  (congrArg nerve.homEquiv (Edge.ext (ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm) :
    (nerve.edgeMk φ).map (toNFin k A) = nerve.edgeMk ((toFinPtd k A).map φ))).trans
      (nerve.homEquiv_edgeMk _)

/-- Edges of the nerve with equal classes in the homotopy category have equal morphisms. -/
theorem eq_of_homMk_eq {f g : X ⟶ Y}
    (h : Truncated.HomotopyCategory.homMk (nerve.edgeMk f).toTruncated =
      Truncated.HomotopyCategory.homMk (nerve.edgeMk g).toTruncated) : f = g := by
  let p : nerve (ActionTuple k A) ⟶ nerve (ActionTuple k A) := 𝟙 _
  have hp : ∀ r : X ⟶ Y, arrowBelow p (nerve.edgeMk r) = r := fun r =>
    (congrArg nerve.homEquiv (Edge.ext rfl :
      (nerve.edgeMk r).map p = nerve.edgeMk r)).trans (nerve.homEquiv_edgeMk r)
  have h' := congrArg (indexFunctor p).map h
  exact (hp f).symm.trans (((indexFunctor_map p (nerve.edgeMk f)).symm.trans
    (h'.trans (indexFunctor_map p (nerve.edgeMk g)))).trans (hp g))

/-- A coCartesian edge over pointed finite sets is a strongly coCartesian map of tuples. -/
theorem isStronglyCocartesian_of_isCoCartesianEdge (φ : X ⟶ Y)
    (hφ : IsCoCartesianEdge (toNFin k A) (ComposableArrows.mk₁ φ)) :
    (toFinPtd k A).IsStronglyCocartesian ((toFinPtd k A).map φ) φ := by
  refine { toIsHomLift := IsHomLift.map (toFinPtd k A) φ, universal_property' := ?_ }
  intro Z g φ' hφ'
  have hg : (toFinPtd k A).map φ ≫ g = (toFinPtd k A).map φ' :=
    IsHomLift.eq_of_isHomLift (toFinPtd k A) ((toFinPtd k A).map φ ≫ g) φ'
  have he : IsCoCartesianEdge (toNFin k A) (nerve.edgeMk φ).edge := hφ
  obtain ⟨r, hr, ⟨s⟩⟩ := IsCoCartesianEdge.exists_comp_eq (D := FinPtd.{u + 1})
    (p := toNFin k A) he (nerve.edgeMk φ') g
    (((congrArg (· ≫ g) (arrowBelow_toNFin_edgeMk φ)).trans hg).trans
      (arrowBelow_toNFin_edgeMk φ').symm)
  obtain ⟨χ, rfl⟩ := nerve.edgeMk_surjective r
  have hχ : (toFinPtd k A).map χ = g := (arrowBelow_toNFin_edgeMk χ).symm.trans hr
  refine ⟨χ, ⟨?_, (nerve.nonempty_compStruct_iff φ χ φ').1 ⟨s⟩⟩, fun χ' hχ' => ?_⟩
  · rw [← hχ]
    exact IsHomLift.map (toFinPtd k A) χ
  · obtain ⟨hl, hc⟩ := hχ'
    obtain ⟨s'⟩ := (nerve.nonempty_compStruct_iff φ χ' φ').2 hc
    refine eq_of_homMk_eq (IsCoCartesianEdge.eq_of_comp_eq (D := FinPtd.{u + 1})
      (p := toNFin k A) he
      ?_ ((Truncated.HomotopyCategory.homMk_comp_homMk s'.toTruncated).trans
        (Truncated.HomotopyCategory.homMk_comp_homMk s.toTruncated).symm))
    refine (arrowBelow_toNFin_edgeMk χ').trans (Eq.trans ?_ hr.symm)
    exact (IsHomLift.eq_of_isHomLift (toFinPtd k A) g χ').symm

end Edges

/-- **The coCartesian edges are the universal maps.** -/
theorem isUniversalMap_of_isCoCartesianEdge {k : Type u} [Field k] {A : Type u} [Ring A]
    [Algebra k A] {X Y : ActionTuple k A} (φ : X ⟶ Y)
    (hφ : IsCoCartesianEdge (toNFin k A) (ComposableArrows.mk₁ φ)) : IsUniversalMap φ :=
  have := isStronglyCocartesian_of_isCoCartesianEdge φ hφ
  isUniversalMap_of_isStronglyCocartesian φ

end SatakeTheory.ActionTuple
