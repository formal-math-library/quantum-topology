/-
Matching maps and the simplicial sets of maps to a simplicial object.
-/
import Canon.Lemmas.SimplicialPresheaf.HomotopyFunctionComplex.Basic
import Canon.Published3.SimplicialObject.RelativeMatchingMap

/-!
# Matching maps and simplicial sets of maps

For a simplicial object `Y` the maps from an object `B` to the matching object `M_n Y` are the maps
from the boundary of the `n`-simplex to the simplicial set of the maps from `B` to `Y`.

## Main definitions

* `mapsBoundaryEquiv`: this bijection.

## Main results

* `hasLiftingProperty_matchingMap_iff`: lifts against the matching map.
-/

universe w v u

open CategoryTheory Limits Opposite Simplicial

noncomputable section

namespace FurtherNotions.HomotopyFunctionComplex

/-- A simplex of the boundary of the `n`-simplex in another universe. -/
def boundarySimplex {n : ℕ} {m : SimplexCategoryᵒᵖ} (σ : (∂Δ[n] : SSet.{w}).obj m) :
    (∂Δ[n] : SSet.{v}).obj m :=
  ⟨SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv σ.1), σ.2⟩

variable {C : Type u} [Category.{v} C] {A B : C} (n : ℕ) (Y : SimplexCategoryᵒᵖ ⥤ C)

/-- The maps from the `n`-simplex to the simplicial set of the maps from `B` to `Y` are the maps
from `B` to `Y_n`. -/
def mapsSimplexEquiv : (Δ[n] ⟶ maps ((Functor.const _).obj B) Y) ≃ (B ⟶ Y.obj (op ⦋n⦌)) :=
  SSet.yonedaEquiv

variable {n Y} in
/-- The bijection is natural in `B`. -/
theorem mapsSimplexEquiv_precomp (i : A ⟶ B) (b : Δ[n] ⟶ maps ((Functor.const _).obj B) Y) :
    mapsSimplexEquiv n Y (b ≫ mapsPrecomp ((Functor.const _).map i) Y) =
      i ≫ mapsSimplexEquiv n Y b :=
  rfl

variable [HasWeightedLimit (∂Δ[n] : SSet.{0}) Y]

/-- The maps from the boundary of the `n`-simplex to the simplicial set of the maps from `B` to `Y`
are the maps from `B` to the matching object of `Y`. -/
def mapsBoundaryEquiv : ((∂Δ[n] : SSet.{v}) ⟶ maps ((Functor.const _).obj B) Y) ≃
    (B ⟶ SimplicialObject.matchingObject n Y) where
  toFun t := (Functor.isLimitWeightedLimCone (∂Δ[n] : SSet.{0}) Y).lift
    (fun m σ ↦ t.app m (boundarySimplex σ))
    fun m m' σ f ↦ (Category.id_comp _).symm.trans
      (ConcreteCategory.congr_hom (t.naturality f) (boundarySimplex σ)).symm
  invFun τ :=
    { app m := ↾fun σ ↦ τ ≫ Functor.weightedLimObjObjπ (∂Δ[n] : SSet.{0}) Y (boundarySimplex σ)
      naturality m m' f := by
        ext σ
        refine Eq.trans ?_ (Category.id_comp _).symm
        refine Eq.trans ?_ (Category.assoc _ _ _).symm
        exact congrArg (τ ≫ ·) (Functor.weightedLimObjObj_w (∂Δ[n] : SSet.{0}) Y
          (boundarySimplex σ) f).symm }
  left_inv t := by
    ext m σ
    exact Functor.isLimitWeightedLimCone_fac _ _ _ _ _
  right_inv τ := by
    ext m σ
    exact Functor.isLimitWeightedLimCone_fac _ _ _ _ _

variable {n Y}

/-- The components of the map to the matching object are the values on the boundary. -/
theorem mapsBoundaryEquiv_π (t : (∂Δ[n] : SSet.{v}) ⟶ maps ((Functor.const _).obj B) Y)
    {m : SimplexCategoryᵒᵖ} (σ : (∂Δ[n] : SSet.{0}).obj m) :
    mapsBoundaryEquiv n Y t ≫ Functor.weightedLimObjObjπ (∂Δ[n] : SSet.{0}) Y σ =
      t.app m (boundarySimplex σ) :=
  Functor.isLimitWeightedLimCone_fac _ _ _ _ _

/-- A simplex restricts to its boundary as its value followed by the matching map. -/
theorem mapsBoundaryEquiv_ι (b : Δ[n] ⟶ maps ((Functor.const _).obj B) Y) :
    mapsBoundaryEquiv n Y (∂Δ[n].ι ≫ b) =
      mapsSimplexEquiv n Y b ≫ SimplicialObject.matchingMap n Y := by
  obtain ⟨β, rfl⟩ := (mapsSimplexEquiv n Y).symm.surjective b
  refine Functor.weightedLimObjObj.hom_ext fun {m} σ ↦ ?_
  rw [mapsBoundaryEquiv_π, Category.assoc, Equiv.apply_symm_apply,
    Published3.matchingMap_π]
  exact Category.id_comp (β ≫ Y.map (SSet.stdSimplex.objEquiv σ.1).op)

/-- The bijection is natural in `B`. -/
theorem mapsBoundaryEquiv_precomp (i : A ⟶ B)
    (t : (∂Δ[n] : SSet.{v}) ⟶ maps ((Functor.const _).obj B) Y) :
    mapsBoundaryEquiv n Y (t ≫ mapsPrecomp ((Functor.const _).map i) Y) =
      i ≫ mapsBoundaryEquiv n Y t := by
  refine Functor.weightedLimObjObj.hom_ext fun {m} σ ↦ ?_
  rw [mapsBoundaryEquiv_π, Category.assoc, mapsBoundaryEquiv_π]
  rfl

/-- **Lifts against the matching map** `Y_n ⟶ M_n Y` of a simplicial object `Y` are lifts of the
boundary of the `n`-simplex against the map of simplicial sets of maps to `Y`. -/
theorem hasLiftingProperty_matchingMap_iff (i : A ⟶ B) :
    HasLiftingProperty i (SimplicialObject.matchingMap n Y) ↔
      HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{v}).Subcomplex).ι
        (mapsPrecomp ((Functor.const _).map i) Y) := by
  constructor
  · refine fun h ↦ ⟨fun {t b} sq ↦ ?_⟩
    have sq' : CommSq (mapsSimplexEquiv n Y b) i (SimplicialObject.matchingMap n Y)
        (mapsBoundaryEquiv n Y t) :=
      ⟨by rw [← mapsBoundaryEquiv_precomp, sq.w, mapsBoundaryEquiv_ι]⟩
    have := h.sq_hasLift sq'
    refine CommSq.HasLift.mk' ⟨(mapsSimplexEquiv n Y).symm sq'.lift,
      (mapsBoundaryEquiv n Y).injective ?_, (mapsSimplexEquiv n Y).injective ?_⟩
    · rw [mapsBoundaryEquiv_ι, Equiv.apply_symm_apply, sq'.fac_right]
    · rw [mapsSimplexEquiv_precomp, Equiv.apply_symm_apply, sq'.fac_left]
  · refine fun h ↦ ⟨fun {a τ} sq ↦ ?_⟩
    have sq' : CommSq ((mapsBoundaryEquiv n Y).symm τ) (∂Δ[n] : (Δ[n] : SSet.{v}).Subcomplex).ι
        (mapsPrecomp ((Functor.const _).map i) Y) ((mapsSimplexEquiv n Y).symm a) :=
      ⟨(mapsBoundaryEquiv n Y).injective (by
        rw [mapsBoundaryEquiv_precomp, Equiv.apply_symm_apply, ← sq.w, mapsBoundaryEquiv_ι,
          Equiv.apply_symm_apply])⟩
    have := h.sq_hasLift sq'
    refine CommSq.HasLift.mk' ⟨mapsSimplexEquiv n Y sq'.lift, ?_, ?_⟩
    · rw [← mapsSimplexEquiv_precomp, sq'.fac_right, Equiv.apply_symm_apply]
    · rw [← mapsBoundaryEquiv_ι, sq'.fac_left, Equiv.apply_symm_apply]

end FurtherNotions.HomotopyFunctionComplex
