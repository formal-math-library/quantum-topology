/-
The connecting map of a mapping cone.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Quadratic.MappingConeHomology
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact

/-!
# The connecting map of a mapping cone

The map from the homology of the cone of `f : K ⟶ L` to that of `K` one degree up is natural in
`f` and is an isomorphism where `L` is acyclic.

## Main results

* `FarTopology.SkeinFloer.coneHomologyConnecting`,
  `FarTopology.SkeinFloer.coneHomologyConnecting_naturality`.
* `FarTopology.SkeinFloer.isIso_coneHomologyConnecting`: the case of an acyclic target.
-/

universe v u

open CategoryTheory Limits CochainComplex

noncomputable section

namespace FarTopology.SkeinFloer

variable {C : Type u} [Category.{v} C] [Abelian C] {K L K' L' : CochainComplex C ℤ} (f : K ⟶ L)
  (f' : K' ⟶ L') (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁)

/-- The map from the homology of the cone to that of the source one degree up. -/
def coneHomologyConnecting : (mappingCone f).homology n₀ ⟶ K.homology n₁ :=
  (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap
    (mappingCone.triangle f).mor₃ n₀ n₁ (by rw [add_comm 1, h])

/-- The connecting map is natural. -/
theorem coneHomologyConnecting_naturality (a : K ⟶ K') (b : L ⟶ L') (w : f ≫ b = a ≫ f') :
    HomologicalComplex.homologyMap (mappingCone.map f f' a b w) n₀ ≫
        coneHomologyConnecting f' n₀ n₁ h =
      coneHomologyConnecting f n₀ n₁ h ≫ HomologicalComplex.homologyMap a n₁ := by
  let H := HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0
  have hn : (1 : ℤ) + n₀ = n₁ := by rw [add_comm 1, h]
  refine (H.shiftMap_comp' _ _ n₀ n₁ hn).symm.trans
    (Eq.trans ?_ (H.shiftMap_comp _ a n₀ n₁ hn))
  exact congrArg (H.shiftMap · n₀ n₁ hn) (mappingCone.triangleMap f f' a b w).comm₃.symm

/-- Where the target is acyclic the connecting map is an isomorphism. -/
theorem isIso_coneHomologyConnecting (hL : IsZero (L.homology n₀)) (hL' : IsZero (L.homology n₁)) :
    IsIso (coneHomologyConnecting f n₀ n₁ h) := by
  subst h
  have := isIso_homologySequenceδ_mappingCone f n₀ hL hL'
  have e := CochainComplex.homologySequenceδ_quotient_mapTriangle_obj (mappingCone.triangle f)
    n₀ (n₀ + 1) rfl
  let e₀ := HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n₀
  let e₁ := HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) (n₀ + 1)
  have h' : coneHomologyConnecting f n₀ (n₀ + 1) rfl = e₀.inv.app _ ≫
      (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0).homologySequenceδ
        (mappingCone.triangleh f) n₀ (n₀ + 1) rfl ≫ e₁.hom.app _ := by
    erw [e, Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id,
      Iso.inv_hom_id_app_assoc]
    rfl
  rw [h']
  exact IsIso.comp_isIso' (e₀.app _).isIso_inv (IsIso.comp_isIso' this (e₁.app _).isIso_hom)

end FarTopology.SkeinFloer
