import Canon.Lemmas.LanglandsSatake.HEqCongr
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SmoothExternalSystem
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SmoothPoint

/-!
# Products of the functions of the point

On smooth spaces `P`, `Q` the pulled back functions of the point multiply: the comparison of the
product of the maps to the point after `s^* O ≅ O ⊠ O` takes `1` to `(1 ⊗ 1) ⊠ (1 ⊗ 1)`, and so is
compatible with products of maps.

## Main definitions

* `LanglandsSatake.pointIota`: the product.

## Main results

* `LanglandsSatake.carries_pointIota`, `LanglandsSatake.pointIota_theta`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] sectionsAlgebra

open SmoothSpace

variable {k : Type u} [Field k] [CharZero k]

/-- The product of the pulled back functions of the point. -/
def pointIota (P Q : SmoothSpace k) :
    ((smoothPullbackSystem k).pull (toPoint (P.prod Q))).obj (pointModule k) ⟶
      ((externalProduct P.toOver Q.toOver).obj
        (((smoothPullbackSystem k).pull (toPoint P)).obj (pointModule k))).obj
          (((smoothPullbackSystem k).pull (toPoint Q)).obj (pointModule k)) :=
  ((smoothPullbackSystem k).compMap ((smoothExternalSystem k).tmap (toPoint P) (toPoint Q))
      (toPoint ((point k).prod (point k))) (toPoint (P.prod Q))
      ((pointIsTerminal k).hom_ext _ _)).app (pointModule k) ≫
    ((smoothPullbackSystem k).pull ((smoothExternalSystem k).tmap (toPoint P) (toPoint Q))).map
      (pointSquareUnit k).hom ≫
    (smoothExternalSystem k).theta (toPoint P) (toPoint Q) (pointModule k) (pointModule k)

/-- **The product takes `1` to `(1 ⊗ 1) ⊠ (1 ⊗ 1)`.** -/
theorem carries_pointIota (P Q : SmoothSpace k) :
    Carries (toPoint (P.prod Q)).map (pointIota P Q) (oneSection (point k).toOver ⊤)
      ((externalPairing P.toOver Q.toOver _ _).app ((toPoint P).map.left ⁻¹ᵁ ⊤)
        ((toPoint Q).map.left ⁻¹ᵁ ⊤)
        (transferUnitOn (toPoint P).map (pointModule k) le_rfl (oneSection (point k).toOver ⊤))
        (transferUnitOn (toPoint Q).map (pointModule k) le_rfl
          (oneSection (point k).toOver ⊤))) := by
  have h := Carries.comp
    (isPullbackComposition_compMap k ((smoothExternalSystem k).tmap (toPoint P) (toPoint Q))
      (toPoint ((point k).prod (point k))) ((pointIsTerminal k).hom_ext _ (toPoint (P.prod Q)))
      (pointModule k))
    (carries_pointSquareUnit k)
    (carries_theta (toPoint P) (toPoint Q) (pointModule k) (pointModule k)
      (oneSection (point k).toOver ⊤) (oneSection (point k).toOver ⊤))
  unfold pointIota
  refine Eq.mp (congrArg (fun z => Carries (toPoint (P.prod Q)).map z
    (oneSection (point k).toOver ⊤) _) (eq_of_heq ?_)) h
  exact heq_comp_of_category_eq rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
    (heq_comp_of_category_eq rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
      (heq_map_of_category_eq rfl HEq.rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
        (Iso.heq_hom_of_category_eq rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl))
      HEq.rfl)

end SatakePackage.LanglandsSatake

end
