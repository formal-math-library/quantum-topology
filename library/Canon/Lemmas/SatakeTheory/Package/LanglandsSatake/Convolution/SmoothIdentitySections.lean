import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.PullbackIdentitySections

/-!
# The comparison for identities on sections

The comparison `(id)^* M ⟶ M` of the inverse images of D-modules along smooth maps takes a section
`1 ⊗ m` to `m`.

## Main results

* `LanglandsSatake.idMap_app_transferUnitOn`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite DerivedGeometry ClassicalLanglands

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k] [CharZero k]

/-- **The comparison for identities takes `1 ⊗ m` to `m`.** -/
theorem idMap_app_transferUnitOn (P : SmoothSpace k) (M : P.Modules) {W V : P.toOver.left.Opens}
    (hW : W ≤ (𝟙 P.toOver : P.toOver ⟶ P.toOver).left ⁻¹ᵁ V) (m : DSections M V) :
    (((smoothPullbackSystem k).idMap P).app M).val.app (op W)
        (transferUnitOn (𝟙 P.toOver) M hW m) = restrictDSection M hW m := by
  have h : transferUnitOn (𝟙 P.toOver) M (le_of_eq rfl) (restrictDSection M hW m) =
      transferUnitOn (𝟙 P.toOver) M hW m :=
    transferUnitOn_restrict (𝟙 P.toOver) M (le_of_eq rfl) hW m
  refine (congrArg (fun z => (((smoothPullbackSystem k).idMap P).app M).val.app (op W) z)
    h.symm).trans ?_
  exact transferPullbackIdIso_apply M W (restrictDSection M hW m)

end SatakePackage.LanglandsSatake

end
