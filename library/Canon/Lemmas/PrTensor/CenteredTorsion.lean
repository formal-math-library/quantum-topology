/-
Torsion modules over a polynomial ring as a centered bimodule category.
-/
import Canon.Lemmas.PrTensor.TorsionBimodule
import Canon.PrTensor.Centered
import Canon.PrTensor.RegularAlgebra

/-!
# Centered bimodule categories from tensor ideals

* `PrTensorLemmas.idealCenteredBimod`: a colimit-closed tensor ideal of a central algebra,
  centered by the half-braidings of the algebra.
* `PrTensorLemmas.exists_torsionBimod`: the locally nilpotent modules over `k[X]` form a centered
  bimodule category over the regular central algebra of all `k[X]`-modules without enough compact
  projectives.
-/

universe u

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor Polynomial

variable {k : Type u} [Field k] {A B : BrTensCat k} (C : CentralAlg A B)
  (P : ObjectProperty C.carrier) (hl : ∀ c m, P m → P (c ⊗ m)) (hr : ∀ m d, P m → P (m ⊗ d))
  [PreservesColimitsOfSize.{u, u} P.ι]

/-- A colimit-closed tensor ideal of a central algebra, as a centered bimodule category between
the algebra and itself: the bimodule category of `idealBimod`, centered by the half-braidings. -/
def idealCenteredBimod (hlp : IsLocallyPresentable.{u} P.FullSubcategory) : CenteredBimod C C where
  toBimodCatB := idealBimod C.toTensCat P hl hr hlp
  centering p m := P.isoMk ((C.functor.obj p).2.β m.1)
  centering_naturality f g := ObjectProperty.hom_ext _
    ((CenteredBimod.regular C).centering_naturality f g.hom)
  centering_left p c m := ObjectProperty.hom_ext _
    ((CenteredBimod.regular C).centering_left p c m.1)
  centering_right p m d := ObjectProperty.hom_ext _
    ((CenteredBimod.regular C).centering_right p m.1 d)
  centering_tensor p q m := ObjectProperty.hom_ext _
    ((CenteredBimod.regular C).centering_tensor p q m.1)

/-- There is a centered bimodule category over the regular central algebra of all modules over
`k[X]` without enough compact projectives: that of the locally nilpotent modules. -/
theorem exists_torsionBimod (k : Type u) [Field k] :
    ∃ M : CenteredBimod (CentralAlg.regular (moduleBrTensCat k k[X]))
        (CentralAlg.regular (moduleBrTensCat k k[X])),
      ¬ HasEnoughCompactProjectives k M.carrier :=
  ⟨@idealCenteredBimod k _ _ _ (CentralAlg.regular (moduleBrTensCat k k[X]))
      (powerTorsion (X : k[X])) (powerTorsion_tensor_left X) (powerTorsion_tensor_right X)
      (inferInstance : PreservesColimitsOfSize.{u, u} (powerTorsion (X : k[X])).ι)
      (isLocallyPresentable_powerTorsion X),
    not_hasEnoughCompactProjectives_torsionBimod k⟩

end PrTensorLemmas
