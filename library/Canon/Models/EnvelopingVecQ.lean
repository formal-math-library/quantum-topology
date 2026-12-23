import Canon.Lemmas.CategoryTheory.Monoidal.EnvelopingVecQ

namespace EnvelopingVecQ

open CategoryTheory MonoidalCategory

noncomputable section

scoped instance (Y : V) : (tensorRight Y).IsLeftAdjoint :=
  Functor.isLeftAdjoint_of_iso (tensorRightIsoLeft Y)

scoped instance : MonoidalLeftAction.HasInternalHom V V where
  isLeftAdjoint_actionRight m :=
    Functor.isLeftAdjoint_of_iso (F := tensorLeft m)
      (NatIso.ofComponents (fun X => β_ m X)
        (fun f => BraidedCategory.braiding_naturality_right m f))

abbrev qTwo : V := FGModuleCat.of ℚ (Fin 2 → ℚ)

abbrev qTwoSwap : qTwo ⟶ qTwo :=
  ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.funLeft ℚ ℚ (Equiv.swap (0 : Fin 2) 1)))

end

end EnvelopingVecQ
