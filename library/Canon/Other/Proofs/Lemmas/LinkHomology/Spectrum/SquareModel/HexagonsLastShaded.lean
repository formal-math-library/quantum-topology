import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SquareModel.Basic

/-!
# The check of three-crossing codes with shades `[false, false, true]`

Every such code is either non-planar or has a closed hexagon.
-/

namespace Canon

namespace LinkHomology

namespace SquareModel

theorem hexagonOK_lastShaded_zero :
    ((orders [1, 2, 3, 4, 5]).all fun p => hexagonOK (codeOf 3 [false, false, true] (0 :: p)) ||
      isNotPlanar (codeOf 3 [false, false, true] (0 :: p)) 3) = true := by
  decide +kernel

theorem hexagonOK_lastShaded_one :
    ((orders [0, 2, 3, 4, 5]).all fun p => hexagonOK (codeOf 3 [false, false, true] (1 :: p)) ||
      isNotPlanar (codeOf 3 [false, false, true] (1 :: p)) 3) = true := by
  decide +kernel

theorem hexagonOK_lastShaded_two :
    ((orders [0, 1, 3, 4, 5]).all fun p => hexagonOK (codeOf 3 [false, false, true] (2 :: p)) ||
      isNotPlanar (codeOf 3 [false, false, true] (2 :: p)) 3) = true := by
  decide +kernel

theorem hexagonOK_lastShaded_three :
    ((orders [0, 1, 2, 4, 5]).all fun p => hexagonOK (codeOf 3 [false, false, true] (3 :: p)) ||
      isNotPlanar (codeOf 3 [false, false, true] (3 :: p)) 3) = true := by
  decide +kernel

theorem hexagonOK_lastShaded_four :
    ((orders [0, 1, 2, 3, 5]).all fun p => hexagonOK (codeOf 3 [false, false, true] (4 :: p)) ||
      isNotPlanar (codeOf 3 [false, false, true] (4 :: p)) 3) = true := by
  decide +kernel

theorem hexagonOK_lastShaded_five :
    ((orders [0, 1, 2, 3, 4]).all fun p => hexagonOK (codeOf 3 [false, false, true] (5 :: p)) ||
      isNotPlanar (codeOf 3 [false, false, true] (5 :: p)) 3) = true := by
  decide +kernel

end SquareModel

end LinkHomology

end Canon
