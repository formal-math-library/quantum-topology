import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SquareModel.Basic

/-!
# The check of three-crossing codes with shades `[false, true, false]`

Every such code is either non-planar or has a closed hexagon.
-/

namespace Canon

namespace LinkHomology

namespace SquareModel

theorem hexagonOK_middleShaded_zero :
    ((orders [1, 2, 3, 4, 5]).all fun p => hexagonOK (codeOf 3 [false, true, false] (0 :: p)) ||
      isNotPlanar (codeOf 3 [false, true, false] (0 :: p)) 3) = true := by
  decide +kernel

theorem hexagonOK_middleShaded_one :
    ((orders [0, 2, 3, 4, 5]).all fun p => hexagonOK (codeOf 3 [false, true, false] (1 :: p)) ||
      isNotPlanar (codeOf 3 [false, true, false] (1 :: p)) 3) = true := by
  decide +kernel

theorem hexagonOK_middleShaded_two :
    ((orders [0, 1, 3, 4, 5]).all fun p => hexagonOK (codeOf 3 [false, true, false] (2 :: p)) ||
      isNotPlanar (codeOf 3 [false, true, false] (2 :: p)) 3) = true := by
  decide +kernel

theorem hexagonOK_middleShaded_three :
    ((orders [0, 1, 2, 4, 5]).all fun p => hexagonOK (codeOf 3 [false, true, false] (3 :: p)) ||
      isNotPlanar (codeOf 3 [false, true, false] (3 :: p)) 3) = true := by
  decide +kernel

theorem hexagonOK_middleShaded_four :
    ((orders [0, 1, 2, 3, 5]).all fun p => hexagonOK (codeOf 3 [false, true, false] (4 :: p)) ||
      isNotPlanar (codeOf 3 [false, true, false] (4 :: p)) 3) = true := by
  decide +kernel

theorem hexagonOK_middleShaded_five :
    ((orders [0, 1, 2, 3, 4]).all fun p => hexagonOK (codeOf 3 [false, true, false] (5 :: p)) ||
      isNotPlanar (codeOf 3 [false, true, false] (5 :: p)) 3) = true := by
  decide +kernel

end SquareModel

end LinkHomology

end Canon
