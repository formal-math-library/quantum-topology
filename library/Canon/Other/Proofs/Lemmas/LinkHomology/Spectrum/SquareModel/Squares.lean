import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SquareModel.Basic

/-!
# The check of all two-crossing codes

Every code with two crossings and a shading is either non-planar or has single mutual partners
across its squares.
-/

namespace Canon

namespace LinkHomology

namespace SquareModel

theorem all_squareOK : ∀ r ∈ [[false, false], [false, true]], ((orders [0, 1, 2, 3]).all fun p =>
    squareOK (codeOf 2 r p) || isNotPlanar (codeOf 2 r p) 2) = true := by
  decide +kernel

end SquareModel

end LinkHomology

end Canon
