import Canon.Soergel.HomotopyData

/-!
# Twisting maps of complexes of graded bimodules

* `Soergel.BimoduleComplex.TwistMap M N`: a degree-one chain map from `M` to `N`, the datum of
  the two-term twisted complex `(M → N)`.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The data needed to twist a direct sum `M ⊕ N`: a bimodule map `M → N` of homological degree
one that anticommutes with the differentials. These are the bimodule maps of homological degree one
that give `M ⊕ N` a twisted differential (`Soergel.BimoduleComplex.exists_twistMap_iff`).

See more: hogancamp-mellit-torus-link-homology p.7 -/
structure TwistMap (M N : BimoduleComplex k n) where
  /-- The underlying linear map. -/
  toFun : M.carrier →ₗ[k] N.carrier
  isBimodHom : IsBimodHom M N 0 1 toFun
  anti : ∀ m, toFun (M.d m) + N.d (toFun m) = 0

end BimoduleComplex

end Soergel

end
