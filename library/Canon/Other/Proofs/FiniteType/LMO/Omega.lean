import Canon.Other.Proofs.FiniteType.Kontsevich.FramedLink
import Canon.Other.Proofs.FiniteType.LMO.Iota
import Canon.Other.Proofs.Manifold.Surgery.Presentation

/-!
# The values `Ω_n` of Le, Murakami and Ohtsuki

The class of `ι_n` of the modified Kontsevich invariant of a framed link in the algebra of
trivalent graphs truncated above degree `n`, and its normalisation by the unknots with framings
`±1` and the signature data of the linking matrix.
-/

noncomputable section

namespace Canon.FiniteType.LMO

/-- `w` is the class `[ι_n Ž(F)]` in `A(∅)/D_{>n}` of the oriented framed link `F`.


-/
def IsIotaValue (n : ℕ) (F : SpatialFramedLink) (w : TruncatedTrivalentAlgebra ℂ n) : Prop :=
  ∃ (G : SpatialFramedLink) (J : ∀ m, FramedChordSpace ℂ (Skeleton.circles G.numComponents) m),
    G.IsIsotopic F ∧ G.IsModifiedKontsevichIntegral J ∧ iotaSeries n J = w

/-- `w` is the class `[ι_n Ž(U)]` of an unknot `U` with framing number `f`. -/
def IsUnknotValue (n : ℕ) (f : ℤ) (w : TruncatedTrivalentAlgebra ℂ n) : Prop :=
  ∃ U : SpatialFramedLink, U.toLink.IsUnknot ∧ (∀ i, U.framingNumber i = f) ∧ IsIotaValue n U w

/-- `x` is `Ω_n` of the oriented framed link `L`: the product
`[ι_n Ž(U₊)]^{-σ₊} [ι_n Ž(U₋)]^{-σ₋} [ι_n Ž(L)]` in `A(∅)/D_{>n}`, where `U₊` and `U₋` are
unknots with framings `+1` and `-1`, whose classes are units, and `σ₊` and `σ₋` are the numbers of
positive and of negative eigenvalues of the linking matrix.


-/
def IsOmega (n : ℕ) (L : SpatialFramedLink) (x : TruncatedTrivalentAlgebra ℂ n) : Prop :=
  ∃ (a b : (TruncatedTrivalentAlgebra ℂ n)ˣ) (w : TruncatedTrivalentAlgebra ℂ n),
    IsUnknotValue n 1 a ∧ IsUnknotValue n (-1) b ∧ IsIotaValue n L w ∧
      x = ((a⁻¹ ^ L.sigmaPos * b⁻¹ ^ L.sigmaNeg : (TruncatedTrivalentAlgebra ℂ n)ˣ) :
        TruncatedTrivalentAlgebra ℂ n) * w

end Canon.FiniteType.LMO
