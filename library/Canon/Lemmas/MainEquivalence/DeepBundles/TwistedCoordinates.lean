import Canon.Lemmas.ClassicalLanglands.BunG.Family
import Canon.Lemmas.MainEquivalence.DeepBundles.Triangular
import Canon.Lemmas.MainEquivalence.DeepBundles.TwistedPoints

/-!
# Coordinates of twisted points

Let `P → M` be a retraction of affine groups with a unipotent kernel. The points of the kernel that
is twisted by a torsor under `M` have coordinates that are sections of bundles.

## Main definitions

* `MainEquivalence.TwistedCoordinates`: such coordinates, for all torsors under `M`.
-/

noncomputable section

universe u

open HopfAlgebra LanglandsSpectral
open scoped TensorProduct
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

namespace MainEquivalence

/-- Coordinates of the twisted points of all torsors under `M`, for a retraction `P → M` of affine
groups: they are sections of bundles and triangular. -/
structure TwistedCoordinates {k H L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L]
    [HopfAlgebra k L] (i : H →ₐc[k] L) (r : L →ₐc[k] H) where
  /-- The indices of the bundles. -/
  Level : Type
  finite : Finite Level
  /-- The level of a bundle. -/
  weight : Level → ℕ
  weight_pos : ∀ d, 0 < weight d
  /-- The rank of a bundle. -/
  rank : Level → ℕ
  /-- The representation that gives the bundle. -/
  matrix : ∀ d, Fin (rank d) → Fin (rank d) → L
  isComatrix : ∀ d, FDComod.IsComatrix (k := k) (matrix d)
  /-- The coordinates of a twisted point. -/
  coord : ∀ {A : Type u} [CommRing A] [Algebra k A] (V : AffineTorsor k L A),
    twistedPoints i r V → ∀ d, V.rows (matrix d)
  isTriangular : ∀ {A : Type u} [CommRing A] [Algebra k A] (V : AffineTorsor k L A),
    IsTriangular weight (coord V)
  coord_mapTwisted : ∀ {A A' : Type u} [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A']
    {ψ : A →ₐ[k] A'} {V : AffineTorsor k L A} {V' : AffineTorsor k L A'}
    (φ : AffineTorsor.Hom ψ V V') (g : twistedPoints i r V) (d : Level),
    coord V' (mapTwisted φ g) d = φ.mapRows (coord V g d)
  exists_scaling : ∀ {C : TwoChartCurve k} {A : Type u} [CommRing A] [Algebra k A]
    (E : TwoChartTorsor L C A) (t : Aˣ), ∃ a : TwoChartTorsor.Hom (AlgHom.id k A) E E,
      ∀ (g : twistedPoints i r E.P) (d : Level), coord E.P (mapTwisted a.homOverlap g) d =
        algebraMap A (A ⊗[k] C.A) ↑(t ^ weight d) • coord E.P g d

end MainEquivalence
