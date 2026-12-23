/-
Isomorphisms of manifolds with corners that carry a tangential structure.
-/
import Canon.AlgebraicTopology.TQFT.Extended.CobordismHypothesis
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Isomorphisms of manifolds with tangential structure

Let `M'` and `M` be manifolds with corners of the same dimension `k`, each with a tangential
structure of the same kind in dimension `n`: an `XStructure n ζ I M`, that is, a map to a space
`Y` with an isomorphism of the inflated tangent bundle `T̃M = TM ⊕ ℝ^{n-k}` onto the pullback of
a bundle `ζ` of rank `n` on `Y`.  An isomorphism between them is a diffeomorphism `Φ : M' → M`
with a lift `ℓ` to the inflated tangent bundles and a homotopy of tangential structures on `M'`
from the given one to the one pulled back along `Φ` and `ℓ`.  The lift is tied to the
differential of `Φ`, but only up to homotopy and up to one linear automorphism `a` of the trivial
summand `ℝ^{n-k}`: it can be deformed, through fibrewise linear isomorphisms, to `dΦ ⊕ a`.

As `a` may be a reflection, these isomorphisms do not keep orientations of the trivial summand:
the positive and the negative framed point are isomorphic.  The isomorphisms with `a = id` tell
them apart.

## Main definitions

* `Manifold.XStructure.TangentialIso S' S`: the isomorphisms from `(M', S')` to `(M, S)`.
* `ComplementaryLemmas.FixesTrivialSummand`: those whose lift can be deformed to `dΦ ⊕ id`.
-/

open Bundle Module
open scoped Manifold ContDiff

namespace Manifold.XStructure

variable {Y : Type*} [TopologicalSpace Y] {n : ℕ} {ζ : Y → Type*} [∀ y, AddCommGroup (ζ y)]
  [∀ y, Module ℝ (ζ y)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) ζ)]
  [Bundle.IsRankVectorBundle n ζ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- An **isomorphism** from a manifold with corners `M'` with tangential structure `S'` to a
manifold with corners `M` of the same dimension `k` with tangential structure `S` of the same
kind.  It consists of three things.

* A diffeomorphism `Φ : M' → M`.
* A lift `ℓ` of `Φ` to the inflated tangent bundles `T̃ = T ⊕ ℝ^{n-k}`: for every point `x` of
  `M'` a linear isomorphism `ℓ x` from `T_x M' ⊕ ℝ^{n-k}` onto `T_{Φ x} M ⊕ ℝ^{n-k}`.  The lift
  is homotopic to `dΦ ⊕ a` for some linear automorphism `a` of `ℝ^{n-k}`, the same at all
  points: there is a family `L t`, for `t` in the unit interval, of lifts of the same kind,
  continuous in `(t, x, v)` as a map into the total space of `T̃M`, with `L 0 = ℓ` and
  `L 1 x (v, w) = (dΦ_x v, a w)`.
* A homotopy of tangential structures on `M'`, continuous in `(t, x)` on the maps to `Y` and in
  `(t, x, v)` on the maps of total spaces, which starts at `S'` and ends at the pullback of `S`
  along `Φ` and `ℓ`: the structure with map `S.toFun ∘ Φ` whose isomorphism at `x` is that of
  `S` at `Φ x` after `ℓ x`.

The automorphism `a` need not be the identity, nor keep the orientation of `ℝ^{n-k}`.  So for
`k < n` every tangential structure is isomorphic to its dual, the structure after a reflection of
the trivial summand; in particular the positive and the negative point, which are different
objects of framed bordism, are isomorphic in this sense.  For a comparison that tells them apart
ask in addition for `ComplementaryLemmas.FixesTrivialSummand`.

See more: standard textbooks
Convention: a tangential structure is an `XStructure n ζ I M`: a map to `Y` and an isomorphism of `TM ⊕ ℝ^{n-k}`, summands in this order, onto the pullback of `ζ`; the third item is in the rigid form, a homotopy of such structures; `n - k` is `0` if `k > n`; `k` is `0` if `E` has infinite dimension. -/
structure TangentialIso (S' : XStructure n ζ I M') (S : XStructure n ζ I M) where
  /-- The diffeomorphism `Φ`. -/
  diffeo : M' ≃ₘ⟮I, I⟯ M
  /-- The lift `ℓ`: linear isomorphisms of the fibres of the inflated tangent bundles. -/
  lift : ∀ x, (TangentSpace I x × EuclideanSpace ℝ (Fin (n - finrank ℝ E))) ≃ₗ[ℝ]
    (TangentSpace I (diffeo x) × EuclideanSpace ℝ (Fin (n - finrank ℝ E)))
  /-- The lift is homotopic, through lifts of the same kind, to `dΦ ⊕ a` for an automorphism `a`
  of the trivial summand. -/
  exists_lift_homotopy : ∃ (a : EuclideanSpace ℝ (Fin (n - finrank ℝ E)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (n - finrank ℝ E)))
    (L : unitInterval → ∀ x, (TangentSpace I x × EuclideanSpace ℝ (Fin (n - finrank ℝ E))) ≃ₗ[ℝ]
      (TangentSpace I (diffeo x) × EuclideanSpace ℝ (Fin (n - finrank ℝ E)))),
    Continuous (fun q : unitInterval × TotalSpace (E × EuclideanSpace ℝ (Fin (n - finrank ℝ E)))
        ((TangentSpace I : M' → Type _) ×ᵇ
          Trivial M' (EuclideanSpace ℝ (Fin (n - finrank ℝ E)))) =>
      (⟨diffeo q.2.proj, L q.1 q.2.proj q.2.2⟩ :
        TotalSpace (E × EuclideanSpace ℝ (Fin (n - finrank ℝ E)))
          ((TangentSpace I : M → Type _) ×ᵇ
            Trivial M (EuclideanSpace ℝ (Fin (n - finrank ℝ E)))))) ∧
      L 0 = lift ∧ ∀ x v, L 1 x v = (mfderiv I I diffeo x v.1, a v.2)
  /-- The homotopy of tangential structures on `M'`. -/
  homotopy : unitInterval → XStructure n ζ I M'
  /-- The homotopy starts at `S'`. -/
  homotopy_zero : homotopy 0 = S'
  /-- The homotopy ends at the pullback of `S` along `Φ` and `ℓ`. -/
  homotopy_one : ∀ x v, (⟨(homotopy 1).toFun x, (homotopy 1).fiberEquiv x v⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin n)) ζ) =
    ⟨S.toFun (diffeo x), S.fiberEquiv (diffeo x) (lift x v)⟩
  /-- The maps to `Y` of the homotopy are continuous together. -/
  continuous_homotopy : Continuous fun q : unitInterval × M' => (homotopy q.1).toFun q.2
  /-- The maps of total spaces of the homotopy are continuous together. -/
  continuous_homotopy_total : Continuous fun q : unitInterval ×
      TotalSpace (E × EuclideanSpace ℝ (Fin (n - finrank ℝ E)))
        ((TangentSpace I : M' → Type _) ×ᵇ
          Trivial M' (EuclideanSpace ℝ (Fin (n - finrank ℝ E)))) =>
    (⟨(homotopy q.1).toFun q.2.proj, (homotopy q.1).fiberEquiv q.2.proj q.2.2⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin n)) ζ)

end Manifold.XStructure

namespace ComplementaryLemmas

open Manifold Manifold.XStructure

variable {Y : Type*} [TopologicalSpace Y] {n : ℕ} {ζ : Y → Type*} [∀ y, AddCommGroup (ζ y)]
  [∀ y, Module ℝ (ζ y)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) ζ)]
  [Bundle.IsRankVectorBundle n ζ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- An isomorphism of manifolds with tangential structure *fixes the trivial summand* if its lift
can be deformed, through fibrewise linear isomorphisms, to `dΦ ⊕ id`: the automorphism `a` of
`ℝ^{n-k}` can be taken to be the identity. -/
def FixesTrivialSummand {S' : XStructure n ζ I M'} {S : XStructure n ζ I M}
    (e : TangentialIso S' S) : Prop :=
  ∃ L : unitInterval → ∀ x, (TangentSpace I x × EuclideanSpace ℝ (Fin (n - finrank ℝ E))) ≃ₗ[ℝ]
      (TangentSpace I (e.diffeo x) × EuclideanSpace ℝ (Fin (n - finrank ℝ E))),
    Continuous (fun q : unitInterval × TotalSpace (E × EuclideanSpace ℝ (Fin (n - finrank ℝ E)))
        ((TangentSpace I : M' → Type _) ×ᵇ
          Trivial M' (EuclideanSpace ℝ (Fin (n - finrank ℝ E)))) =>
      (⟨e.diffeo q.2.proj, L q.1 q.2.proj q.2.2⟩ :
        TotalSpace (E × EuclideanSpace ℝ (Fin (n - finrank ℝ E)))
          ((TangentSpace I : M → Type _) ×ᵇ
            Trivial M (EuclideanSpace ℝ (Fin (n - finrank ℝ E)))))) ∧
      L 0 = e.lift ∧ ∀ x v, L 1 x v = (mfderiv I I e.diffeo x v.1, v.2)

end ComplementaryLemmas
