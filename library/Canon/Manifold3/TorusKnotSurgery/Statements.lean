/-
Moser's theorems on Dehn surgery along torus knots, stated.
-/
import Canon.Knot.Torus
import Canon.Knot.Framing
import Canon.Knot.Sphere
import Canon.Knot.Standard
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.ConnectedSum
import Canon.Manifold3.DehnSurgery
import Canon.Manifold3.LensSpace
import Canon.Manifold3.OrientedLensSpace
import Canon.Manifold3.OrientedSurgery
import Canon.Topology.ThreeManifold.SeifertFibered

/-!
# Dehn surgery on torus knots

Moser's classification of the Dehn surgeries on the torus knot `t ↦ (e^{irt}, e^{ist}) / √2` of
the 3-sphere, which is `Knot.torusKnot s r`, for coprime `r` and `s` of absolute value at least
two. With `d = |r s q - p|`, the surgery of coefficient `p / q` is

* for `d ≥ 2`, Seifert fibred over the 2-sphere with three exceptional fibres, of multiplicities
  `|r|`, `|s|` and `d` (`exists_seifertFibration_torusKnot_surgery`);
* for `d = 1`, the lens space `L(|p|, q s²)`, with its orientation reversed if `p > 0`
  (`torusKnot_surgery_homeomorph_lensSpace`);
* for `d = 0`, the connected sum `L(r, s) # L(s, r)`
  (`torusKnot_surgery_isConnectedSum`).

The coefficient is measured by a tube that preserves the orientation of the sphere and is
zero-framed, so that its meridian has linking number `+1` with the knot and its parallel is the
preferred longitude.
-/

open scoped Manifold ContDiff

namespace Manifold3

/-- **Moser's theorem, the Seifert fibred surgeries.** Let `r`, `s` be coprime with `|r|, |s| ≥ 2`,
let `p`, `q` be coprime with `|r s q - p| > 1` and let `W` be obtained by `p / q` surgery on the
torus knot `t ↦ (e^{irt}, e^{ist}) / √2`. Then the space `W` is Hausdorff and has a Seifert
fibration with base the 2-sphere and exactly three exceptional fibres, over the points `a`, `b`,
`c` of the base; their multiplicities are `|r|`, `|s|` and `|r s q - p|`, and all others are one.

The projection of a Seifert fibration is an open surjection, so its base is the quotient of the
total space by the fibres.

Catalogue: qt-thm-w-moser-s-theorem-seifert-fibred-surgeries-on-toru
First proved or stated (we believe): Moser (1971), Elementary surgery along a torus knot; Seifert (1933), Topologie dreidimensionaler gefaserter Räume [the case p = ±1]. -/
theorem exists_seifertFibration_torusKnot_surgery (r s : ℤ) (hr : 2 ≤ |r|) (hs : 2 ≤ |s|)
    (hrs : Int.gcd s r = 1) (T : Knot.Tube (Knot.torusKnot s r hrs))
    (hT : T.IsZeroFramed) (hT' : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (p q : ℤ) (hpq : IsCoprime p q) (hd : 1 < |r * s * q - p|)
    (W : Type*) [TopologicalSpace W] (hW : IsDehnSurgery T ![p] ![q] W) :
    ∃ (_ : T2Space W) (S : SeifertFibration W (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (a b c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ {x | S.multiplicity x ≠ 1} = {a, b, c} ∧
      S.multiplicity a = r.natAbs ∧ S.multiplicity b = s.natAbs ∧
      S.multiplicity c = (r * s * q - p).natAbs :=
  sorry

/-- **Moser's theorem, the lens space surgeries.** Let `r`, `s` be coprime with `|r|, |s| ≥ 2`, let
`p`, `q` be coprime with `|r s q - p| = 1` and let `W` be obtained by `p / q` surgery on the torus
knot `t ↦ (e^{irt}, e^{ist}) / √2`. Then `p` is prime to `q s²` and `W` is homeomorphic to the lens
space `L(|p|, q s²)`.

The lens space is the quotient of the 3-sphere by `(z, w) ↦ (ζ z, ζ ^ (q s²) w)` with
`ζ = exp (2πi/|p|)`. Orient it by the sphere, and orient `W` so that it agrees with the sphere
outside the knot. Then the homeomorphism preserves orientation for `p < 0` and reverses it for
`p > 0`: as an oriented manifold `W` is the lens space `L(|p|, q s²)` for `p < 0` and the lens space
`L(p, -q s²)` for `p > 0`. For example, `5 / 1` surgery on the positive trefoil is the oriented lens
space `L(5, 1)` and not `L(5, 4)`.

Here `p` is never zero, as `r s q = ± 1` has no solution.

Catalogue: qt-thm-w-moser-s-theorem-lens-space-case-of-surgery-on-to
First proved or stated (we believe): Moser (1971), Elementary surgery along a torus knot. -/
theorem torusKnot_surgery_homeomorph_lensSpace (r s : ℤ) (hr : 2 ≤ |r|) (hs : 2 ≤ |s|)
    (hrs : Int.gcd s r = 1) (T : Knot.Tube (Knot.torusKnot s r hrs))
    (hT : T.IsZeroFramed) (hT' : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (p q : ℤ) (hpq : IsCoprime p q) (hd : |r * s * q - p| = 1)
    (W : Type*) [TopologicalSpace W] (hW : IsDehnSurgery T ![p] ![q] W) :
    IsCoprime p (q * s ^ 2) ∧ Nonempty (W ≃ₜ LensSpace p.natAbs (q * s ^ 2)) ∧
      ∀ [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] [IsManifold (𝓡 3) ∞ W]
        (oW : Manifold.Orientation (𝓡 3) W),
        IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oW →
          IsOrientedLensSpace p.natAbs (-(p.sign * q * s ^ 2)) oW :=
  sorry

/-- **Moser's theorem, the reducible surgery.** Let `r`, `s` be coprime with `|r|, |s| ≥ 2`, let
`p`, `q` be coprime with `q > 0` and `p = r s q`, and let the oriented manifold `(M, oM)` be
obtained by `p / q` surgery on the torus knot `t ↦ (e^{irt}, e^{ist}) / √2` in the standardly
oriented 3-sphere. Then `q = 1`, `p = r s`, and `(M, oM)` is an oriented connected sum
`L(r, s) # L(s, r)`, where `L(n, m)` is the oriented result `(A, oA)` of `n / m` surgery on the
unknot, along any tube `U` of the unknot that preserves orientation and is zero-framed. As spaces
the two summands are the lens spaces `L(|r|, s)` and `L(|s|, r)`, with fundamental groups of
orders `|r|` and `|s|`.

Catalogue: qt-thm-w-moser-s-theorem-the-reducible-surgery-on-a-torus
First proved or stated (we believe): Moser (1971), Elementary surgery along a torus knot. -/
theorem torusKnot_surgery_isConnectedSum (r s : ℤ) (hr : 2 ≤ |r|) (hs : 2 ≤ |s|)
    (hrs : Int.gcd s r = 1) (T : Knot.Tube (Knot.torusKnot s r hrs))
    (hT : T.IsZeroFramed) (p q : ℤ) (hpq : IsCoprime p q) (hq : 0 < q) (hp : p = r * s * q)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM)
    (U : Knot.Tube Knot.unknot.toSphere) (hU : U.IsZeroFramed)
    (hU' : U.PreservesOrientation (Manifold.sphereOrientation 3)) :
    q = 1 ∧ p = r * s ∧
    ∃ (A : Type) (_ : TopologicalSpace A) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) A)
      (_ : IsManifold (𝓡 3) ∞ A) (oA : Manifold.Orientation (𝓡 3) A)
      (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) B)
      (_ : IsManifold (𝓡 3) ∞ B) (oB : Manifold.Orientation (𝓡 3) B),
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U ![r] ![s] oA ∧
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U ![s] ![r] oB ∧
      IsConnectedSum oA oB oM ∧
      Nonempty (A ≃ₜ LensSpace r.natAbs s) ∧ Nonempty (B ≃ₜ LensSpace s.natAbs r) ∧
      (∀ a : A, Nat.card (FundamentalGroup A a) = r.natAbs) ∧
      ∀ b : B, Nat.card (FundamentalGroup B b) = s.natAbs :=
  sorry

end Manifold3
