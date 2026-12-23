/-
The bound on the invariants of a unitary TQFT by the Heegaard genus: statements.
-/
import Canon.Bordism.UnitaryTQFT3
import Canon.Bordism.SphereTimesCircle
import Canon.Knot.Framing
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.HeegaardGenus
import Canon.Manifold3.OrientedSurgery
import Canon.Manifold3.TunnelNumber
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Unitary TQFT invariants and the Heegaard genus: statements

* `BordismB.UnitaryTQFT3.exists_norm_closedValue_le`: the inequality of Garoufalidis.
* `BordismB.UnitaryTQFT3.exists_one_sub_log_div_log_le`: the lower bound on the genus.
* `BordismB.UnitaryTQFT3.exists_norm_closedValue_dehnSurgery_le`: the bound for Dehn fillings of a
  knot by its tunnel number.
-/

open scoped Manifold ContDiff
open BordismB

namespace BordismB

/-- **Heegaard-genus bound for unitary TQFT invariants.**  Let `Z` be a unitary
(2+1)-dimensional TQFT, possibly with an anomaly, so that its values are determined up to phases,
with `Z(S²)` one-dimensional and with `Z(S³)` a real number `s`, `0 < s < 1`.  A closed, connected,
oriented 3-manifold `M` has a finite Heegaard genus `g`, and `|Z(M)| ≤ s ^ (1 - g)`.

Catalogue: qt-thm-w-heegaard-genus-bound-for-unitary-tqft-invariants

First proved or stated (we believe): Garoufalidis (1998), Applications of quantum invariants in low dimensional topology; Turaev (1994), Quantum invariants of knots and 3-manifolds.
See more: ohtsuki-problems-invariants p.107 -/
theorem UnitaryTQFT3.exists_norm_closedValue_le (Z : UnitaryTQFT3)
    (hS2 : Module.finrank ℂ (Z.H
      { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
        orientation := Manifold.sphereOrientation 2 }) = 1) (s : ℝ)
    (hS3 : Z.closedValue
      { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
        orientation := Manifold.sphereOrientation 3 } = (s : ℂ)) (hs₀ : 0 < s) (hs₁ : s < 1)
    (M : ClosedOrientedManifold 3) [ConnectedSpace M.carrier] :
    ∃ g : ℕ, Manifold3.smoothHeegaardGenus M.carrier = g ∧
      ‖Z.closedValue M‖ ≤ s ^ (1 - (g : ℤ)) :=
  sorry

/-- **Heegaard genus lower bound from a unitary TQFT.**  Let `Z` be a unitary
(2+1)-dimensional TQFT, with exact values or, if it has an anomaly, with values up to phases, with
`Z(S²)` one-dimensional and `Z(S³)` a real number `s`, `0 < s < 1`.  For a closed, connected,
oriented 3-manifold `M` with `Z(M) ≠ 0` the Heegaard genus `g` is at least
`1 - log |Z(M)| / log s`, with natural logarithms.

Catalogue: qt-thm-w-heegaard-genus-lower-bound-from-a-unitary-tqft

First proved or stated (we believe): Garoufalidis (1998), Applications of quantum invariants in low dimensional topology; Turaev (1994), Quantum invariants of knots and 3-manifolds.
See more: wong-quantum-invariants-can p.3 -/
theorem UnitaryTQFT3.exists_one_sub_log_div_log_le (Z : UnitaryTQFT3)
    (hS2 : Module.finrank ℂ (Z.H
      { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
        orientation := Manifold.sphereOrientation 2 }) = 1) (s : ℝ)
    (hS3 : Z.closedValue
      { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
        orientation := Manifold.sphereOrientation 3 } = (s : ℂ)) (hs₀ : 0 < s) (hs₁ : s < 1)
    (M : ClosedOrientedManifold 3) [ConnectedSpace M.carrier] (hM : Z.closedValue M ≠ 0) :
    ∃ g : ℕ, Manifold3.smoothHeegaardGenus M.carrier = g ∧
      1 - Real.log ‖Z.closedValue M‖ / Real.log s ≤ g :=
  sorry

/-- **Unitary TQFT invariants of Dehn fillings bound the tunnel number of a knot.**  Let `Z` be a
unitary (2+1)-dimensional TQFT, with values up to phases, such that `Z(S² × S¹) = 1` and `Z(S³)` is
a real number `s`, `0 < s < 1`.  Let `K` be a smooth knot in `S³` with a positively oriented tube
`T` whose parallel is the preferred longitude, `p` and `q` coprime integers, and `M` the result of
the Dehn filling of the exterior of `K` along `p / q`.  The tunnel number of `K` is a natural
number `t`, the Heegaard genus of `M` is at most `t + 1`, `|Z(M)| ≤ s ^ (-t)`,
`t ≥ log |Z(M)| / (- log s)` when `Z(M) ≠ 0`, and `|Z(M)| > s ^ (-n)` forces `t ≥ n + 1`.

Catalogue: qt-thm-w-unitary-tqft-invariants-of-dehn-fillings-bound-t

First proved or stated (we believe): Garoufalidis (1998), Applications of quantum invariants in low dimensional topology [Heegaard genus bound]; Turaev (1994), Quantum invariants of knots and 3-manifolds [Heegaard genus bound]; Clark (1980), The Heegaard genus of manifolds obtained by surgery on links and knots [tunnel number bound].
See more: standard textbooks
Convention: a tame knot is taken in its smooth form, and the slope `p / q` is read in the meridian and the null-homologous parallel of a positively oriented tube. -/
theorem UnitaryTQFT3.exists_norm_closedValue_dehnSurgery_le (Z : UnitaryTQFT3)
    (hS2S1 : ∃ P : ClosedOrientedManifold 3, P.IsSphereTimesCircle ∧ Z.closedValue P = 1)
    (s : ℝ) (hS3 : Z.closedValue
      { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
        orientation := Manifold.sphereOrientation 3 } = (s : ℂ)) (hs₀ : 0 < s)
    (hs₁ : s < 1) (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (T : Knot.Tube K) (hT : T.IsZeroFramed) (p q : ℤ) (hpq : IsCoprime p q)
    (M : ClosedOrientedManifold 3)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => q)
      M.orientation) :
    ∃ t : ℕ, K.tunnelNumber = t ∧
      Manifold3.smoothHeegaardGenus M.carrier ≤ (t + 1 : ℕ∞) ∧
      ‖Z.closedValue M‖ ≤ s ^ (-(t : ℤ)) ∧
      (Z.closedValue M ≠ 0 → Real.log ‖Z.closedValue M‖ / -Real.log s ≤ t) ∧
      ∀ n : ℕ, s ^ (-(n : ℤ)) < ‖Z.closedValue M‖ → n + 1 ≤ t :=
  sorry

end BordismB
