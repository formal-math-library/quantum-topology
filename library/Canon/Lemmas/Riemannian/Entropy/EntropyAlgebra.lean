/-
The algebra of Perelman's pointwise entropy identity.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The algebra of the entropy identity

Perelman's pointwise identity for `v = (τ (2Δf − |df|² + R) + f − n) u` under a Ricci flow and
the conjugate heat equation, as two identities between the values at one point of the functions
and derivatives that enter it.

In the hypotheses `L`, `P`, `R` are the values of `Δf`, `|df|²` and the scalar curvature, `ip`
stands for an inner product with `df`, and `q = 2Δf − |df|² + R`.
-/

namespace Riemannian.Entropy

/-- The heat operator applied to `q = 2Δf − |df|² + R`: from the evolutions of `R`, `Δf` and
`|df|²`, Bochner's formula and `∂f = −Δf + |df|² − R + c`, it is
`2 |Ric + Hess f|² + 2 ⟨df, dq⟩`. -/
theorem heat_operator_q {qt lapq Lt Pt Rt lapL lapP lapR lapft ipft ipL ipP ipR ipq
    ricSq ricHess hessSq ricdf sSq : ℝ}
    (hqt : qt = 2 * Lt - Pt + Rt) (hlapq : lapq = 2 * lapL - lapP + lapR)
    (hRt : Rt = lapR + 2 * ricSq) (hLt : Lt = lapft + 2 * ricHess)
    (hPt : Pt = 2 * ricdf + 2 * ipft)
    (hboch : lapP = 2 * hessSq + 2 * ipL + 2 * ricdf)
    (hlapft : lapft = -lapL + lapP - lapR) (hipft : ipft = -ipL + ipP - ipR)
    (hipq : ipq = 2 * ipL - ipP + ipR) (hsSq : sSq = ricSq + 2 * ricHess + hessSq) :
    qt + lapq = 2 * sSq + 2 * ipq := by
  linarith

/-- The heat operator applied to `h = τ q + f − n`, corrected by its drift along `df`: with
`∂τ = −1` and the evolutions of `q` and `f` it is `2τ |S − g/(2τ)|²`, where `S = Ric + Hess f`
has squared norm `sSq` and trace `R + Δf`. -/
theorem heat_operator_h {τ n q qt lapq ipq L P R ft ht laph iph sSq : ℝ} (hτ : τ ≠ 0)
    (hq : q = 2 * L - P + R) (hheat : qt + lapq = 2 * sSq + 2 * ipq)
    (hft : ft = -L + P - R + n / (2 * τ)) (hht : ht = -q + τ * qt + ft)
    (hlaph : laph = τ * lapq + L) (hiph : iph = τ * ipq + P) :
    ht + laph - 2 * iph = 2 * τ * (sSq - (R + L) / τ + n / (4 * τ ^ 2)) := by
  obtain rfl : lapq = 2 * sSq + 2 * ipq - qt := by linarith
  rw [hht, hlaph, hiph, hft, hq]
  field_simp
  ring

/-- The conjugate heat operator applied to a product `v = h u`, where `∂u = −Δu + R u` and
`du = −u df`: it is `u` times the corrected heat operator applied to `h`. -/
theorem conjugate_operator_mul {u h ut lapu ht laph R iph ipuh vt lapv : ℝ}
    (hut : ut = -lapu + R * u) (hvt : vt = ht * u + h * ut)
    (hlapv : lapv = laph * u + h * lapu + 2 * ipuh) (hipuh : ipuh = -(u * iph)) :
    vt + lapv - R * (h * u) = u * (ht + laph - 2 * iph) := by
  subst hut hvt hlapv hipuh
  ring

end Riemannian.Entropy
