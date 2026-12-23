import Canon.Bridge.Proofs.TuraevViro.StateSum
import Canon.Published3.TuraevViro.LoopOperator
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.LinkedThetas

/-!
# The Hopf link as a sum of twists

The proof on fundamental shadow links expands the Hopf link of two even colours by the twists of the
even colours in their product, as `TuraevViro.ShadowLink.hopfSum`. This is the official sum over all
colours: if two colours of an admissible triple are even, so is the third.

## Main results

* `Published3.Links.HopfTwistSum.hopfSum_sq`
-/

open Canon.RobertsDouble

namespace Published3.Links.HopfTwistSum

/-- **The twist expansion of the Hopf link** of two even colours at a level `r ≥ 2`, for every
function `t` of the even colours. The sum at the square of the variable `A` is the official one at
`A`, for any function of all colours that extends `t`. -/
theorem hopfSum_sq {r : ℕ} (hr : 2 ≤ r) (A : ℂˣ) {t : Colour r → ℂ} {t' : ℕ → ℂ}
    (ht : ∀ e : Colour r, t' e.1 = t e) (a p : Colour r) :
    TuraevViro.ShadowLink.hopfSum (A ^ 2) t a p = hopfTwistSum r A t' a.1 p.1 := by
  have hmem (e : ℕ) : e ∈ (Finset.Iic (r - 2)).filter Even ↔ e + 2 ≤ r ∧ Even e := by
    rw [Finset.mem_filter, Finset.mem_Iic, Nat.le_sub_iff_add_le hr]
  have hiff (e : ℕ) : Canon.IsAdmissibleTriple r a.1 e p.1 ↔ TuraevViro.Admissible r a.1 p.1 e := by
    simp only [TuraevViro.Admissible, Canon.IsAdmissibleTriple, Nat.even_iff]
    omega
  simp only [TuraevViro.ShadowLink.hopfSum, hopfTwistSum, ← ht, hiff]
  rw [Finset.sum_coe_sort ((Finset.Iic (r - 2)).filter Even) fun e =>
    if TuraevViro.Admissible r a.1 p.1 e then
      Canon.colorWeight (A ^ 2) e * (t' e / (t' a.1 * t' p.1)) else 0, ← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun e => ?_) fun e _ => ?_
  · have ha := ((hmem _).1 a.2).2
    have hp := ((hmem _).1 p.2).2
    rw [Finset.mem_filter (s := Finset.filter _ _), hmem, Finset.mem_filter, Finset.mem_range]
    simp only [TuraevViro.Admissible, Nat.even_iff] at ha hp ⊢
    omega
  · rw [Canon.colorWeight, ← TuraevViro.qInt_natCast_eq_other]
    push_cast
    rfl

end Published3.Links.HopfTwistSum
