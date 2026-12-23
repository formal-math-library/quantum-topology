/-
The coordinates of the lines behind the pages of an aligned field.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Basic

/-!
# The lines behind the pages

Behind the pages the lines near a curve run to a handle, and come closer to each other. We define
the sets of their coordinates `(z, t)`: the curve is `im z = 0`, and `t` is the time.

## Main definitions

* `SeibergWitten.HeegaardPlug.lineDomain`: lines that come closer to each other from the beginning.
* `SeibergWitten.HeegaardPlug.wideDomain`: lines that come closer to each other at the end.
-/

open Set

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The points `(z, t)` with `s < t < s'` at which the imaginary part of `z` is less than `δ` for
`t ≤ 0`, and becomes small like `exp (-2 t / μ)` for `t ≥ 0`. -/
def lineDomain (δ μ s s' : ℝ) : Set (ℂ × ℝ) :=
  {p | p.2 ∈ Ioo s s' ∧ |p.1.im| < δ * Real.exp (-2 * max p.2 0 / μ)}

/-- The points `(z, t)` with `s < t < s'` at which the imaginary part of `z` is less than `δ` for
`t < r`, and small like `exp (-2 t / μ)` for `t ≥ r`. -/
def wideDomain (δ μ r s s' : ℝ) : Set (ℂ × ℝ) :=
  {p | p.2 ∈ Ioo s s' ∧ (p.2 < r ∧ |p.1.im| < δ ∨ |p.1.im| < δ * Real.exp (-2 * max p.2 0 / μ))}

variable {δ δ' μ r r' s s' t t' : ℝ}

theorem lineDomain_subset_wideDomain : lineDomain δ μ s s' ⊆ wideDomain δ μ r s s' :=
  fun _ hp => ⟨hp.1, Or.inr hp.2⟩

theorem isOpen_lineDomain (δ μ s s' : ℝ) : IsOpen (lineDomain δ μ s s') :=
  (isOpen_Ioo.preimage continuous_snd).inter
    (isOpen_lt (f := fun p : ℂ × ℝ => |p.1.im|) (by fun_prop) (by fun_prop))

theorem isOpen_wideDomain (δ μ r s s' : ℝ) : IsOpen (wideDomain δ μ r s s') :=
  (isOpen_Ioo.preimage continuous_snd).inter
    (((isOpen_lt continuous_snd continuous_const).inter
      (isOpen_lt (f := fun p : ℂ × ℝ => |p.1.im|) (by fun_prop) continuous_const)).union
        (isOpen_lt (f := fun p : ℂ × ℝ => |p.1.im|) (by fun_prop) (by fun_prop)))

/-- Smaller sets of coordinates. -/
theorem wideDomain_subset (hδ : δ ≤ δ') (hr : r ≤ r') (hs : t ≤ s) (hs' : s' ≤ t') :
    wideDomain δ μ r s s' ⊆ wideDomain δ' μ r' t t' := fun _ hp =>
  ⟨⟨hs.trans_lt hp.1.1, hp.1.2.trans_le hs'⟩,
    hp.2.imp (fun h => ⟨h.1.trans_le hr, h.2.trans_le hδ⟩)
      fun h => h.trans_le (mul_le_mul_of_nonneg_right hδ (Real.exp_pos _).le)⟩

/-- The lines behind the pages come closer to each other. -/
theorem mul_exp_max_le (hδ : 0 ≤ δ) (hμ : 0 < μ) (t : ℝ) :
    δ * Real.exp (-2 * max t 0 / μ) ≤ δ :=
  mul_le_of_le_one_right hδ (Real.exp_le_one_iff.2
    (div_nonpos_of_nonpos_of_nonneg (by linarith [le_max_right t (0 : ℝ)]) hμ.le))

/-- The lines behind the pages are near the curve. -/
theorem abs_im_lt_of_mem_wideDomain (hδ : 0 ≤ δ) (hμ : 0 < μ) {p : ℂ × ℝ}
    (hp : p ∈ wideDomain δ μ r s s') : |p.1.im| < δ :=
  hp.2.elim And.right fun h => h.trans_le (mul_exp_max_le hδ hμ _)

theorem ordConnected_wideDomain (hδ : 0 ≤ δ) (hμ : 0 < μ) (r s s' : ℝ) (z : ℂ) :
    {t | (z, t) ∈ wideDomain δ μ r s s'}.OrdConnected :=
  ⟨fun t ht t' ht' x hx => ⟨⟨ht.1.1.trans_le hx.1, hx.2.trans_lt ht'.1.2⟩,
    ht'.2.imp (fun h => ⟨hx.2.trans_lt h.1, h.2⟩) fun h => h.trans_le (by
      have h1 : max x 0 ≤ max t' 0 := max_le_max_right 0 hx.2
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
        (div_le_div_of_nonneg_right (by linarith) hμ.le)) hδ)⟩⟩

end SeibergWitten.HeegaardPlug
