/-
The normal form of a dip in the bottom collar of a framed tangle: vertical strands and one strand
that dips below them and passes a cable of them on its way up.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.Dip
import Canon.Lemmas.Tangle.Ribbon.StrandPass
import Canon.Tangle.Category

/-!
# A dip in the bottom collar

`FramedTangleB.IsLowDip T Lc cable Rc x₀ r ρ c₀ e σ` says how the framed tangle `T` looks below
the height `dipHeight c₀ r (15 * r / 32)`: it consists of vertical strands of the plane `y = 0`,
over the positions of the three lists `Lc`, `cable` and `Rc`, and of the dip
`FramedTangleB.dipCurve x₀ r ρ c₀ σ`, which has its lowest point on the left of the cable and
passes the strands of the cable on its way up to the right, in front of them for `σ = -1` and
behind them for `σ = 1`; the framing is `(0, -1, 0)`.

`TangleB.RibbonCat.dipSlabs p s l w r` is the word of slabs that such a dip reads as: a cup of
sign `s` on the left of the strands of `w`, whose right leg then passes the strands of `w` from
their left to their right (`TangleB.RibbonCat.strandPass`), in front of them when `p` holds and
behind them otherwise.
-/

open Set Autonomous.WordCat
open scoped ContDiff

namespace TangleB

namespace RibbonCat

/-- The word of a dip: a cup of sign `s` on the left of the strands of `w`, whose right leg then
passes the strands of `w`. -/
def dipSlabs (p s : Bool) (l w r : List Bool) : List (Slab sig) :=
  ⟨l, Gen.cup (S := sig) s, w ++ r⟩ :: strandPass p (!s) (l ++ [s]) w r

/-- The word of a dip is a path from the word of the passive strands to the word with the two
legs of the dip on the two sides of `w`. -/
theorem isPath_dipSlabs (p s : Bool) (l w r : List Bool) :
    IsPath (S := sig) (l ++ (w ++ r)) (dipSlabs p s l w r) (l ++ s :: (w ++ (!s) :: r)) := by
  refine ⟨rfl, ?_⟩
  exact isPath_cast (isPath_strandPass p (!s) (l ++ [s]) w r)
    (by simp [Slab.tgt, Gen.cod]) (by simp)

end RibbonCat

end TangleB

namespace FramedTangleB

open TangleB

variable {a c : ℕ}

/-- `T.IsLowDip Lc cable Rc x₀ r ρ c₀ e σ`: the framed tangle `T` has a dip in its bottom collar.
Below the height `dipHeight c₀ r (15 * r / 32)` the oriented image of `T` consists of

* the vertical strands of the plane `y = 0` over the positions of the lists `Lc`, `cable` and
  `Rc`, each directed downwards exactly when its entry has the second component `true`;
* the dip `dipCurve x₀ r ρ c₀ σ` over `|x - (x₀ - r / 4)| ≤ 15 * r / 32`, run in the direction
  of the sign `e` of the `x`-axis;

and the framing of `T` is `(0, -1, 0)` there. The positions increase along the three lists; those
of `cable` lie within `r / 16` of `x₀`, those of `Lc` on the left of `x₀ - 3 * r / 4` and those
of `Rc` on the right of `x₀ + r / 4`. The sign `σ` is the side of the plane `y = 0` on which the
dip passes the cable. -/
structure IsLowDip (T : FramedTangleB a c) (Lc cable Rc : List (ℝ × Bool))
    (x₀ r ρ c₀ e σ : ℝ) : Prop where
  r_pos : 0 < r
  ρ_pos : 0 < ρ
  c₀_pos : 0 < c₀
  top_lt : dipHeight c₀ r (15 * r / 32) < T.height
  sign : σ = 1 ∨ σ = -1
  dir : e = 1 ∨ e = -1
  sorted : (Lc ++ cable ++ Rc).Pairwise fun q q' => q.1 < q'.1
  left_lt : ∀ q ∈ Lc, q.1 < x₀ - 3 * r / 4
  cable_mem : ∀ q ∈ cable, |q.1 - x₀| ≤ r / 16
  right_gt : ∀ q ∈ Rc, x₀ + r / 4 < q.1
  mem_iff : ∀ p v : ℝ × ℝ × ℝ, p.2.2 ≤ dipHeight c₀ r (15 * r / 32) →
    ((p, v) ∈ T.toTangleB.orientedCarrier ↔
      (∃ q ∈ Lc ++ cable ++ Rc, p.1 = q.1 ∧ p.2.1 = 0 ∧ 0 ≤ p.2.2 ∧ v.1 = 0 ∧ v.2.1 = 0 ∧
        if q.2 then v.2.2 < 0 else 0 < v.2.2) ∨
      ∃ s : ℝ, |s - (x₀ - r / 4)| ≤ 15 * r / 32 ∧ ∃ k : ℝ, 0 < k ∧
        p = dipCurve x₀ r ρ c₀ σ s ∧ v = k • e • deriv (dipCurve x₀ r ρ c₀ σ) s)
  flat : ∀ q ∈ T.framing, q.1.2.2 ≤ dipHeight c₀ r (15 * r / 32) → q.2 = (0, -1, 0)

end FramedTangleB
