import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Bending
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PlanarMatchingCount
import Canon.Skein.Spider.TemperleyLieb

/-!
# Crossingless matchings of the points of an interval and of one side of a strip

The official crossingless matchings `Spider.CrossinglessMatching n` pair the numbers `0, …, n - 1`.
The proofs on Temperley–Lieb diagrams also use pairings of the natural numbers between `a` and `b`,
and planar matchings of a strip.  The former are the official matchings of `b - a` points, shifted
by `a`; planar matchings of a strip with all points on top are the official matchings, read from
left to right, and the nested cups are the official rainbow.

## Main results

* `Published3.Links.exists_equiv_intervalPairing`: pairings of an interval.
* `Published3.Links.exists_equiv_nestedCup`: matchings of the top of a strip and nested cups.
-/

namespace Published3.Links

open Spider Canon.PlanarMatching

/-- **Pairings of an interval.**  The crossingless pairings of the natural numbers from `a` up to,
and excluding, `b` are the official crossingless matchings of `b - a` points: the partner of the
`i`-th point corresponds to the partner of `a + i`. -/
theorem exists_equiv_intervalPairing (a b : ℕ) :
    ∃ e : IntervalPairing a b ≃ CrossinglessMatching (b - a),
      ∀ p i, p.toFun (a + i) = a + (e p).partner i := by
  let f (p : IntervalPairing a b) : CrossinglessMatching (b - a) :=
    { partner := fun i => ⟨p.toFun (a + i) - a, by
        have := p.apply_mem (a + i) (by omega) (by omega)
        omega⟩
      involutive := fun i => by
        have := p.apply_mem (a + i) (by omega) (by omega)
        have h := p.apply_apply (a + i)
        refine Fin.ext ?_
        simp only [show a + (p.toFun (a + i) - a) = p.toFun (a + i) by omega, h]
        omega
      ne_self := fun i h => by
        have := p.apply_mem (a + i) (by omega) (by omega)
        have := Fin.ext_iff.1 h
        simp only at this
        omega
      noncrossing := fun i j h => by
        have := p.apply_mem (a + i) (by omega) (by omega)
        have := p.apply_mem (a + j) (by omega) (by omega)
        refine p.noncrossing (a + i) (a + j) ?_
        simp only [Fin.lt_def] at h
        omega }
  let g (m : CrossinglessMatching (b - a)) : IntervalPairing a b :=
    { toFun := fun x => if h : a ≤ x ∧ x < b then a + m.partner ⟨x - a, by omega⟩ else x
      apply_outside := fun x hx => dif_neg (by omega)
      apply_mem := fun x h₁ h₂ => by
        have := m.ne_self ⟨x - a, by omega⟩
        rw [dif_pos ⟨h₁, h₂⟩]
        simp only [ne_eq, Fin.ext_iff] at this
        omega
      apply_apply := fun x => by
        by_cases h : a ≤ x ∧ x < b
        · have := m.involutive ⟨x - a, by omega⟩
          rw [dif_pos h, dif_pos (by omega)]
          simp only [Nat.add_sub_cancel_left, Fin.eta, this]
          omega
        · rw [dif_neg h, dif_neg h]
      noncrossing := fun x y => by
        by_cases hx : a ≤ x ∧ x < b <;> by_cases hy : a ≤ y ∧ y < b
        · have := m.noncrossing ⟨x - a, by omega⟩ ⟨y - a, by omega⟩
          rw [dif_pos hx, dif_pos hy]
          simp only [Fin.lt_def] at this
          omega
        · rw [dif_pos hx, dif_neg hy]
          omega
        all_goals rw [dif_neg hx]; omega }
  have hf (p : IntervalPairing a b) (i : Fin (b - a)) : p.toFun (a + i) = a + (f p).partner i := by
    have := p.apply_mem (a + i) (by omega) (by omega)
    simp only [f]
    omega
  refine ⟨⟨f, g, fun p => IntervalPairing.ext' fun x => ?_, fun m => ?_⟩, hf⟩
  · by_cases h : a ≤ x ∧ x < b
    · have := hf p ⟨x - a, by omega⟩
      simp only [g, dif_pos h, ← this, Nat.add_sub_cancel' h.1]
    · simp only [g, dif_neg h, p.apply_outside x (by omega)]
  · refine CrossinglessMatching.ext (funext fun i => Fin.ext ?_)
    have h : (g m).toFun (a + i) = a + m.partner i := by
      simp only [g, dif_pos (show a ≤ a + (i : ℕ) ∧ a + (i : ℕ) < b by omega),
        Nat.add_sub_cancel_left, Fin.eta]
    have := hf (g m) i
    omega

/-- **Nested cups.**  Planar matchings of a strip with `n` points on top and none at the bottom are
the official crossingless matchings of `n` points, with the same partners, and `k` nested cups are
the official rainbow. -/
theorem exists_equiv_nestedCup :
    ∃ e : ∀ n, Canon.PlanarMatching 0 n ≃ CrossinglessMatching n,
      (∀ (n : ℕ) (D : Canon.PlanarMatching 0 n) (i : Fin n),
        D.partner (.inr i) = .inr ((e n D).partner i)) ∧
        ∀ k, e (k + k) (nestedCup k) = CrossinglessMatching.rainbow k := by
  have hne {n : ℕ} (D : Canon.PlanarMatching 0 n) (i : Fin n) :
      ∃ j, D.partner (.inr i) = .inr j := by
    rcases h : D.partner (.inr i) with j | j
    exacts [j.elim0, ⟨j, rfl⟩]
  choose p hp using @hne
  let f {n : ℕ} (D : Canon.PlanarMatching 0 n) : CrossinglessMatching n :=
    { partner := p D
      involutive := fun i => Sum.inr_injective (by rw [← hp, ← hp, D.partner_partner])
      ne_self := fun i h => D.partner_ne (.inr i) (by rw [hp, h])
      noncrossing := fun i j h => by
        have := D.noncrossing (.inr (p D j)) (.inr (p D i))
        rw [← hp, ← hp, D.partner_partner, D.partner_partner, hp, hp] at this
        simp only [boundaryPosition_inr, Fin.lt_def] at this h
        omega }
  let g {n : ℕ} (m : CrossinglessMatching n) : Canon.PlanarMatching 0 n :=
    { partner := Sum.map id m.partner
      partner_involutive := by
        rintro (i | i)
        exacts [i.elim0, congrArg Sum.inr (m.involutive i)]
      partner_ne := by
        rintro (i | i)
        exacts [i.elim0, fun h => m.ne_self i (Sum.inr_injective h)]
      noncrossing := by
        rintro (i | i) (j | j)
        iterate 3 first | exact i.elim0 | exact j.elim0
        have := m.noncrossing (m.partner j) (m.partner i)
        simp only [m.involutive _, Fin.lt_def] at this
        simp only [Sum.map_inr, boundaryPosition_inr]
        omega }
  refine ⟨fun n => ⟨f, g, fun D => ?_, fun m => ?_⟩, fun n D i => hp D i, fun k => ?_⟩
  · refine Canon.PlanarMatching.ext (funext ?_)
    rintro (i | i)
    exacts [i.elim0, (hp D i).symm]
  · exact CrossinglessMatching.ext (funext fun i => Sum.inr_injective (hp (g m) i).symm)
  · exact CrossinglessMatching.ext (funext fun i => Sum.inr_injective (hp (nestedCup k) i).symm)

end Published3.Links
