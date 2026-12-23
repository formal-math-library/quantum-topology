/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Classical.SeparatedOrder
import Canon.Lemmas.QuantumTrace.Lead.ArcExchange
import Canon.Lemmas.QuantumTrace.Lead.PieceEx

/-!
# The exchange of two consecutive ends of a separated family of vertical arcs at `r² = 1`

Let a family of vertical bands over regular arcs of a smooth triangle be a stated tangle which
is separated (`Skein.IsSeparatedArcs`): the arcs are simple and may cross each other, two arcs
which meet being wholly separated in height.  Let `a`, `b` be two of its ends at different
points of one boundary component, transversal to the boundary and consecutive in height.  If
`r² = 1`, the class of the stated tangle in the stated skein module does not change when the
heights are replaced by any heights which are separated in the same way and order the ends as
the given ones do after the exchange of `a` and `b`, whatever the states of the ends: the states
stay with the strands.  At `r² = 1` the four height exchange relations
(`Skein.StatedSkein.exists_endStrands_of_endStrandsNeg`) have the coefficient `1` and no
correction term.

The proof follows the exchange for pairwise disjoint arcs and equal states
(`Canon/Lemmas/QuantumTrace/Lead/SwapExchange.lean`, `ArcExchange.lean`).  The two ends have a
swap chart (`Skein.exists_isSwapChart_of_ne`), and the given heights and the heights after the
exchange are replaced by heights in normal form (`Skein.EndSwap.swapHeight`) with the descent at
`b`, respectively at `a`.  Since arcs which meet have to stay wholly separated, the values of
the two normal forms at the ends come from one function of the ends
(`Skein.EndSwap.exists_normalValues`): a positive combination of the given heights and of the
heights after the exchange which vanishes at `a` and at `b`; it increases along every constraint
of both families.

## Main statements

* `Skein.exists_isSwapChart_of_ne`: two ends at different points of a side have a swap chart.
* `Skein.EndSwap.exists_normalValues`: the values of the ends in the two normal forms.
* `Skein.StatedSkein.mk_verticalBand_exchange_of_isSeparatedArcs`: the exchange.
-/

open scoped Manifold ContDiff Topology
open Set Surface

noncomputable section

namespace Skein

open KRel (fromEnd)

section Chart

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*}

/-- **Two ends of arcs of a smooth triangle at different points of one boundary component,
transversal to the boundary, have a swap chart**, one of them at the point `(0, -1)` and the
other at `(0, 1)`.  The arcs may cross each other. -/
theorem exists_isSwapChart_of_ne [Subsingleton F]
    {o : Manifold.Orientation (𝓡∂ 2) S} {lam : Surface.IdealTriangulation S F E}
    (hlam : lam.IsSmooth (𝓡∂ 2) o) (f : F) (hf : Function.Injective (lam.side f)) {m : ℕ}
    {γ : Fin m → ℝ → S} (hγ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ j) (Icc 0 1))
    (hbd : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (γ j t ∈ (𝓡∂ 2).boundary S ↔ t = 0 ∨ t = 1))
    {a b : Fin m × Bool} (hne : γ a.1 (endParam a.2) ≠ γ b.1 (endParam b.2))
    (hcomp : connectedComponentIn ((𝓡∂ 2).boundary S) (γ a.1 (endParam a.2)) =
      connectedComponentIn ((𝓡∂ 2).boundary S) (γ b.1 (endParam b.2)))
    (hta : IsTransverseEnd (γ a.1) (endParam a.2))
    (htb : IsTransverseEnd (γ b.1) (endParam b.2)) :
    ∃ (ψ : EuclideanHalfSpace 2 → S) (ca cb : ℝ),
      IsSwapChart o γ a b ψ ca cb ∨ IsSwapChart o γ b a ψ cb ca := by
  have hend : ∀ e : Bool, endParam e ∈ Icc (0 : ℝ) 1 := fun e => by
    cases e <;> simp [endParam]
  have hAb : γ a.1 (endParam a.2) ∈ (𝓡∂ 2).boundary S :=
    (hbd a.1 _ (hend a.2)).2 (endParam_mem a.2)
  -- both ends lie on the side `0` of a rotated triangulation
  obtain ⟨lam', hlam', hf', ha, hb⟩ := exists_isSmooth_mem_edgeSet_side_zero hlam f hf hAb hcomp
  obtain ⟨par, pl, hpl, hplx, hside⟩ := hlam'.exists_isPlaneChart f hf'
  -- the two ends are different points of the side
  have hne' : pl (γ a.1 (endParam a.2)) 0 ≠ pl (γ b.1 (endParam b.2)) 0 := by
    intro h0
    have h1 : pl (γ a.1 (endParam a.2)) 1 = pl (γ b.1 (endParam b.2)) 1 :=
      (((hside 0 _).1 ha).2 : pl (γ a.1 (endParam a.2)) 1 = 0).trans
        (((hside 0 _).1 hb).2 : pl (γ b.1 (endParam b.2)) 1 = 0).symm
    have h2 : pl (γ a.1 (endParam a.2)) = pl (γ b.1 (endParam b.2)) := by
      ext i
      fin_cases i
      · exact h0
      · exact h1
    exact hne (by rw [← hpl.par_pl (γ a.1 (endParam a.2)), h2, hpl.par_pl])
  rcases lt_or_gt_of_ne hne' with h | h
  · obtain ⟨ψ, cb, ca, hψ⟩ :=
      exists_isSwapChart_of_lt hlam' f hf' hγ hbd hb ha htb hta hpl hplx hside h
    exact ⟨ψ, ca, cb, Or.inr hψ⟩
  · obtain ⟨ψ, ca, cb, hψ⟩ :=
      exists_isSwapChart_of_lt hlam' f hf' hγ hbd ha hb hta htb hpl hplx hside h
    exact ⟨ψ, ca, cb, Or.inl hψ⟩

end Chart

namespace EndSwap

/-- The heights of the ends in a normal form: let the values `g` vanish at the two points `u` and
`v` and increase by at least `4` along the order `y` of the points of every component, except
from `v` to `u`, the point `v` lying below `u`.  Then the values `g`, with `1` in place of `0`
at `u`, order the points of every component as `y` does, and two different points of one
component get values further apart than `1 / 2`. -/
theorem normalValues_order {P K : Type*} [DecidableEq P] (κ : P → K) (y g : P → ℝ) {u v : P}
    (hgu : g u = 0) (hgv : g v = 0) (hvu : y v < y u)
    (htot : ∀ p q, p ≠ q → κ p = κ q → y p < y q ∨ y q < y p)
    (hg : ∀ p q, κ p = κ q → y p < y q → ¬(p = v ∧ q = u) → g p + 4 ≤ g q) :
    (∀ p q, κ p = κ q →
      (y p < y q ↔ (if p = u then 1 else g p) < (if q = u then (1 : ℝ) else g q))) ∧
    ∀ p q, p ≠ q → κ p = κ q →
      1 / 2 < |(if p = u then 1 else g p) - (if q = u then (1 : ℝ) else g q)| := by
  have hne : v ≠ u := fun e => by rw [e] at hvu; exact lt_irrefl _ hvu
  have key : ∀ p q, κ p = κ q → y p < y q →
      (if p = u then 1 else g p) + 1 ≤ (if q = u then (1 : ℝ) else g q) := by
    intro p q hpq hlt
    by_cases hc : p = v ∧ q = u
    · rw [hc.1, hc.2, if_neg hne, if_pos rfl, hgv]
      norm_num
    · have h4 := hg p q hpq hlt hc
      have h1 : (if p = u then 1 else g p) ≤ g p + 1 := by
        by_cases hp : p = u
        · rw [if_pos hp, hp, hgu]
          norm_num
        · rw [if_neg hp]
          linarith
      have h2 : g q ≤ (if q = u then (1 : ℝ) else g q) := by
        by_cases hq : q = u
        · rw [if_pos hq, hq, hgu]
          norm_num
        · rw [if_neg hq]
      linarith
  refine ⟨fun p q hpq => ⟨fun hlt => by linarith [key p q hpq hlt], fun hlt => ?_⟩,
    fun p q hne' hpq => ?_⟩
  · by_contra hcon
    by_cases hpq' : p = q
    · rw [hpq'] at hlt
      exact lt_irrefl _ hlt
    · rcases htot p q hpq' hpq with h1 | h1
      · exact hcon h1
      · linarith [key q p hpq.symm h1]
  · rcases htot p q hne' hpq with h1 | h1
    · rw [abs_sub_comm]
      exact lt_of_lt_of_le (by linarith [key p q hpq h1]) (le_abs_self _)
    · exact lt_of_lt_of_le (by linarith [key q p hpq.symm h1]) (le_abs_self _)

/-- **Values of the ends for the two normal forms of a separated family.**  Let the points `p`
(the ends of the arcs `arc p`) lie on the components `κ p`, with heights `x p` and, after the
exchange of the two points `a` and `b`, heights `x' p`: `a` lies below `b` for `x`, with no
point of their component in between, `x'` orders the points of every component as `x` does after
the exchange of `a` and `b`, and both `x` and `x'` increase from the ends of an arc to the ends
of every arc above it for the relation `below`.  Then there are values `g`, vanishing at `a` and
at `b`, larger than `13 / 4` in absolute value at the other points of the component of `a`,
increasing by at least `4` from the ends of an arc to the ends of every arc above it, such that

* the values `g`, with `1` at `b`, order the points of every component as `x` does, and
* the values `g`, with `1` at `a`, order the points of every component as `x'` does,

different points of one component getting values further apart than `1 / 2` in both cases.  The
values are a positive combination of `x` and `x'`, which increases along every constraint of
both. -/
theorem exists_normalValues {P K J : Type*} [Finite P] [DecidableEq P] (κ : P → K) (arc : P → J)
    (below : J → J → Prop) (x x' : P → ℝ) {a b : P} (hlt : x a < x b) (hcomp : κ a = κ b)
    (hinj : ∀ p q, p ≠ q → κ p = κ q → x p ≠ x q)
    (hcons : ∀ c, κ c = κ a → ¬(x a < x c ∧ x c < x b))
    (hord : ∀ p q, κ p = κ q →
      (x p < x q ↔ x' (Equiv.swap a b p) < x' (Equiv.swap a b q)))
    (hb : ∀ p q, below (arc p) (arc q) → x p < x q)
    (hb' : ∀ p q, below (arc p) (arc q) → x' p < x' q) :
    ∃ g : P → ℝ, g a = 0 ∧ g b = 0 ∧
      (∀ p, p ≠ a → p ≠ b → κ p = κ a → 13 / 4 < |g p|) ∧
      (∀ p q, below (arc p) (arc q) → g p + 4 ≤ g q) ∧
      (∀ p q, κ p = κ q →
        (x p < x q ↔ (if p = b then 1 else g p) < (if q = b then (1 : ℝ) else g q))) ∧
      (∀ p q, p ≠ q → κ p = κ q →
        1 / 2 < |(if p = b then 1 else g p) - (if q = b then (1 : ℝ) else g q)|) ∧
      (∀ p q, κ p = κ q →
        (x' p < x' q ↔ (if p = a then 1 else g p) < (if q = a then (1 : ℝ) else g q))) ∧
      ∀ p q, p ≠ q → κ p = κ q →
        1 / 2 < |(if p = a then 1 else g p) - (if q = a then (1 : ℝ) else g q)| := by
  have hab : a ≠ b := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
  have hlt' : x' b < x' a := by
    have := (hord a b hcomp).1 hlt
    rwa [Equiv.swap_apply_left, Equiv.swap_apply_right] at this
  -- the order of a component for `x`
  have htot : ∀ p q, p ≠ q → κ p = κ q → x p < x q ∨ x q < x p := fun p q hpq hc =>
    lt_or_gt_of_ne (hinj p q hpq hc)
  -- the points of the component of `a` lie below `a` or above `b`
  have hout : ∀ p, p ≠ a → p ≠ b → κ p = κ a → x p < x a ∨ x b < x p := by
    intro p hpa hpb hp
    rcases htot p a hpa hp with h1 | h1
    · exact Or.inl h1
    · rcases htot p b hpb (hp.trans hcomp) with h2 | h2
      · exact absurd ⟨h1, h2⟩ (hcons p hp)
      · exact Or.inr h2
  -- `x'` orders the points of a component as `x` does, except for `a` and `b`
  have hxx' : ∀ p q, κ p = κ q → x p < x q → ¬(p = a ∧ q = b) → x' p < x' q := by
    intro p q hpq hpq' hc
    have hne : p ≠ q := fun e => by rw [e] at hpq'; exact lt_irrefl _ hpq'
    by_cases hpa : p = a
    · subst hpa
      have hqb : q ≠ b := fun e => hc ⟨rfl, e⟩
      have hqa : q ≠ p := fun e => hne e.symm
      have h1 : x b < x q := by
        rcases hout q hqa hqb hpq.symm with h | h
        · exact absurd hpq' (not_lt.2 h.le)
        · exact h
      have := (hord b q (hcomp.symm.trans hpq)).1 h1
      rwa [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hqa hqb] at this
    by_cases hpb : p = b
    · subst hpb
      have hqa : q ≠ a := fun e => by
        rw [e] at hpq'
        exact lt_irrefl _ (hpq'.trans hlt)
      have hqb : q ≠ p := fun e => hne e.symm
      have := (hord a q (hcomp.trans hpq)).1 (hlt.trans hpq')
      rwa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hqa hqb] at this
    by_cases hqa : q = a
    · subst hqa
      have := (hord p b (hpq.trans hcomp)).1 (hpq'.trans hlt)
      rwa [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hpa hpb] at this
    by_cases hqb : q = b
    · subst hqb
      have h1 : x p < x a := by
        rcases hout p hpa hpb (hpq.trans hcomp.symm) with h | h
        · exact h
        · exact absurd hpq' (not_lt.2 h.le)
      have := (hord p a (hpq.trans hcomp.symm)).1 h1
      rwa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hpa hpb] at this
    have := (hord p q hpq).1 hpq'
    rwa [Equiv.swap_apply_of_ne_of_ne hpa hpb, Equiv.swap_apply_of_ne_of_ne hqa hqb] at this
  -- the order of a component for `x'`
  have htot' : ∀ p q, p ≠ q → κ p = κ q → x' p < x' q ∨ x' q < x' p := by
    intro p q hne hpq
    rcases htot p q hne hpq with h1 | h1
    · by_cases hc : p = a ∧ q = b
      · rw [hc.1, hc.2]
        exact Or.inr hlt'
      · exact Or.inl (hxx' p q hpq h1 hc)
    · by_cases hc : q = a ∧ p = b
      · rw [hc.1, hc.2]
        exact Or.inl hlt'
      · exact Or.inr (hxx' q p hpq.symm h1 hc)
  -- the combination of the two heights which vanishes at `a` and at `b`
  set g₀ : P → ℝ := fun p => (x' a - x' b) * (x p - x a) + (x b - x a) * (x' p - x' a) with hg₀
  have hg₀a : g₀ a = 0 := by simp only [hg₀]; ring
  have hg₀b : g₀ b = 0 := by simp only [hg₀]; ring
  have hmono : ∀ p q, x p < x q → x' p < x' q → g₀ p < g₀ q := by
    intro p q h1 h2
    simp only [hg₀]
    nlinarith [mul_pos (sub_pos.2 hlt') (sub_pos.2 h1), mul_pos (sub_pos.2 hlt) (sub_pos.2 h2)]
  obtain ⟨ε, hε, hgap⟩ := exists_pos_forall_le_abs_sub g₀
    (fun p q => (κ p = κ q ∧ x p < x q ∧ ¬(p = a ∧ q = b)) ∨ below (arc p) (arc q))
    (fun p q hpq => by
      rcases hpq with ⟨h1, h2, h3⟩ | h
      · exact (hmono p q h2 (hxx' p q h1 h2 h3)).ne
      · exact (hmono p q (hb p q h) (hb' p q h)).ne)
  have hstep : ∀ p q, ((κ p = κ q ∧ x p < x q ∧ ¬(p = a ∧ q = b)) ∨ below (arc p) (arc q)) →
      4 / ε * g₀ p + 4 ≤ 4 / ε * g₀ q := by
    intro p q hpq
    have h1 : g₀ p < g₀ q := by
      rcases hpq with ⟨h1, h2, h3⟩ | h
      · exact hmono p q h2 (hxx' p q h1 h2 h3)
      · exact hmono p q (hb p q h) (hb' p q h)
    have h2 := hgap p q hpq
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 h1)] at h2
    have h3 : 4 / ε * ε = 4 := by field_simp
    have h4 : 4 / ε * ε ≤ 4 / ε * (g₀ q - g₀ p) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have hord₁ := normalValues_order κ x (fun p => 4 / ε * g₀ p) (u := b) (v := a)
    (by simp only [hg₀b, mul_zero]) (by simp only [hg₀a, mul_zero]) hlt htot
    fun p q hpq h1 hc => hstep p q (Or.inl ⟨hpq, h1, hc⟩)
  have hord₂ := normalValues_order κ x' (fun p => 4 / ε * g₀ p) (u := a) (v := b)
    (by simp only [hg₀a, mul_zero]) (by simp only [hg₀b, mul_zero]) hlt' htot'
    fun p q hpq h1 hc => by
      have hne : p ≠ q := fun e => by rw [e] at h1; exact lt_irrefl _ h1
      rcases htot p q hne hpq with h2 | h2
      · by_cases hc' : p = a ∧ q = b
        · rw [hc'.1, hc'.2] at h1
          exact absurd h1 (not_lt.2 hlt'.le)
        · exact hstep p q (Or.inl ⟨hpq, h2, hc'⟩)
      · by_cases hc' : q = a ∧ p = b
        · exact absurd ⟨hc'.2, hc'.1⟩ hc
        · exact absurd h1 (not_lt.2 (hxx' q p hpq.symm h2 hc').le)
  refine ⟨fun p => 4 / ε * g₀ p, by simp only [hg₀a, mul_zero], by simp only [hg₀b, mul_zero],
    fun p hpa hpb hp => ?_, fun p q h => hstep p q (Or.inr h), hord₁.1, hord₁.2, hord₂.1,
    hord₂.2⟩
  rcases hout p hpa hpb hp with h1 | h1
  · have := hstep p a (Or.inl ⟨hp, h1, fun hc => hpa hc.1⟩)
    rw [hg₀a, mul_zero] at this
    rw [lt_abs]
    right
    linarith
  · have := hstep b p (Or.inl ⟨hcomp.symm.trans hp.symm, h1, fun hc => hab hc.1.symm⟩)
    rw [hg₀b, mul_zero] at this
    rw [lt_abs]
    left
    linarith


variable {m : ℕ}

/-- The heights in normal form stay between the two values of `g` at the ends of the arc, up to
the height `1` of the descent. -/
theorem swapHeight_mem_Icc (g : Fin m × Bool → ℝ) (u : Fin m × Bool) (c : ℝ) (j : Fin m)
    (t : ℝ) :
    swapHeight g u c j t ∈
      Icc (min (g (j, false)) (g (j, true))) (max (g (j, false)) (g (j, true)) + 1) := by
  have hs0 := Real.smoothTransition.nonneg (3 * t - 1)
  have hs1 := Real.smoothTransition.le_one (3 * t - 1)
  have hb0 : 0 ≤ (if u.1 = j then Real.smoothTransition (1 - fromEnd u.2 t / c) else 0) := by
    split_ifs
    · exact Real.smoothTransition.nonneg _
    · exact le_rfl
  have hb1 : (if u.1 = j then Real.smoothTransition (1 - fromEnd u.2 t / c) else 0) ≤ 1 := by
    split_ifs
    · exact Real.smoothTransition.le_one _
    · exact zero_le_one
  rw [swapHeight, endFlatHeight]
  constructor
  · rcases le_total (g (j, false)) (g (j, true)) with hle | hle
    · rw [min_eq_left hle]
      nlinarith [mul_nonneg (sub_nonneg.2 hle) hs0]
    · rw [min_eq_right hle]
      nlinarith [mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 hs1)]
  · rcases le_total (g (j, false)) (g (j, true)) with hle | hle
    · rw [max_eq_right hle]
      nlinarith [mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 hs1)]
    · rw [max_eq_left hle]
      nlinarith [mul_nonneg (sub_nonneg.2 hle) hs0]

end EndSwap

open EndSwap

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- **The exchange of two consecutive ends of a separated family in a swap chart, at `r² = 1`.**
Let the vertical bands over the regular arcs `γ` with the heights `η` and the half-width `ρ`,
and with the heights `η'` and the half-width `ρ'`, be stated tangles, both families being
separated along the same relation `below`, and let `ψ` be a swap chart of two ends `a` (at the
boundary point `(0, -1)`) and `b` (at `(0, 1)`), `a` below `b` for `η` with no end of their
boundary component between them.  If `η'` orders the ends of every boundary component as `η`
does after the exchange of `a` and `b`, and `r² = 1`, then the two stated tangles have the same
class in the stated skein module, for every state. -/
theorem StatedSkein.mk_verticalBand_exchange_of_isSwapChart_of_isSeparatedArcs [T2Space S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*) [CommRing R] (r : Rˣ) (hr : r ^ 2 = 1)
    {m : ℕ} {γ : Fin m → ℝ → S} {η η' : Fin m → ℝ → ℝ} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (hγ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ j) (Icc 0 1))
    (hγ' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ j) (Icc 0 1) t ≠ 0)
    (hη : ∀ j, ContDiffOn ℝ ∞ (η j) (Icc 0 1)) (hη' : ∀ j, ContDiffOn ℝ ∞ (η' j) (Icc 0 1))
    {below : Fin m → Fin m → Prop}
    (hsep : IsSeparatedArcs γ η ρ below) (hsep' : IsSeparatedArcs γ η' ρ' below)
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      fun j => verticalBand (γ j) (η j) ρ)
    (h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      fun j => verticalBand (γ j) (η' j) ρ')
    (σ : Fin m → Bool → ℤˣ) {a b : Fin m × Bool} (hab : a ≠ b)
    {ψ : EuclideanHalfSpace 2 → S} {ca cb : ℝ} (hψ : IsSwapChart o γ a b ψ ca cb)
    (hlt : η a.1 (endParam a.2) < η b.1 (endParam b.2))
    (hcons : ∀ c : Fin m × Bool,
      connectedComponentIn ((𝓡∂ 2).boundary S) (γ c.1 (endParam c.2)) =
        connectedComponentIn ((𝓡∂ 2).boundary S) (γ a.1 (endParam a.2)) →
      ¬(η a.1 (endParam a.2) < η c.1 (endParam c.2) ∧
        η c.1 (endParam c.2) < η b.1 (endParam b.2)))
    (hord : ∀ p q : Fin m × Bool,
      connectedComponentIn ((𝓡∂ 2).boundary S) (γ p.1 (endParam p.2)) =
        connectedComponentIn ((𝓡∂ 2).boundary S) (γ q.1 (endParam q.2)) →
      (η p.1 (endParam p.2) < η q.1 (endParam q.2) ↔
        η' (Equiv.swap a b p).1 (endParam (Equiv.swap a b p).2) <
          η' (Equiv.swap a b q).1 (endParam (Equiv.swap a b q).2))) :
    StatedSkein.mk o R r (StatedTangle.ofParam h σ) =
      StatedSkein.mk o R r (StatedTangle.ofParam h' σ) := by
  classical
  have hbd : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (γ j t ∈ (𝓡∂ 2).boundary S ↔ t = 0 ∨ t = 1) :=
    fun j t ht => h.verticalBand_mem_boundary_iff j ht
  have hX : ∀ p : Fin m × Bool, γ p.1 (endParam p.2) ∈ (𝓡∂ 2).boundary S :=
    h.verticalBand_end_mem
  have h03 : (0 : ℝ) ∈ Icc (0 : ℝ) 3 := ⟨le_rfl, by norm_num⟩
  have hendI : ∀ e : Bool, endParam e ∈ Icc (0 : ℝ) 1 := fun e => by
    cases e <;> simp [endParam]
  -- the two ends lie on the boundary component of the chart
  have hca : connectedComponentIn ((𝓡∂ 2).boundary S) (γ a.1 (endParam a.2)) =
      connectedComponentIn ((𝓡∂ 2).boundary S) (ψ 0) := by
    have := hψ.isOrientedHalfDisc.connectedComponentIn_eq (-1)
    rwa [hψ.left 0 h03, mul_zero, KRel.fromEnd_zero] at this
  have hcb : connectedComponentIn ((𝓡∂ 2).boundary S) (γ b.1 (endParam b.2)) =
      connectedComponentIn ((𝓡∂ 2).boundary S) (ψ 0) := by
    have := hψ.isOrientedHalfDisc.connectedComponentIn_eq 1
    rwa [hψ.right 0 h03, mul_zero, KRel.fromEnd_zero] at this
  have hcomp : connectedComponentIn ((𝓡∂ 2).boundary S) (γ a.1 (endParam a.2)) =
      connectedComponentIn ((𝓡∂ 2).boundary S) (γ b.1 (endParam b.2)) := hca.trans hcb.symm
  -- the values of the ends in the two normal forms
  obtain ⟨g, hga, hgb, hgfar, hgbelow, hO₁, hG₁, hO₂, hG₂⟩ := exists_normalValues
    (fun p : Fin m × Bool => connectedComponentIn ((𝓡∂ 2).boundary S) (γ p.1 (endParam p.2)))
    (fun p : Fin m × Bool => p.1) below
    (fun p : Fin m × Bool => η p.1 (endParam p.2))
    (fun p : Fin m × Bool => η' p.1 (endParam p.2)) hlt hcomp
    (fun p q hpq hc e => by
      have := h.two_mul_lt_abs_sub_of_verticalBand hρ hpq hc
      rw [e, sub_self, abs_zero] at this
      linarith)
    hcons hord
    (fun p q hpq => by
      have := hsep.add_lt _ _ hpq _ (hendI p.2) _ (hendI q.2)
      linarith)
    (fun p q hpq => by
      have := hsep'.add_lt _ _ hpq _ (hendI p.2) _ (hendI q.2)
      linarith)
  have hB : IsSwapBox γ ψ b a 1 (-1) cb ca g :=
    isSwapBox_of_isSwapChart hψ hab hga hgb hgfar
  -- the heights of the ends in the two normal forms
  have hH₁ : ∀ p : Fin m × Bool,
      swapHeight g b cb p.1 (endParam p.2) = if p = b then 1 else g p := fun p => by
    rw [swapHeight_endParam g hB.pos_left hB.le_left p, hgb, zero_add]
  have hH₂ : ∀ p : Fin m × Bool,
      swapHeight g a ca p.1 (endParam p.2) = if p = a then 1 else g p := fun p => by
    rw [swapHeight_endParam g hB.pos_right hB.le_right p, hga, zero_add]
  have hsmooth : ∀ (u : Fin m × Bool) (c : ℝ) (j : Fin m),
      ContDiffOn ℝ ∞ (swapHeight g u c j) (Icc 0 1) :=
    fun u c j => (contDiff_swapHeight g u c j).contDiffOn
  -- the normal forms are separated along the same relation
  have hsepN : ∀ (u : Fin m × Bool) (c : ℝ),
      IsSeparatedArcs γ (swapHeight g u c) (1 / 4) below := fun u c =>
    ⟨hsep.injOn, hsep.below_or_below, fun j j' hjj' t _ t' _ => by
      have h1 := (swapHeight_mem_Icc g u c j t).2
      have h2 := (swapHeight_mem_Icc g u c j' t').1
      have e1 := hgbelow (j, false) (j', false) hjj'
      have e2 := hgbelow (j, false) (j', true) hjj'
      have e3 := hgbelow (j, true) (j', false) hjj'
      have e4 := hgbelow (j, true) (j', true) hjj'
      have h3 : max (g (j, false)) (g (j, true)) + 4 ≤ min (g (j', false)) (g (j', true)) := by
        rcases max_choice (g (j, false)) (g (j, true)) with hm | hm <;>
          rcases min_choice (g (j', false)) (g (j', true)) with hn | hn <;>
          rw [hm, hn] <;> assumption
      linarith⟩
  -- the two normal forms are stated tangles, isotopic to the given ones
  have h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      (swapBands γ g b cb) :=
    (hsepN b cb).isTangleParam (by norm_num) hγ hγ' (hsmooth b cb) hbd hX
      fun p q hpq hc => by
        rw [hH₁, hH₁]
        linarith [hG₁ p q hpq hc]
  have h₂ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      (swapBands γ g a ca) :=
    (hsepN a ca).isTangleParam (by norm_num) hγ hγ' (hsmooth a ca) hbd hX
      fun p q hpq hc => by
        rw [hH₂, hH₂]
        linarith [hG₂ p q hpq hc]
  have iso₁ : (StatedTangle.ofParam h σ).IsotopicB (StatedTangle.ofParam h₁ σ) :=
    isotopicB_ofParam_verticalBand_of_isSeparatedArcs hρ (by norm_num) hγ hγ' hη (hsmooth b cb)
      hsep (hsepN b cb) h h₁
      (fun p q hc => by
        rw [hH₁, hH₁]
        exact hO₁ p q hc) σ
  have iso₂ : (StatedTangle.ofParam h₂ σ).IsotopicB (StatedTangle.ofParam h' σ) :=
    isotopicB_ofParam_verticalBand_of_isSeparatedArcs (by norm_num) hρ' hγ hγ' (hsmooth a ca) hη'
      (hsepN a ca) hsep' h₂ h'
      (fun p q hc => by
        rw [hH₂, hH₂]
        exact (hO₂ p q hc).symm) σ
  -- the height exchange in the box of the chart
  have hno : NoEndBetween (𝓡∂ 2)
      ((StatedTangle.ofParam h₁ σ).1.1 \ Prod.map ψ id '' standardHalfBall) (ψ 0)
      (Prod.map ψ id '' turnEndLower 1) (Prod.map ψ id '' turnEndUpper 1) :=
    hB.noEndBetween (fun j t ht hm => (hbd j t ht).1 hm) fun p hpb hpa hp =>
      hgfar p hpa hpb (hp.trans hca.symm)
  obtain ⟨P, hP1, hP2, hP⟩ := StatedSkein.exists_endStrands_of_endStrandsNeg o R r
    hψ.isOrientedHalfDisc (f := id) ⟨contDiff_id, fun _ => by simp⟩
    (T := StatedTangle.ofParam h₁ σ) hB.inter_box hno
    ⟨σ b.1 b.2, σ a.1 a.2, hB.bandEnds_eq σ⟩ (hB.disjoint_otherEnds σ)
  -- the result of the exchange is the second normal form: the states stay with the strands
  have hPeq : P (σ a.1 a.2) (σ b.1 b.2) = StatedTangle.ofParam h₂ σ := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · rw [hP1]
      change bandSystemSet (fun i : Fin 0 => i.elim0) (swapBands γ g b cb) \
          Prod.map ψ id '' standardHalfBall ∪ Prod.map ψ id '' (endStrands ∩ standardHalfBall) =
        bandSystemSet (fun i : Fin 0 => i.elim0) (swapBands γ g a ca)
      rw [hB.sdiff_box, ← hB.symm.inter_box, sdiff_union_inter]
    · rw [hP2]
      change _ = bandEnds (swapBands γ g a ca) σ
      rw [hB.symm.bandEnds_eq σ, otherEnds_comm]
  have hT : (StatedTangle.ofParam h₁ σ).1.2 =
      addEnds (otherEnds γ g σ b a) (Prod.map ψ id '' turnEndUpper 1)
        (Prod.map ψ id '' turnEndLower 1) (σ b.1 b.2) (σ a.1 a.2) := by
    change bandEnds (swapBands γ g b cb) σ = _
    rw [hB.bandEnds_eq σ]
  have hq : (((r ^ 2)⁻¹ : Rˣ) : R) = 1 := by rw [hr, inv_one, Units.val_one]
  have hq2 : ((r ^ 2 : Rˣ) : R) = 1 := by rw [hr, Units.val_one]
  have hq6 : ((r ^ 6 : Rˣ) : R) = 1 := by
    have : r ^ 6 = (r ^ 2) ^ 3 := by rw [← pow_mul]
    rw [this, hr, one_pow, Units.val_one]
  have hmain : StatedSkein.mk o R r (StatedTangle.ofParam h₁ σ) =
      StatedSkein.mk o R r (StatedTangle.ofParam h₂ σ) := by
    obtain ⟨hpp, hmm, hmp, hpm⟩ := hP (StatedTangle.ofParam h₁ σ) rfl
    rw [← hPeq]
    rcases Int.units_eq_one_or (σ b.1 b.2) with hb | hb <;>
      rcases Int.units_eq_one_or (σ a.1 a.2) with ha | ha <;> rw [hb, ha] at hT
    · rw [hpp hT, hq, one_smul, ha, hb]
    · rw [hpm hT, hq, hq2, hq6, sub_self, zero_smul, zero_add, one_smul, ha, hb]
    · rw [hmp hT, hq2, one_smul, ha, hb]
    · rw [hmm hT, hq, one_smul, ha, hb]
  rw [StatedSkein.mk_eq_of_isotopic iso₁, hmain, StatedSkein.mk_eq_of_isotopic iso₂]

/-- **The exchange of two consecutive ends of a separated family of vertical arcs in a triangle,
at `r² = 1`.**  Let `γ` be regular arcs of a smooth triangle, and let the vertical bands over
them with the heights `η` and the half-width `ρ`, and with the heights `η'` and the half-width
`ρ'`, be stated tangles which are separated along the same relation `below`: the arcs are
simple, and two arcs which meet are wholly separated in height, in the same order for `η` and
for `η'`.  Let `a`, `b` be two ends at different points of one boundary component, transversal
to the boundary, `a` below `b` for `η` with no end of that component between them, and let `η'`
order the ends of every boundary component as `η` does after the exchange of `a` and `b`.  If
`r² = 1`, the two stated tangles have the same class in the stated skein module, for every
state: the states stay with the strands. -/
theorem StatedSkein.mk_verticalBand_exchange_of_isSeparatedArcs [T2Space S]
    {F E : Type*} [Subsingleton F]
    {o : Manifold.Orientation (𝓡∂ 2) S} {lam : Surface.IdealTriangulation S F E}
    (hlam : lam.IsSmooth (𝓡∂ 2) o) (f : F) (hf : Function.Injective (lam.side f))
    (R : Type*) [CommRing R] (r : Rˣ) (hr : r ^ 2 = 1) {m : ℕ}
    {γ : Fin m → ℝ → S} {η η' : Fin m → ℝ → ℝ} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (hγ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ j) (Icc 0 1))
    (hγ' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ j) (Icc 0 1) t ≠ 0)
    (hη : ∀ j, ContDiffOn ℝ ∞ (η j) (Icc 0 1)) (hη' : ∀ j, ContDiffOn ℝ ∞ (η' j) (Icc 0 1))
    {below : Fin m → Fin m → Prop}
    (hsep : IsSeparatedArcs γ η ρ below) (hsep' : IsSeparatedArcs γ η' ρ' below)
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      fun j => verticalBand (γ j) (η j) ρ)
    (h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      fun j => verticalBand (γ j) (η' j) ρ')
    (σ : Fin m → Bool → ℤˣ) {a b : Fin m × Bool}
    (hne : γ a.1 (endParam a.2) ≠ γ b.1 (endParam b.2))
    (hcomp : connectedComponentIn ((𝓡∂ 2).boundary S) (γ a.1 (endParam a.2)) =
      connectedComponentIn ((𝓡∂ 2).boundary S) (γ b.1 (endParam b.2)))
    (hta : IsTransverseEnd (γ a.1) (endParam a.2))
    (htb : IsTransverseEnd (γ b.1) (endParam b.2))
    (hlt : η a.1 (endParam a.2) < η b.1 (endParam b.2))
    (hcons : ∀ c : Fin m × Bool,
      connectedComponentIn ((𝓡∂ 2).boundary S) (γ c.1 (endParam c.2)) =
        connectedComponentIn ((𝓡∂ 2).boundary S) (γ a.1 (endParam a.2)) →
      ¬(η a.1 (endParam a.2) < η c.1 (endParam c.2) ∧
        η c.1 (endParam c.2) < η b.1 (endParam b.2)))
    (hord : ∀ p q : Fin m × Bool,
      connectedComponentIn ((𝓡∂ 2).boundary S) (γ p.1 (endParam p.2)) =
        connectedComponentIn ((𝓡∂ 2).boundary S) (γ q.1 (endParam q.2)) →
      (η p.1 (endParam p.2) < η q.1 (endParam q.2) ↔
        η' (Equiv.swap a b p).1 (endParam (Equiv.swap a b p).2) <
          η' (Equiv.swap a b q).1 (endParam (Equiv.swap a b q).2))) :
    StatedSkein.mk o R r (StatedTangle.ofParam h σ) =
      StatedSkein.mk o R r (StatedTangle.ofParam h' σ) := by
  have hab : a ≠ b := fun e => hne (by rw [e])
  have hbd : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (γ j t ∈ (𝓡∂ 2).boundary S ↔ t = 0 ∨ t = 1) :=
    fun j t ht => h.verticalBand_mem_boundary_iff j ht
  -- the exchange of `a` and `b`
  have hsw : ∀ p : Fin m × Bool,
      connectedComponentIn ((𝓡∂ 2).boundary S)
          (γ (Equiv.swap a b p).1 (endParam (Equiv.swap a b p).2)) =
        connectedComponentIn ((𝓡∂ 2).boundary S) (γ p.1 (endParam p.2)) := by
    intro p
    by_cases hpa : p = a
    · rw [hpa, Equiv.swap_apply_left, hcomp]
    · by_cases hpb : p = b
      · rw [hpb, Equiv.swap_apply_right, hcomp]
      · rw [Equiv.swap_apply_of_ne_of_ne hpa hpb]
  obtain ⟨ψ, ca, cb, hψ | hψ⟩ := exists_isSwapChart_of_ne hlam f hf hγ hbd hne hcomp hta htb
  · exact StatedSkein.mk_verticalBand_exchange_of_isSwapChart_of_isSeparatedArcs o R r hr hρ hρ'
      hγ hγ' hη hη' hsep hsep' h h' σ hab hψ hlt hcons hord
  · -- the second tangle has `b` below `a`, consecutive, and the first orders the ends as the
    -- second does after the exchange
    have hlt' : η' b.1 (endParam b.2) < η' a.1 (endParam a.2) := by
      have := (hord a b hcomp).1 hlt
      rwa [Equiv.swap_apply_left, Equiv.swap_apply_right] at this
    have hord' : ∀ p q : Fin m × Bool,
        connectedComponentIn ((𝓡∂ 2).boundary S) (γ p.1 (endParam p.2)) =
          connectedComponentIn ((𝓡∂ 2).boundary S) (γ q.1 (endParam q.2)) →
        (η' p.1 (endParam p.2) < η' q.1 (endParam q.2) ↔
          η (Equiv.swap b a p).1 (endParam (Equiv.swap b a p).2) <
            η (Equiv.swap b a q).1 (endParam (Equiv.swap b a q).2)) := by
      intro p q hpq
      have := hord (Equiv.swap a b p) (Equiv.swap a b q) ((hsw p).trans (hpq.trans (hsw q).symm))
      rw [Equiv.swap_apply_self, Equiv.swap_apply_self] at this
      rw [Equiv.swap_comm b a]
      exact this.symm
    have hcons' : ∀ c : Fin m × Bool,
        connectedComponentIn ((𝓡∂ 2).boundary S) (γ c.1 (endParam c.2)) =
          connectedComponentIn ((𝓡∂ 2).boundary S) (γ b.1 (endParam b.2)) →
        ¬(η' b.1 (endParam b.2) < η' c.1 (endParam c.2) ∧
          η' c.1 (endParam c.2) < η' a.1 (endParam a.2)) := by
      rintro c hc ⟨h1, h2⟩
      have hca : connectedComponentIn ((𝓡∂ 2).boundary S) (γ c.1 (endParam c.2)) =
          connectedComponentIn ((𝓡∂ 2).boundary S) (γ a.1 (endParam a.2)) := hc.trans hcomp.symm
      have e1 := (hord' b c hc.symm).1 h1
      have e2 := (hord' c a hca).1 h2
      rw [Equiv.swap_apply_left] at e1
      rw [Equiv.swap_apply_right] at e2
      have hcb : c ≠ b := fun e => by rw [e] at h1; exact lt_irrefl _ h1
      have hcaa : c ≠ a := fun e => by rw [e] at h2; exact lt_irrefl _ h2
      rw [Equiv.swap_apply_of_ne_of_ne hcb hcaa] at e1 e2
      exact hcons c hca ⟨e1, e2⟩
    exact (StatedSkein.mk_verticalBand_exchange_of_isSwapChart_of_isSeparatedArcs o R r hr hρ' hρ
      hγ hγ' hη' hη hsep' hsep h' h σ hab.symm hψ hlt' hcons' hord').symm

end Skein
