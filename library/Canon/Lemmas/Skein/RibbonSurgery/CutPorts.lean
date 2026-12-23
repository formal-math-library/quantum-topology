/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RibbonSurgery.PortLine
import Canon.Lemmas.Skein.RibbonSurgery.TurnRibbon
import Canon.Lemmas.Skein.RibbonSurgery.Window
import Canon.Lemmas.Skein.Wall.Position

/-!
# The four ports of a crossing of a tangle

Let the two ribbons of a crossing of a tangle be lengthwise pieces of two bands of the tangle:
the ribbon along the first axis is the band `ko` at the parameters `so + co * x`, the ribbon
along the second axis is the band `ku` at the parameters `su + cu * y`.  The four ports of the
crossing then have the parameters `so ± 9/4 * co` and `su ± 9/4 * cu`, the strips leave them in
the directions `± co / |co|` and `± cu / |cu|`, and one unit of length of the ribbons is `|co|`,
resp. `|cu|`, on the line of the parameters.  This file proves what the cut of the bands at the
crossing (`Skein.RibbonSurgery.IsRibbonCut`) uses of the geometry of the tangle.

## Main results

* `Skein.RibbonSurgery.sumElim_eq_portRibbon_of_crossing`: near its port each of the four
  strips is the standing ribbon along the half-axis.
* `Skein.RibbonSurgery.portParam_of_crossing`, `Skein.RibbonSurgery.sumElim_portParam_of_crossing`:
  the parameter at the signed distance `r` from the centre on the ribbon through a port, and the
  point of the core of the tangle there.
* `Skein.RibbonSurgery.isPortLine_of_crossing`: the parameters of the two ribbons, read from the
  four ports, form a port line (`Skein.RibbonSurgery.IsPortLine`).
* `Skein.RibbonSurgery.sumElim_mem_image_standardBall_iff`: a point of a band lies in the ball
  of the crossing exactly when its lengthwise parameter is a parameter of one of the two ribbons.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

namespace RibbonSurgery

open KauffmanSphere (axis)
open KRel

variable {n m : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : Set S} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

omit [TopologicalSpace S] in
/-- A ribbon of a crossing which is a lengthwise piece of a band, with the transversal variable
of the band. -/
private theorem sumElim_eq_of_ribbon {k : Fin n ⊕ Fin m} {s₀ c₀ e₀ : ℝ} (he₀ : |e₀| = 1)
    {ρ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hρ : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      s₀ + c₀ * x ∈ coreDom (n := n) (m := m) k ∧
        Sum.elim c a k (s₀ + c₀ * x, e₀ * s) = φ (ρ (x, s)))
    {x : ℝ} (hx : x ∈ Icc (-3 : ℝ) 3) {t : ℝ} (ht : |t| ≤ 1) :
    Sum.elim c a k (s₀ + c₀ * x, t) = φ (ρ (x, e₀ * t)) := by
  have hs : e₀ * t ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_Icc, ← abs_le, abs_mul, he₀, one_mul]
    exact ht
  have h := (hρ x hx (e₀ * t) hs).2
  rwa [← mul_assoc, ← abs_mul_abs_self, he₀, one_mul, one_mul] at h

omit [TopologicalSpace S] in
/-- (A2) **The strips at the ports.**  Near its port each of the four strips is the standing
ribbon along the half-axis: the clause `start` of `IsRibbonCut`. -/
theorem sumElim_eq_portRibbon_of_crossing
    {ko ku : Fin n ⊕ Fin m} {so co eo su cu eu : ℝ} (hco : co ≠ 0) (hcu : cu ≠ 0)
    (heo : |eo| = 1) (heu : |eu| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      so + co * x ∈ coreDom (n := n) (m := m) ko ∧
        Sum.elim c a ko (so + co * x, eo * s) = φ (overRibbon (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      su + cu * y ∈ coreDom (n := n) (m := m) ku ∧
        Sum.elim c a ku (su + cu * y, eu * s) = φ (underRibbon (y, s)))
    (d : Fin 4) (ξ t : ℝ) (hξ : |ξ| ≤ 3 * (![|co|, |cu|, |co|, |cu|] : Fin 4 → ℝ) d / 4)
    (ht : |t| ≤ 1) :
    Sum.elim c a ((![ko, ku, ko, ku] : Fin 4 → Fin n ⊕ Fin m) d)
        ((![so + 9 / 4 * co, su + 9 / 4 * cu, so - 9 / 4 * co, su - 9 / 4 * cu] : Fin 4 → ℝ) d +
          (![co / |co|, cu / |cu|, -(co / |co|), -(cu / |cu|)] : Fin 4 → ℝ) d * ξ, t) =
      φ (portRibbon d (9 / 4 + ξ / (![|co|, |cu|, |co|, |cu|] : Fin 4 → ℝ) d,
        (![eo, eu, eo, eu] : Fin 4 → ℝ) d * t)) := by
  have key : ∀ {c₀ : ℝ}, c₀ ≠ 0 → |ξ| ≤ 3 * |c₀| / 4 →
      -(3 / 4) ≤ ξ / |c₀| ∧ ξ / |c₀| ≤ 3 / 4 := by
    intro c₀ hc₀ h
    have hpos : 0 < |c₀| := abs_pos.2 hc₀
    have h' := abs_le.1 h
    exact ⟨by rw [le_div_iff₀ hpos]; linarith [h'.1], by rw [div_le_iff₀ hpos]; linarith [h'.2]⟩
  fin_cases d
  · have hr := key hco hξ
    have h1 : so + 9 / 4 * co + co / |co| * ξ = so + co * (9 / 4 + ξ / |co|) := by ring
    show Sum.elim c a ko (so + 9 / 4 * co + co / |co| * ξ, t) =
      φ (portRibbon 0 (9 / 4 + ξ / |co|, eo * t))
    rw [h1, sumElim_eq_of_ribbon heo hover ⟨by linarith [hr.1], by linarith [hr.2]⟩ ht,
      overRibbon_of_one_le (by linarith [hr.1])]
  · have hr := key hcu hξ
    have h1 : su + 9 / 4 * cu + cu / |cu| * ξ = su + cu * (9 / 4 + ξ / |cu|) := by ring
    show Sum.elim c a ku (su + 9 / 4 * cu + cu / |cu| * ξ, t) =
      φ (portRibbon 1 (9 / 4 + ξ / |cu|, eu * t))
    rw [h1, sumElim_eq_of_ribbon heu hunder ⟨by linarith [hr.1], by linarith [hr.2]⟩ ht,
      underRibbon_of_one_le (by linarith [hr.1])]
  · have hr := key hco hξ
    have h1 : so - 9 / 4 * co + -(co / |co|) * ξ = so + co * -(9 / 4 + ξ / |co|) := by ring
    show Sum.elim c a ko (so - 9 / 4 * co + -(co / |co|) * ξ, t) =
      φ (portRibbon 2 (9 / 4 + ξ / |co|, eo * t))
    rw [h1, sumElim_eq_of_ribbon heo hover ⟨by linarith [hr.2], by linarith [hr.1]⟩ ht,
      overRibbon_of_le_neg_one (by linarith [hr.1]), neg_neg]
  · have hr := key hcu hξ
    have h1 : su - 9 / 4 * cu + -(cu / |cu|) * ξ = su + cu * -(9 / 4 + ξ / |cu|) := by ring
    show Sum.elim c a ku (su - 9 / 4 * cu + -(cu / |cu|) * ξ, t) =
      φ (portRibbon 3 (9 / 4 + ξ / |cu|, eu * t))
    rw [h1, sumElim_eq_of_ribbon heu hunder ⟨by linarith [hr.2], by linarith [hr.1]⟩ ht,
      underRibbon_of_le_neg_one (by linarith [hr.1]), neg_neg]

/-! ### The port line -/

/-- The parameter at the signed distance `r` from the centre of the crossing on the ribbon through
the port `d`: the ports `0` and `2` lie on the upper ribbon, on the sides `x > 0` and `x < 0`,
the ports `1` and `3` on the lower ribbon, on the sides `y > 0` and `y < 0`. -/
theorem portParam_of_crossing {so co su cu : ℝ} (hco : co ≠ 0) (hcu : cu ≠ 0) (d : Fin 4)
    (r : ℝ) :
    portParam ![so + 9 / 4 * co, su + 9 / 4 * cu, so - 9 / 4 * co, su - 9 / 4 * cu]
      ![co / |co|, cu / |cu|, -(co / |co|), -(cu / |cu|)] ![|co|, |cu|, |co|, |cu|] d r =
      (![so + co * r, su + cu * r, so + co * -r, su + cu * -r] : Fin 4 → ℝ) d := by
  have h1 : co / |co| * |co| = co := div_mul_cancel₀ _ (abs_ne_zero.2 hco)
  have h2 : cu / |cu| * |cu| = cu := div_mul_cancel₀ _ (abs_ne_zero.2 hcu)
  fin_cases d
  · change so + 9 / 4 * co + co / |co| * (|co| * (r - 9 / 4)) = so + co * r
    linear_combination (r - 9 / 4) * h1
  · change su + 9 / 4 * cu + cu / |cu| * (|cu| * (r - 9 / 4)) = su + cu * r
    linear_combination (r - 9 / 4) * h2
  · change so - 9 / 4 * co + -(co / |co|) * (|co| * (r - 9 / 4)) = so + co * -r
    linear_combination -(r - 9 / 4) * h1
  · change su - 9 / 4 * cu + -(cu / |cu|) * (|cu| * (r - 9 / 4)) = su + cu * -r
    linear_combination -(r - 9 / 4) * h2

omit [TopologicalSpace S] in
/-- The point of the core of the tangle at the parameter of the signed distance `r` from the
centre of the crossing on the ribbon through the port `d` is the image of the point of the core
of that ribbon at the signed distance `r` along the half-axis of the port. -/
theorem sumElim_portParam_of_crossing {ko ku : Fin n ⊕ Fin m} {so co eo su cu eu : ℝ}
    (hco : co ≠ 0) (hcu : cu ≠ 0)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      so + co * x ∈ coreDom (n := n) (m := m) ko ∧
        Sum.elim c a ko (so + co * x, eo * s) = φ (overRibbon (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      su + cu * y ∈ coreDom (n := n) (m := m) ku ∧
        Sum.elim c a ku (su + cu * y, eu * s) = φ (underRibbon (y, s)))
    (d : Fin 4) {r : ℝ} (hr : r ∈ Icc (-3 : ℝ) 3) :
    portParam ![so + 9 / 4 * co, su + 9 / 4 * cu, so - 9 / 4 * co, su - 9 / 4 * cu]
        ![co / |co|, cu / |cu|, -(co / |co|), -(cu / |cu|)] ![|co|, |cu|, |co|, |cu|] d r ∈
        coreDom (n := n) (m := m) ((![ko, ku, ko, ku] : Fin 4 → Fin n ⊕ Fin m) d) ∧
      Sum.elim c a ((![ko, ku, ko, ku] : Fin 4 → Fin n ⊕ Fin m) d)
          (portParam ![so + 9 / 4 * co, su + 9 / 4 * cu, so - 9 / 4 * co, su - 9 / 4 * cu]
            ![co / |co|, cu / |cu|, -(co / |co|), -(cu / |cu|)] ![|co|, |cu|, |co|, |cu|] d r,
            0) =
        φ ((![overRibbon (r, 0), underRibbon (r, 0), overRibbon (-r, 0), underRibbon (-r, 0)] :
          Fin 4 → EuclideanSpace ℝ (Fin 3)) d) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hr' : -r ∈ Icc (-3 : ℝ) 3 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
  rw [portParam_of_crossing hco hcu]
  fin_cases d
  · simpa using hover r hr 0 h0
  · simpa using hunder r hr 0 h0
  · simpa using hover (-r) hr' 0 h0
  · simpa using hunder (-r) hr' 0 h0

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- **The port line of a crossing.**  The parameters of the two ribbons of a crossing of a
tangle, read from the four ports, form a port line: the ball of the crossing is embedded, so that
two parameters of the ribbons are the same point of the tangle only if they are the same point of
one ribbon, and it does not meet the boundary, so that a ribbon on an arc does not reach the
ends of the arc. -/
theorem isPortLine_of_crossing (hp : IsTangleParam I X c a)
    (hinj : InjOn φ standardBall)
    (hbd : Disjoint (φ '' standardBall) ((I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)))
    {ko ku : Fin n ⊕ Fin m} {so co eo su cu eu : ℝ} (hco : co ≠ 0) (hcu : cu ≠ 0)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      so + co * x ∈ coreDom (n := n) (m := m) ko ∧
        Sum.elim c a ko (so + co * x, eo * s) = φ (overRibbon (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      su + cu * y ∈ coreDom (n := n) (m := m) ku ∧
        Sum.elim c a ku (su + cu * y, eu * s) = φ (underRibbon (y, s))) :
    IsPortLine ![ko, ku, ko, ku]
      ![so + 9 / 4 * co, su + 9 / 4 * cu, so - 9 / 4 * co, su - 9 / 4 * cu]
      ![co / |co|, cu / |cu|, -(co / |co|), -(cu / |cu|)] ![|co|, |cu|, |co|, |cu|] := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hpt := fun (d : Fin 4) {r : ℝ} (hr : r ∈ Icc (-3 : ℝ) 3) =>
    sumElim_portParam_of_crossing hco hcu hover hunder d hr
  have hball : ∀ (d : Fin 4) {r : ℝ}, r ∈ Icc (-3 : ℝ) 3 →
      (![overRibbon (r, 0), underRibbon (r, 0), overRibbon (-r, 0), underRibbon (-r, 0)] :
          Fin 4 → EuclideanSpace ℝ (Fin 3)) d ∈ standardBall := by
    intro d r hr
    have hr' : -r ∈ Icc (-3 : ℝ) 3 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    fin_cases d
    · exact overRibbon_mem_standardBall ⟨hr, h0⟩
    · exact underRibbon_mem_standardBall ⟨hr, h0⟩
    · exact overRibbon_mem_standardBall ⟨hr', h0⟩
    · exact underRibbon_mem_standardBall ⟨hr', h0⟩
  have h1 : co / |co| * |co| = co := div_mul_cancel₀ _ (abs_ne_zero.2 hco)
  have h2 : cu / |cu| * |cu| = cu := div_mul_cancel₀ _ (abs_ne_zero.2 hcu)
  have h3 : |(co / |co|)| = 1 := by rw [abs_div, abs_abs, div_self (abs_ne_zero.2 hco)]
  have h4 : |(cu / |cu|)| = 1 := by rw [abs_div, abs_abs, div_self (abs_ne_zero.2 hcu)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d
    fin_cases d <;> simp [h3, h4]
  · intro d
    fin_cases d <;> simp [hco, hcu]
  · intro d
    fin_cases d <;> rfl
  · intro d
    fin_cases d <;> simp
  · intro d
    fin_cases d <;> rfl
  · intro d
    fin_cases d
    · change so - 9 / 4 * co = so + 9 / 4 * co - 9 / 2 * (co / |co| * |co|)
      linear_combination 9 / 2 * h1
    · change su - 9 / 4 * cu = su + 9 / 4 * cu - 9 / 2 * (cu / |cu| * |cu|)
      linear_combination 9 / 2 * h2
    · change so + 9 / 4 * co = so - 9 / 4 * co - 9 / 2 * (-(co / |co|) * |co|)
      linear_combination -9 / 2 * h1
    · change su + 9 / 4 * cu = su - 9 / 4 * cu - 9 / 2 * (-(cu / |cu|) * |cu|)
      linear_combination -9 / 2 * h2
  · intro d j hk r hr
    obtain ⟨hdom, heq⟩ := hpt d hr
    have hnot : ∀ {z : ℝ}, z = 0 ∨ z = 1 →
        portParam ![so + 9 / 4 * co, su + 9 / 4 * cu, so - 9 / 4 * co, su - 9 / 4 * cu]
          ![co / |co|, cu / |cu|, -(co / |co|), -(cu / |cu|)] ![|co|, |cu|, |co|, |cu|] d r ≠
          z := by
      rintro z hz rfl
      refine disjoint_left.1 hbd (mem_image_of_mem φ (hball d hr)) ?_
      rw [← heq]
      exact (hp.1.elim_mem_boundary_iff hdom h0).2 ⟨j, hk, hz⟩
    rw [hk, coreDom_inr] at hdom
    exact ⟨lt_of_le_of_ne hdom.1 (hnot (Or.inl rfl)).symm,
      lt_of_le_of_ne hdom.2 (hnot (Or.inr rfl))⟩
  · intro d d' r r' hr hr' hsame
    obtain ⟨hdom, heq⟩ := hpt d hr
    obtain ⟨hdom', heq'⟩ := hpt d' hr'
    have hQ := hinj (hball d hr) (hball d' hr') (by
      rw [← heq, ← heq']
      exact (hp.1.elim_eq_iff hdom hdom' h0 h0).2 ⟨hsame, rfl⟩)
    have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hQ
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hQ
    have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hQ
    fin_cases d <;> fin_cases d'
    all_goals
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
        overRibbon_apply_zero, overRibbon_apply_one, overRibbon_apply_two,
        underRibbon_apply_zero, underRibbon_apply_one, underRibbon_apply_two] at e0 e1 e2
    all_goals
      first
      | exact Or.inl ⟨rfl, by linarith⟩
      | exact Or.inr ⟨rfl, by linarith⟩
      | (exfalso
         obtain rfl : r = 0 := by linarith
         obtain rfl : r' = 0 := by linarith
         norm_num [hill_zero] at e2)

/-! ### The points of the bands in the ball -/

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- (A3) **The points of the bands in the ball.**  A point of a band of the tangle lies in the
ball of the crossing exactly when its lengthwise parameter is a parameter of one of the two
ribbons; in particular this does not depend on the transversal variable. -/
theorem sumElim_mem_image_standardBall_iff (hp : IsTangleParam I X c a)
    {ko ku : Fin n ⊕ Fin m} {so co eo su cu eu : ℝ} (hco : co ≠ 0) (hcu : cu ≠ 0)
    (heo : |eo| = 1) (heu : |eu| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      so + co * x ∈ coreDom (n := n) (m := m) ko ∧
        Sum.elim c a ko (so + co * x, eo * s) = φ (overRibbon (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      su + cu * y ∈ coreDom (n := n) (m := m) ku ∧
        Sum.elim c a ku (su + cu * y, eu * s) = φ (underRibbon (y, s)))
    (hball : bandSystemSet c a ∩ φ '' standardBall = φ '' (ribbonCrossing ∩ standardBall))
    (x : Fin n ⊕ Fin m) {s t : ℝ} (hs : s ∈ coreDom (n := n) (m := m) x)
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    Sum.elim c a x (s, t) ∈ φ '' standardBall ↔
      s ∈ ribbonParams ![ko, ku, ko, ku]
        ![so + 9 / 4 * co, su + 9 / 4 * cu, so - 9 / 4 * co, su - 9 / 4 * cu]
        ![co / |co|, cu / |cu|, -(co / |co|), -(cu / |cu|)] ![|co|, |cu|, |co|, |cu|] x := by
  have hta : |t| ≤ 1 := abs_le.2 ht
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsign : ∀ {e₀ σ : ℝ}, |e₀| = 1 → |σ| ≤ 1 → e₀ * σ ∈ Icc (-1 : ℝ) 1 := by
    intro e₀ σ he hσ
    rw [mem_Icc, ← abs_le, abs_mul, he, one_mul]
    exact hσ
  constructor
  · -- a point of the bands in the ball is a point of one of the two ribbons
    intro hmem
    have hband : Sum.elim c a x (s, t) ∈ bandSystemSet c a := by
      rcases x with i | j
      · exact Or.inl ⟨i, s, t, hta, rfl⟩
      · exact Or.inr (mem_iUnion.2 ⟨j, (s, t), ⟨hs, ht⟩, rfl⟩)
    have h1 : Sum.elim c a x (s, t) ∈ φ '' (ribbonCrossing ∩ standardBall) :=
      hball ▸ ⟨hband, hmem⟩
    rw [ribbonCrossing_inter_standardBall] at h1
    obtain ⟨q, hq | hq, hφq⟩ := h1
    · obtain ⟨⟨r, σ⟩, ⟨hr, hσ⟩, rfl⟩ := hq
      obtain ⟨hdom, heq⟩ := hover r hr σ hσ
      have hsame := ((hp.1.elim_eq_iff hs hdom ht (hsign heo (abs_le.2 hσ))).1
        (hφq.symm.trans heq.symm)).1
      refine ⟨0, r, hr, ?_⟩
      rw [portParam_of_crossing hco hcu]
      exact hsame
    · obtain ⟨⟨r, σ⟩, ⟨hr, hσ⟩, rfl⟩ := hq
      obtain ⟨hdom, heq⟩ := hunder r hr σ hσ
      have hsame := ((hp.1.elim_eq_iff hs hdom ht (hsign heu (abs_le.2 hσ))).1
        (hφq.symm.trans heq.symm)).1
      refine ⟨1, r, hr, ?_⟩
      rw [portParam_of_crossing hco hcu]
      exact hsame
  · -- a parameter of a ribbon gives a point of the ribbon, whatever the transversal variable
    rintro ⟨d, r, hr, hsame⟩
    rw [portParam_of_crossing hco hcu] at hsame
    have hr' : -r ∈ Icc (-3 : ℝ) 3 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hov : ∀ {r : ℝ}, r ∈ Icc (-3 : ℝ) 3 → SameParam x ko s (so + co * r) →
        Sum.elim c a x (s, t) ∈ φ '' standardBall := by
      intro r hr hsame
      rw [(hp.1.elim_eq_iff hs (hover r hr 0 h0).1 ht ht).2 ⟨hsame, rfl⟩,
        sumElim_eq_of_ribbon heo hover hr hta]
      exact mem_image_of_mem φ (overRibbon_mem_standardBall ⟨hr, hsign heo hta⟩)
    have hun : ∀ {r : ℝ}, r ∈ Icc (-3 : ℝ) 3 → SameParam x ku s (su + cu * r) →
        Sum.elim c a x (s, t) ∈ φ '' standardBall := by
      intro r hr hsame
      rw [(hp.1.elim_eq_iff hs (hunder r hr 0 h0).1 ht ht).2 ⟨hsame, rfl⟩,
        sumElim_eq_of_ribbon heu hunder hr hta]
      exact mem_image_of_mem φ (underRibbon_mem_standardBall ⟨hr, hsign heu hta⟩)
    fin_cases d
    · exact hov hr hsame
    · exact hun hr hsame
    · exact hov hr' hsame
    · exact hun hr' hsame

end RibbonSurgery

end Skein
