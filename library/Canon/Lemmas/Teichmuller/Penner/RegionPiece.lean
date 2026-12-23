/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.RegionEndType

/-!
# The three ends of a component over a piece

A component `R` over a piece has two deck elements `A` and `B` that generate the elements keeping
it, such that `A`, `B` and `(A * B)⁻¹` are the turns of end maps at `0`, `1` and infinity: the
figure eight around `0` and `1` deforms to a large circle.  Every boundary lift of `R` is at one
of these three ends, moved by an element that keeps `R`, and its deck element is then the turn of
this end, or its inverse, moved alike.

## Main definitions and statements

* `Teichmuller.pieceTurn`: the three turns.
* `Teichmuller.IsPieceChart.exists_ends`: **the three ends**.
* `Teichmuller.exists_piece`: they exist for each component.
* `Teichmuller.exists_smul_eq_pieceTurn_of_lift`: **the deck element of a boundary lift**.
-/

open UpperHalfPlane Topology Filter Set MeasureTheory Surface.PointPush
open scoped MatrixGroups unitInterval

noncomputable section

namespace Teichmuller

variable {S : Type*} [TopologicalSpace S] {Δ : Subgroup SL(2, ℝ)} {p : ℍ → S} {κ : Type*}
  {c : κ → C(Circle, S)} {R : Set ℍ} {q : ℍ → ℂ} {E : C(leftHalfPlane, ℍ)} {γ : SL(2, ℝ)}

/-- The turns at `0`, `1` and infinity of a component with generators `A` and `B`. -/
def pieceTurn (A B : SL(2, ℝ)) : Fin 3 → SL(2, ℝ) :=
  ![A, B, (A * B)⁻¹]

/-- The turn of an end map may be replaced by a group element with the same action. -/
theorem IsEndMap.congr (hE : IsEndMap Δ R q E γ) {γ' : SL(2, ℝ)} (hγ' : γ' ∈ Δ)
    (h : ∀ z : ℍ, γ' • z = γ • z) : IsEndMap Δ R q E γ' :=
  ⟨hE.mem, hE.apply_eq, hγ', fun w => (hE.turn_eq w).trans (h _).symm⟩

/-- An element that keeps the component moves end maps to end maps. -/
theorem IsEndMap.smul (hE : IsEndMap Δ R q E γ) (hq : IsPieceChart Δ R q) {g : SL(2, ℝ)}
    (hg : g ∈ Δ) (hgR : ∀ z ∈ R, g • z ∈ R) :
    IsEndMap Δ R q ⟨fun w => g • E w, (continuous_const_smul g).comp E.continuous⟩
      (g * γ * g⁻¹) :=
  ⟨fun w => hgR _ (hE.mem w),
    fun w => (hq.apply_smul hg (hE.mem w) (hgR _ (hE.mem w))).trans (hE.apply_eq w),
    Δ.mul_mem (Δ.mul_mem hg hE.mem_group) (Δ.inv_mem hg), fun w => by
      show g • E (turn w 1) = (g * γ * g⁻¹) • g • E w
      rw [hE.turn_eq, mul_smul, mul_smul, inv_smul_smul]⟩

/-- A point between a small circle and a large half circle is on the real axis only at the ends
or to the left. -/
theorem eq_of_segment_im_eq_zero {s u : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (h : (1 - s) * (Real.sin (2 * (Real.pi * u)) / 2) + s * (2 * Real.cos (Real.pi * u)) = 0) :
    (1 - s) * (Real.cos (2 * (Real.pi * u)) / 2) + s * (-2 * Real.sin (Real.pi * u)) =
        -(1 - s) / 2 - 2 * s ∨
      s = 0 ∧ Real.cos (2 * (Real.pi * u)) = 1 := by
  have hsin : 0 ≤ Real.sin (Real.pi * u) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hu)
      (mul_le_of_le_one_right Real.pi_pos.le hu1)
  have hsq := Real.sin_sq_add_cos_sq (Real.pi * u)
  rw [Real.sin_two_mul] at h
  have hprod : Real.cos (Real.pi * u) * ((1 - s) * Real.sin (Real.pi * u) + 2 * s) = 0 := by
    linear_combination h
  rw [Real.cos_two_mul]
  rcases mul_eq_zero.1 hprod with hc | hc
  · left
    have h1 : Real.sin (Real.pi * u) = 1 := by nlinarith
    rw [hc, h1]
    ring
  · right
    have h0 : 0 ≤ (1 - s) * Real.sin (Real.pi * u) := mul_nonneg (by linarith) hsin
    have hs0 : s = 0 := by linarith
    subst hs0
    have h1 : Real.sin (Real.pi * u) = 0 := by linarith
    refine ⟨rfl, ?_⟩
    rw [h1] at hsq
    nlinarith

/-- **The figure eight and a large circle.** The loop around `0` followed by the loop around `1`
deforms through loops of the twice punctured plane to a circle around both. -/
theorem exists_homotopy_figureEight : ∃ F : C(I × I, ℂ), (∀ a, F a ∈ twicePuncturedPlane) ∧
    (∀ t, F (0, t) = (pantsLoopZero.trans pantsLoopOne t : ℂ)) ∧
    (∀ t : I, F (1, t) = 2 * Complex.I * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) ∧
      ∀ s, F (s, 1) = F (s, 0) := by
  let F : C(I × I, ℂ) :=
    ⟨fun a => (1 - (a.1 : ℝ) : ℝ) * (pantsLoopZero.trans pantsLoopOne a.2 : ℂ) +
      ((a.1 : ℝ) : ℂ) * (2 * Complex.I * Complex.exp ((2 * Real.pi * a.2 : ℝ) * Complex.I)),
      by fun_prop⟩
  refine ⟨F, fun ⟨s, t⟩ => ?_, fun t => ?_, fun t => ?_, fun s => ?_⟩
  · have hs : 0 ≤ (s : ℝ) ∧ (s : ℝ) ≤ 1 := s.2
    refine mem_twicePuncturedPlane.2 (?_ : F (s, t) ≠ 0 ∧ F (s, t) ≠ 1)
    simp only [F, ContinuousMap.coe_mk, Path.trans_apply, Ne, Complex.ext_iff]
    split_ifs with ht
    · have hu : (0 : ℝ) ≤ 2 * t ∧ 2 * (t : ℝ) ≤ 1 := ⟨by linarith [t.2.1], by linarith⟩
      have key := eq_of_segment_im_eq_zero hs.1 hs.2 hu.1 hu.2
      simp only [pantsLoopZero, Path.coe_mk', ContinuousMap.coe_mk, Circle.loop, Circle.coe_exp]
      simp [Complex.exp_re, Complex.exp_im, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im]
      ring_nf at key ⊢
      refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩ <;>
        rcases key (by linarith) with h | ⟨h, h'⟩ <;>
        first
          | nlinarith
          | (rw [h] at h1; linarith)
    · have hu : (0 : ℝ) ≤ 2 * t - 1 ∧ 2 * (t : ℝ) - 1 ≤ 1 :=
        ⟨by linarith, by linarith [t.2.2]⟩
      have key := eq_of_segment_im_eq_zero hs.1 hs.2 hu.1 hu.2
      simp only [pantsLoopOne, Path.coe_mk', ContinuousMap.coe_mk, Circle.loop, Circle.coe_exp]
      simp [Complex.exp_re, Complex.exp_im, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Real.cos_add, Real.sin_add]
      have e1 : Real.cos (2 * Real.pi * (t : ℝ)) =
          -Real.cos (Real.pi * (2 * (t : ℝ) - 1)) := by
        rw [← Real.cos_add_pi]; ring_nf
      have e2 : Real.sin (2 * Real.pi * (t : ℝ)) =
          -Real.sin (Real.pi * (2 * (t : ℝ) - 1)) := by
        rw [← Real.sin_add_pi]; ring_nf
      simp only [e1, e2]
      ring_nf at key ⊢
      refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩ <;>
        rcases key (by linarith) with h | ⟨h, h'⟩ <;>
        first
          | nlinarith
          | (rw [h] at h1; linarith)
  · simp [F]
  · simp [F]
  · simp [F, Complex.exp_mul_I]

/-- **The three ends.** The deck elements of the loops around `0` and `1` at a point over `1/2`
are the turns of ends at `0` and `1`, and the inverse of their product is the turn of an end at
infinity. -/
theorem IsPieceChart.exists_ends (hq : IsPieceChart Δ R q) (hp : IsUniformization Δ p) {x : ℍ}
    (hx : x ∈ R) (hxb : q x = pantsBase) {A B : SL(2, ℝ)} (hA : A ∈ Δ) (hB : B ∈ Δ)
    {LA LB : C(I, ℍ)}
    (hLA0 : LA 0 = x) (hLA1 : LA 1 = A • x) (hLA : ∀ t, LA t ∈ R ∧ q (LA t) = pantsLoopZero t)
    (hLB0 : LB 0 = x) (hLB1 : LB 1 = B • x) (hLB : ∀ t, LB t ∈ R ∧ q (LB t) = pantsLoopOne t) :
    ∃ E : Fin 3 → C(leftHalfPlane, ℍ),
      ∀ k, IsEndMap Δ R (fun z => toZero k (q z)) (E k) (pieceTurn A B k) := by
  have hsmall : ∀ (k : Fin 3) (L : C(I, ℍ)) (γ₀ : SL(2, ℝ)) (y : ℍ), γ₀ ∈ Δ → L 0 = y →
      L 1 = γ₀ • y → (∀ t, L t ∈ R) →
      (∀ t : I, toZero k (q (L t)) =
        toZero k (q y) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) →
      ‖toZero k (q y)‖ < 1 →
      ∃ E, IsEndMap Δ R (fun z => toZero k (q z)) E γ₀ := by
    intro k L γ₀ y hγ₀ hL0 hL1 hLR hLq hlt
    obtain ⟨E, γ, hE, w, hw⟩ := (hq.comp k).exists_endMap (hL0 ▸ hLR 0 : y ∈ R) hlt
    have := Cube.contractibleSpace_unitInterval
    have e := (hq.comp k).eq_of_lift I L
      ⟨fun t : I => E (turn w t), E.continuous.comp (continuous_turn.comp
        (continuous_const.prodMk continuous_subtype_val))⟩ hLR (fun t => hE.mem _) (fun t => by
        show toZero k (q (L t)) = toZero k (q (E (turn w (t : ℝ))))
        rw [hLq, hE.apply_eq, ← hw, hE.apply_eq, ← Complex.exp_add]
        rfl) 0 (by
        show L 0 = E (turn w ((0 : I) : ℝ))
        rw [hL0, Set.Icc.coe_zero, turn_zero, hw])
    have h1 : γ₀ • y = γ • y := by
      rw [← hL1, e]
      show E (turn w ((1 : I) : ℝ)) = _
      rw [Set.Icc.coe_one, hE.turn_eq, hw]
    exact ⟨E, hE.congr hγ₀ (hp.smul_eq_smul hγ₀ hE.mem_group h1)⟩
  have hbase : q x = 1 / 2 := hxb
  obtain ⟨E₀, h₀⟩ := hsmall 0 LA A x hA hLA0 hLA1 (fun t => (hLA t).1) (fun t => by
      simp only [toZero, Matrix.cons_val_zero, hbase, (hLA t).2]
      simp [pantsLoopZero, Circle.loop, Circle.coe_exp]
      ring_nf) (by simp [toZero, hbase]; norm_num)
  obtain ⟨E₁, h₁⟩ := hsmall 1 LB B x hB hLB0 hLB1 (fun t => (hLB t).1) (fun t => by
      simp only [toZero, Matrix.cons_val_one, Matrix.cons_val_zero, hbase, (hLB t).2]
      simp [pantsLoopOne, Circle.loop, Circle.coe_exp]
      ring_nf) (by simp [toZero, hbase]; norm_num)
  -- the figure eight lifts from `x` to `A • B • x`
  have hAB : ∀ t, A • LB t ∈ R := fun t =>
    hq.smul_mem A hA x hx (hLA1 ▸ (hLA 1).1) _ (hLB t).1
  let pv : Path x (A • x) := ⟨LA, hLA0, hLA1⟩
  let pu : Path (A • x) (A • B • x) :=
    ⟨⟨fun t => A • LB t, (continuous_const_smul A).comp LB.continuous⟩,
      congrArg (A • ·) hLB0, congrArg (A • ·) hLB1⟩
  have hpath : ∀ t, (pv.trans pu) t ∈ R ∧
      q ((pv.trans pu) t) = (pantsLoopZero.trans pantsLoopOne t : ℂ) := fun t => by
    simp only [Path.trans_apply]
    split_ifs with ht
    · exact hLA _
    · exact ⟨hAB _, (hq.apply_smul hA (hLB _).1 (hAB _)).trans (hLB _).2⟩
  have := Cube.contractibleSpace_unitInterval
  have := Cube.locallyPathConnectedSpace_unitInterval
  obtain ⟨F, hFP, hF0, hF1, hFper⟩ := exists_homotopy_figureEight
  obtain ⟨G, hG0, hG⟩ := hq.exists_lift (I × I) F hFP (0, 0) x hx (by
    rw [hF0, (pantsLoopZero.trans pantsLoopOne).source, hxb])
  have hbot : G (0, 1) = A • B • x := by
    have e := hq.eq_of_lift I (G.comp ⟨fun t => (0, t), by fun_prop⟩) (pv.trans pu).toContinuousMap
      (fun t => (hG _).1) (fun t => (hpath t).1) (fun t => by
        show q (G (0, t)) = q ((pv.trans pu) t)
        rw [(hG _).2, (hpath t).2, hF0]) 0 (hG0.trans (pv.trans pu).source.symm)
    exact (DFunLike.congr_fun e 1).trans (pv.trans pu).target
  have hside : (A * B) • G (1, 0) = G (1, 1) :=
    hq.smul_eq_of_lift (G.comp ⟨fun s => (s, 0), by fun_prop⟩)
      (G.comp ⟨fun s => (s, 1), by fun_prop⟩)
      (fun s => (hG _).1) (fun s => (hG _).1) (fun s => by simp [(hG _).2, hFper s])
      (Δ.mul_mem hA hB) (a₀ := 0) (by simp [hG0, hbot, mul_smul]) 1
  -- the top side, run backwards, goes once around infinity
  obtain ⟨E₂, h₂⟩ := hsmall 2
    (G.comp ⟨fun t : I => ((1 : I), σ t), by fun_prop⟩) (A * B)⁻¹ (G (1, 1))
    (Δ.inv_mem (Δ.mul_mem hA hB)) (by simp)
    (by
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, unitInterval.symm_one]
      rw [← hside, inv_smul_smul])
    (fun t => (hG _).1) (fun t => by
      simp only [toZero, Matrix.cons_val, ContinuousMap.comp_apply, ContinuousMap.coe_mk, (hG _).2,
        hF1, unitInterval.coe_symm_eq, Set.Icc.coe_one]
      rw [mul_inv (2 * Complex.I), mul_inv (2 * Complex.I), mul_assoc (2 * Complex.I)⁻¹,
        ← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_add]
      congr 2
      push_cast
      ring)
    (by
      simp only [toZero, Matrix.cons_val, (hG _).2, hF1]
      simp
      norm_num)
  exact ⟨![E₀, E₁, E₂], fun k => by fin_cases k <;> assumption⟩

variable [Finite κ] [T2Space S]

/-- **A component over a piece**: a chart, two generators of the elements keeping the component,
and the three ends. -/
theorem exists_piece (hp : IsUniformization Δ p) (hc : IsPantsSystem c) (hR : IsOpen R)
    (hconn : IsPreconnected R) (hne : R.Nonempty) (hfree : ∀ z ∈ R, p z ∉ ⋃ i, range (c i))
    (hfr : ∀ z ∈ frontier R, p z ∈ ⋃ i, range (c i)) :
    ∃ (q : ℍ → ℂ) (A B : SL(2, ℝ)) (E : Fin 3 → C(leftHalfPlane, ℍ)),
      IsPieceChart Δ R q ∧ A ∈ Δ ∧ B ∈ Δ ∧ (∀ z ∈ R, A • z ∈ R) ∧ (∀ z ∈ R, B • z ∈ R) ∧
      (∀ γ ∈ Δ, ∀ z ∈ R, γ • z ∈ R →
        ∃ h ∈ Subgroup.closure {A, B}, ∀ w : ℍ, γ • w = h • w) ∧
      ∀ k, IsEndMap Δ R (fun z => toZero k (q z)) (E k) (pieceTurn A B k) := by
  obtain ⟨q, hq⟩ := exists_pieceChart hp hc hR hconn hne hfree hfr
  obtain ⟨x, hx, hxb, A, hA, B, hB, hAx, hBx, ⟨LA, hA0, hA1, hLA⟩, ⟨LB, hB0, hB1, hLB⟩, hgen⟩ :=
    hq.exists_generators hp hR hconn hne
  obtain ⟨E, hE⟩ := hq.exists_ends hp hx hxb hA hB hA0 hA1 hLA hB0 hB1 hLB
  exact ⟨q, A, B, E, hq, hA, hB, hq.smul_mem A hA x hx hAx, hq.smul_mem B hB x hx hBx, hgen, hE⟩

variable (hp : IsUniformization Δ p) (hc : IsPantsSystem c) (hR : IsOpen R)
  (hconn : IsPreconnected R) (hfree : ∀ z ∈ R, p z ∉ ⋃ i, range (c i))
  (hfr : ∀ z ∈ frontier R, p z ∈ ⋃ i, range (c i))
  {D : Set ℍ} (hD : MeasurableSet D) (hDsurj : p '' D = univ) (hDfin : volume D < ⊤)
  {i : κ} {l : C(ℝ, ℍ)} (hl : ∀ s, p (l s) = turns (c i) s) (hlR : range l ⊆ frontier R)
  {N : SL(2, ℝ)} (hN : N ∈ Δ) (hNl : ∀ (n : ℤ) (s : ℝ), l (s + n) = N ^ n • l s)

include hp hc hR hconn hfree hfr hD hDsurj hDfin hl hlR hN hNl

omit hR hconn hfree hfr hD hDsurj hDfin hlR [Finite κ] [T2Space S] in
/-- Two lifts with one image have one deck element, up to its action. -/
theorem smul_eq_deck_of_range_eq {j : κ} {m : C(ℝ, ℍ)} (hm : ∀ s, p (m s) = turns (c j) s)
    {M : SL(2, ℝ)} (hM : M ∈ Δ) (hMm : ∀ (n : ℤ) (s : ℝ), m (s + n) = M ^ n • m s)
    (heq : range l = range m) (z : ℍ) : N • z = M • z := by
  obtain ⟨s, hs⟩ : l 0 ∈ range m := heq ▸ mem_range_self 0
  obtain ⟨-, a, ha⟩ := eq_and_exists_int_of_lift_eq hp hc hl hm hs.symm
  refine hp.smul_eq_smul hN hM (z := l 0) ?_ z
  rw [← zpow_one N, ← hNl 1 0, ← ha, ← ha 0, ← zpow_one M, ← hMm]
  congr 1
  push_cast
  ring

/-- The turn at the end of a boundary lift is its deck element or the inverse. -/
theorem IsEndMap.deck_eq_turn_or_inv (hE : IsEndMap Δ R q E γ) (hq : IsPieceChart Δ R q)
    (hev : ∀ u ∈ range l, ∀ᶠ z in 𝓝[R] u, z ∈ range E) :
    (∀ z : ℍ, N • z = γ • z) ∨ ∀ z : ℍ, N • z = γ⁻¹ • z := by
  rcases hE.exists_translation_or_lift hp hc hR hconn hfree hfr hq hD hDsurj hDfin with
    ⟨g, t, -, hg, -⟩ | ⟨j, m, M, hm, hmR, hM, hMm, -, hev', hor⟩
  · exfalso
    obtain ⟨n, hn⟩ := hE.exists_deck_eq_zpow hp hc hR hconn hfree hfr hl hlR hq hev hN hNl
    have h2 := (exists_axis_coordinate hp hc hl hN hNl).1
    rw [abs_trace_eq_two_of_trans (g := g) (t := n * t) fun w => by
      rw [hn, zpow_smul_of_smul hg, trans_zpow]] at h2
    exact lt_irrefl 2 h2
  · have hNM := smul_eq_deck_of_range_eq hp hc hl hN hNl hm hM hMm
      (hE.range_eq_of_boundary_lift hp hc hR hconn hfree hfr hq hl hm hlR hmR hev hev')
    rcases hor with h | h
    · exact Or.inl fun z => (hNM z).trans (h z).symm
    · refine Or.inr fun z => ?_
      rw [hNM, eq_inv_smul_iff, h, inv_smul_smul]

/-- **The deck element of a boundary lift.** It is one of the three turns or its inverse, moved
by an element that keeps the component, and the moved end is beside the lift. -/
theorem exists_smul_eq_pieceTurn_of_lift (hq : IsPieceChart Δ R q) {A B : SL(2, ℝ)}
    {E : Fin 3 → C(leftHalfPlane, ℍ)}
    (hE : ∀ k, IsEndMap Δ R (fun z => toZero k (q z)) (E k) (pieceTurn A B k)) :
    ∃ (k : Fin 3) (g : SL(2, ℝ)), g ∈ Δ ∧ (∀ z ∈ R, g • z ∈ R) ∧
      (∀ u ∈ range l, ∀ᶠ z in 𝓝[R] u, z ∈ (fun w : ℍ => g • w) '' range (E k)) ∧
      ((∀ z : ℍ, N • g • z = g • pieceTurn A B k • z) ∨
        ∀ z : ℍ, N • g • z = g • (pieceTurn A B k)⁻¹ • z) := by
  have hloc : ∀ u ∈ range l, ∀ U ∈ 𝓝 u, ∃ B ⊆ U, B ∈ 𝓝 u ∧ IsPreconnected (B ∩ R) :=
    fun u hu U hU => exists_nhds_isPreconnected_inter hp hc hR hconn hfree hfr hl hlR hu hU
  obtain ⟨k, hk⟩ := hq.exists_tendsto hR (isPreconnected_range l.continuous) hlR hloc
  obtain ⟨E', γ', hE', hev⟩ := (hq.comp k).exists_endMap_of_tendsto hR
    (isPreconnected_range l.continuous) ⟨l 0, mem_range_self 0⟩ hlR hloc hk
  obtain ⟨g, hg, hgE, hgγ⟩ := (hE k).exists_smul_eq hE' (hq.comp k) hp
  let w₀ : leftHalfPlane := ⟨-1, by simp⟩
  have hgR : ∀ z ∈ R, g • z ∈ R :=
    hq.smul_mem g hg _ ((hE k).mem w₀) (hgE w₀ ▸ hE'.mem w₀)
  refine ⟨k, g, hg, hgR, fun u hu => (hev u hu).mono ?_, ?_⟩
  · rintro _ ⟨w, rfl⟩
    exact ⟨E k w, mem_range_self w, hgE w⟩
  rcases hE'.deck_eq_turn_or_inv hp hc hR hconn hfree hfr hD hDsurj hDfin hl hlR hN hNl
    (hq.comp k) hev with h | h
  · exact Or.inl fun z => by rw [h, hgγ, inv_smul_smul]
  · refine Or.inr fun z => ?_
    rw [h, inv_smul_eq_iff, hgγ, inv_smul_smul, smul_inv_smul]

end Teichmuller
