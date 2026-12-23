/-
A loop of a picture is removed by one first Reidemeister move.
-/
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Isotopy
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.KinkDisc

/-!
# Kinks

Two sets of corner data differ in one line between two short vertical parts in a box.  If the five
parts in the box have no crossing in the first and one in the second, the two pictures differ by a
first Reidemeister move in the disc round the box.

* `LowDimensionalTopology.GridPicture.IsKinkData`: the hypotheses.
* `LowDimensionalTopology.GridPicture.IsKinkData.reidemeisterStep`: one move.
-/

open Real Set Grid.RoundStair Diagram Diagram.PlaneDiagram

open scoped Real

namespace LowDimensionalTopology.GridPicture

variable {n : ℕ} {K c τ σ : ℝ} {a b b' lev : ℤ → ℝ} {r q p : ℤ} {D D' : PlaneDiagram 1}

/-- The data `b` and `b'` differ in the middle line of a box.  The parts in the box do not cross
for `b`; for `b'` the last vertical one crosses the first horizontal one and nothing else does. -/
structure IsKinkData (n : ℕ) (K : ℝ) (a b b' : ℤ → ℝ) (r : ℤ) : Prop where
  before : IsBoxed n K a b r
  after : IsBoxed n K a b' r
  eq_off : ∀ q, ¬ (n : ℤ) ∣ q - r → b' q = b q
  plain : ¬ Crosses a b r (r - 2) ∧ ¬ Crosses a b (r - 1) r
  plain_after : ¬ Crosses a b' (r - 1) r
  crosses : Crosses a b' r (r - 2)

namespace IsKinkData

/-- The outer lines are the same. -/
theorem eq_outer (h : IsKinkData n K a b b' r) :
    b' (r - 1) = b (r - 1) ∧ b' (r + 1) = b (r + 1) := by
  have h3 : (3 : ℤ) ≤ n := by exact_mod_cast h.before.three_le
  constructor <;> refine h.eq_off _ fun e => ?_
  · exact IsBoxed.not_dvd (n := n) (d := 1) one_pos (by omega)
      (by have := dvd_neg.2 e; rwa [show -(r - 1 - r) = (1 : ℤ) by ring] at this)
  · exact IsBoxed.not_dvd (n := n) (d := 1) one_pos (by omega)
      (by rwa [show r + 1 - r = (1 : ℤ) by ring] at e)

/-- The ends of the arc are the same for both. -/
theorem isArcEnds (h : IsKinkData n K a b b' r) {τ₁ τ₂ : ℝ} (hE : IsArcEnds c a b r τ₁ τ₂) :
    IsArcEnds c a b' r τ₁ τ₂ :=
  ⟨hE.mem_fst, hE.mem_snd, by rw [h.eq_outer.1]; exact hE.eq_fst,
    by rw [h.eq_outer.2]; exact hE.eq_snd⟩

end IsKinkData

/-- The crossings on the arc of a box are of two kinds only. -/
theorem IsCrossingAt.eq_of_mem_box {τ₁ τ₂ : ℝ} (hx : IsCrossingAt c a b q p τ σ)
    (hE : IsArcEnds c a b r τ₁ τ₂) (hc' : 0 < c) (hτ : τ ∈ Icc τ₁ τ₂) (hσ : σ ∈ Icc τ₁ τ₂) :
    q = r ∧ p = r - 2 ∨ q = r - 1 ∧ p = r := by
  obtain ⟨⟨t11, t12⟩, ⟨t21, t22⟩, -, -⟩ := hE
  obtain ⟨⟨h1, h2⟩, v, u, -, -, -, -⟩ := hx
  have q0 : r - 1 ≤ q := by
    by_contra g
    have : (q : ℝ) ≤ r - 2 := by exact_mod_cast (by omega : q ≤ r - 2)
    linarith [v.2, hτ.1]
  have q1 : q ≤ r := by
    by_contra g
    have : (r : ℝ) + 1 ≤ q := by exact_mod_cast (by omega : r + 1 ≤ q)
    linarith [v.1, hτ.2]
  have p0 : r - 2 ≤ p := by
    by_contra g
    have : (p : ℝ) ≤ r - 3 := by exact_mod_cast (by omega : p ≤ r - 3)
    linarith [u.2, hσ.1]
  have p1 : p ≤ r := by
    by_contra g
    have : (r : ℝ) + 1 ≤ p := by exact_mod_cast (by omega : r + 1 ≤ p)
    linarith [u.1, hσ.2]
  have ne1 : q ≠ p := fun e => by subst e; rcases h1 with g | g <;> linarith [g.1, g.2]
  have ne2 : q ≠ p + 1 := fun e => by subst e; rcases h1 with g | g <;> linarith [g.1, g.2]
  omega

/-- A loop of the kink data is one first move. -/
theorem IsKinkData.reidemeisterStep (h : IsKinkData n K a b b' r)
    (hD : IsPicture n a b lev D) (hD' : IsPicture n a b' lev D') : D.ReidemeisterStep D' := by
  obtain ⟨-, -, -, hn, -, -, -, hl, -, -⟩ := id hD
  obtain ⟨-, -, -, -, -, -, -, hl', -, -⟩ := id hD'
  obtain ⟨c, hc', hsmall⟩ := exists_isSmall K
  have hc : IsSmall K c := hsmall c hc'.le le_rfl
  have hB := h.before
  have hA := h.after
  obtain ⟨L, hL⟩ := exists_link hB.loose hl hn hc hc'
  obtain ⟨P, hP⟩ := exists_isProjectionOf_of_isGeneric L
    (by simpa only [vertProj_eq_curve hL] using isGeneric_curve hB.loose hn hc hc')
  obtain ⟨M, hM⟩ := exists_link hA.loose hl' hn hc hc'
  obtain ⟨Q, hQ⟩ := exists_isProjectionOf_of_isGeneric M
    (by simpa only [vertProj_eq_curve hM] using isGeneric_curve hA.loose hn hc hc')
  obtain ⟨τ₁, τ₂, hE⟩ := hB.exists_ends hc
  have hE' := h.isArcEnds hE
  obtain ⟨⟨t11, t12⟩, ⟨t21, t22⟩, -, -⟩ := id hE
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hB.three_le
  have hp : (0 : ℝ) < π / n := by positivity
  have hnp : (n : ℝ) * (π / n) = π := by field_simp
  have hdiv : ∀ x : ℝ, x * (π / n) / (π / n) = x := fun x => mul_div_cancel_right₀ x hp.ne'
  have hPc : ∀ i s, P i s = curve n a b c s := fun i s => by
    rw [hP.1, Subsingleton.elim i 0, vertProj_eq_curve hL]
  have hQc : ∀ i s, Q i s = curve n a b' c s := fun i s => by
    rw [hQ.1, Subsingleton.elim i 0, vertProj_eq_curve hM]
  set A := τ₁ * (π / n) with hAdef
  set B := τ₂ * (π / n) with hBdef
  have hopen : ∀ j s, InArc (0 : Fin 1) A B j s ↔
      curve n a b c s ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 4 := fun j s =>
    ((and_iff_right (Subsingleton.elim j 0))).trans (hB.mem_disc_iff hE hc hc' s).2.symm
  have hout : ∀ (j : Fin 1) s, ¬ InArc 0 A B j s → Q j s = P j s := fun j s hs => by
    rw [hQc, hPc]
    exact hB.curve_eq hA h.eq_off hE hc fun e => hs ⟨Subsingleton.elim j 0, e⟩
  have hover : ∀ (j : Fin 1) s, ¬ InArc 0 A B j s → (Q.IsOver j s ↔ P.IsOver j s) := by
    intro j s hs
    have other : ∀ (E : PlaneDiagram 1) k t, (E = P ∨ E = Q) → E j s = E k t →
        ¬ InArc 0 A B k t := by
      intro E k t hE'' he ht
      have hbP := (hopen k t).1 ht
      rcases hE'' with rfl | rfl
      · rw [hPc, hPc] at he
        exact hs ((hopen j s).2 (by rw [he]; exact hbP))
      · have hbQ := ((hA.mem_disc_iff hE' hc hc' t).2.2 ht.2)
        rw [hQc, hQc] at he
        rw [← he] at hbQ
        exact hs ⟨Subsingleton.elim j 0, (hA.mem_disc_iff hE' hc hc' s).2.1 hbQ⟩
    have same : ∀ k t, M k t 2 = L k t 2 := fun k t => by
      rw [Subsingleton.elim k 0, hM, hL]
      simp
    constructor <;> intro ho
    · obtain ⟨k, t, h1, h2⟩ := Q.isOver_crossing ho
      have e := other Q k t (Or.inr rfl) h1
      have h1' : P j s = P k t := by rw [← hout j s hs, ← hout k t e, h1]
      exact (hP.2 j k s t h1' h2).2 (by rw [← same, ← same]; exact (hQ.2 j k s t h1 h2).1 ho)
    · obtain ⟨k, t, h1, h2⟩ := P.isOver_crossing ho
      have e := other P k t (Or.inl rfl) h1
      have h1' : Q j s = Q k t := by rw [hout j s hs, hout k t e, h1]
      exact (hQ.2 j k s t h1' h2).2 (by rw [same, same]; exact (hP.2 j k s t h1 h2).1 ho)
  have hdisc : ∀ {b₀ : ℤ → ℝ} (E : PlaneDiagram 1), IsBoxed n K a b₀ r →
      IsArcEnds c a b₀ r τ₁ τ₂ → (∀ i s, E i s = curve n a b₀ c s) →
      E.MeetsDisc 0 4 (OnArc 0 A B) (InArc 0 A B) := fun E hb₀ he₀ hEc =>
    ⟨fun j s => by
      rw [hEc]
      exact (hb₀.mem_disc_iff he₀ hc hc' s).1.trans (and_iff_right (Subsingleton.elim j 0)).symm,
    fun j s => by
      rw [hEc]
      exact (hb₀.mem_disc_iff he₀ hc hc' s).2.trans (and_iff_right (Subsingleton.elim j 0)).symm⟩
  -- the double points of an arc
  have meet : ∀ {b₀ : ℤ → ℝ}, IsBoxed n K a b₀ r → IsArcEnds c a b₀ r τ₁ τ₂ → ∀ {s t : ℝ},
      s ∈ Icc A B → t ∈ Icc A B → s < t → curve n a b₀ c s = curve n a b₀ c t →
      ∃ τ σ, (IsCrossingAt c a b₀ r (r - 2) τ σ ∧ s / (π / n) = σ ∧ t / (π / n) = τ) ∨
        Crosses a b₀ (r - 1) r := by
    intro b₀ hb₀ he₀ s t hs ht hst he
    have mem : ∀ {x : ℝ}, x ∈ Icc A B → x / (π / n) ∈ Icc τ₁ τ₂ := fun hx =>
      ⟨(le_div_iff₀ hp).2 hx.1, (div_le_iff₀ hp).2 hx.2⟩
    rcases sameParam_or_crossingAt hb₀.loose hn hc hc' he with
      ⟨k, hk⟩ | ⟨q, p, τ, σ, hcase, hx⟩
    · exfalso
      have hw : B - A < 2 * π := by
        have := mul_lt_mul_of_pos_right (show τ₂ - τ₁ < 2 * n by linarith) hp
        rw [sub_mul, mul_assoc, hnp] at this
        exact this
      have : (k : ℝ) * (2 * π) < 0 ∧ -(2 * π) < (k : ℝ) * (2 * π) :=
        ⟨by linarith, by linarith [hs.1, ht.2]⟩
      have k1 : k < 0 := by exact_mod_cast (by nlinarith [pi_pos] : (k : ℝ) < 0)
      have k2 : -1 < k := by exact_mod_cast (by nlinarith [pi_pos] : (-1 : ℝ) < k)
      omega
    refine ⟨τ, σ, ?_⟩
    rcases hcase with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rcases hx.eq_of_mem_box he₀ hc' (e1 ▸ mem hs) (e2 ▸ mem ht) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exfalso
        have : s / (π / n) < t / (π / n) := div_lt_div_of_pos_right hst hp
        have := hx.mem_vertical.1
        have u := hx.mem_horizontal.2
        push_cast at u
        linarith
      · exact Or.inr hx.crosses
    · rcases hx.eq_of_mem_box he₀ hc' (e1 ▸ mem ht) (e2 ▸ mem hs) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hx, e2, e1⟩
      · exact Or.inr hx.crosses
  -- the one crossing of the loop
  obtain ⟨τ, σ, hx⟩ := exists_isCrossingAt hA.loose hc hc' h.crosses
  have hmem : σ * (π / n) ∈ Icc A B ∧ τ * (π / n) ∈ Icc A B := by
    obtain ⟨v1, v2⟩ := hx.mem_vertical
    obtain ⟨u1, u2⟩ := hx.mem_horizontal
    push_cast at u1 u2
    have sq : a r ^ 2 + b' (r - 2 + 1) ^ 2 ≤ 16 := by
      rw [show r - 2 + 1 = r - 1 by ring]
      nlinarith [abs_le.1 hA.fst_self, abs_le.1 hA.snd_pred]
    have inσ : σ ∈ Icc τ₁ τ₂ := by
      refine (hA.mem_disc_of_mem_period hE' hc hc' ⟨by linarith, by linarith⟩).1.1 ?_
      rw [(mem_disc_iff_sq _).1, curve_apply_zero, curve_apply_one, hdiv, hx.fst_horizontal,
        hx.snd_horizontal]
      exact sq
    have inτ : τ ∈ Icc τ₁ τ₂ := ⟨by linarith, by linarith⟩
    constructor <;> refine ⟨?_, ?_⟩ <;> refine mul_le_mul_of_nonneg_right ?_ hp.le
    exacts [inσ.1, inσ.2, inτ.1, inτ.2]
  have hPQ : AddsKink P Q 0 4 0 A B (σ * (π / n)) (τ * (π / n)) := by
    refine ⟨⟨fun j s hs => ⟨hout j s hs, hover j s hs⟩, hdisc P hB hE hPc, hdisc Q hA hE' hQc⟩,
      eq_empty_of_forall_notMem ?_, ?_⟩
    · rintro ⟨s, t⟩ ⟨hs, ht, hst, he⟩
      rw [hPc, hPc] at he
      obtain ⟨_, _, g | g⟩ := meet hB hE hs ht hst he
      · exact h.plain.1 g.1.crosses
      · exact h.plain.2 g
    · ext ⟨s, t⟩
      constructor
      · rintro ⟨hs, ht, hst, he⟩
        rw [hQc, hQc] at he
        obtain ⟨τ', σ', g | g⟩ := meet hA hE' hs ht hst he
        · obtain ⟨hx', e1, e2⟩ := g
          have eσ : σ' = σ := by
            refine injOn_moving hc (a := a) (q := r - 2)
              (fun e => by
                have := (hA.loose.step_fst (r - 2)).1
                rw [e, sub_self, abs_zero] at this
                linarith)
              ⟨by linarith [hx'.mem_horizontal.1], by linarith [hx'.mem_horizontal.2]⟩
              ⟨by linarith [hx.mem_horizontal.1], by linarith [hx.mem_horizontal.2]⟩
              (hx'.fst_horizontal.trans hx.fst_horizontal.symm)
          have eτ : τ' + 1 = τ + 1 := by
            refine injOn_moving hc (a := b') (q := r)
              (fun e => by
                have := (hA.loose.step_snd r).1
                rw [e, sub_self, abs_zero] at this
                linarith)
              ⟨by linarith [hx'.mem_vertical.1], by linarith [hx'.mem_vertical.2]⟩
              ⟨by linarith [hx.mem_vertical.1], by linarith [hx.mem_vertical.2]⟩
              (hx'.snd_vertical.trans hx.snd_vertical.symm)
          rw [mem_singleton_iff, Prod.mk.injEq, ← eσ, ← add_right_cancel eτ, ← e1, ← e2,
            div_mul_cancel₀ _ hp.ne', div_mul_cancel₀ _ hp.ne']
          exact ⟨rfl, rfl⟩
        · exact absurd g h.plain_after
      · rintro ⟨rfl, rfl⟩
        refine ⟨hmem.1, hmem.2, mul_lt_mul_of_pos_right ?_ hp, ?_⟩
        · have u := hx.mem_horizontal.2
          push_cast at u
          linarith [hx.mem_vertical.1]
        · rw [hQc, hQc]
          ext k
          fin_cases k <;>
            simp [curve, hdiv, hx.fst_vertical, hx.fst_horizontal, hx.snd_vertical,
              hx.snd_horizontal]
  exact ⟨P, Q, hD.planeIsotopic ⟨K, c, L, hn, hc', hc, hB.loose, hl, hL, hP⟩,
    Or.inl (Or.inl ⟨_, _, _, _, _, _, _, hPQ⟩),
    (hD'.planeIsotopic ⟨K, c, M, hn, hc', hc, hA.loose, hl', hM, hQ⟩).symm⟩

end LowDimensionalTopology.GridPicture
