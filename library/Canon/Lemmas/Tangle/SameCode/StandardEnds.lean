/-
Tangles whose arcs enter the box vertically with unit speed.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Tangle.FramedStraighten
import Canon.Tangle.EndWord

/-!
# Standard ends

A tangle has standard ends when its arcs run vertically and with unit speed near their end points.
Two such tangles with the same end points agree near them.  A tangle with vertical ends gets
standard ends by a change of parametrisation.

## Main definitions and results

* `TangleB.exists_isReparamVia`: the tangle with given changes of parametrisation.
* `TangleB.HasStandardEnds`: the arcs enter the box vertically with unit speed.
* `TangleB.HasVerticalEnds.exists_hasStandardEnds`: a change of parametrisation gives standard ends.
-/

open Set Filter Topology
open scoped ContDiff

namespace TangleB

variable {k l : ℕ}

/-- Changes of parametrisation of the components of a tangle, with a numbering of them, lead to a
tangle. -/
theorem exists_isReparamVia (T : TangleB k l) (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin l))
    {φ : Fin k → ℝ → ℝ} {ψ : Fin l → ℝ → ℝ} (hφ : ∀ i, IsIncrDiffeo (φ i) ∧ φ i 0 = 0 ∧ φ i 1 = 1)
    (hψ : ∀ j, IsIncrDiffeo (ψ j) ∧ ∀ t, ψ j (t + 1) = ψ j t + 1) :
    ∃ S : TangleB k l, T.IsReparamVia S σ τ φ ψ ∧ ∀ i t, S.arc (σ i) t = T.arc i (φ i t) := by
  have hs : ∀ i, ContDiff ℝ ∞ fun t => T.arc (σ.symm i) (φ (σ.symm i) t) := fun i =>
    (T.arc_contDiff _).comp (hφ _).1.contDiff
  have h : T.IsReparamOf T.width T.height (fun i t => T.arc (σ.symm i) (φ (σ.symm i) t))
      fun j t => T.circle (τ.symm j) (ψ (τ.symm j) t) :=
    ⟨σ, τ, φ, ψ, rfl, rfl, fun i => ⟨(hφ i).1, (hφ i).2.1, (hφ i).2.2, fun t _ => by simp⟩,
      fun j => ⟨(hψ j).1, (hψ j).2, fun t => by simp⟩⟩
  refine ⟨mkOfReparam _ _ _ _ hs ⟨T, h⟩, IsReparamVia.of_forall rfl rfl
    (fun i => ⟨(hφ i).1, (hφ i).2.1, (hφ i).2.2, fun t _ => ?_⟩)
    (fun j => ⟨(hψ j).1, (hψ j).2, fun t => ?_⟩), fun i t => ?_⟩
  · show T.arc (σ.symm (σ i)) (φ (σ.symm (σ i)) t) = _
    rw [Equiv.symm_apply_apply]
  · show T.circle (τ.symm (τ j)) (ψ (τ.symm (τ j)) t) = _
    rw [Equiv.symm_apply_apply]
  · show T.arc (σ.symm (σ i)) (φ (σ.symm (σ i)) t) = _
    rw [Equiv.symm_apply_apply]

/-- The arcs of the tangle enter the box vertically with unit speed: at the time `τ`, counted from
the end point into the box, the arc is at distance `τ` from the face of the end point, up to
`|τ| = ε`. -/
def HasStandardEnds (S : TangleB k l) (ε : ℝ) : Prop :=
  ∀ e : Fin k × Bool, ∀ τ, |τ| ≤ ε → S.arc e.1 (if e.2 then 1 - τ else τ) =
    ((S.endPoint e).1, 0, if (S.endPoint e).2.2 = 0 then τ else S.height - τ)

/-- Standard ends remain so up to a shorter time. -/
theorem HasStandardEnds.mono {S : TangleB k l} {ε ε' : ℝ} (h : S.HasStandardEnds ε) (hε : ε' ≤ ε) :
    S.HasStandardEnds ε' := fun e τ hτ => h e τ (hτ.trans hε)

/-- **Standard ends by a change of parametrisation.**  A tangle whose arcs are vertical near their
end points has a reparametrisation with standard ends; the end points keep their numbers. -/
theorem HasVerticalEnds.exists_hasStandardEnds {T : TangleB k l} (hv : T.HasVerticalEnds) :
    ∃ S : TangleB k l, T.IsReparam S ∧ S.endPoint = T.endPoint ∧
      ∃ ε, 0 < ε ∧ S.HasStandardEnds ε := by
  obtain ⟨U, hTU, hU, hUv, hUe⟩ := hv.exists_isReparam_hasStraightEnds
  -- the velocity of the end `e`, directed into the box
  obtain ⟨s, hs⟩ : ∃ s : Fin k × Bool → ℝ, ∀ e, s e ≠ 0 ∧ ∀ᶠ τ in 𝓝 (0 : ℝ),
      U.arc e.1 (if e.2 then 1 - τ else τ) =
        ((U.endPoint e).1, 0, (U.endPoint e).2.2 + s e * τ) := by
    refine ⟨fun e => if e.2 then -(deriv (U.arc e.1) 1).2.2 else (deriv (U.arc e.1) 0).2.2, ?_⟩
    rintro ⟨i, b⟩
    obtain ⟨⟨ε, hε, h⟩, -⟩ := hU i
    obtain ⟨ε', hε', hv'⟩ := hUv i
    have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), |τ| < ε :=
      (continuous_abs.tendsto' 0 0 abs_zero).eventually (gt_mem_nhds hε)
    have key : ∀ t, t = 0 ∨ t = 1 → (deriv (U.arc i) t).1 = 0 ∧ (deriv (U.arc i) t).2.1 = 0 ∧
        (deriv (U.arc i) t).2.2 ≠ 0 := by
      intro t ht
      have h1 : t ∈ Icc 0 ε' ∪ Icc (1 - ε') 1 := by
        rcases ht with rfl | rfl
        · exact Or.inl ⟨le_rfl, hε'.le⟩
        · exact Or.inr ⟨by linarith, le_rfl⟩
      refine ⟨(hv' t h1).1, (hv' t h1).2, fun h0 => U.arc_deriv_ne_zero i t ?_
        (Prod.ext (hv' t h1).1 (Prod.ext (hv' t h1).2 h0))⟩
      rcases ht with rfl | rfl <;> simp
    cases b
    · obtain ⟨k1, k2, k3⟩ := key 0 (Or.inl rfl)
      refine ⟨by simpa using k3, hev.mono fun τ hτ => ?_⟩
      have h2 := (h τ hτ).1
      simp only [Bool.false_eq_true, if_false, endPoint]
      rw [h2]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [k1]
      · simp [k2, (U.arc_zero_mem i).2.2.1]
      · simp [mul_comm]
    · obtain ⟨k1, k2, k3⟩ := key 1 (Or.inr rfl)
      refine ⟨by simpa using k3, hev.mono fun τ hτ => ?_⟩
      have h2 := (h (-τ) (by rwa [abs_neg])).2
      simp only [if_true, endPoint]
      rw [sub_eq_add_neg, h2]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [k1]
      · simp [k2, (U.arc_one_mem i).2.2.1]
      · simp [mul_comm]
  -- it points into the box
  have hface : ∀ e, (U.endPoint e).2.2 = 0 ∧ 0 < s e ∨
      (U.endPoint e).2.2 ≠ 0 ∧ (U.endPoint e).2.2 = U.height ∧ s e < 0 := by
    rintro ⟨i, b⟩
    obtain ⟨h0, h1⟩ := hs (i, b)
    obtain ⟨τ, ⟨hτ, hτ1⟩, hτ0⟩ := (((h1.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).and
        (self_mem_nhdsWithin (s := Ioi 0))).exists
    have hτ0 : 0 < τ := hτ0
    have hbox := U.arc_mem_openBox i (if b then 1 - τ else τ) (by
      cases b
      · exact hτ1
      · exact ⟨by simp only [if_true]; linarith [hτ1.2], by simp only [if_true]; linarith⟩)
    simp only at hτ
    rw [hτ] at hbox
    obtain ⟨-, -, -, -, hz0, hz1⟩ := hbox
    simp only at hz0 hz1
    have hmem : (U.endPoint (i, b)).2.2 = 0 ∨ (U.endPoint (i, b)).2.2 = U.height := by
      cases b
      · exact (U.arc_zero_mem i).2.2.2
      · exact (U.arc_one_mem i).2.2.2
    rcases hmem with h | h
    · rw [h, zero_add] at hz0
      exact Or.inl ⟨h, (pos_iff_pos_of_mul_pos hz0).2 hτ0⟩
    · refine Or.inr ⟨by rw [h]; exact U.height_pos.ne', h, ?_⟩
      rw [h] at hz1
      by_contra hn
      nlinarith [mul_nonneg (not_lt.1 hn) hτ0.le]
  have habs : ∀ e, 0 < |s e| := fun e => abs_pos.2 (hs e).1
  -- the changes of parametrisation
  have hφ : ∀ i, ∃ φ : ℝ → ℝ, (IsIncrDiffeo φ ∧ φ 0 = 0 ∧ φ 1 = 1) ∧ ∃ a > 0, ∀ τ ≤ a,
      φ τ = τ / |s (i, false)| ∧ φ (1 - τ) = 1 - τ / |s (i, true)| := by
    intro i
    set p := |s (i, false)|
    set q := |s (i, true)|
    have hp : 0 < p := habs _
    have hq : 0 < q := habs _
    set a := min (1 / 4) (min (p / 4) (q / 4)) with ha
    have ha0 : 0 < a := by positivity
    have h1 : a ≤ 1 / 4 := min_le_left _ _
    have h2 : a ≤ p / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : a ≤ q / 4 := (min_le_right _ _).trans (min_le_right _ _)
    have h4 : a / p ≤ 1 / 4 := by rw [div_le_iff₀ hp]; linarith
    have h5 : a / q ≤ 1 / 4 := by rw [div_le_iff₀ hq]; linarith
    obtain ⟨φ, hφ, hφd, hφ0, hφ1⟩ := SmoothReparam.exists_contDiff_deriv_pos_eq_affine (a := a)
      (b := 1 - a) (α₀ := 1 / p) (β₀ := 0) (α₁ := 1 / q) (β₁ := 1 - 1 / q) (by linarith)
      (by positivity) (by positivity) (by
        have e1 : 1 / p * a = a / p := by ring
        have e2 : 1 / q * (1 - a) + (1 - 1 / q) = 1 - a / q := by ring
        rw [e2, add_zero, e1]
        linarith)
    have hl : ∀ τ ≤ a, φ τ = τ / p := fun τ hτ => by rw [hφ0 τ hτ]; ring
    have hr : ∀ τ ≤ a, φ (1 - τ) = 1 - τ / q := fun τ hτ => by rw [hφ1 _ (by linarith)]; ring
    refine ⟨φ, ⟨⟨hφ, hφd, ?_⟩, by rw [hl 0 ha0.le, zero_div], ?_⟩, a, ha0, fun τ hτ =>
      ⟨hl τ hτ, hr τ hτ⟩⟩
    · refine hφ.continuous.surjective ?_ ?_
      · refine (tendsto_atTop_add_const_right _ (1 - 1 / q)
          (tendsto_id.const_mul_atTop (by positivity : 0 < 1 / q))).congr' ?_
        filter_upwards [eventually_ge_atTop (1 - a)] with t ht
        rw [hφ1 t ht]
        rfl
      · refine (tendsto_id.const_mul_atBot (by positivity : 0 < 1 / p)).congr' ?_
        filter_upwards [eventually_le_atBot a] with t ht
        rw [hφ0 t ht, add_zero]
        rfl
    · have := hr 0 ha0.le
      rwa [sub_zero, zero_div, sub_zero] at this
  choose φ hφ a ha hφa using hφ
  obtain ⟨S, hUS, hS⟩ := U.exists_isReparamVia 1 1 hφ (ψ := fun _ t => t)
    (fun _ => ⟨isIncrDiffeo_id, fun _ => rfl⟩)
  have hend : S.endPoint = U.endPoint := by
    funext e
    have h := hS e.1 (if e.2 then 1 else 0)
    unfold endPoint
    rw [show S.arc e.1 = S.arc ((1 : Equiv.Perm (Fin k)) e.1) from rfl, h]
    congr 1
    split_ifs
    · exact (hφ _).2.2
    · exact (hφ _).2.1
  refine ⟨S, hTU.trans ⟨_, _, _, _, hUS⟩, hend.trans ?_, ?_⟩
  · funext ⟨i, b⟩
    cases b
    · exact (hUe i).1
    · exact (hUe i).2
  have hev : ∀ e : Fin k × Bool, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ τ, |τ| ≤ ε →
      S.arc e.1 (if e.2 then 1 - τ else τ) =
        ((S.endPoint e).1, 0, if (S.endPoint e).2.2 = 0 then τ else S.height - τ) := by
    intro e
    obtain ⟨r, hr, hrs⟩ := Metric.eventually_nhds_iff.1 (hs e).2
    filter_upwards [Ioo_mem_nhdsGT (lt_min (ha e.1) (mul_pos hr (habs e)))] with ε hε τ hτ
    obtain ⟨hε1, hε2⟩ := lt_min_iff.1 hε.2
    have hτa : τ ≤ a e.1 := (le_abs_self τ).trans (hτ.trans hε1.le)
    have hu := hrs (y := τ / |s e|) (by
      rw [Real.dist_eq, sub_zero, abs_div, abs_abs, div_lt_iff₀ (habs e)]
      exact hτ.trans_lt hε2)
    have e1 : S.arc e.1 (if e.2 then 1 - τ else τ) =
        U.arc e.1 (if e.2 then 1 - τ / |s e| else τ / |s e|) := by
      rw [show S.arc e.1 = S.arc ((1 : Equiv.Perm (Fin k)) e.1) from rfl, hS]
      congr 1
      obtain ⟨i, b⟩ := e
      cases b
      · exact (hφa i τ hτa).1
      · exact (hφa i τ hτa).2
    rw [e1, hu, hend, ← hUS.height_eq]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show (U.endPoint e).2.2 + s e * (τ / |s e|) = _
    rcases hface e with ⟨h0, hp⟩ | ⟨h0, hH, hn⟩
    · rw [if_pos h0, h0, abs_of_pos hp]
      field_simp
      ring
    · rw [if_neg h0, hH, abs_of_neg hn]
      have : s e ≠ 0 := hn.ne
      field_simp
      ring
  obtain ⟨ε, hε, hε0⟩ := ((eventually_all.2 hev).and self_mem_nhdsWithin).exists
  exact ⟨ε, hε0, fun e τ hτ => hε e τ hτ⟩

end TangleB
