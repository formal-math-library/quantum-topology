/-
The chord diagram of feet given by parameters on one circle.
-/
import Canon.Lemmas.ChordDiagram.EndpointsOrder
import Canon.Lemmas.Vassiliev.Curve
import Canon.Vassiliev.Symbol

/-!
# The chord diagram of feet given by parameters on one circle

The chord diagram of a singular knot is read from the parameters of the preimages of its double
points.  This file collects what is needed to follow such parameters along a construction: the
diagram of feet given by real parameters on the circle `ℝ / 2πℤ` depends only on their cyclic
order.

* `Vassiliev.paramDiagram p`: the chord diagram of the chords with the feet `p l true` and
  `p l false`.
* `Vassiliev.paramDiagram_eq_of_window`: two families of feet that come in the same order, each
  read in a window of the length of a period, have the same diagram.
* `Vassiliev.paramDiagram_eq_of_nearMod`: two families of feet that lie in the same pairwise
  disjoint windows have the same diagram.
* `Vassiliev.chordDiagram_eq_paramDiagram`: the chord diagram of a singular knot.
-/

open scoped Manifold

namespace Vassiliev

variable {k : ℕ}

/-- The chord diagram of `k` chords on one circle whose feet are the points of the circle
`ℝ / 2πℤ` with the parameters `p l true` and `p l false`. -/
noncomputable def paramDiagram (p : Fin k → Bool → ℝ) : ChordDiagram.OnCircles 1 :=
  ChordDiagram.ofEndpoints fun l b => ((0 : Fin 1), toIcoMod Real.two_pi_pos 0 (p l b))

/-- The diagram of feet given by parameters may be read in any window of the length of a
period. -/
theorem paramDiagram_eq_toIcoMod (p : Fin k → Bool → ℝ) (t₀ : ℝ) :
    paramDiagram p = ChordDiagram.ofEndpoints fun l b =>
      ((0 : Fin 1), toIcoMod Real.two_pi_pos t₀ (p l b)) :=
  (ChordDiagram.ofEndpoints_toIcoMod Real.two_pi_pos (fun l b => ((0 : Fin 1), p l b))
    fun _ => t₀).symm

/-- **The diagram depends only on the cyclic order of the feet.** If the feet of `p`, read in
the window `[t₀, t₀ + 2π)`, and the feet of `p'`, read in the window `[t₀', t₀' + 2π)`, come in
the same order, the diagrams are equal. -/
theorem paramDiagram_eq_of_window {p p' : Fin k → Bool → ℝ} (t₀ t₀' : ℝ)
    (h : ∀ l b l' b',
      toIcoMod Real.two_pi_pos t₀ (p l b) ≤ toIcoMod Real.two_pi_pos t₀ (p l' b') ↔
        toIcoMod Real.two_pi_pos t₀' (p' l b) ≤ toIcoMod Real.two_pi_pos t₀' (p' l' b')) :
    paramDiagram p = paramDiagram p' := by
  rw [paramDiagram_eq_toIcoMod p t₀, paramDiagram_eq_toIcoMod p' t₀']
  exact ChordDiagram.ofEndpoints_congr (fun _ _ => rfl) fun l b l' b' _ => h l b l' b'

/-- A parameter at distance at most `ρ` from the representative of `c` in a window is at
distance at most `ρ` from `c` on the circle. -/
theorem exists_abs_sub_le_of_toIcoMod {t₀ c t ρ : ℝ}
    (h : |t - toIcoMod Real.two_pi_pos t₀ c| ≤ ρ) :
    ∃ m : ℤ, |t - c - m * (2 * Real.pi)| ≤ ρ := by
  refine ⟨-toIcoDiv Real.two_pi_pos t₀ c, ?_⟩
  have h1 := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos t₀ c
  rw [zsmul_eq_mul] at h1
  have e : t - c - ((-toIcoDiv Real.two_pi_pos t₀ c : ℤ) : ℝ) * (2 * Real.pi) =
      t - toIcoMod Real.two_pi_pos t₀ c := by
    push_cast
    linarith
  rw [e]
  exact h

/-- Feet that lie in pairwise disjoint windows of the circle have the diagram of the centres of
the windows. -/
theorem paramDiagram_eq_center {p c : Fin k → Bool → ℝ} {ρ : ℝ}
    (hp : ∀ l b, ∃ m : ℤ, |p l b - c l b - m * (2 * Real.pi)| ≤ ρ)
    (hsep : ∀ l b l' b', (l, b) ≠ (l', b') → ∀ t,
      (∃ m : ℤ, |t - c l b - m * (2 * Real.pi)| ≤ ρ) →
        ¬ ∃ m : ℤ, |t - c l' b' - m * (2 * Real.pi)| ≤ ρ) :
    paramDiagram p = paramDiagram c := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · unfold paramDiagram
    congr 1
    funext l
    exact l.elim0
  have hpi := Real.pi_pos
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin k, x₀ = ⟨0, hk⟩ := ⟨_, rfl⟩
  have hρ : 0 ≤ ρ := by
    obtain ⟨m, hm⟩ := hp x₀ true
    exact (abs_nonneg _).trans hm
  -- a window is shorter than the circle
  have hρπ : ρ < Real.pi := by
    by_contra hcon
    push Not at hcon
    refine hsep x₀ true x₀ false (by simp) (c x₀ false) ?_ ⟨0, by simpa using hρ⟩
    refine ⟨round ((c x₀ false - c x₀ true) / (2 * Real.pi)), ?_⟩
    have h1 := abs_sub_round ((c x₀ false - c x₀ true) / (2 * Real.pi))
    have h2 : c x₀ false - c x₀ true -
        (round ((c x₀ false - c x₀ true) / (2 * Real.pi)) : ℝ) * (2 * Real.pi) =
        ((c x₀ false - c x₀ true) / (2 * Real.pi) -
          round ((c x₀ false - c x₀ true) / (2 * Real.pi))) * (2 * Real.pi) := by
      field_simp
    rw [h2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, t₀ = c x₀ true - ρ := ⟨_, rfl⟩
  have hW0 : ∃ m : ℤ, |t₀ - c x₀ true - m * (2 * Real.pi)| ≤ ρ :=
    ⟨0, by rw [ht₀]; simp [abs_of_nonneg hρ]⟩
  have hW1 : ∃ m : ℤ, |t₀ + 2 * Real.pi - c x₀ true - m * (2 * Real.pi)| ≤ ρ :=
    ⟨1, by
      rw [ht₀]
      have e : c x₀ true - ρ + 2 * Real.pi - c x₀ true - ((1 : ℤ) : ℝ) * (2 * Real.pi) = -ρ := by
        push_cast
        ring
      rw [e, abs_neg, abs_of_nonneg hρ]⟩
  -- the window of every foot lies inside the window of parameters
  have hu : ∀ l b, t₀ ≤ toIcoMod Real.two_pi_pos t₀ (c l b) - ρ ∧
      toIcoMod Real.two_pi_pos t₀ (c l b) + ρ < t₀ + 2 * Real.pi := by
    intro l b
    have hm := toIcoMod_mem_Ico Real.two_pi_pos t₀ (c l b)
    by_cases hx : (l, b) = (x₀, true)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
      have e : toIcoMod Real.two_pi_pos t₀ (c l true) = c l true := by
        rw [toIcoMod_eq_self]
        exact ⟨by linarith, by linarith⟩
      rw [e]
      exact ⟨by linarith, by linarith⟩
    · constructor
      · by_contra hcon
        push Not at hcon
        refine hsep x₀ true l b (fun h => hx h.symm) t₀ hW0
          (exists_abs_sub_le_of_toIcoMod (t₀ := t₀) ?_)
        rw [abs_le]
        exact ⟨by linarith [hm.1], by linarith [hm.1]⟩
      · by_contra hcon
        push Not at hcon
        refine hsep x₀ true l b (fun h => hx h.symm) (t₀ + 2 * Real.pi) hW1
          (exists_abs_sub_le_of_toIcoMod (t₀ := t₀) ?_)
        rw [abs_le]
        exact ⟨by linarith [hm.2], by linarith [hm.2]⟩
  -- the feet of `p` in the window of parameters
  have hP : ∀ l b, |toIcoMod Real.two_pi_pos t₀ (p l b) -
      toIcoMod Real.two_pi_pos t₀ (c l b)| ≤ ρ := by
    intro l b
    obtain ⟨m, hm⟩ := hp l b
    have h1 := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos t₀ (c l b)
    rw [zsmul_eq_mul] at h1
    have hl := abs_le.1 hm
    have e : toIcoMod Real.two_pi_pos t₀ (p l b) =
        toIcoMod Real.two_pi_pos t₀ (c l b) + (p l b - c l b - m * (2 * Real.pi)) := by
      rw [toIcoMod_eq_iff]
      refine ⟨⟨by linarith [(hu l b).1, hl.1], by linarith [(hu l b).2, hl.2]⟩,
        m + toIcoDiv Real.two_pi_pos t₀ (c l b), ?_⟩
      rw [zsmul_eq_mul]
      push_cast
      linarith
    rw [e, add_sub_cancel_left]
    exact hm
  -- distinct feet have disjoint windows
  have hdis : ∀ l b l' b', (l, b) ≠ (l', b') →
      toIcoMod Real.two_pi_pos t₀ (c l b) < toIcoMod Real.two_pi_pos t₀ (c l' b') →
      toIcoMod Real.two_pi_pos t₀ (c l b) + ρ < toIcoMod Real.two_pi_pos t₀ (c l' b') - ρ := by
    intro l b l' b' hne hlt
    by_contra hcon
    push Not at hcon
    refine hsep l b l' b' hne (toIcoMod Real.two_pi_pos t₀ (c l' b') - ρ)
      (exists_abs_sub_le_of_toIcoMod (t₀ := t₀) ?_) (exists_abs_sub_le_of_toIcoMod (t₀ := t₀) ?_)
    · rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    · rw [abs_le]
      exact ⟨by linarith, by linarith⟩
  have hne' : ∀ l b l' b', (l, b) ≠ (l', b') →
      toIcoMod Real.two_pi_pos t₀ (c l b) ≠ toIcoMod Real.two_pi_pos t₀ (c l' b') := by
    intro l b l' b' hne heq
    refine hsep l b l' b' hne (toIcoMod Real.two_pi_pos t₀ (c l b))
      (exists_abs_sub_le_of_toIcoMod (t₀ := t₀) (by simpa using hρ))
      (exists_abs_sub_le_of_toIcoMod (t₀ := t₀) (by rw [heq]; simpa using hρ))
  refine paramDiagram_eq_of_window t₀ t₀ fun l b l' b' => ?_
  by_cases hx : (l, b) = (l', b')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
    exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  · have h1 := abs_le.1 (hP l b)
    have h2 := abs_le.1 (hP l' b')
    rcases lt_or_gt_of_ne (hne' l b l' b' hx) with hlt | hlt
    · have h3 := hdis l b l' b' hx hlt
      exact ⟨fun _ => hlt.le, fun _ => by linarith⟩
    · have h3 := hdis l' b' l b (fun h => hx h.symm) hlt
      exact ⟨fun h => by linarith, fun h => by linarith⟩

/-- **Feet in pairwise disjoint windows.** If the feet `p l b` and `p' l b` lie in the window
of half-width `ρ` around `c l b` on the circle, and these windows are pairwise disjoint, the
diagrams of `p` and `p'` are equal. -/
theorem paramDiagram_eq_of_nearMod {p p' c : Fin k → Bool → ℝ} {ρ : ℝ}
    (hp : ∀ l b, ∃ m : ℤ, |p l b - c l b - m * (2 * Real.pi)| ≤ ρ)
    (hp' : ∀ l b, ∃ m : ℤ, |p' l b - c l b - m * (2 * Real.pi)| ≤ ρ)
    (hsep : ∀ l b l' b', (l, b) ≠ (l', b') → ∀ t,
      (∃ m : ℤ, |t - c l b - m * (2 * Real.pi)| ≤ ρ) →
        ¬ ∃ m : ℤ, |t - c l' b' - m * (2 * Real.pi)| ≤ ρ) :
    paramDiagram p = paramDiagram p' :=
  (paramDiagram_eq_center hp hsep).trans (paramDiagram_eq_center hp' hsep).symm

/-- The chord diagram of a singular knot is the diagram of the parameters of the preimages of
its double points. -/
theorem chordDiagram_eq_paramDiagram
    (K : Knot.MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k) :
    K.chordDiagram = paramDiagram fun l b => (K.branch l b).2 := by
  unfold Knot.MarkedSingularLink.chordDiagram paramDiagram
  congr 1
  funext l b
  exact Prod.ext (Subsingleton.elim _ _) rfl

end Vassiliev
