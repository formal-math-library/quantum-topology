/-
At a cusp event the pairs of small depth of the component of the cusp are confined to a window
round the parameter of the cusp.
-/
import Canon.Lemmas.Tangle.BoardDepth
import Canon.Lemmas.Tangle.DepthWindow
import Canon.Lemmas.Tangle.EventCurl

/-!
# Pairs of small depth near a cusp event

A *pair* of depth `h` of a component of a tangle is a pair of parameters at which the component
passes through two points over the same point of the plane of the diagram, the first one at the
distance `h` in front of the second.  At the time of a cusp event the component of the cusp has
no pair of small depth, and at the times close to it the pairs of small depth have both
parameters close to the parameter of the cusp.

## Main results

* `TangleB.IsCuspEvent.exists_noPairAt_window`: the depth, and the window in which the pairs of
  at most this depth lie at the times close to the event.
-/

open Set Filter Reidemeister.Smooth
open scoped Topology ContDiff

namespace TangleB

variable {a c : ℕ}

/-- The compact set of pairs of parameters of the component `κ` in which the pairs of points of
the component are looked for: the unit square for an arc, and for a closed component the pairs
whose first parameter is within `1 / 2` of `t₀` and whose second parameter is within `1 / 2` of
the first. -/
def pairWindow (κ : Fin a ⊕ Fin c) (t₀ : ℝ) : Set (ℝ × ℝ) :=
  Sum.elim (fun _ => Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (fun _ => {z : ℝ × ℝ | |z.1 - t₀| ≤ 1 / 2 ∧ |z.2 - z.1| ≤ 1 / 2}) κ

/-- The window of pairs is compact. -/
theorem isCompact_pairWindow (κ : Fin a ⊕ Fin c) (t₀ : ℝ) : IsCompact (pairWindow κ t₀) := by
  rcases κ with i | j
  · exact isCompact_Icc.prod isCompact_Icc
  · have hcl : IsClosed ({z : ℝ × ℝ | |z.1 - t₀| ≤ 1 / 2} ∩ {z : ℝ × ℝ | |z.2 - z.1| ≤ 1 / 2}) :=
      (isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_le (by fun_prop) continuous_const)
    refine IsCompact.of_isClosed_subset
      ((isCompact_Icc (a := t₀ - 1) (b := t₀ + 1)).prod
        (isCompact_Icc (a := t₀ - 1) (b := t₀ + 1))) hcl ?_
    rintro ⟨x, y⟩ ⟨h1, h2⟩
    have h1' := abs_le.1 h1
    have h2' := abs_le.1 h2
    dsimp only at h1' h2'
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Every pair of parameters of a component is carried into the window of pairs by integers,
which vanish for an arc; the points of the component do not change. -/
theorem exists_int_mem_pairWindow (G : ℝ → TangleB a c) (κ : Fin a ⊕ Fin c) (t₀ : ℝ) {s t : ℝ}
    (hs : s ∈ familyDomain κ) (ht : t ∈ familyDomain κ) :
    ∃ m n : ℤ, (κ.isLeft → m = 0 ∧ n = 0) ∧ (s - m, t - n) ∈ pairWindow κ t₀ ∧
      ∀ u, familyCurve G κ u (s - m) = familyCurve G κ u s ∧
        familyCurve G κ u (t - n) = familyCurve G κ u t := by
  rcases κ with i | j
  · have h0 : (s - ((0 : ℤ) : ℝ), t - ((0 : ℤ) : ℝ)) = (s, t) := by simp
    refine ⟨0, 0, fun _ => ⟨rfl, rfl⟩, ?_, fun u => by simp⟩
    rw [h0]
    exact ⟨hs, ht⟩
  · refine ⟨round (s - t₀), round (t - (s - round (s - t₀))), by simp, ⟨?_, ?_⟩, fun u => ⟨?_, ?_⟩⟩
    · have h1 := abs_sub_round (s - t₀)
      have h2 : s - (round (s - t₀) : ℝ) - t₀ = s - t₀ - round (s - t₀) := by ring
      change |s - (round (s - t₀) : ℝ) - t₀| ≤ 1 / 2
      rw [h2]
      exact h1
    · have h1 := abs_sub_round (t - (s - round (s - t₀)))
      have h2 : t - (round (t - (s - round (s - t₀))) : ℝ) - (s - (round (s - t₀) : ℝ)) =
          t - (s - round (s - t₀)) - round (t - (s - round (s - t₀))) := by ring
      change |t - (round (t - (s - round (s - t₀))) : ℝ) - (s - (round (s - t₀) : ℝ))| ≤ 1 / 2
      rw [h2]
      exact h1
    · have h1 := (G u).circle_add_int j (s - (round (s - t₀) : ℝ)) (round (s - t₀))
      rw [sub_add_cancel] at h1
      exact h1.symm
    · have h1 := (G u).circle_add_int j
        (t - (round (t - (s - round (s - t₀))) : ℝ)) (round (t - (s - round (s - t₀))))
      rw [sub_add_cancel] at h1
      exact h1.symm

/-- Two parameters of a pair of the window at which the component passes through the same point
are equal. -/
theorem eq_of_mem_pairWindow (G : ℝ → TangleB a c) (u : ℝ) {κ : Fin a ⊕ Fin c} {t₀ : ℝ}
    {z : ℝ × ℝ} (hz : z ∈ pairWindow κ t₀)
    (h : familyCurve G κ u z.1 = familyCurve G κ u z.2) : z.1 = z.2 := by
  rcases κ with i | j
  · exact ((G u).arc_injective i i z.1 hz.1 z.2 hz.2 h).2
  · obtain ⟨-, n, hn⟩ := (G u).circle_eq_imp h
    have h2 := abs_le.1 hz.2
    have h3 : (n : ℝ) = 0 := by
      have h4 : |(n : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> linarith [h2.1, h2.2]
      exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
    linarith

/-- **Pairs of small depth near a cusp event.**  At a cusp event there is a depth `h₀ > 0` such
that at the time `e` the component of the cusp has no pair of depth at most `h₀`, and for every
`r > 0` and all times close to `e` its pairs of depth at most `h₀` have both parameters within
`r` of the parameter of the cusp, up to integers for a closed component. -/
theorem IsCuspEvent.exists_noPairAt_window {G : ℝ → TangleB a c} (hG : IsSmoothFamily G)
    {e : ℝ} (hd : HasNondegenerateDefects G e) {κ : Fin a ⊕ Fin c} {t₀ : ℝ}
    (h : IsCuspEvent G e κ t₀) :
    ∃ h₀ > 0, (∀ ε ∈ Ioc (0 : ℝ) h₀, (G e).NoPairAt κ ε) ∧
      ∀ r > 0, ∀ᶠ u in 𝓝 e, ∀ s ∈ familyDomain κ, ∀ t ∈ familyDomain κ, ∀ ε ∈ Ioc (0 : ℝ) h₀,
        familyCurve G κ u s = familyCurve G κ u t + ε • ((0, -1, 0) : ℝ × ℝ × ℝ) →
          ∃ m n : ℤ, (κ.isLeft → m = 0 ∧ n = 0) ∧ |s - m - t₀| < r ∧ |t - n - t₀| < r := by
  -- the projection of the component at the time of the event is injective near the cusp
  obtain ⟨κ', -, hcusp⟩ := exists_cusp isAreaForm_det2L (hG.contDiff_projCurve κ)
    h.deriv_eq_zero h.injective_fderiv (by rw [det2L_apply]; exact h.det_ne_zero)
  obtain ⟨δ, hδ, -, ε₁, hε₁, -, hinjW, -⟩ := hcusp 1 one_pos
  have hwin : InjOn (fun τ => proj (familyCurve G κ e τ)) (Icc (t₀ - δ) (t₀ + δ)) :=
    hinjW e (by simpa using hε₁) (by simp)
  -- the only zero of the projected velocity in the window of pairs is the cusp
  have hzero : ∀ s, (s, s) ∈ pairWindow κ t₀ →
      deriv (fun τ => proj (familyCurve G κ e τ)) s = 0 → s = t₀ := by
    intro s hs h0
    have hsdom : s ∈ familyDomain κ := by
      rcases κ with i | j
      · exact hs.1
      · exact mem_univ s
    have hx : projCurve G κ e s = projCurve G κ e t₀ :=
      hd.unique _ _ (Or.inl ⟨κ, s, hsdom, rfl, h0⟩)
        (Or.inl ⟨κ, t₀, h.mem, rfl, h.deriv_eq_zero⟩)
    obtain ⟨-, m, hm, hst⟩ := familyCurve_eq_imp G e hsdom h.mem (h.alone κ s hsdom hx)
    rcases κ with i | j
    · rw [hst, hm rfl]
      simp
    · have h1 := abs_le.1 hs.1
      dsimp only at h1
      have h3 : (m : ℝ) = 0 := by
        have h4 : |(m : ℝ)| < 1 := by
          rw [abs_lt]
          constructor <;> linarith [h1.1, h1.2]
        exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
      linarith
  obtain ⟨h₀, hh₀, hno, hnear⟩ := exists_depth_window (hG.contDiff_familyCurve κ)
    (isCompact_pairWindow κ t₀) (fun z hz => eq_of_mem_pairWindow G e hz) hzero hδ hwin
  refine ⟨h₀, hh₀, fun ε hε s hs t ht hst => ?_, fun r hr => ?_⟩
  · obtain ⟨m, n, -, hP, hper⟩ := exists_int_mem_pairWindow G κ t₀ hs ht
    refine hno _ hP ε hε ?_
    rw [(hper e).1, (hper e).2]
    rcases κ with i | j <;> exact hst
  · filter_upwards [hnear r hr] with u hu s hs t ht ε hε hst
    obtain ⟨m, n, hmn, hP, hper⟩ := exists_int_mem_pairWindow G κ t₀ hs ht
    exact ⟨m, n, hmn, hu _ hP ε hε (by rw [(hper u).1, (hper u).2]; exact hst)⟩

end TangleB
