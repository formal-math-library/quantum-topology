/-
A twist around a puncture of the sphere with three punctures.
-/
import Canon.Lemmas.Published5.Dumbbell
import Canon.Lemmas.Published5.StripRetraction

/-!
# A twist around a puncture

When a vertex of the fat graph `dumbbell` moves once around its loop, the edge that joins the loops
is drawn over this loop.  So the identity of the thickening is homotopic to a map that takes this
edge along the loop and the edge.

## Main definitions

* `Published5.dumbbell.twistPath`: the edge paths.
* `Published5.dumbbell.twist`: the homotopy on the graph.

## Main results

* `Published5.dumbbell.twist_homotopic`: the identity is homotopic to the last map.
* `Published5.dumbbell.twist_one`: the last map runs along the edge paths.
-/

noncomputable section

open Set unitInterval

namespace Published5.dumbbell

/-- The edge paths when the vertex has moved once around its loop. -/
def twistPath (h : Fin 6) : List (Fin 6) := ![[3, 0], [1, 2], [2], [3], [4], [5]] h

/-- The loop `2` begins and ends at its vertex. -/
theorem stripPoint_two_one :
    dumbbell.stripPoint (2 : Fin 6) 1 0 = dumbbell.stripPoint (2 : Fin 6) 0 0 :=
  (stripPoint_facePerm dumbbell (2 : Fin 6) 0).symm

/-- The point at the parameter `s` of the loop `2`, which is run through twice. -/
def loopPoint (s : ℝ) : dumbbell.surface :=
  if s ≤ 1 then dumbbell.stripPoint (2 : Fin 6) (projIcc 0 1 zero_le_one s) 0
  else dumbbell.stripPoint (2 : Fin 6) (projIcc 0 1 zero_le_one (s - 1)) 0

theorem continuous_strip (h : Fin 6) :
    Continuous fun s : ℝ => dumbbell.stripPoint h (projIcc 0 1 zero_le_one s) 0 :=
  (continuous_stripPoint (Γ := dumbbell) h).comp
    ((continuous_projIcc (h := zero_le_one)).prodMk continuous_const)

theorem continuous_loopPoint : Continuous loopPoint := by
  refine Continuous.if_le (continuous_strip 2)
    ((continuous_strip 2).comp (continuous_id.sub continuous_const)) continuous_id continuous_const
    fun s hs => ?_
  obtain rfl : s = 1 := hs
  simpa using stripPoint_two_one

theorem loopPoint_coe (x : I) : loopPoint x = dumbbell.stripPoint (2 : Fin 6) x 0 := by
  rw [loopPoint, if_pos x.2.2, projIcc_val]

theorem loopPoint_coe_add_one (x : I) :
    loopPoint (x + 1) = dumbbell.stripPoint (2 : Fin 6) x 0 := by
  rcases x.2.1.eq_or_lt with hx | hx
  · obtain rfl : x = 0 := Subtype.ext hx.symm
    rw [loopPoint, if_pos (by simp)]
    simpa using stripPoint_two_one
  · rw [loopPoint, if_neg (by linarith), add_sub_cancel_right, projIcc_val]

/-- The image of the edge that joins the loops, at the time `t`. -/
def barPoint (t x : ℝ) : dumbbell.surface :=
  if (1 + t) * x ≤ t then loopPoint (t - (1 + t) * x)
  else dumbbell.stripPoint (0 : Fin 6) (projIcc 0 1 zero_le_one ((1 + t) * x - t)) 0

theorem continuous_barPoint : Continuous fun p : ℝ × ℝ => barPoint p.1 p.2 := by
  refine Continuous.if_le (continuous_loopPoint.comp (by fun_prop))
    ((continuous_strip 0).comp (by fun_prop)) (by fun_prop) continuous_fst fun p hp => ?_
  have h0 : loopPoint 0 = dumbbell.stripPoint (2 : Fin 6) 0 0 := by simpa using loopPoint_coe 0
  rw [hp, sub_self, h0]
  simpa using stripPoint_rot dumbbell (0 : Fin 6)

/-- The image of a half-edge at the time `t`. -/
def twistPoint (t : ℝ) (h : Fin 6) (x : I) : dumbbell.surface :=
  ![barPoint t x, barPoint t (σ x), loopPoint (x + t), loopPoint (σ x + t),
    dumbbell.stripPoint (4 : Fin 6) x 0, dumbbell.stripPoint (5 : Fin 6) x 0] h

/-- The image of the vertex of a half-edge at the time `t`. -/
def twistVertex (t : ℝ) (h : Fin 6) : dumbbell.surface :=
  if h = 0 ∨ h = 2 ∨ h = 3 then loopPoint t else dumbbell.stripPoint (4 : Fin 6) 0 0

/-- Every half-edge starts at the image of its vertex. -/
theorem twistPoint_zero (t : I) (h : Fin 6) : twistPoint t h 0 = twistVertex t h := by
  have h5 : dumbbell.stripPoint (5 : Fin 6) 0 0 = dumbbell.stripPoint (4 : Fin 6) 0 0 :=
    stripPoint_rot dumbbell (4 : Fin 6)
  have h1 : barPoint t 1 = dumbbell.stripPoint (4 : Fin 6) 0 0 := by
    rw [barPoint, if_neg (by linarith), mul_one, add_sub_cancel_right]
    have h2 := stripPoint_opp dumbbell (0 : Fin 6) 1
    rw [symm_one] at h2
    simpa using h2.symm.trans ((stripPoint_rot dumbbell (5 : Fin 6)).trans h5)
  fin_cases h
  · change barPoint t 0 = loopPoint t
    rw [barPoint, mul_zero, if_pos t.2.1, sub_zero]
  · change barPoint t (σ 0) = dumbbell.stripPoint (4 : Fin 6) 0 0
    simpa using h1
  · change loopPoint ((0 : I) + t) = loopPoint t
    simp
  · change loopPoint ((σ 0 : I) + t) = loopPoint t
    rw [symm_zero, Icc.coe_one, add_comm, loopPoint_coe_add_one, loopPoint_coe]
  · rfl
  · exact h5

/-- The images of opposite half-edges are the same with opposite directions. -/
theorem twistPoint_opp (t : ℝ) (h : Fin 6) (x : I) :
    twistPoint t (dumbbell.opp h) (σ x) = twistPoint t h x := by
  have h4 : dumbbell.stripPoint (5 : Fin 6) (σ x) 0 = dumbbell.stripPoint (4 : Fin 6) x 0 :=
    stripPoint_opp dumbbell (4 : Fin 6) x
  have h5 : dumbbell.stripPoint (4 : Fin 6) (σ x) 0 = dumbbell.stripPoint (5 : Fin 6) x 0 :=
    stripPoint_opp dumbbell (5 : Fin 6) x
  have e : σ (σ x) = x := symm_symm x
  fin_cases h
  · change barPoint t (σ (σ x)) = barPoint t x
    rw [e]
  · rfl
  · change loopPoint (σ (σ x) + t) = loopPoint (x + t)
    rw [e]
  · rfl
  · exact h4
  · exact h5

/-- The map of the thickened graph at the time `t`. -/
def twistMap (t : I) : dumbbell.surface → dumbbell.surface :=
  Quot.lift (r := dumbbell.StripRel) (fun p => twistPoint t p.1 p.2.1) (by
    rintro _ _ (⟨h, x⟩ | ⟨h, y⟩)
    · exact (twistPoint_opp t h x).symm
    · have key : ∀ h : Fin 6, (dumbbell.facePerm h = 0 ∨ dumbbell.facePerm h = 2 ∨
          dumbbell.facePerm h = 3) ↔ (dumbbell.opp h = 0 ∨ dumbbell.opp h = 2 ∨
            dumbbell.opp h = 3) := by decide
      have h1 : twistVertex t (dumbbell.facePerm h) = twistVertex t (dumbbell.opp h) := by
        simp only [twistVertex, key h]
      have h2 := twistPoint_opp t h 1
      rw [symm_one] at h2
      exact h2.symm.trans ((twistPoint_zero t _).trans (h1.symm.trans (twistPoint_zero t _).symm)))

theorem continuous_twistPoint (h : Fin 6) :
    Continuous fun p : I × I => twistPoint p.1 h p.2 := by
  fin_cases h
  exacts [continuous_barPoint.comp
      (by fun_prop : Continuous fun p : I × I => ((p.1 : ℝ), (p.2 : ℝ))),
    continuous_barPoint.comp (by fun_prop : Continuous fun p : I × I => ((p.1 : ℝ), (σ p.2 : ℝ))),
    continuous_loopPoint.comp (by fun_prop : Continuous fun p : I × I => (p.2 : ℝ) + p.1),
    continuous_loopPoint.comp (by fun_prop : Continuous fun p : I × I => (σ p.2 : ℝ) + p.1),
    (continuous_stripPoint (Γ := dumbbell) 4).comp (continuous_snd.prodMk continuous_const),
    (continuous_stripPoint (Γ := dumbbell) 5).comp (continuous_snd.prodMk continuous_const)]

/-- The homotopy that moves the vertex of the loop `2` once around this loop. -/
def twist : C(I × dumbbell.surface, dumbbell.surface) where
  toFun p := twistMap p.1 p.2
  continuous_toFun := continuous_of_strips fun h => (continuous_twistPoint h).comp
    (by fun_prop : Continuous fun p : I × I × Ico (0 : ℝ) 1 => (p.1, p.2.1))

/-- The homotopy begins at the identity of the graph. -/
theorem twist_zero (h : Fin 6) (x : I) (y : Ico (0 : ℝ) 1) :
    twist (0, dumbbell.stripPoint h x y) = dumbbell.stripPoint h x 0 := by
  have h0 (x : I) : barPoint (0 : I) x = dumbbell.stripPoint (0 : Fin 6) x 0 := by
    rcases x.2.1.eq_or_lt with hx | hx
    · obtain rfl : x = 0 := Subtype.ext hx.symm
      exact (twistPoint_zero 0 0).trans ((loopPoint_coe 0).trans (stripPoint_rot dumbbell 0))
    · rw [barPoint, if_neg (by simpa using hx)]
      simp
  have h2 (x : I) : loopPoint ((x : ℝ) + (0 : I)) = dumbbell.stripPoint (2 : Fin 6) x 0 := by
    simpa using loopPoint_coe x
  change twistPoint (0 : I) h x = _
  fin_cases h
  exacts [h0 x, (h0 (σ x)).trans (stripPoint_opp dumbbell (1 : Fin 6) x), h2 x,
    (h2 (σ x)).trans (stripPoint_opp dumbbell (3 : Fin 6) x), rfl, rfl]

/-- At the end the edge that joins the loops runs first along the loop and then along itself. -/
theorem barPoint_one {x s : ℝ} (hs : s ∈ I) :
    (2 * x = s → barPoint 1 x = dumbbell.stripPoint (3 : Fin 6) ⟨s, hs⟩ 0) ∧
      (2 * x = 1 + s → barPoint 1 x = dumbbell.stripPoint (0 : Fin 6) ⟨s, hs⟩ 0) := by
  have e : (1 + 1) * x = 2 * x := by ring
  rw [barPoint, e]
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [hx, if_pos hs.2]
    exact (loopPoint_coe (σ ⟨s, hs⟩)).trans (stripPoint_opp dumbbell (3 : Fin 6) _)
  · rcases hs.1.eq_or_lt with h0 | h0
    · subst h0
      rw [hx, if_pos (by norm_num)]
      refine .trans ?_ (stripPoint_rot dumbbell (0 : Fin 6))
      simpa using loopPoint_coe 0
    · rw [hx, if_neg (by linarith), add_sub_cancel_left]
      exact congrArg (dumbbell.stripPoint _ · 0) (projIcc_val zero_le_one ⟨s, hs⟩)

/-- At the end every half-edge runs along its edge path. -/
theorem twist_one (h : Fin 6) (i : Fin (twistPath h).length) (x s : I)
    (hx : (twistPath h).length * (x : ℝ) = i + s) :
    twist (1, dumbbell.stripPoint h x 0) = dumbbell.stripPoint (twistPath h)[i] s 0 := by
  have single {x : I} (i : Fin 1) (hx : ((1 : ℕ) : ℝ) * x = i + s) : x = s :=
    Subtype.ext (by simpa using hx)
  change twistPoint (1 : I) h x = _
  have h2 (x : I) : loopPoint ((x : ℝ) + (1 : I)) = dumbbell.stripPoint (2 : Fin 6) x 0 :=
    loopPoint_coe_add_one x
  fin_cases h
  · have hx' : ((2 : ℕ) : ℝ) * x = i + s := hx
    fin_cases i
    · exact (barPoint_one s.2).1 (by simpa using hx')
    · exact (barPoint_one s.2).2 (by simpa using hx')
  · have hx' : ((2 : ℕ) : ℝ) * x = i + s := hx
    fin_cases i
    · refine ((barPoint_one (σ s).2).2 ?_).trans (stripPoint_opp dumbbell (1 : Fin 6) s)
      have : 2 * (x : ℝ) = s := by simpa using hx'
      rw [coe_symm_eq, coe_symm_eq]
      linarith
    · refine ((barPoint_one (σ s).2).1 ?_).trans (stripPoint_opp dumbbell (2 : Fin 6) s)
      have : 2 * (x : ℝ) = 1 + s := by simpa using hx'
      rw [coe_symm_eq, coe_symm_eq]
      linarith
  · obtain rfl := single i hx
    obtain rfl : i = ⟨0, Nat.one_pos⟩ := Subsingleton.elim (α := Fin 1) _ _
    exact h2 x
  · obtain rfl := single i hx
    obtain rfl : i = ⟨0, Nat.one_pos⟩ := Subsingleton.elim (α := Fin 1) _ _
    exact (h2 (σ x)).trans (stripPoint_opp dumbbell (3 : Fin 6) x)
  · obtain rfl := single i hx
    obtain rfl : i = ⟨0, Nat.one_pos⟩ := Subsingleton.elim (α := Fin 1) _ _
    rfl
  · obtain rfl := single i hx
    obtain rfl : i = ⟨0, Nat.one_pos⟩ := Subsingleton.elim (α := Fin 1) _ _
    rfl

/-- The identity is homotopic to the last map. -/
theorem twist_homotopic :
    (ContinuousMap.id dumbbell.surface).Homotopic (twist.comp (.prodMk (.const _ 1) (.id _))) := by
  have h1 : (ContinuousMap.id dumbbell.surface).Homotopic
      (twist.comp (.prodMk (.const _ 0) (.id _))) :=
    ⟨{ toContinuousMap := squeeze dumbbell
       map_zero_left := squeeze_zero dumbbell
       map_one_left z := by
        obtain ⟨h, x, y⟩ := z
        refine .trans ?_ (twist_zero h x y).symm
        exact congrArg (dumbbell.stripPoint h x) (lower_one_left y) }⟩
  exact h1.trans
    ⟨{ toContinuousMap := twist, map_zero_left _ := rfl, map_one_left _ := rfl }⟩

end Published5.dumbbell
