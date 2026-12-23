/-
The blackboard framing of a tangle turned at a list of marks, as a framing of that tangle.
-/
import Canon.Lemmas.Tangle.BoardInvariance
import Canon.Lemmas.Tangle.FramedTurn
import Canon.Lemmas.Tangle.TurnPieces

/-!
# The blackboard framing turned at marks

A framed tangle whose projection is an immersion is determined up to fixed-end isotopy by its
tangle and the numbers of full turns its framing makes about the blackboard framing along the
components. Here these turns are concentrated near given marks.

* `Real.floorStep`: a smooth version of the floor function.
* `TangleB.markAngle`: the angle by which a list of marks turns the framing; away from the marks
  it is `TangleB.markFloor` full turns (`TangleB.markAngle_eq_markFloor`).
* `FramedTangleB.markFrame`: the blackboard framing turned by the angles of the marks, with its
  framing numbers (`FramedTangleB.framingNumber_markFrame`) and self-linking numbers
  (`FramedTangleB.selfLinking_markFrame`).
* `TangleB.markFloor_sub_markFloor_of_isPiece`, `TangleB.markFloor_sub_markFloor_of_isPiece_of_ne`:
  between two levels with exactly one mark between them, the turns are made on the piece
  through the marked point.
* `FramedTangleB.exists_fixedEndIsotopic_markFrame`: a framed tangle whose numbers exceed its
  blackboard numbers by the sums of the multiplicities of marks is fixed-end isotopic to the
  blackboard framing turned at the marks, whose parts between two levels around one mark have
  the multiplicity of the mark as the framing number of the marked strand.
-/

open Set
open scoped ContDiff

namespace Real

/-- A smooth version of the floor function, with steps of width `2ρ` centred at the integers:
between `n - ρ` and `n + ρ` it rises from `n - 1` to `n` along the smooth transition, and it is
constant between these steps. -/
noncomputable def floorStep (ρ x : ℝ) : ℝ :=
  ⌊x + ρ⌋ - 1 + smoothTransition ((x + ρ - ⌊x + ρ⌋) / (2 * ρ))

/-- Between `n - 1 + ρ` and `n + 1 - ρ` the smooth floor is given by one smooth formula. -/
theorem floorStep_eq {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2) {n : ℤ} {x : ℝ}
    (h1 : n - 1 + ρ ≤ x) (h2 : x ≤ n + 1 - ρ) :
    floorStep ρ x = n - 1 + smoothTransition ((x + ρ - n) / (2 * ρ)) := by
  have hf : ⌊x + ρ⌋ = n - 1 ∨ ⌊x + ρ⌋ = n ∨ ⌊x + ρ⌋ = n + 1 := by
    have h3 : n - 1 ≤ ⌊x + ρ⌋ := Int.le_floor.2 (by push_cast; linarith)
    have h4 : ⌊x + ρ⌋ < n + 2 := Int.floor_lt.2 (by push_cast; linarith)
    omega
  have h2ρ : (0 : ℝ) < 2 * ρ := by linarith
  rcases hf with hf | hf | hf
  · have h5 : x + ρ < n := by
      have := Int.lt_floor_add_one (x + ρ)
      rw [hf] at this
      push_cast at this
      linarith
    simp only [floorStep, hf]
    rw [smoothTransition.one_of_one_le (by
        rw [le_div_iff₀ h2ρ]
        push_cast
        linarith),
      smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) h2ρ.le)]
    push_cast
    ring
  · simp only [floorStep, hf]
  · have h5 : (n : ℝ) + 1 ≤ x + ρ := by
      have := Int.floor_le (x + ρ)
      rw [hf] at this
      push_cast at this
      exact this
    simp only [floorStep, hf]
    rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by
        push_cast
        linarith) h2ρ.le),
      smoothTransition.one_of_one_le (by
        rw [le_div_iff₀ h2ρ]
        linarith)]
    push_cast
    ring

/-- The smooth floor is smooth. -/
theorem contDiff_floorStep {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 2) :
    ContDiff ℝ ∞ (floorStep ρ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have h1 : ((⌊x + ρ⌋ : ℤ) : ℝ) - 1 + ρ < x := by
    have := Int.floor_le (x + ρ)
    linarith
  have h2 : x < ((⌊x + ρ⌋ : ℤ) : ℝ) + 1 - ρ := by
    have := Int.lt_floor_add_one (x + ρ)
    linarith
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ⌊x + ρ⌋ := ⟨_, rfl⟩
  rw [← hn] at h1 h2
  have h3 : ContDiffAt ℝ ∞
      (fun y : ℝ => (n : ℝ) - 1 + smoothTransition ((y + ρ - n) / (2 * ρ))) x :=
    (contDiff_const.add (smoothTransition.contDiff.comp
      (((contDiff_id.add contDiff_const).sub contDiff_const).div_const _))).contDiffAt
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds h1 h2] with y hy
  exact floorStep_eq hρ hρ'.le hy.1.le hy.2.le

/-- The smooth floor of a number at distance at least `ρ` from the integers is its floor. -/
theorem floorStep_of_le {ρ : ℝ} (hρ : 0 < ρ) {n : ℤ} {x : ℝ} (h1 : n + ρ ≤ x)
    (h2 : x ≤ n + 1 - ρ) : floorStep ρ x = n := by
  have hρ' : ρ ≤ 1 / 2 := by linarith
  rw [floorStep_eq hρ hρ' (by linarith) h2, smoothTransition.one_of_one_le (by
    rw [le_div_iff₀ (by linarith)]
    linarith)]
  ring

/-- The smooth floor commutes with the addition of an integer. -/
theorem floorStep_add_intCast (ρ x : ℝ) (k : ℤ) : floorStep ρ (x + k) = floorStep ρ x + k := by
  have h : ⌊x + k + ρ⌋ = ⌊x + ρ⌋ + k := by
    rw [show x + (k : ℝ) + ρ = x + ρ + k by ring, Int.floor_add_intCast]
  simp only [floorStep, h]
  push_cast
  rw [show x + (k : ℝ) + ρ - ((⌊x + ρ⌋ : ℝ) + k) = x + ρ - ⌊x + ρ⌋ by ring]
  ring

/-- The smooth floor of a number at distance at least `ρ` from all integers is its floor. -/
theorem floorStep_eq_floor {ρ : ℝ} (hρ : 0 < ρ) {x : ℝ} (h : ∀ k : ℤ, ρ ≤ |x - k|) :
    floorStep ρ x = ⌊x⌋ := by
  have h1 := h ⌊x⌋
  have h2 := h (⌊x⌋ + 1)
  rw [abs_of_nonneg (sub_nonneg.2 (Int.floor_le x))] at h1
  rw [abs_of_nonpos (by
    push_cast
    linarith [Int.lt_floor_add_one x])] at h2
  push_cast at h2
  exact floorStep_of_le hρ (by linarith) (by linarith)

end Real

namespace TangleB

variable {a c : ℕ}

/-- The weighted number of the marks of `M` on the component `κ` that lie before the parameter
`t`: the sum over these marks of the multiplicity times the integer part of the difference of
`t` and the parameter of the mark. -/
noncomputable def markFloor (M : List (Mark a c)) (κ : Fin a ⊕ Fin c) (t : ℝ) : ℤ :=
  ((M.filter fun m => m.comp = κ).map fun m => m.mult * ⌊t - m.param⌋).sum

/-- The angle by which the marks of `M` turn the framing at the parameter `t` of the component
`κ`: every mark on `κ` contributes its multiplicity times a full turn, made between the
parameters at distance `ρ` before and after the mark, once in every period of a closed
component. -/
noncomputable def markAngle (M : List (Mark a c)) (ρ : ℝ) (κ : Fin a ⊕ Fin c) (t : ℝ) : ℝ :=
  2 * Real.pi * ((M.filter fun m => m.comp = κ).map
    fun m => (m.mult : ℝ) * Real.floorStep ρ (t - m.param)).sum

/-- The angle of the marks is a smooth function of the parameter. -/
theorem contDiff_markAngle (M : List (Mark a c)) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (κ : Fin a ⊕ Fin c) : ContDiff ℝ ∞ (markAngle M ρ κ) := by
  have key : ∀ l : List (Mark a c), ContDiff ℝ ∞ fun t : ℝ =>
      (l.map fun m => (m.mult : ℝ) * Real.floorStep ρ (t - m.param)).sum := by
    intro l
    induction l with
    | nil => simpa using contDiff_const
    | cons m l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (contDiff_const.mul ((Real.contDiff_floorStep hρ hρ').comp
        (contDiff_id.sub contDiff_const))).add ih
  exact contDiff_const.mul (key _)

/-- After one period the angle of the marks has grown by as many full turns as the sum of the
multiplicities of the marks on the component. -/
theorem markAngle_add_one (M : List (Mark a c)) (ρ : ℝ) (κ : Fin a ⊕ Fin c) (t : ℝ) :
    markAngle M ρ κ (t + 1) = markAngle M ρ κ t + markSum M κ * (2 * Real.pi) := by
  have key : ∀ l : List (Mark a c),
      (l.map fun m => (m.mult : ℝ) * Real.floorStep ρ (t + 1 - m.param)).sum =
        (l.map fun m => (m.mult : ℝ) * Real.floorStep ρ (t - m.param)).sum +
          ((l.map Mark.mult).sum : ℤ) := by
    intro l
    induction l with
    | nil => simp
    | cons m l ih =>
      have e : Real.floorStep ρ (t + 1 - m.param) = Real.floorStep ρ (t - m.param) + 1 := by
        have := Real.floorStep_add_intCast ρ (t - m.param) 1
        rw [Int.cast_one] at this
        rw [← this]
        congr 1
        ring
      simp only [List.map_cons, List.sum_cons, ih, e]
      push_cast
      ring
  rw [markAngle, markAngle, key, markSum]
  ring

/-- At a parameter at distance at least `ρ` from the marks of its component, and from their
translates by integers, the angle of the marks is an integer number of full turns. -/
theorem markAngle_eq_markFloor (M : List (Mark a c)) {ρ : ℝ} (hρ : 0 < ρ)
    {κ : Fin a ⊕ Fin c} {t : ℝ}
    (h : ∀ m ∈ M, m.comp = κ → ∀ k : ℤ, ρ ≤ |t - m.param - k|) :
    markAngle M ρ κ t = markFloor M κ t * (2 * Real.pi) := by
  have key : ∀ l : List (Mark a c), (∀ m ∈ l, ∀ k : ℤ, ρ ≤ |t - m.param - k|) →
      (l.map fun m => (m.mult : ℝ) * Real.floorStep ρ (t - m.param)).sum =
        ((l.map fun m => m.mult * ⌊t - m.param⌋).sum : ℤ) := by
    intro l
    induction l with
    | nil => simp
    | cons m l ih =>
      intro hl
      simp only [List.map_cons, List.sum_cons]
      rw [ih fun m' hm' => hl m' (List.mem_cons_of_mem _ hm'),
        Real.floorStep_eq_floor hρ (hl m List.mem_cons_self)]
      push_cast
      ring
  rw [markAngle, markFloor, key _ fun m hm => h m (List.mem_filter.1 hm).1
    (by simpa using (List.mem_filter.1 hm).2)]
  ring

/-- A parameter in `[0, 1]` stays at distance at least `ρ` from the translates by non-zero
integers of a parameter in `[ρ, 1 - ρ]`. -/
theorem le_abs_sub_sub_intCast {ρ t p : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hp1 : ρ ≤ p)
    (hp2 : p ≤ 1 - ρ) {k : ℤ} (hk : k ≠ 0) : ρ ≤ |t - p - k| := by
  rcases lt_or_gt_of_ne hk with h | h
  · have h' : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
    exact le_trans (by linarith [ht.1]) (le_abs_self _)
  · have h' : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt h
    exact le_trans (by linarith [ht.2]) (neg_le_abs _)

/-- **A radius for the marks.** For marks at interior points of a tangle and `η > 0` there is a
radius `ρ` such that the points of a component whose parameters differ by at most `ρ` from the
parameter of a mark lie at heights that differ by less than `η` from the height of the mark,
and such that the marks on the arcs have parameters between `ρ` and `1 - ρ`. -/
theorem exists_markRadius (S : TangleB a c) {M : List (Mark a c)}
    (hd : ∀ m ∈ M, m.param ∈ familyDomain (a := a) (c := c) m.comp)
    (hM0 : ∀ m ∈ M, 0 < m.height S ∧ m.height S < S.height) {η : ℝ} (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 2 ∧
      (∀ m ∈ M, ∀ τ : ℝ, |τ - m.param| ≤ ρ → |(S.comp m.comp τ).2.2 - m.height S| < η) ∧
      ∀ m ∈ M, ∀ i, m.comp = Sum.inl i → ρ ≤ m.param ∧ m.param ≤ 1 - ρ := by
  induction M with
  | nil => exact ⟨1 / 4, by norm_num, by norm_num, by simp, by simp⟩
  | cons m M ih =>
    obtain ⟨ρ₀, hρ₀, hρ₀', h1, h2⟩ := ih (fun m' hm' => hd m' (List.mem_cons_of_mem _ hm'))
      fun m' hm' => hM0 m' (List.mem_cons_of_mem _ hm')
    -- the radius of the new mark
    have hc : ContinuousAt (fun τ => (S.comp m.comp τ).2.2) m.param :=
      (continuous_snd.comp (continuous_snd.comp (S.comp_contDiff m.comp).continuous)).continuousAt
    obtain ⟨δ, hδ, hδm⟩ := Metric.continuousAt_iff.1 hc η hη
    obtain ⟨ρ₁, hρ₁, hρ₁m⟩ : ∃ ρ₁ : ℝ, 0 < ρ₁ ∧
        ∀ i, m.comp = Sum.inl i → ρ₁ ≤ m.param ∧ m.param ≤ 1 - ρ₁ := by
      rcases hκ : m.comp with i | j
      · have hp : m.param ∈ Icc (0 : ℝ) 1 := by
          have := hd m List.mem_cons_self
          rw [hκ] at this
          exact this
        have hh := hM0 m List.mem_cons_self
        have hz : m.height S = (S.arc i m.param).2.2 := by
          rw [Mark.height, hκ]
          rfl
        have h0 : m.param ≠ 0 := fun e => by
          rcases S.arc_end_snd_snd i (e := m.param) (Or.inl e) with h | h
          · rw [← hz] at h
            linarith [hh.1]
          · rw [← hz] at h
            linarith [hh.2]
        have h1' : m.param ≠ 1 := fun e => by
          rcases S.arc_end_snd_snd i (e := m.param) (Or.inr e) with h | h
          · rw [← hz] at h
            linarith [hh.1]
          · rw [← hz] at h
            linarith [hh.2]
        have hp0 : 0 < m.param := lt_of_le_of_ne hp.1 (Ne.symm h0)
        have hp1 : m.param < 1 := lt_of_le_of_ne hp.2 h1'
        refine ⟨min m.param (1 - m.param), lt_min hp0 (by linarith), fun i' _ =>
          ⟨min_le_left _ _, ?_⟩⟩
        have := min_le_right m.param (1 - m.param)
        linarith
      · exact ⟨1, one_pos, fun i' h' => by simp at h'⟩
    refine ⟨min ρ₀ (min (δ / 2) ρ₁), lt_min hρ₀ (lt_min (by linarith) hρ₁),
      lt_of_le_of_lt (min_le_left _ _) hρ₀', ?_, ?_⟩
    · intro m' hm' τ hτ
      rcases List.mem_cons.1 hm' with rfl | hm'
      · have hτ' : dist τ m'.param < δ := by
          rw [Real.dist_eq]
          have := (min_le_right ρ₀ (min (δ / 2) ρ₁)).trans (min_le_left _ _)
          linarith
        exact hδm hτ'
      · exact h1 m' hm' τ (hτ.trans (min_le_left _ _))
    · intro m' hm' i hi
      rcases List.mem_cons.1 hm' with rfl | hm'
      · have hle : min ρ₀ (min (δ / 2) ρ₁) ≤ ρ₁ :=
          (min_le_right ρ₀ (min (δ / 2) ρ₁)).trans (min_le_right _ _)
        exact ⟨hle.trans (hρ₁m i hi).1, by linarith [(hρ₁m i hi).2]⟩
      · have hle : min ρ₀ (min (δ / 2) ρ₁) ≤ ρ₀ := min_le_left _ _
        exact ⟨hle.trans (h2 m' hm' i hi).1, by linarith [(h2 m' hm' i hi).2]⟩

end TangleB

namespace FramedTangleB

open TangleB

variable {a c : ℕ}

/-- **The blackboard framing turned at the marks.** The blackboard framing of a tangle whose
projection is an immersion, turned by the angles of a list of marks: near every mark the
framing makes as many full turns as the multiplicity of the mark, between the parameters at
distance `ρ` before and after the mark, and away from the marks it is `(0, -1, 0)`. The marks
on the arcs have parameters between `ρ` and `1 - ρ`. -/
noncomputable def markFrame (S : TangleB a c)
    (harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (deriv (S.arc i) t).1 ≠ 0 ∨ (deriv (S.arc i) t).2.2 ≠ 0)
    (hcircle : ∀ j t, (deriv (S.circle j) t).1 ≠ 0 ∨ (deriv (S.circle j) t).2.2 ≠ 0)
    (M : List (Mark a c)) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (hMρ : ∀ m ∈ M, ∀ i, m.comp = Sum.inl i → ρ ≤ m.param ∧ m.param ≤ 1 - ρ) :
    FramedTangleB a c :=
  (blackboard S harc hcircle).turn (fun i => markAngle M ρ (Sum.inl i))
    (fun j => markAngle M ρ (Sum.inr j)) (fun i => contDiff_markAngle M hρ hρ' _)
    (fun j => contDiff_markAngle M hρ hρ' _)
    (fun i => ⟨markFloor M (Sum.inl i) 0, markAngle_eq_markFloor M hρ fun m hm hκ k => by
      by_cases hk : k = 0
      · rw [hk, Int.cast_zero, sub_zero, zero_sub, abs_neg,
          abs_of_nonneg (hρ.le.trans (hMρ m hm i hκ).1)]
        exact (hMρ m hm i hκ).1
      · exact le_abs_sub_sub_intCast ⟨le_rfl, zero_le_one⟩ (hMρ m hm i hκ).1
          (hMρ m hm i hκ).2 hk⟩)
    (fun i => ⟨markFloor M (Sum.inl i) 1, markAngle_eq_markFloor M hρ fun m hm hκ k => by
      by_cases hk : k = 0
      · rw [hk, Int.cast_zero, sub_zero, abs_of_nonneg (by linarith [(hMρ m hm i hκ).2])]
        linarith [(hMρ m hm i hκ).2]
      · exact le_abs_sub_sub_intCast ⟨zero_le_one, le_rfl⟩ (hMρ m hm i hκ).1
          (hMρ m hm i hκ).2 hk⟩)
    (fun j => ⟨markSum M (Sum.inr j), fun t => markAngle_add_one M ρ _ t⟩)

section MarkFrame

variable (S : TangleB a c)
  (harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (deriv (S.arc i) t).1 ≠ 0 ∨ (deriv (S.arc i) t).2.2 ≠ 0)
  (hcircle : ∀ j t, (deriv (S.circle j) t).1 ≠ 0 ∨ (deriv (S.circle j) t).2.2 ≠ 0)
  (M : List (Mark a c)) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
  (hMρ : ∀ m ∈ M, ∀ i, m.comp = Sum.inl i → ρ ≤ m.param ∧ m.param ≤ 1 - ρ)

/-- The blackboard framing turned at the marks is a framing of the given tangle. -/
theorem markFrame_toTangle : (markFrame S harc hcircle M hρ hρ' hMρ).toTangleB = S :=
  turn_toTangle _ _ _ _ _ _

/-- The framing vectors of the blackboard framing turned at the marks. -/
theorem markFrame_compFrame (κ : Fin a ⊕ Fin c) (t : ℝ) :
    (markFrame S harc hcircle M hρ hρ' hMρ).compFrame κ t =
      Real.cos (markAngle M ρ κ t) • ((0, -1, 0) : ℝ × ℝ × ℝ) +
        Real.sin (markAngle M ρ κ t) • TangleB.cross (deriv (S.comp κ) t) (0, -1, 0) := by
  rcases κ with i | j
  · exact turn_arcFrame _ _ _ _ _ _ i t
  · exact turn_circleFrame _ _ _ _ _ _ j t

/-- At a parameter at distance at least `ρ` from the marks of its component, and from their
translates by integers, the blackboard framing turned at the marks is `(0, -1, 0)`. -/
theorem markFrame_compFrame_eq {κ : Fin a ⊕ Fin c} {t : ℝ}
    (h : ∀ m ∈ M, m.comp = κ → ∀ k : ℤ, ρ ≤ |t - m.param - k|) :
    (markFrame S harc hcircle M hρ hρ' hMρ).compFrame κ t = (0, -1, 0) := by
  rw [markFrame_compFrame, markAngle_eq_markFloor M hρ h, Real.cos_int_mul_two_pi,
    Real.sin_eq_zero_iff.2 ⟨2 * markFloor M κ t, by push_cast; ring⟩, one_smul, zero_smul,
    add_zero]

/-- The framing numbers of the blackboard framing turned at the marks: those of the blackboard
framing plus the sums of the multiplicities of the marks. -/
theorem framingNumber_markFrame (i : Fin a) :
    (markFrame S harc hcircle M hρ hρ' hMρ).framingNumber i =
      (blackboard S harc hcircle).framingNumber i + markSum M (Sum.inl i) := by
  have hpi := Real.pi_pos
  rw [markFrame, framingNumber_turn]
  have e := markAngle_add_one M ρ (Sum.inl i) 0
  rw [zero_add] at e
  rw [e]
  field_simp
  ring

/-- The self-linking numbers of the blackboard framing turned at the marks: those of the
blackboard framing plus the sums of the multiplicities of the marks. -/
theorem selfLinking_markFrame (j : Fin c) :
    (markFrame S harc hcircle M hρ hρ' hMρ).selfLinking j =
      (blackboard S harc hcircle).selfLinking j + markSum M (Sum.inr j) := by
  have hpi := Real.pi_pos
  rw [markFrame, selfLinking_turn]
  have e := markAngle_add_one M ρ (Sum.inr j) 0
  rw [zero_add] at e
  rw [e]
  field_simp
  ring

end MarkFrame

end FramedTangleB

namespace TangleB

variable {a c : ℕ}

/-- A parameter of a component at a height that differs by at least `δ` from the heights of
all marks stays at distance at least `ρ` from the marks of its component and from their
translates by integers, if the points with parameters at distance at most `ρ` from a mark lie
at heights that differ by less than `δ` from the height of the mark. -/
theorem le_abs_sub_param_sub_intCast {S : TangleB a c} {M : List (Mark a c)} {ρ δ : ℝ}
    (hwin : ∀ m ∈ M, ∀ τ : ℝ, |τ - m.param| ≤ ρ → |(S.comp m.comp τ).2.2 - m.height S| < δ)
    (hMρ : ∀ m ∈ M, ∀ i, m.comp = Sum.inl i → ρ ≤ m.param ∧ m.param ≤ 1 - ρ)
    {κ : Fin a ⊕ Fin c} {t : ℝ} (ht : t ∈ familyDomain κ)
    (h : ∀ m ∈ M, δ ≤ |(S.comp κ t).2.2 - m.height S|) :
    ∀ m ∈ M, m.comp = κ → ∀ k : ℤ, ρ ≤ |t - m.param - k| := by
  intro m hm hκ k
  by_contra hlt
  have hlt' := (not_le.1 hlt).le
  have hk : κ.isLeft = true → k = 0 := by
    intro hl
    by_contra hk0
    rcases κ with i | j
    · exact hlt (le_abs_sub_sub_intCast ht (hMρ m hm i hκ).1 (hMρ m hm i hκ).2 hk0)
    · simp at hl
  have h1 := hwin m hm (t - k) (by rwa [sub_right_comm])
  rw [hκ, (S.comp_sub_int κ t hk).1] at h1
  exact absurd (h m hm) (not_le.2 h1)

/-- The difference of the weighted numbers of marks before two parameters. -/
theorem markFloor_sub_markFloor (M : List (Mark a c)) (κ : Fin a ⊕ Fin c) (s t : ℝ) :
    markFloor M κ t - markFloor M κ s = ((M.filter fun m => m.comp = κ).map
      fun m => m.mult * (⌊t - m.param⌋ - ⌊s - m.param⌋)).sum := by
  have key : ∀ l : List (Mark a c), (l.map fun m => m.mult * ⌊t - m.param⌋).sum -
      (l.map fun m => m.mult * ⌊s - m.param⌋).sum =
        (l.map fun m => m.mult * (⌊t - m.param⌋ - ⌊s - m.param⌋)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons m l ih =>
      simp only [List.map_cons, List.sum_cons, ← ih]
      ring
  exact key _

section Count

variable {S : TangleB a c} {M : List (Mark a c)} {ρ p q : ℝ}

/-- If the integer parts of the differences of the two end parameters of a piece and the
parameter of a mark on its component differ, then the marked point lies on the piece. -/
theorem IsPiece.exists_comp_eq_of_floor_ne (hρ : 0 < ρ)
    (hMρ : ∀ m ∈ M, ∀ i, m.comp = Sum.inl i → ρ ≤ m.param ∧ m.param ≤ 1 - ρ)
    {x : (Fin a ⊕ Fin c) × ℝ × ℝ} (hx : S.IsPiece p q x) {m : Mark a c} (hm : m ∈ M)
    (hκ : m.comp = x.1) (hne : ⌊x.2.2 - m.param⌋ ≠ ⌊x.2.1 - m.param⌋) :
    ∃ τ ∈ Icc x.2.1 x.2.2, S.comp x.1 τ = S.comp m.comp m.param := by
  obtain ⟨κ, s, t⟩ := x
  simp only at hκ hne ⊢
  have hle : ⌊s - m.param⌋ ≤ ⌊t - m.param⌋ := Int.floor_le_floor (by linarith [hx.1.1])
  have hlt : ⌊s - m.param⌋ < ⌊t - m.param⌋ := lt_of_le_of_ne hle (Ne.symm hne)
  have h1 : s - m.param < (⌊t - m.param⌋ : ℤ) := Int.floor_lt.1 hlt
  have h2 := Int.floor_le (t - m.param)
  have hN : κ.isLeft = true → -⌊t - m.param⌋ = 0 := by
    intro hl
    rcases κ with i | j
    · have hp := hMρ m hm i hκ
      have ht1 : t ≤ 1 := hx.2.2.2 rfl
      have hs0 : 0 ≤ s := hx.2.1
      have h3 : ⌊t - m.param⌋ < 1 := Int.floor_lt.2 (by push_cast; linarith)
      have h4 : -1 ≤ ⌊s - m.param⌋ := Int.le_floor.2 (by push_cast; linarith)
      omega
    · simp at hl
  refine ⟨m.param + ⌊t - m.param⌋, ⟨by linarith, by linarith⟩, ?_⟩
  have h5 := (S.comp_sub_int κ m.param hN).1
  rw [Int.cast_neg, sub_neg_eq_add] at h5
  rw [h5, hκ]

/-- **The marks of a piece.** Let exactly one mark `m` of a list of marks lie at a height
between two levels at which a tangle is vertical. Along the piece between the two levels that
passes through the marked point, the weighted number of marks grows by the multiplicity of
`m`. -/
theorem markFloor_sub_markFloor_of_isPiece (hM : M.Nodup) (hρ : 0 < ρ)
    (hMρ : ∀ m ∈ M, ∀ i, m.comp = Sum.inl i → ρ ≤ m.param ∧ m.param ≤ 1 - ρ) (hpq : p ≤ q)
    {m : Mark a c} (hm : m ∈ M) (hoth : ∀ m' ∈ M, m' ≠ m → m'.height S ∉ Icc p q)
    {s₀ t₀ : ℝ} {n : ℤ} (hx₀ : S.IsPiece p q (m.comp, s₀, t₀))
    (hu : m.param - n ∈ Ioo s₀ t₀) :
    markFloor M m.comp t₀ - markFloor M m.comp s₀ = m.mult := by
  classical
  rw [markFloor_sub_markFloor, List.sum_map_eq_nsmul_single m, List.count_eq_one_of_mem
    (hM.filter _) (List.mem_filter.2 ⟨hm, by simp⟩), one_smul]
  · have hlen := hx₀.sub_le_one
    simp only at hlen
    have e1 : ⌊t₀ - m.param⌋ = -n := by
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have e2 : ⌊s₀ - m.param⌋ = -n - 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
    rw [e1, e2]
    ring
  · intro m' hne hm'
    obtain ⟨hm'M, hκ⟩ := List.mem_filter.1 hm'
    have hκ' : m'.comp = m.comp := by simpa using hκ
    by_contra h0
    have hfl : ⌊t₀ - m'.param⌋ ≠ ⌊s₀ - m'.param⌋ := fun e => h0 (by rw [e, sub_self, mul_zero])
    obtain ⟨τ, hτ, e⟩ := hx₀.exists_comp_eq_of_floor_ne hρ hMρ hm'M hκ' hfl
    refine hoth m' hm'M hne ?_
    have h1 : (S.comp m.comp τ).2.2 ∈ Icc p q := hx₀.1.mem_Icc hpq hτ
    rw [e] at h1
    exact h1

/-- **The pieces without marks.** Let exactly one mark `m` of a list of marks lie at a height
between two levels at which a tangle is vertical. Along a piece between the two levels that is
not the piece through the marked point, the weighted number of marks does not change. -/
theorem markFloor_sub_markFloor_of_isPiece_of_ne (hρ : 0 < ρ)
    (hMρ : ∀ m ∈ M, ∀ i, m.comp = Sum.inl i → ρ ≤ m.param ∧ m.param ≤ 1 - ρ) (hpq : p ≤ q)
    (hvp : S.IsVerticalAt p) (hvq : S.IsVerticalAt q)
    {m : Mark a c} (hoth : ∀ m' ∈ M, m' ≠ m → m'.height S ∉ Icc p q)
    {s₀ t₀ : ℝ} {n : ℤ} (hx₀ : S.IsPiece p q (m.comp, s₀, t₀))
    (hn : m.comp.isLeft = true → n = 0) (hu : m.param - n ∈ Ioo s₀ t₀)
    {x : (Fin a ⊕ Fin c) × ℝ × ℝ} (hx : S.IsPiece p q x) (hne : x ≠ (m.comp, s₀, t₀)) :
    markFloor M x.1 x.2.2 - markFloor M x.1 x.2.1 = 0 := by
  rw [markFloor_sub_markFloor]
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hy
  obtain ⟨hm'M, hκ⟩ := List.mem_filter.1 hm'
  have hκ' : m'.comp = x.1 := by simpa using hκ
  by_contra h0
  have hfl : ⌊x.2.2 - m'.param⌋ ≠ ⌊x.2.1 - m'.param⌋ := fun e =>
    h0 (by rw [e, sub_self, mul_zero])
  obtain ⟨τ, hτ, e⟩ := hx.exists_comp_eq_of_floor_ne hρ hMρ hm'M hκ' hfl
  have hmm : m' = m := by
    by_contra hmm
    refine hoth m' hm'M hmm ?_
    have h1 : (S.comp x.1 τ).2.2 ∈ Icc p q := hx.1.mem_Icc hpq hτ
    rw [e] at h1
    exact h1
  rw [hmm, ← (S.comp_sub_int m.comp m.param hn).1] at e
  exact hne (IsPiece.eq_of_comp_eq hvp hvq hx hx₀ hτ ⟨hu.1.le, hu.2.le⟩ e).1

end Count

end TangleB

namespace FramedTangleB

open TangleB

variable {a c : ℕ}

section MarkFrame

variable {S : TangleB a c}
  {harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (deriv (S.arc i) t).1 ≠ 0 ∨ (deriv (S.arc i) t).2.2 ≠ 0}
  {hcircle : ∀ j t, (deriv (S.circle j) t).1 ≠ 0 ∨ (deriv (S.circle j) t).2.2 ≠ 0}
  {M : List (Mark a c)} {ρ : ℝ} {hρ : 0 < ρ} {hρ' : ρ < 1 / 2}
  {hMρ : ∀ m ∈ M, ∀ i, m.comp = Sum.inl i → ρ ≤ m.param ∧ m.param ≤ 1 - ρ} {δ : ℝ}

/-- The blackboard framing turned at the marks is `(0, -1, 0)` at the points whose heights
differ by at least `δ` from the heights of all marks, if the points with parameters at distance
at most `ρ` from a mark lie at heights that differ by less than `δ` from the height of the
mark. -/
theorem markFrame_eq_of_mem_framing
    (hwin : ∀ m ∈ M, ∀ τ : ℝ, |τ - m.param| ≤ ρ → |(S.comp m.comp τ).2.2 - m.height S| < δ)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q ∈ (markFrame S harc hcircle M hρ hρ' hMρ).framing)
    (h : ∀ m ∈ M, δ ≤ |q.1.2.2 - m.height S|) : q.2 = (0, -1, 0) := by
  obtain ⟨κ, t, ht, rfl⟩ := (mem_framing_iff_comp _).1 hq
  exact markFrame_compFrame_eq S harc hcircle M hρ hρ' hMρ
    (le_abs_sub_param_sub_intCast hwin hMρ ht h)

/-- The blackboard framing turned at the marks is `(0, -1, 0)` near a height that differs by
at least `2δ` from the heights of all marks. -/
theorem isFlatAt_markFrame (hδ : 0 < δ)
    (hwin : ∀ m ∈ M, ∀ τ : ℝ, |τ - m.param| ≤ ρ → |(S.comp m.comp τ).2.2 - m.height S| < δ)
    {ζ : ℝ} (h : ∀ m ∈ M, 2 * δ ≤ |ζ - m.height S|) :
    (markFrame S harc hcircle M hρ hρ' hMρ).IsFlatAt ζ := by
  refine ⟨δ, hδ, fun q hq hqζ => markFrame_eq_of_mem_framing hwin hq fun m hm => ?_⟩
  have h1 := h m hm
  have h2 : |ζ - m.height S| ≤ |q.1.2.2 - ζ| + |q.1.2.2 - m.height S| := by
    rw [show ζ - m.height S = -(q.1.2.2 - ζ) + (q.1.2.2 - m.height S) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_neg])
  linarith

end MarkFrame

/-- **The framing is normalised at marks.** Let the framing numbers and self-linking numbers
of a framed tangle whose projection is an immersion exceed its blackboard numbers by the sums of
the multiplicities of a list of different marks at interior points. For every `η > 0` the framed
tangle is fixed-end isotopic to a framing `T₂` of the same tangle that is `(0, -1, 0)` at all
points whose height differs by at least `η` from the heights of all marks, and such that between
any two levels `p < q` where the tangle is vertical, with only regular levels between them, `p`
at least `η` below one mark and `q` at least `η` above it, and the other marks at least `η`
below `p` or above `q`, the framed tangle `T₂` has a part in which the strand through the marked
point has the multiplicity of the mark as its framing number, and the other strands have the
framing number `0`. -/
theorem exists_fixedEndIsotopic_markFrame {T : FramedTangleB a c}
    (himm : T.toTangleB.IsProjImmersed) {M : List (Mark a c)} (hM : M.Nodup)
    (hd : ∀ m ∈ M, m.param ∈ familyDomain (a := a) (c := c) m.comp)
    (hM0 : ∀ m ∈ M, 0 < m.height T.toTangleB ∧ m.height T.toTangleB < T.height)
    (hi : ∀ i, T.framingNumber i = boardNumber T.toTangleB (Sum.inl i) + markSum M (Sum.inl i))
    (hj : ∀ j, T.selfLinking j = boardNumber T.toTangleB (Sum.inr j) + markSum M (Sum.inr j))
    {η : ℝ} (hη : 0 < η) :
    ∃ T₂ : FramedTangleB a c, T₂.toTangleB = T.toTangleB ∧ T.FixedEndIsotopic T₂ ∧
      (∀ q ∈ T₂.framing, (∀ m ∈ M, η ≤ |q.1.2.2 - m.height T.toTangleB|) → q.2 = (0, -1, 0)) ∧
      ∀ m ∈ M, ∀ p q : ℝ, 0 ≤ p → q ≤ T.height → T.toTangleB.IsVerticalAt p →
        T.toTangleB.IsVerticalAt q → p + η ≤ m.height T.toTangleB →
        m.height T.toTangleB + η ≤ q →
        (∀ m' ∈ M, m' ≠ m →
          m'.height T.toTangleB + η ≤ p ∨ q + η ≤ m'.height T.toTangleB) →
        (∀ z ∈ Icc p q, ∃ l, T.toTangleB.IsLevelWord 0 T.width z l) →
        ∃ (a' c' : ℕ) (X : FramedTangleB a' c'), X.IsSlabOf T₂ p q ∧
          ∃ (n₀ : Fin a') (t₀ : ℝ), t₀ ∈ Icc (0 : ℝ) 1 ∧
            X.arc n₀ t₀ + (0, 0, p) = T.toTangleB.comp m.comp m.param ∧
            (∃ r : ℝ, 0 < r ∧
              deriv (X.arc n₀) t₀ = r • deriv (T.toTangleB.comp m.comp) m.param) ∧
            X.framingNumber n₀ = m.mult ∧ ∀ n, n ≠ n₀ → X.framingNumber n = 0 := by
  obtain ⟨harc, hcircle⟩ := (isProjImmersed_iff _).1 himm
  obtain ⟨ρ, hρ, hρ', hwin, hMρ⟩ := exists_markRadius T.toTangleB hd hM0 (half_pos hη)
  have hboard := boardNumber_of_isProjImmersed himm
  refine ⟨markFrame T.toTangleB harc hcircle M hρ hρ' hMρ, markFrame_toTangle _ _ _ _ _ _ _,
    ?_, ?_, ?_⟩
  · -- the two framings of the tangle have the same numbers
    refine fixedEndIsotopic_of_framingNumber_eq_of_selfLinking_eq rfl (fun i => ?_) fun j => ?_
    · rw [hi, framingNumber_markFrame, hboard]
      rfl
    · rw [hj, selfLinking_markFrame, hboard]
      rfl
  · intro q hq h
    exact markFrame_eq_of_mem_framing hwin hq fun m hm => by linarith [h m hm]
  · intro m hm p q h0 h1 hvp hvq hpm hmq hoth hreg
    have hpq : p < q := by linarith
    -- the heights of the marks stay away from the two levels
    have hfar : ∀ m' ∈ M, η ≤ |p - m'.height T.toTangleB| ∧ η ≤ |q - m'.height T.toTangleB| := by
      intro m' hm'
      by_cases e : m' = m
      · rw [e]
        exact ⟨le_trans (by linarith) (neg_le_abs _), le_trans (by linarith) (le_abs_self _)⟩
      · rcases hoth m' hm' e with h | h
        · exact ⟨le_trans (by linarith) (le_abs_self _), le_trans (by linarith) (le_abs_self _)⟩
        · exact ⟨le_trans (by linarith) (neg_le_abs _), le_trans (by linarith) (neg_le_abs _)⟩
    have hout : ∀ m' ∈ M, m' ≠ m → m'.height T.toTangleB ∉ Icc p q := by
      rintro m' hm' e ⟨h2, h3⟩
      rcases hoth m' hm' e with h | h
      · linarith
      · linarith
    have hfp : (markFrame T.toTangleB harc hcircle M hρ hρ' hMρ).IsFlatAt p :=
      isFlatAt_markFrame (half_pos hη) hwin fun m' hm' => by linarith [(hfar m' hm').1]
    have hfq : (markFrame T.toTangleB harc hcircle M hρ hρ' hMρ).IsFlatAt q :=
      isFlatAt_markFrame (half_pos hη) hwin fun m' hm' => by linarith [(hfar m' hm').2]
    -- at the ends of the pieces the angle is a whole number of turns
    have hend : ∀ x : {x // T.toTangleB.IsPiece p q x}, ∀ τ : ℝ, τ ∈ Icc x.1.2.1 x.1.2.2 →
        ((T.toTangleB.comp x.1.1 τ).2.2 = p ∨ (T.toTangleB.comp x.1.1 τ).2.2 = q) →
        Sum.elim (fun i => markAngle M ρ (Sum.inl i)) (fun j => markAngle M ρ (Sum.inr j))
          x.1.1 τ = markFloor M x.1.1 τ * (2 * Real.pi) := by
      intro x τ hτ hlev
      have e : Sum.elim (fun i => markAngle M ρ (Sum.inl i))
          (fun j => markAngle M ρ (Sum.inr j)) x.1.1 = markAngle M ρ x.1.1 := by
        rcases x.1.1 with i | j <;> rfl
      rw [e]
      refine markAngle_eq_markFloor M hρ (le_abs_sub_param_sub_intCast hwin hMρ
        (x.2.mem_familyDomain hτ) fun m' hm' => ?_)
      rcases hlev with e' | e'
      · rw [e']
        linarith [(hfar m' hm').1]
      · rw [e']
        linarith [(hfar m' hm').2]
    obtain ⟨a', c', X, e, hX, hXarc, hXfn⟩ := exists_isSlabOf_turn_blackboard harc hcircle
      (fun i => contDiff_markAngle M hρ hρ' _) (fun j => contDiff_markAngle M hρ hρ' _) _ _ _
      h0 hpq h1 hvp hvq hfp hfq hreg (fun x => markFloor M x.1.1 x.1.2.1)
      (fun x => markFloor M x.1.1 x.1.2.2)
      (fun x => hend x _ ⟨le_rfl, x.2.1.1.le⟩ x.2.1.2.1)
      (fun x => hend x _ ⟨x.2.1.1.le, le_rfl⟩ x.2.1.2.2.1)
    -- the piece through the marked point
    obtain ⟨s₀, t₀, n', hx₀, hn', hu⟩ := exists_isPiece_of_forall_isLevelWord h0 h1 hreg
      (hd m hm) (show (T.toTangleB.comp m.comp m.param).2.2 ∈ Ioo p q from
        ⟨by have := hpm; rw [Mark.height] at this; linarith,
          by have := hmq; rw [Mark.height] at this; linarith⟩)
    have hst : 0 < t₀ - s₀ := sub_pos.2 hx₀.1.1
    refine ⟨a', c', X, hX, e.symm ⟨(m.comp, s₀, t₀), hx₀⟩, (m.param - n' - s₀) / (t₀ - s₀),
      ⟨div_nonneg (by linarith [hu.1]) hst.le, (div_le_one hst).2 (by linarith [hu.2])⟩,
      ?_, ⟨t₀ - s₀, hst, ?_⟩, ?_, fun n hn => ?_⟩
    · rw [hXarc, Equiv.apply_symm_apply, pieceCurve_add]
      simp only
      rw [mul_div_cancel₀ _ hst.ne', sub_add_cancel, (T.toTangleB.comp_sub_int _ _ hn').1]
    · rw [hXarc, Equiv.apply_symm_apply, deriv_pieceCurve]
      simp only
      rw [mul_div_cancel₀ _ hst.ne', sub_add_cancel, (T.toTangleB.comp_sub_int _ _ hn').2]
    · rw [hXfn, Equiv.apply_symm_apply]
      simp only
      rw [← Int.cast_sub, markFloor_sub_markFloor_of_isPiece hM hρ hMρ hpq.le hm hout hx₀ hu]
    · rw [hXfn]
      have hne : (e n).1 ≠ (m.comp, s₀, t₀) := fun h => hn (by
        rw [← e.symm_apply_apply n]
        exact congrArg e.symm (Subtype.ext h))
      rw [← Int.cast_sub, markFloor_sub_markFloor_of_isPiece_of_ne hρ hMρ hpq.le hvp hvq hout
        hx₀ hn' hu (e n).2 hne, Int.cast_zero]

end FramedTangleB
