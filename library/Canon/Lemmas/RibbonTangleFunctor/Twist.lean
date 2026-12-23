import Canon.Lemmas.RibbonGraph.TubePoints
import Canon.Lemmas.RibbonTangleFunctor.MovingPoints

/-!
# Drawings of full twists

The full twist of a letter is drawn by one point of the square whose framing vector makes one full
turn. Every motion of one point whose framing vector turns in the same direction draws the full
twist, up to deformation.

## Main definitions

* `ComparisonTheorems.RibbonTangleFunctor.TurnsOnce`: vectors of the plane that make one full turn.

## Main results

* `ComparisonTheorems.RibbonTangleFunctor.isDeformableTo_twist`: diagrams that draw a full twist.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.RibbonTangleFunctor

universe v u

/-- The vector `v t` of the plane makes one full turn from the first coordinate direction towards
the second one: it is on the upper side, or points forwards, before the time `1 / 2`, points
backwards at this time, and is on the lower side, or points forwards, after it. -/
def TurnsOnce (v : ℝ → ℝ × ℝ) : Prop :=
  (∀ t < 1 / 2, 0 < (v t).2 ∨ (v t).2 = 0 ∧ 0 < (v t).1) ∧
    ((v (1 / 2)).2 = 0 ∧ (v (1 / 2)).1 < 0) ∧
    ∀ t, 1 / 2 < t → (v t).2 < 0 ∨ (v t).2 = 0 ∧ 0 < (v t).1

/-- A vector on a side of a line, or pointing forwards on the line, is not moved to zero by another
one of this kind. -/
theorem false_of_segment {a b c d u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (h1 : (1 - u) * a + u * c = 0)
    (h2 : (1 - u) * b + u * d = 0) (h : 0 < b ∨ b = 0 ∧ 0 < a) (h' : 0 < d ∨ d = 0 ∧ 0 < c) :
    False := by
  rcases hu.1.eq_or_lt with h0 | h0
  · subst h0
    simp only [sub_zero, one_mul, zero_mul, add_zero] at h1 h2
    rcases h with h | h
    · exact h.ne' h2
    · exact h.2.ne' h1
  have hu1 := sub_nonneg.2 hu.2
  have hb : 0 ≤ b := h.elim le_of_lt fun h => h.1.ge
  rcases h' with h' | h'
  · linarith [mul_nonneg hu1 hb, mul_pos h0 h']
  · rw [h'.1, mul_zero, add_zero] at h2
    rcases mul_eq_zero.1 h2 with h3 | h3
    · rw [h3, zero_mul, zero_add] at h1
      exact (mul_pos h0 h'.2).ne' h1
    · rcases h with h | h
      · exact h.ne' h3
      · linarith [mul_nonneg hu1 h.2.le, mul_pos h0 h'.2]

/-- Vectors that make one full turn do not vanish when they are moved straight into each other. -/
theorem TurnsOnce.segment_ne_zero {v w : ℝ → ℝ × ℝ} (hv : TurnsOnce v) (hw : TurnsOnce w) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) : (1 - u) • v t + u • w t ≠ 0 := by
  intro h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.fst_zero,
    Prod.snd_zero] at h1 h2
  have hu0 := hu.1
  have hu1 := sub_nonneg.2 hu.2
  rcases lt_trichotomy t (1 / 2) with ht | rfl | ht
  · exact false_of_segment hu h1 h2 (hv.1 t ht) (hw.1 t ht)
  · have a := hv.2.1
    have b := hw.2.1
    rcases hu0.eq_or_lt with h0 | h0
    · rw [← h0] at h1
      linarith [a.2]
    · nlinarith [mul_nonneg hu1 (neg_pos.2 a.2).le, mul_pos h0 (neg_pos.2 b.2)]
  · have hneg : (1 - u) * -(v t).2 + u * -(w t).2 = 0 := by linarith
    exact false_of_segment hu h1 hneg
      ((hv.2.2 t ht).imp neg_pos.2 fun h => ⟨neg_eq_zero.2 h.1, h.2⟩)
      ((hw.2.2 t ht).imp neg_pos.2 fun h => ⟨neg_eq_zero.2 h.1, h.2⟩)

/-- Vectors of an angle that grows from `0` to `2 π` and is `π` in the middle make one full turn,
also after positive rescaling of both coordinates. -/
theorem turnsOnce_of_angle {r r' θ : ℝ → ℝ} (hr : ∀ t, 0 < r t ∧ 0 < r' t)
    (h0 : ∀ t < 1 / 2, θ t ∈ Ico 0 Real.pi) (h1 : θ (1 / 2) = Real.pi)
    (h2 : ∀ t, 1 / 2 < t → θ t ∈ Ioc Real.pi (2 * Real.pi)) :
    TurnsOnce fun t => (r t * Real.cos (θ t), r' t * Real.sin (θ t)) := by
  refine ⟨fun t ht => ?_, ⟨?_, ?_⟩, fun t ht => ?_⟩
  · rcases (h0 t ht).1.eq_or_lt with h | h
    · right
      simp only [← h, Real.sin_zero, mul_zero, Real.cos_zero, mul_one]
      exact ⟨trivial, (hr t).1⟩
    · exact Or.inl (mul_pos (hr t).2 (Real.sin_pos_of_pos_of_lt_pi h (h0 t ht).2))
  · show r' (1 / 2) * Real.sin (θ (1 / 2)) = 0
    rw [h1, Real.sin_pi, mul_zero]
  · show r (1 / 2) * Real.cos (θ (1 / 2)) < 0
    rw [h1, Real.cos_pi]
    linarith [(hr (1 / 2)).1]
  · rcases (h2 t ht).2.eq_or_lt with h | h
    · right
      simp only [h, Real.sin_two_pi, mul_zero, Real.cos_two_pi, mul_one]
      exact ⟨trivial, (hr t).1⟩
    · left
      have := Real.sin_pos_of_pos_of_lt_pi (x := θ t - Real.pi) (by linarith [(h2 t ht).1])
        (by linarith)
      rw [Real.sin_sub_pi] at this
      exact mul_neg_of_pos_of_neg (hr t).2 (by linarith)

variable {C : Type u}

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The motion of one point that draws the full twist of a letter. -/
def twistPoints (a : C × Bool) : MovingPoints (Fin 1) C :=
  letterPoints (fun _ => a) Block.isPath_fullTurn

/-- The point of a full twist draws the full twist. -/
theorem figure_twistPoints (a : C × Bool) :
    (twistPoints a).figure = (RibbonDiagramB.twist (FreeMonoidalCategory.of a)).figure :=
  (figure_letterPoints _ _).trans iSup_const

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The framing vector of a full twist makes one full turn. -/
theorem turnsOnce_twistPoints (a : C × Bool) : TurnsOnce ((twistPoints a).frame 0) := by
  have h : (twistPoints a).frame 0 = fun t =>
      ((1 - (smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t) / 2) *
        Real.cos (2 * Real.pi * smoothStep (4 / 9) (5 / 9) t),
      (1 - (smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t) / 2) *
        Real.sin (2 * Real.pi * smoothStep (4 / 9) (5 / 9) t)) := by
    funext t
    show (Block.fullTurn t).lin (1, 0) = _
    ext
    · simp [Block.fullTurn, Block.spin, Block.lin_fst]
    · simp [Block.fullTurn, Block.spin, Block.lin_snd]
  rw [h]
  have hm : StrictMonoOn (smoothStep (4 / 9) (5 / 9)) (Icc (4 / 9) (5 / 9)) :=
    strictMonoOn_smoothStep (by norm_num)
  have hhalf : smoothStep (4 / 9) (5 / 9) (1 / 2) = 1 / 2 :=
    smoothStep_half (by norm_num) (by norm_num)
  have hpi := Real.pi_pos
  refine turnsOnce_of_angle (fun t => ⟨Block.fullTurn_scale_pos t, Block.fullTurn_scale_pos t⟩)
    (fun t ht => ?_) (by rw [hhalf]; ring)
    fun t ht => ?_
  · have h0 := smoothStep_nonneg (4 / 9) (5 / 9) t
    have h1 : smoothStep (4 / 9) (5 / 9) t < 1 / 2 := by
      rcases le_or_gt t (4 / 9) with h2 | h2
      · rw [smoothStep_of_le (by norm_num) h2]
        norm_num
      · rw [← hhalf]
        exact hm ⟨h2.le, by linarith⟩ ⟨by norm_num, by norm_num⟩ ht
    exact ⟨by positivity, by nlinarith⟩
  · have h0 := smoothStep_le_one (4 / 9) (5 / 9) t
    have h1 : 1 / 2 < smoothStep (4 / 9) (5 / 9) t := by
      rcases le_or_gt (5 / 9) t with h2 | h2
      · rw [smoothStep_of_ge (by norm_num) h2]
        norm_num
      · rw [← hhalf]
        exact hm ⟨by norm_num, by norm_num⟩ ⟨by linarith, h2.le⟩ ht
    exact ⟨by nlinarith, by nlinarith⟩

/-- **Full twists.** A point moves in the square, from the centre to the centre, and its framing
vector makes one full turn. Then a diagram with its figure can be deformed into the drawing of the
full twist. -/
theorem isDeformableTo_twist (a : C × Bool) {W : MovingPoints (Fin 1) C} (hcol : W.colour 0 = a.1)
    (hdir : W.dir 0 = a.2) (h0 : W.pos 0 0 = (1 / 2, 1 / 2) ∧ W.frame 0 0 = (1, 0))
    (h1 : W.pos 0 1 = (1 / 2, 1 / 2) ∧ W.frame 0 1 = (1, 0)) (hframe : TurnsOnce (W.frame 0))
    {D D' : Diagram (boundary (FreeMonoidalCategory.of a)) (boundary (FreeMonoidalCategory.of a))}
    (hD : D.figure = W.figure)
    (hD' : D'.figure = (RibbonDiagramB.twist (FreeMonoidalCategory.of a)).figure) :
    D.IsDeformableTo D' := by
  have hp : ∀ t, (twistPoints a).pos 0 t = (1 / 2, 1 / 2) := Block.fullTurn_app_centre
  have hf0 : (twistPoints a).frame 0 0 = (1, 0) := by
    show (Block.fullTurn 0).lin (1, 0) = _
    rw [Block.fullTurn_zero, Block.lin_one]
  have hf1 : (twistPoints a).frame 0 1 = (1, 0) := by
    show (Block.fullTurn 1).lin (1, 0) = _
    rw [Block.fullTurn_one, Block.lin_one]
  refine isDeformableTo_of_segment W (twistPoints a) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hD
    (hD'.trans (figure_twistPoints a).symm)
  · funext i
    rw [Subsingleton.elim i 0, hcol]
    rfl
  · funext i
    rw [Subsingleton.elim i 0, hdir]
    rfl
  · intro i
    rw [Subsingleton.elim i 0, hp, hf0, h0.1, h0.2]
    exact ⟨rfl, rfl⟩
  · intro i
    rw [Subsingleton.elim i 0, hp, hf1, h1.1, h1.2]
    exact ⟨rfl, rfl⟩
  · exact fun _ _ i j _ _ => Subsingleton.elim i j
  · intro u hu i t
    rw [Subsingleton.elim i 0]
    exact hframe.segment_ne_zero (turnsOnce_twistPoints a) hu t
  · refine Eq.trans ?_
      (range_unique (f := fun i => (W.pos i 0, W.frame i 0, W.colour i, W.dir i))).symm
    rw [show (default : Fin 1) = 0 from rfl, h0.1, h0.2, hcol, hdir]
    rfl
  · refine Eq.trans ?_
      (range_unique (f := fun i => (W.pos i 1, W.frame i 1, W.colour i, W.dir i))).symm
    rw [show (default : Fin 1) = 0 from rfl, h1.1, h1.2, hcol, hdir]
    rfl

end ComparisonTheorems.RibbonTangleFunctor

end
