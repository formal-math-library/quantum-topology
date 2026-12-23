/-
Framed arcs turning back at a wall and the exchange of their ends.
-/
import Canon.Lemmas.Skein.SLnCut.TurnTangle
import Canon.Lemmas.Skein.SLnCut.LevelClass

/-!
# Exchanging the ends of an arc turning back at a wall

An arc with any framing may turn back at a wall.  When the lines of its two ends are exchanged,
the heights of the ends staying, an upward framing becomes one which makes a full turn around the
arc.

## Main definitions

* `Skein.WallTangle.framedArc`: one arc with a framing, directed either way.
* `Skein.WallTangle.swapPoint`, `swapVelocity`: the arcs of the exchange.
* `Skein.WallTangle.sideFraming`: the framing at a given angle around the exchanged arc.

## Main results

* `Skein.WallTangle.IsBase.mk_plug_swap`: the exchange does not change the class of the web.
* `Skein.WallTangle.IsBase.mk_plug_sideFraming_congr`: only the ends of the angle matter.
-/

open scoped Manifold ContDiff Topology
open Set Real

universe u

noncomputable section

namespace Skein

namespace WallTangle

open WebPicture

variable {n : ℕ} {d : Bool}

/-- The sign of the direction of an arc: `1` along increasing times. -/
def arcDir (d : Bool) : ℝ :=
  bif d then 1 else -1

/-- The direction sign of an arc squares to one. -/
theorem arcDir_sq (d : Bool) : arcDir d * arcDir d = 1 := by
  cases d <;> simp [arcDir]

/-- The direction sign of an arc is `1` or `-1`. -/
theorem arcDir_or (d : Bool) : arcDir d = 1 ∨ arcDir d = -1 := by
  cases d <;> simp [arcDir]

/-- One arc with the positions `g` and the framing `F` on `[-3/2, 3/2]`, directed along increasing
times if `d`; `sA` is the state at the time `-3/2` and `sB` that at `3/2`. -/
def framedArc (d : Bool) (g F : ℝ → ModelVec) (sA sB : Fin n) : Data n 0 1 where
  pos _ τ := g (arcDir d * (3 * τ - 3 / 2))
  framing _ τ := F (arcDir d * (3 * τ - 3 / 2))
  state _ e := bif e == d then sB else sA

/-- An arc turning back with upward framing is a framed arc. -/
theorem turnTangle_eq_framedArc (side : Fin 0 → Bool) (line h : Fin 0 → ℝ) (a b hA hB : ℝ)
    (st : Fin 0 → Fin n) (sA sB : Fin n) :
    turnTangle side line h (bif d then a else b) (bif d then b else a) (bif d then hA else hB)
        (bif d then hB else hA) st (bif d then sA else sB) (bif d then sB else sA) =
      framedArc d (turnPoint a b hA hB) (fun _ => (0, 1)) sA sB := by
  simp only [turnTangle, arcTangle, vertical, framedArc, Data.mk.injEq, funext_iff, Sum.forall]
  cases d
  · simp only [cond_false, arcDir, neg_one_mul]
    exact ⟨⟨fun i => i.elim0, fun _ τ => (turnPoint_neg a b hA hB _).symm⟩, trivial,
      fun i => i.elim0, fun _ e => by cases e <;> rfl⟩
  · simp only [cond_true, arcDir, one_mul]
    exact ⟨⟨fun i => i.elim0, fun _ _ => rfl⟩, trivial, fun i => i.elim0,
      fun _ e => by cases e <;> rfl⟩

/-- For times in `[0, 1]` the parameter of a framed arc runs in `[-3/2, 3/2]`, in either direction.
-/
theorem time_mem (d : Bool) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    arcDir d * (3 * τ - 3 / 2) ∈ Icc (-3 / 2 : ℝ) (3 / 2) := by
  rcases arcDir_or d with h | h <;> rw [h] <;> constructor <;> linarith [hτ.1, hτ.2]

/-- At its two ends a framed arc has the parameter `±3/2`, the sign given by the end and the
direction. -/
theorem time_endTime (d b : Bool) :
    arcDir d * (3 * endTime b - 3 / 2) = (bif b == d then 3 / 2 else -3 / 2 : ℝ) := by
  cases b <;> cases d <;> norm_num [endTime, arcDir]

/-- A framed arc has the velocity of its curve times three and times its direction sign. -/
theorem hasDerivAt_framedArc {g g' : ℝ → ModelVec} (hd : ∀ t, HasDerivAt g (g' t) t) (d : Bool)
    (τ : ℝ) : HasDerivAt (fun τ => g (arcDir d * (3 * τ - 3 / 2)))
      ((3 * arcDir d) • g' (arcDir d * (3 * τ - 3 / 2))) τ := by
  refine (hd _).scomp τ ?_
  simpa [mul_comm] using (((hasDerivAt_id τ).const_mul (3 : ℝ)).sub_const (3 / 2 : ℝ)).const_mul
    (arcDir d)

/-- An embedded arc in the box with its ends on the wall at different heights, and a transversal
framing which is upward at the ends, form a tangle. -/
theorem isTangle_framedArc {side : Fin 0 → Bool} {line : Fin 0 → ℝ} {g g' F : ℝ → ModelVec}
    {sA sB : Fin n} (hd : ∀ t, HasDerivAt g (g' t) t) (hg : ContDiff ℝ ∞ g) (hF : Continuous F)
    (hli : ∀ t ∈ Icc (-3 / 2 : ℝ) (3 / 2), LinearIndependent ℝ ![g' t, F t])
    (hbox : ∀ t ∈ Icc (-3 / 2 : ℝ) (3 / 2), g t ∈ box)
    (hpos : ∀ t ∈ Ioo (-3 / 2 : ℝ) (3 / 2), 0 < (g t).1 0)
    (hgi : InjOn g (Icc (-3 / 2 : ℝ) (3 / 2))) (hA : (g (-3 / 2)).1 0 = 0)
    (hB : (g (3 / 2)).1 0 = 0) (hFA : F (-3 / 2) = (0, 1)) (hFB : F (3 / 2) = (0, 1))
    (hne : (g (-3 / 2)).2 ≠ (g (3 / 2)).2) :
    IsTangle side line (framedArc d g F sA sB) := by
  have hend : ∀ x : (Fin 0 ⊕ Fin 1) × Bool, ((framedArc d g F sA sB).endPos x).1 0 = 0 ∧
      (framedArc d g F sA sB).endFraming x = (0, 1) ∧
      ((framedArc d g F sA sB).endPos x).2 =
        bif x.2 == d then (g (3 / 2)).2 else (g (-3 / 2)).2 := by
    rintro ⟨q, e⟩
    simp only [Data.endPos, Data.endFraming, framedArc, time_endTime]
    cases e <;> cases d <;> simp [hA, hB, hFA, hFB]
  have ht : ContDiff ℝ ∞ fun τ : ℝ => arcDir d * (3 * τ - 3 / 2) :=
    contDiff_const.mul ((contDiff_const.mul contDiff_id).sub contDiff_const)
  refine ⟨fun a => ?_, fun a => ?_, fun a τ hτ => ?_, fun a τ hτ => ?_, fun i => i.elim0,
    fun i => i.elim0, fun a τ hτ => hbox _ (time_mem d hτ), fun a a' τ hτ τ' hτ' h => ?_,
    fun x _ _ => ⟨1, one_pos, (hend x).2.1⟩, fun x y _ _ _ _ h => ?_,
    fun x _ h => absurd (hend x).1 h.ne'⟩
  · exact (hg.comp ht).contDiffOn
  · exact (hF.comp ht.continuous).continuousOn
  · show LinearIndependent ℝ ![derivWithin (fun τ => g (arcDir d * (3 * τ - 3 / 2))) (Icc 0 1) τ,
      F (arcDir d * (3 * τ - 3 / 2))]
    rw [(hasDerivAt_framedArc hd d τ).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc one_pos τ hτ)]
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    rw [smul_smul] at hab
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 (hli _ (time_mem d hτ)) _ b hab
    refine ⟨?_, h2⟩
    rcases arcDir_or d with h | h <;> rw [h] at h1 <;> linarith
  · refine hpos _ ?_
    rcases arcDir_or d with h | h <;> rw [h] <;> constructor <;> linarith [hτ.1, hτ.2]
  · refine .inl ⟨?_, ?_⟩
    · rcases a with i | a
      · exact i.elim0
      rcases a' with i | a'
      · exact i.elim0
      rw [Subsingleton.elim a a']
    · have h1 := hgi (time_mem d hτ) (time_mem d hτ') h
      rcases arcDir_or d with h' | h' <;> rw [h'] at h1 <;> linarith
  · obtain ⟨q, e⟩ := x
    obtain ⟨q', e'⟩ := y
    rw [(hend (q, e)).2.2, (hend (q', e')).2.2] at h
    have he : e = e' := by
      cases e <;> cases e' <;> cases d <;>
        first | rfl | exact absurd h hne | exact absurd h.symm hne
    subst he
    rcases q with i | q
    · exact i.elim0
    rcases q' with i | q'
    · exact i.elim0
    rw [Subsingleton.elim q q']

/-- The horizontal coordinate of a turning arc has derivative zero in the middle, being even. -/
theorem deriv_turnX_zero : deriv turnX 0 = 0 := by
  have h := (contDiff_turnX.differentiable (by simp) (-0 : ℝ)).hasDerivAt.comp (0 : ℝ)
    (hasDerivAt_neg (0 : ℝ))
  have e : (turnX ∘ fun t => -t) = turnX :=
    funext fun t => congrArg (fun v : ModelVec => v.1 0) (turnPoint_neg 0 0 0 0 t)
  rw [e] at h
  have := h.deriv
  simp only [neg_zero] at this
  linarith

/-- The exchange of the lines of the ends: from `-1/2` and `1/2` at `u = 0` to `1/2` and `-1/2`
at `u = 1`, with the heights `1/2` and `-1/2`. -/
def swapPoint (u t : ℝ) : ModelVec :=
  (!₂[turnX t, (1 - 2 * u) * turnY (-1 / 2) (1 / 2) t], -turnY (-1 / 2) (1 / 2) t)

/-- The velocity of the exchange. -/
def swapVelocity (u t : ℝ) : ModelVec :=
  (!₂[deriv turnX t, (1 - 2 * u) * deriv (turnY (-1 / 2) (1 / 2)) t],
    -deriv (turnY (-1 / 2) (1 / 2)) t)

/-- The exchange of the ends is smooth jointly in the deformation parameter and the time. -/
theorem contDiff_swapPoint : ContDiff ℝ ∞ fun p : ℝ × ℝ => swapPoint p.1 p.2 := by
  refine ContDiff.prodMk ?_ ((contDiff_turnY _ _).comp contDiff_snd).neg
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_turnX.comp contDiff_snd
  · exact (contDiff_const.sub (contDiff_const.mul contDiff_fst)).mul
      ((contDiff_turnY _ _).comp contDiff_snd)

/-- The velocity `swapVelocity` is the time derivative of the exchange. -/
theorem hasDerivAt_swapPoint (u t : ℝ) : HasDerivAt (swapPoint u) (swapVelocity u t) t := by
  have hY := ((contDiff_turnY (-1 / 2) (1 / 2)).differentiable (by simp) t).hasDerivAt
  refine HasDerivAt.prodMk ?_ hY.neg
  have h : HasDerivAt (fun r => ![turnX r, (1 - 2 * u) * turnY (-1 / 2) (1 / 2) r])
      ![deriv turnX t, (1 - 2 * u) * deriv (turnY (-1 / 2) (1 / 2)) t] t :=
    hasDerivAt_pi.2 (Fin.forall_fin_two.2
      ⟨(contDiff_turnX.differentiable (by simp) t).hasDerivAt, hY.const_mul _⟩)
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t h

/-- The height of the turn between the lines `-1/2` and `1/2` stays within `1/2` of zero. -/
theorem abs_turnY_half (t : ℝ) : |turnY (-1 / 2) (1 / 2) t| ≤ 1 / 2 := by
  have h := turnY_mem (a := -1 / 2) (b := 1 / 2) t
  rw [uIcc_of_le (by norm_num)] at h
  exact abs_le.2 ⟨by linarith [h.1], h.2⟩

/-- For parameters in `[0, 1]` the exchanged arc stays in the box. -/
theorem swapPoint_mem_box {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (-3 / 2 : ℝ) (3 / 2)) : swapPoint u t ∈ box := by
  obtain ⟨h0, h3⟩ := turnX_nonneg ht
  have hY := abs_turnY_half t
  refine ⟨h0, fun l => ?_, ?_⟩
  · fin_cases l
    · show |turnX t| ≤ 3
      rw [abs_of_nonneg h0]
      linarith
    · show |(1 - 2 * u) * turnY (-1 / 2) (1 / 2) t| ≤ 3
      rw [abs_mul]
      have h1 : |1 - 2 * u| ≤ 1 := abs_le.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩
      exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (hY.trans (by norm_num))
  · show |-turnY (-1 / 2) (1 / 2) t| ≤ 3
    rw [abs_neg]
    linarith

/-- At every parameter the exchanged arc has no self-intersection. -/
theorem injOn_swapPoint (u : ℝ) : InjOn (swapPoint u) (Icc (-3 / 2 : ℝ) (3 / 2)) := by
  intro p hp q hq he
  refine turnPoint_injOn (hA := 0) (hB := 0) (by norm_num : (-1 / 2 : ℝ) ≠ 1 / 2) hp hq
    (Prod.ext ?_ (by simp [turnPoint, turnH]))
  ext i
  fin_cases i
  · exact (congrArg (fun v : ModelVec => v.1 0) he :)
  · exact (neg_injective (congrArg Prod.snd he) :)

/-- The horizontal coordinate of a turning arc moves back towards the wall away from the middle. -/
theorem turnX_mul_deriv_neg {t : ℝ} (ht : t ≠ 0) : t * deriv turnX t < 0 := by
  have hS : HasDerivAt (fun r => smoothTransition ((r + 1) / 2))
      (deriv smoothTransition ((t + 1) / 2) * (1 / 2)) t :=
    ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp t
      (((hasDerivAt_id t).add_const (1 : ℝ)).div_const 2)
  have hd : HasDerivAt turnX (-(2 * (smoothTransition ((t + 1) / 2) - 1 / 2) +
      2 * t * (deriv smoothTransition ((t + 1) / 2) * (1 / 2)))) t := by
    have h := ((((hasDerivAt_id t).const_mul (2 : ℝ)).mul (hS.sub_const (1 / 2))).const_add
      (1 : ℝ)).const_sub (5 / 2 : ℝ)
    exact h.congr_deriv (by simp)
  rw [hd.deriv]
  set S := smoothTransition ((t + 1) / 2)
  have h2 : 0 ≤ t * t * deriv smoothTransition ((t + 1) / 2) :=
    mul_nonneg (mul_self_nonneg t) smoothTransition.monotone.deriv_nonneg
  have h1 : 0 < t * (S - 1 / 2) := by
    have hhalf := RibbonGraphB.smoothTransition_half
    have hmono := smoothTransition.monotone
    rcases lt_or_gt_of_ne ht with h | h
    · refine mul_pos_of_neg_of_neg h (sub_neg.2 ?_)
      rcases le_or_gt t (-1) with h' | h'
      · show smoothTransition ((t + 1) / 2) < 1 / 2
        rw [smoothTransition.zero_of_nonpos (by linarith)]
        norm_num
      · exact hhalf ▸ RibbonGraphB.strictMonoOn_smoothTransition ⟨by linarith, by linarith⟩
          ⟨by norm_num, by norm_num⟩ (by linarith)
    · refine mul_pos h (sub_pos.2 ?_)
      rcases le_or_gt 1 t with h' | h'
      · show 1 / 2 < smoothTransition ((t + 1) / 2)
        rw [smoothTransition.one_of_one_le (by linarith)]
        norm_num
      · exact hhalf ▸ RibbonGraphB.strictMonoOn_smoothTransition ⟨by norm_num, by norm_num⟩
          ⟨by linarith, by linarith⟩ (by linarith)
  nlinarith

/-- Away from the middle the horizontal coordinate of a turning arc has nonzero derivative. -/
theorem deriv_turnX_ne {t : ℝ} (ht : t ≠ 0) : deriv turnX t ≠ 0 := fun h => by
  simpa [h] using turnX_mul_deriv_neg ht

/-- In the middle the turn between the lines `-1/2` and `1/2` rises with positive speed. -/
theorem deriv_turnY_half_zero_pos : 0 < deriv (turnY (-1 / 2) (1 / 2)) 0 := by
  rw [deriv_turnY]
  exact mul_pos (by norm_num) (mul_pos
    (RibbonGraphB.deriv_smoothTransition_pos ⟨by norm_num, by norm_num⟩) (by norm_num))

/-- The weight of the horizontal framing in the exchange: `1` in the middle, `0` for
`1 ≤ |t|`. -/
def tipWeight (t : ℝ) : ℝ :=
  4 * smoothTransition ((t + 1) / 2) * (1 - smoothTransition ((t + 1) / 2))

/-- The weight of the horizontal framing lies in `[0, 1]`. -/
theorem tipWeight_mem (t : ℝ) : tipWeight t ∈ Icc (0 : ℝ) 1 := by
  have h0 := smoothTransition.nonneg ((t + 1) / 2)
  have h1 := smoothTransition.le_one ((t + 1) / 2)
  exact ⟨by rw [tipWeight]; nlinarith,
    by rw [tipWeight]; nlinarith [sq_nonneg (2 * smoothTransition ((t + 1) / 2) - 1)]⟩

/-- In the middle of the arc the weight of the horizontal framing is one. -/
theorem tipWeight_zero : tipWeight 0 = 1 := by
  rw [tipWeight, show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num, RibbonGraphB.smoothTransition_half]
  norm_num

/-- The angle of the framing after the exchange: a full turn. -/
def swapAngle (t : ℝ) : ℝ :=
  2 * π * smoothTransition ((t + 1) / 2)

/-- The angle of the framing after the exchange is continuous. -/
theorem continuous_swapAngle : Continuous swapAngle :=
  continuous_const.mul
    (smoothTransition.continuous.comp ((continuous_id.add continuous_const).div_const 2))

/-- The angle of the framing after the exchange starts at zero. -/
theorem swapAngle_start : swapAngle (-3 / 2) = 0 := by
  simp [swapAngle, smoothTransition.zero_of_nonpos
    (show ((-3 / 2 : ℝ) + 1) / 2 ≤ 0 by norm_num)]

/-- The angle of the framing after the exchange ends at a full turn. -/
theorem swapAngle_end : swapAngle (3 / 2) = 2 * π := by
  simp [swapAngle, smoothTransition.one_of_one_le
    (show 1 ≤ ((3 / 2 : ℝ) + 1) / 2 by norm_num)]

/-- A turn from the line `a` to the line `b` starts on `a`. -/
theorem turnY_start {a b : ℝ} : turnY a b (-3 / 2) = a :=
  congrArg (fun v : ModelVec => v.1 1) (turnPoint_start a b 0 0)

/-- A turn from the line `a` to the line `b` ends on `b`. -/
theorem turnY_end {a b : ℝ} : turnY a b (3 / 2) = b :=
  congrArg (fun v : ModelVec => v.1 1) (turnPoint_end a b 0 0)

/-- A turning arc starts on the wall. -/
theorem turnX_start : turnX (-3 / 2) = 0 :=
  congrArg (fun v : ModelVec => v.1 0) (turnPoint_start 0 0 0 0)

/-- A turning arc ends on the wall. -/
theorem turnX_end : turnX (3 / 2) = 0 :=
  congrArg (fun v : ModelVec => v.1 0) (turnPoint_end 0 0 0 0)

/-- The framing at the angle `φ` around the exchanged arc, from the upward direction towards the
horizontal normal `(Y', X')`. -/
def sideFraming (φ : ℝ → ℝ) (t : ℝ) : ModelVec :=
  (!₂[sin (φ t) * deriv (turnY (-1 / 2) (1 / 2)) t, sin (φ t) * deriv turnX t], cos (φ t))

/-- The horizontal speed of a turning arc is continuous. -/
theorem continuous_deriv_turnX : Continuous (deriv turnX) :=
  contDiff_turnX.continuous_deriv (by simp)

/-- The vertical speed of a turn between two lines is continuous. -/
theorem continuous_deriv_turnY (a b : ℝ) : Continuous (deriv (turnY a b)) :=
  (contDiff_turnY a b).continuous_deriv (by simp)

/-- The framing at a given angle is continuous when the angle and the time vary continuously. -/
theorem continuous_sideFraming {Z : Type*} [TopologicalSpace Z] {Φ : Z → ℝ → ℝ} {τ : Z → ℝ}
    (hΦ : Continuous fun z => Φ z (τ z)) (hτ : Continuous τ) :
    Continuous fun z => sideFraming (Φ z) (τ z) := by
  refine Continuous.prodMk ?_ (continuous_cos.comp hΦ)
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (continuous_sin.comp hΦ).mul ((continuous_deriv_turnY _ _).comp hτ)
  · exact (continuous_sin.comp hΦ).mul (continuous_deriv_turnX.comp hτ)

/-- At an angle `0` or `2 π` the framing at that angle is the upward one. -/
theorem sideFraming_end {φ : ℝ → ℝ} {t : ℝ} (h : φ t = 0 ∨ φ t = 2 * π) :
    sideFraming φ t = (0, 1) := by
  have hs : sin (φ t) = 0 ∧ cos (φ t) = 1 := by rcases h with h | h <;> simp [h]
  refine Prod.ext ?_ hs.2
  ext i
  fin_cases i <;> simp [sideFraming, hs.1]

/-- Any side framing of the exchanged arc is transversal to it. -/
theorem linearIndependent_sideFraming (φ : ℝ → ℝ) (t : ℝ) :
    LinearIndependent ℝ ![swapVelocity 1 t, sideFraming φ t] := by
  have hne := turnVelocity_fst_ne (a := (-1 / 2 : ℝ)) (b := 1 / 2) (hA := 0) (hB := 0) (u := t)
    (by norm_num)
  set X := deriv turnX t
  set Y := deriv (turnY (-1 / 2) (1 / 2)) t
  have hXY : 0 < X * X + Y * Y := by
    by_contra hc
    refine hne ?_
    have hX : X = 0 := mul_self_eq_zero.1 (by nlinarith [mul_self_nonneg X, mul_self_nonneg Y])
    have hY : Y = 0 := mul_self_eq_zero.1 (by nlinarith [mul_self_nonneg X, mul_self_nonneg Y])
    ext i
    fin_cases i
    · exact hX
    · exact hY
  refine LinearIndependent.pair_iff.2 fun b a hab => ?_
  have h0 : b * X + a * (sin (φ t) * Y) = 0 :=
    congrArg (fun v : ModelVec => v.1 0) hab
  have h1 : b * ((1 - 2 * 1) * Y) + a * (sin (φ t) * X) = 0 :=
    congrArg (fun v : ModelVec => v.1 1) hab
  have h2 : b * (-Y) + a * cos (φ t) = 0 := congrArg Prod.snd hab
  have hb : b = 0 := by
    have h3 : b * (X * X + Y * Y) = 0 := by linear_combination X * h0 - Y * h1
    exact (mul_eq_zero.1 h3).resolve_right hXY.ne'
  subst hb
  refine ⟨rfl, ?_⟩
  by_contra ha
  have hs : sin (φ t) * (X * X + Y * Y) = 0 := by
    have e1 : sin (φ t) * Y = 0 := by simpa [ha] using h0
    have e2 : sin (φ t) * X = 0 := by simpa [ha] using h1
    linear_combination X * e2 + Y * e1
  have hc : cos (φ t) = 0 := by simpa [ha] using h2
  simpa [(mul_eq_zero.1 hs).resolve_right hXY.ne', hc] using sin_sq_add_cos_sq (φ t)

/-- The framings of the exchange are transversal. -/
theorem linearIndependent_swap {r u : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hru : r = 1 ∨ u = 0) (t : ℝ) :
    LinearIndependent ℝ ![swapVelocity u t,
      ((!₂[0, r * tipWeight t], 1 - r * tipWeight t) : ModelVec)] := by
  refine LinearIndependent.pair_iff.2 fun b a hab => ?_
  have h0 : b * deriv turnX t = 0 := by
    simpa [swapVelocity] using congrArg (fun v : ModelVec => v.1 0) hab
  have h1 : b * ((1 - 2 * u) * deriv (turnY (-1 / 2) (1 / 2)) t) + a * (r * tipWeight t) = 0 :=
    congrArg (fun v : ModelVec => v.1 1) hab
  have h2 : b * (-deriv (turnY (-1 / 2) (1 / 2)) t) + a * (1 - r * tipWeight t) = 0 :=
    congrArg Prod.snd hab
  have hw := tipWeight_mem t
  rcases mul_eq_zero.1 h0 with rfl | hX
  · simp only [zero_mul, zero_add] at h1 h2
    exact ⟨rfl, by linarith⟩
  obtain rfl : t = 0 := by_contra fun ht => deriv_turnX_ne ht hX
  have hY := deriv_turnY_half_zero_pos
  rw [tipWeight_zero, mul_one] at h1 h2
  rcases hru with rfl | rfl
  · obtain rfl : b = 0 := (mul_eq_zero.1 (by linear_combination -h2 :
      b * deriv (turnY (-1 / 2) (1 / 2)) 0 = 0)).resolve_right hY.ne'
    exact ⟨rfl, by simpa using h1⟩
  · have h3 : b * deriv (turnY (-1 / 2) (1 / 2)) 0 + a * r = 0 := by linear_combination h1
    obtain rfl : a = 0 := by linarith
    exact ⟨(mul_eq_zero.1 (by linear_combination h3)).resolve_right hY.ne', rfl⟩

/-- From the horizontal framing to the side framing of angle `swapAngle`. -/
theorem linearIndependent_turning {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    LinearIndependent ℝ ![swapVelocity 1 t, (1 - s) • ((!₂[0, tipWeight t], 1 - tipWeight t) :
      ModelVec) + s • sideFraming swapAngle t] := by
  refine LinearIndependent.pair_iff.2 fun b a hab => ?_
  set X := deriv turnX t
  set Y := deriv (turnY (-1 / 2) (1 / 2)) t
  set φ := swapAngle t
  set w := tipWeight t
  have h0 : b * X + a * ((1 - s) * 0 + s * (sin φ * Y)) = 0 :=
    congrArg (fun v : ModelVec => v.1 0) hab
  have h1 : b * ((1 - 2 * 1) * Y) + a * ((1 - s) * w + s * (sin φ * X)) = 0 :=
    congrArg (fun v : ModelVec => v.1 1) hab
  have h2 : b * -Y + a * ((1 - s) * (1 - w) + s * cos φ) = 0 := congrArg Prod.snd hab
  rcases eq_or_ne t 0 with rfl | ht
  · have hX : X = 0 := deriv_turnX_zero
    have hY : 0 < Y := deriv_turnY_half_zero_pos
    have hφ : φ = π := by
      simp only [φ, swapAngle, show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num,
        RibbonGraphB.smoothTransition_half]
      ring
    rw [hφ, sin_pi, show w = 1 from tipWeight_zero] at h1
    rw [hφ, cos_pi, show w = 1 from tipWeight_zero] at h2
    have ha : a = 0 := by linear_combination h1 - h2
    subst ha
    exact ⟨by simpa [hY.ne'] using h2, rfl⟩
  have hX : X ≠ 0 := deriv_turnX_ne ht
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨by simpa [hX] using h0, rfl⟩
  exfalso
  have hS := smoothTransition.nonneg ((t + 1) / 2)
  have hS1 := smoothTransition.le_one ((t + 1) / 2)
  -- the horizontal normal of the framing is on one side
  have hsX : 0 ≤ sin φ * X := by
    have hmono := smoothTransition.monotone
    have hhalf := RibbonGraphB.smoothTransition_half
    have hXt := turnX_mul_deriv_neg ht
    rcases lt_or_gt_of_ne ht with h | h
    · refine mul_nonneg (sin_nonneg_of_nonneg_of_le_pi ?_ ?_) (by nlinarith)
      · exact mul_nonneg (by positivity) hS
      · have := hhalf ▸ hmono (show (t + 1) / 2 ≤ 1 / 2 by linarith)
        simp only [φ, swapAngle]
        nlinarith [pi_pos]
    · refine mul_nonneg_of_nonpos_of_nonpos ?_ (by nlinarith)
      have h' : sin (φ - 2 * π) ≤ 0 := by
        refine sin_nonpos_of_nonpos_of_neg_pi_le ?_ ?_
        · simp only [φ, swapAngle]
          nlinarith [pi_pos]
        · have := hhalf ▸ hmono (show 1 / 2 ≤ (t + 1) / 2 by linarith)
          simp only [φ, swapAngle]
          nlinarith [pi_pos]
      rwa [sin_sub_two_pi] at h'
  set P := (1 - s) * w + s * (sin φ * X)
  have hP : 0 ≤ P :=
    add_nonneg (mul_nonneg (sub_nonneg.2 hs.2) (tipWeight_mem t).1) (mul_nonneg hs.1 hsX)
  have hkey : P * X ^ 2 + s * (sin φ * X) * Y ^ 2 = 0 := by
    have h3 : a * (P * X ^ 2 + s * (sin φ * X) * Y ^ 2) = 0 := by
      linear_combination X ^ 2 * h1 + X * Y * h0
    exact (mul_eq_zero.1 h3).resolve_left ha
  have hY2 := mul_nonneg (mul_nonneg hs.1 hsX) (sq_nonneg Y)
  have hP0 : P = 0 := by
    refine le_antisymm ?_ hP
    by_contra hlt
    nlinarith [mul_pos (not_le.1 hlt) (pow_pos (abs_pos.2 hX) 2), sq_abs X]
  have hw0 : (1 - s) * w = 0 := by
    linarith [mul_nonneg hs.1 hsX, mul_nonneg (sub_nonneg.2 hs.2) (tipWeight_mem t).1]
  have hs0 : s * (sin φ * X) = 0 := by linarith
  have hb : b = 0 := by
    have : b * X = 0 := by linear_combination h0 - a * Y * ((mul_eq_zero.1
      (show (s * sin φ) * X = 0 by linear_combination hs0)).resolve_right hX)
    exact (mul_eq_zero.1 this).resolve_right hX
  rw [hb, zero_mul, zero_add] at h2
  have h4 : (1 - s) * (1 - w) + s * cos φ = 0 := (mul_eq_zero.1 h2).resolve_left ha
  rcases mul_eq_zero.1 hs0 with rfl | hsin
  · linarith
  rcases eq_or_ne (1 - s) 0 with hs1 | hs1
  · obtain rfl : s = 1 := by linarith
    have hsin' := (mul_eq_zero.1 hsin).resolve_right hX
    have hc : cos φ = 0 := by simpa using h4
    simpa [hsin', hc] using sin_sq_add_cos_sq φ
  · have hw' : w = 0 := (mul_eq_zero.1 hw0).resolve_left hs1
    have hS01 : smoothTransition ((t + 1) / 2) = 0 ∨ smoothTransition ((t + 1) / 2) = 1 := by
      rcases mul_eq_zero.1 hw' with h | h
      · exact .inl (by linarith)
      · exact .inr (by linarith)
    have hc : cos φ = 1 := by rcases hS01 with h | h <;> simp [φ, swapAngle, h]
    rw [hw', hc] at h4
    linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {nC nE : ℕ}
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {loc : Fin 0 → Fin nE × Bool} {δ line : Fin 0 → ℝ}
  {R : Type*} [CommRing R] {v : Rˣ} {sA sB : Fin n}

/-- Smooth families of framed arcs give the same class. -/
theorem IsBase.mk_plug_framedArc_congr (hbase : IsBase o ψ f n c e loc δ line)
    (s : Fin nE → Bool → Fin n) {G F : ℝ → ℝ → ModelVec}
    (hG : ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 p.2)
    (hF : Continuous fun p : ℝ × ℝ => F p.1 p.2)
    (hT : ∀ r ∈ Icc (0 : ℝ) 1, IsTangle (fun i => (loc i).2) line (framedArc d (G r) (F r) sA sB)) :
    StatedSLnSkein.mk o R v (hbase.plug s (hT 0 ⟨le_rfl, zero_le_one⟩)) =
      StatedSLnSkein.mk o R v (hbase.plug s (hT 1 ⟨zero_le_one, le_rfl⟩)) :=
  StatedSLnSkein.mk_eq_of_isotopic (.rel _ _ (hbase.deformation_plug s hT
    (fun _ => (hG.comp (contDiff_fst.prodMk (contDiff_const.mul
      ((contDiff_const.mul contDiff_snd).sub contDiff_const)))).contDiffOn)
    (fun _ => (hF.comp (continuous_fst.prodMk (continuous_const.mul
      ((continuous_const.mul continuous_snd).sub continuous_const)))).continuousOn) rfl))

/-- A framing on the arcs of the exchange gives a tangle. -/
theorem isTangle_swap {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {F : ℝ → ModelVec} (hF : Continuous F)
    (hli : ∀ t ∈ Icc (-3 / 2 : ℝ) (3 / 2), LinearIndependent ℝ ![swapVelocity u t, F t])
    (hA : F (-3 / 2) = (0, 1)) (hB : F (3 / 2) = (0, 1)) :
    IsTangle (fun i => (loc i).2) line (framedArc d (swapPoint u) F sA sB) := by
  refine isTangle_framedArc (hasDerivAt_swapPoint u)
    (contDiff_swapPoint.comp (contDiff_const.prodMk contDiff_id)) hF hli
    (fun t ht => swapPoint_mem_box hu ht) (fun t ht => turnX_pos ht) (injOn_swapPoint u)
    turnX_start turnX_end hA hB ?_
  show -turnY _ _ (-3 / 2) ≠ -turnY _ _ (3 / 2)
  rw [turnY_start, turnY_end]
  norm_num

/-- One exchanged arc with framing at a continuous angle that is upward at both ends is a tangle.
-/
theorem isTangle_sideFraming {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hA : φ (-3 / 2) = 0 ∨ φ (-3 / 2) = 2 * π) (hB : φ (3 / 2) = 0 ∨ φ (3 / 2) = 2 * π) :
    IsTangle (fun i => (loc i).2) line (framedArc d (swapPoint 1) (sideFraming φ) sA sB) :=
  isTangle_swap ⟨zero_le_one, le_rfl⟩ (continuous_sideFraming (Φ := fun _ => φ) hφ continuous_id)
    (fun t _ => linearIndependent_sideFraming φ t) (sideFraming_end hA) (sideFraming_end hB)

/-- Side framings whose angles agree at the ends give the same class. -/
theorem IsBase.mk_plug_sideFraming_congr (hbase : IsBase o ψ f n c e loc δ line)
    (s : Fin nE → Bool → Fin n) {φ φ' : ℝ → ℝ} (hφ : Continuous φ) (hφ' : Continuous φ')
    (hA : φ (-3 / 2) = 0 ∨ φ (-3 / 2) = 2 * π) (hB : φ (3 / 2) = 0 ∨ φ (3 / 2) = 2 * π)
    (hA' : φ' (-3 / 2) = φ (-3 / 2)) (hB' : φ' (3 / 2) = φ (3 / 2))
    (hT : IsTangle (fun i => (loc i).2) line (framedArc d (swapPoint 1) (sideFraming φ) sA sB))
    (hT' : IsTangle (fun i => (loc i).2) line (framedArc d (swapPoint 1) (sideFraming φ') sA sB)) :
    StatedSLnSkein.mk o R v (hbase.plug s hT) = StatedSLnSkein.mk o R v (hbase.plug s hT') := by
  let Φ : ℝ → ℝ → ℝ := fun r t => φ t + r * (φ' t - φ t)
  have hΦ : Continuous fun p : ℝ × ℝ => Φ p.1 p.2 :=
    (hφ.comp continuous_snd).add
      (continuous_fst.mul ((hφ'.comp continuous_snd).sub (hφ.comp continuous_snd)))
  have hTr : ∀ r ∈ Icc (0 : ℝ) 1, IsTangle (fun i => (loc i).2) line
      (framedArc d (swapPoint 1) (sideFraming (Φ r)) sA sB) := fun r _ =>
    isTangle_sideFraming (hΦ.comp (continuous_const.prodMk continuous_id))
      (by simpa [Φ, hA'] using hA) (by simpa [Φ, hB'] using hB)
  have h := hbase.mk_plug_framedArc_congr (R := R) (v := v) s (G := fun _ => swapPoint 1)
    (contDiff_swapPoint.comp (contDiff_const.prodMk contDiff_snd))
    (continuous_sideFraming (Φ := fun p : ℝ × ℝ => Φ p.1) hΦ continuous_snd) hTr
  simp only [Φ, zero_mul, add_zero, one_mul, add_sub_cancel] at h
  exact h

/-- Arcs with the same position along the wall and any heights, different at the ends. -/
theorem isTangle_heights {a b : ℝ} {H H' : ℝ → ℝ} (ha : |a| ≤ 3) (hb : |b| ≤ 3) (hab : a ≠ b)
    (hd : ∀ t, HasDerivAt H (H' t) t) (hH : ContDiff ℝ ∞ H)
    (hle : ∀ t ∈ Icc (-3 / 2 : ℝ) (3 / 2), |H t| ≤ 3) (hne : H (-3 / 2) ≠ H (3 / 2)) :
    IsTangle (fun i => (loc i).2) line
      (framedArc d (fun t => ((turnPoint a b 0 0 t).1, H t)) (fun _ => (0, 1)) sA sB) := by
  refine isTangle_framedArc (g' := fun t => ((turnVelocity a b 0 0 t).1, H' t)) (fun t => ?_)
    ((contDiff_fst.comp (contDiff_turnPoint a b 0 0)).prodMk hH) continuous_const (fun t _ => ?_)
    (fun t ht => ?_) (fun t ht => turnX_pos ht) (fun p hp q hq he => ?_) turnX_start turnX_end
    rfl rfl hne
  · exact (hasFDerivAt_fst.comp_hasDerivAt t (hasDerivAt_turnPoint a b 0 0 t)).prodMk (hd t)
  · refine LinearIndependent.pair_iff.2 fun r q h => ?_
    have h1 : r • (turnVelocity a b 0 0 t).1 = 0 := by simpa using congrArg Prod.fst h
    obtain rfl := (smul_eq_zero.1 h1).resolve_right (turnVelocity_fst_ne hab)
    simpa using congrArg Prod.snd h
  · obtain ⟨p0, pl, -⟩ := turnPoint_mem_box (hA := 0) (hB := 0) ha hb (by simp) (by simp) ht
    exact ⟨p0, pl, hle t ht⟩
  · exact turnPoint_injOn (hA := 0) (hB := 0) hab hp hq
      (Prod.ext (congrArg Prod.fst he :) (by simp [turnPoint, turnH]))

/-- The heights of an arc may be changed if they stay the same at the ends. -/
theorem IsBase.mk_plug_heights_congr (hbase : IsBase o ψ f n c e loc δ line)
    (s : Fin nE → Bool → Fin n) {a b hA hB : ℝ} {η η' : ℝ → ℝ} (ha : |a| ≤ 3) (hb : |b| ≤ 3)
    (hab : a ≠ b) (hne : hA ≠ hB)
    (hH : ContDiff ℝ ∞ η) (hH' : ContDiff ℝ ∞ η')
    (hle : ∀ t ∈ Icc (-3 / 2 : ℝ) (3 / 2), |η t| ≤ 3 ∧ |η' t| ≤ 3)
    (h0 : η (-3 / 2) = hA ∧ η (3 / 2) = hB) (h1 : η' (-3 / 2) = hA ∧ η' (3 / 2) = hB)
    {G G' : ℝ → ModelVec} (hG : G = fun t => ((turnPoint a b 0 0 t).1, η t))
    (hG' : G' = fun t => ((turnPoint a b 0 0 t).1, η' t))
    (hT : IsTangle (fun i => (loc i).2) line (framedArc d G (fun _ => (0, 1)) sA sB))
    (hT' : IsTangle (fun i => (loc i).2) line (framedArc d G' (fun _ => (0, 1)) sA sB)) :
    StatedSLnSkein.mk o R v (hbase.plug s hT) = StatedSLnSkein.mk o R v (hbase.plug s hT') := by
  subst hG hG'
  let K : ℝ → ℝ → ℝ := fun r t => (1 - r) * η t + r * η' t
  have hK : ContDiff ℝ ∞ fun p : ℝ × ℝ => K p.1 p.2 :=
    ((contDiff_const.sub contDiff_fst).mul (hH.comp contDiff_snd)).add
      (contDiff_fst.mul (hH'.comp contDiff_snd))
  have hK1 : ∀ r, ContDiff ℝ ∞ (K r) := fun r => hK.comp (contDiff_const.prodMk contDiff_id)
  have hTr : ∀ r ∈ Icc (0 : ℝ) 1, IsTangle (fun i => (loc i).2) line
      (framedArc d (fun t => ((turnPoint a b 0 0 t).1, K r t)) (fun _ => (0, 1)) sA sB) := by
    intro r hr
    refine isTangle_heights ha hb hab
      (fun t => (((hK1 r).differentiable (by simp)) t).hasDerivAt) (hK1 r)
      (fun t ht => abs_interp_le (hle t ht).1 (hle t ht).2 hr) ?_
    simp only [K, h0.1, h1.1, h0.2, h1.2]
    rwa [show (1 - r) * hA + r * hA = hA by ring, show (1 - r) * hB + r * hB = hB by ring]
  have h := hbase.mk_plug_framedArc_congr (R := R) (v := v) s
    (G := fun r t => ((turnPoint a b 0 0 t).1, K r t))
    ((contDiff_fst.comp ((contDiff_turnPoint a b 0 0).comp contDiff_snd)).prodMk hK)
    (F := fun _ _ => (0, 1)) continuous_const hTr
  simp only [K, sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at h
  exact h

/-- **The exchange of the ends of an arc.**  The positively ordered arc with upward framing is
isotopic to the negatively ordered one with a framing making a full turn. -/
theorem IsBase.mk_plug_swap (hbase : IsBase o ψ f n c e loc δ line)
    (s : Fin nE → Bool → Fin n)
    (hT : IsTangle (fun i => (loc i).2) line (framedArc d
      (turnPoint (-1 / 2) (1 / 2) (1 / 2) (-1 / 2)) (fun _ => (0, 1)) sA sB))
    (hS : IsTangle (fun i => (loc i).2) line
      (framedArc d (swapPoint 1) (sideFraming swapAngle) sA sB)) :
    StatedSLnSkein.mk o R v (hbase.plug s hT) = StatedSLnSkein.mk o R v (hbase.plug s hS) := by
  have hneg : ContDiff ℝ ∞ fun t => -turnY (-1 / 2) (1 / 2) t := (contDiff_turnY _ _).neg
  have hw : ∀ t, t = -3 / 2 ∨ t = 3 / 2 → tipWeight t = 0 := by
    rintro t (rfl | rfl)
    · simp [tipWeight, smoothTransition.zero_of_nonpos
        (show ((-3 / 2 : ℝ) + 1) / 2 ≤ 0 by norm_num)]
    · simp [tipWeight, smoothTransition.one_of_one_le
        (show 1 ≤ ((3 / 2 : ℝ) + 1) / 2 by norm_num)]
  have hwc : Continuous tipWeight := by
    unfold tipWeight
    fun_prop
  have hend : ∀ r t, t = -3 / 2 ∨ t = 3 / 2 →
      ((!₂[0, r * tipWeight t], 1 - r * tipWeight t) : ModelVec) = (0, 1) := by
    intro r t ht
    rw [hw t ht, mul_zero, sub_zero]
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i <;> rfl
  have hFc : Continuous fun p : ℝ × ℝ =>
      ((!₂[0, p.1 * tipWeight p.2], 1 - p.1 * tipWeight p.2) : ModelVec) := by
    refine Continuous.prodMk ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
      (continuous_pi fun i => ?_))
      (continuous_const.sub (continuous_fst.mul (hwc.comp continuous_snd)))
    fin_cases i
    · exact continuous_const
    · exact continuous_fst.mul (hwc.comp continuous_snd)
  -- the horizontal framing in the middle
  have hA1 : ∀ r ∈ Icc (0 : ℝ) 1, IsTangle (fun i => (loc i).2) line (framedArc d (swapPoint 0)
      (fun t => (!₂[0, r * tipWeight t], 1 - r * tipWeight t)) sA sB) := fun r hr =>
    isTangle_swap ⟨le_rfl, zero_le_one⟩ (hFc.comp (continuous_const.prodMk continuous_id))
      (fun t _ => linearIndependent_swap hr (.inr rfl) t) (hend r _ (.inl rfl))
      (hend r _ (.inr rfl))
  -- the exchange
  have hA2 : ∀ u ∈ Icc (0 : ℝ) 1, IsTangle (fun i => (loc i).2) line (framedArc d (swapPoint u)
      (fun t => (!₂[0, (1 : ℝ) * tipWeight t], 1 - 1 * tipWeight t)) sA sB) := fun u hu =>
    isTangle_swap hu (hFc.comp (continuous_const.prodMk continuous_id))
      (fun t _ => linearIndependent_swap ⟨zero_le_one, le_rfl⟩ (.inl rfl) t)
      (hend 1 _ (.inl rfl)) (hend 1 _ (.inr rfl))
  -- the turn of the framing
  let G : ℝ → ℝ → ModelVec := fun r t => (1 - r) • ((!₂[0, (1 : ℝ) * tipWeight t],
    1 - 1 * tipWeight t) : ModelVec) + r • sideFraming swapAngle t
  have hGc : Continuous fun p : ℝ × ℝ => G p.1 p.2 :=
    ((continuous_const.sub continuous_fst).smul
      (hFc.comp (continuous_const.prodMk continuous_snd))).add (continuous_fst.smul
        (continuous_sideFraming (Φ := fun _ : ℝ × ℝ => swapAngle)
          (continuous_swapAngle.comp continuous_snd) continuous_snd))
  have hA3 : ∀ r ∈ Icc (0 : ℝ) 1, IsTangle (fun i => (loc i).2) line
      (framedArc d (swapPoint 1) (G r) sA sB) := by
    intro r hr
    refine isTangle_swap ⟨zero_le_one, le_rfl⟩ (hGc.comp (continuous_const.prodMk continuous_id))
      (fun t _ => ?_) ?_ ?_
    · simpa [G] using linearIndependent_turning hr t
    all_goals
      simp only [G]
      rw [hend 1 _ (by first | exact .inl rfl | exact .inr rfl), sideFraming_end
        (by first | exact .inl swapAngle_start | exact .inr swapAngle_end), ← add_smul,
        sub_add_cancel, one_smul]
  have h0 : (swapPoint 0) = fun t =>
      ((turnPoint (-1 / 2) (1 / 2) 0 0 t).1, -turnY (-1 / 2) (1 / 2) t) := by
    funext t
    simp [swapPoint, turnPoint]
  have hup : ∀ t, ((!₂[0, (0 : ℝ) * tipWeight t], 1 - 0 * tipWeight t) : ModelVec) = (0, 1) := by
    intro t
    refine Prod.ext ?_ (by simp)
    ext i
    fin_cases i <;> simp
  have e1 := hbase.mk_plug_framedArc_congr (R := R) (v := v) s (G := fun _ => swapPoint 0)
    (contDiff_swapPoint.comp (contDiff_const.prodMk contDiff_snd)) hFc hA1
  have e2 := hbase.mk_plug_framedArc_congr (R := R) (v := v) s contDiff_swapPoint
    (hFc.comp (continuous_const.prodMk continuous_snd)) hA2
  have e3 := hbase.mk_plug_framedArc_congr (R := R) (v := v) s (G := fun _ => swapPoint 1)
    (contDiff_swapPoint.comp (contDiff_const.prodMk contDiff_snd)) hGc hA3
  have hP0 : IsTangle (fun i => (loc i).2) line
      (framedArc d (swapPoint 0) (fun _ => (0, 1)) sA sB) := by
    have h := hA1 0 ⟨le_rfl, zero_le_one⟩
    simpa only [hup] using h
  have e0 := hbase.mk_plug_heights_congr (R := R) (v := v) s (η := turnH (1 / 2) (-1 / 2))
    (η' := fun t => -turnY (-1 / 2) (1 / 2) t) (hA := 1 / 2) (hB := -1 / 2) (a := -1 / 2)
    (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (contDiff_turnH _ _) hneg
    (fun t _ => ⟨abs_turnH_le (by norm_num) (by norm_num), by
      rw [abs_neg]; linarith [abs_turnY_half t]⟩)
    ⟨congrArg Prod.snd (turnPoint_start (-1 / 2) (1 / 2) (1 / 2) (-1 / 2)),
      congrArg Prod.snd (turnPoint_end (-1 / 2) (1 / 2) (1 / 2) (-1 / 2))⟩
    ⟨by simp only [turnY_start]; norm_num, by simp only [turnY_end]; norm_num⟩
    (G := turnPoint (-1 / 2) (1 / 2) (1 / 2) (-1 / 2)) rfl h0 hT hP0
  rw [e0]
  simp only [hup] at e1
  refine e1.trans (e2.trans ?_)
  simp only [G, sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add] at e3
  exact e3

/-- The framing at the angle `0` is upward. -/
theorem sideFraming_zero : sideFraming (fun _ => 0) = fun _ => (0, 1) :=
  funext fun _ => sideFraming_end (.inl rfl)

/-- The exchanged arc with upward framing is the negatively ordered arc turning back. -/
theorem IsBase.mk_plug_swapped_up (hbase : IsBase o ψ f n c e loc δ line)
    (s : Fin nE → Bool → Fin n)
    (hT : IsTangle (fun i => (loc i).2) line
      (framedArc d (swapPoint 1) (fun _ => (0, 1)) sA sB))
    (hN : IsTangle (fun i => (loc i).2) line (framedArc d
      (turnPoint (1 / 2) (-1 / 2) (1 / 2) (-1 / 2)) (fun _ => (0, 1)) sA sB)) :
    StatedSLnSkein.mk o R v (hbase.plug s hT) = StatedSLnSkein.mk o R v (hbase.plug s hN) := by
  refine hbase.mk_plug_heights_congr (R := R) (v := v) s
    (η := fun t => -turnY (-1 / 2) (1 / 2) t) (η' := turnH (1 / 2) (-1 / 2)) (hA := 1 / 2)
    (hB := -1 / 2) (a := 1 / 2) (b := -1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (contDiff_turnY _ _).neg (contDiff_turnH _ _)
    (fun t _ => ⟨by rw [abs_neg]; linarith [abs_turnY_half t],
      abs_turnH_le (by norm_num) (by norm_num)⟩)
    ⟨by simp only [turnY_start]; norm_num, by simp only [turnY_end]; norm_num⟩
    ⟨congrArg Prod.snd (turnPoint_start (1 / 2) (-1 / 2) (1 / 2) (-1 / 2)),
      congrArg Prod.snd (turnPoint_end (1 / 2) (-1 / 2) (1 / 2) (-1 / 2))⟩ ?_ rfl hT hN
  funext t
  refine Prod.ext ?_ rfl
  ext i
  fin_cases i
  · rfl
  · show (1 - 2 * 1) * turnY (-1 / 2) (1 / 2) t = turnY (1 / 2) (-1 / 2) t
    simp only [turnY]
    ring

end WallTangle

end Skein
