/-
The turn close to the wall of a bent leg, expanded into strands ending on the wall.
-/
import Canon.Lemmas.Skein.SLnCut.SLeg
import Canon.Lemmas.Skein.SLnCut.WallPictures
import Canon.Lemmas.Skein.SLnCut.WallRelations
import Canon.Lemmas.Skein.SLnCut.PlugMove

/-!
# Expanding the turn close to the wall of a bent leg

The second turn of a bent leg is an arc turning back in front of the wall in a small half-box.
Its relation replaces it by two strands ending on the wall: a straight leg and an arc turning
back remain.

## Main results

* `Skein.WallTangle.IsBase.mk_plug_sLeg`: the expansion.
-/

open scoped Manifold ContDiff Topology
open Set Real Filter

universe u

noncomputable section

namespace Skein

namespace WebPicture

/-- The position of the arc `Skein.WebPicture.capNearWall` at the time `t`. -/
def capNearPoint (t : ℝ) : ModelVec :=
  (!₂[WallTangle.turnProfile t, smoothTransition ((t + 1) / 2) - 1 / 2], 0)

/-- The cap near the wall is smooth. -/
theorem contDiff_capNearPoint : ContDiff ℝ ∞ capNearPoint := by
  refine ContDiff.prodMk ?_ contDiff_const
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact WallTangle.contDiff_turnProfile
  · exact (smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)).sub
      contDiff_const

/-- The wall picture of the near cap consists of its upward framed points in the given direction.
-/
theorem oriented_capNearWall (b : Bool) :
    capNearWall b = ⋃ t : ℝ,
      upPairs (capNearPoint t) ((bif b then (1 : ℝ) else -1) • deriv capNearPoint t) := by
  have h : framedPoints (halfCurve
      (fun t => 1 + 2 * t * (smoothTransition ((t + 1) / 2) - 1 / 2))
      (fun t => smoothTransition ((t + 1) / 2) - 1 / 2) fun _ => 0) univ =
      ⋃ t ∈ (univ : Set ℝ), upPairs (capNearPoint t) (deriv capNearPoint t) :=
    framedPoints_modelCurve_up (g := capNearPoint)
      (fun t _ => (contDiff_capNearPoint.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt)
      (fun t _ => le_trans zero_le_one (WallTangle.one_le_turnProfile t)) uniqueDiffOn_univ
  ext x
  rw [capNearWall, h, mem_oriented_iff]
  simp only [mem_iUnion, ← oriented_upPairs, mem_oriented_iff, mem_univ, exists_prop, true_and]

end WebPicture

namespace WallTangle

open WebPicture

/-- The small half-box around the second turn of a leg bent below the line `l`. -/
def nearBox (l μ : ℝ) (hμ : 0 < μ) (hb : |l - μ / 2| + 3 * μ ≤ 3) : SubBox where
  lam := 1 / 8
  mu := μ
  nu := 1 / 4
  y₀ := l - μ / 2
  h₀ := 0
  lam_pos := by norm_num
  mu_pos := hμ
  nu_pos := by norm_num
  lam_lt := by norm_num
  mu_le := hb
  nu_le := by norm_num

/-- A point lies in the near box exactly when its three coordinates are in the stated bounds. -/
theorem mem_nearBox {l μ : ℝ} (hμ : 0 < μ) (hb : |l - μ / 2| + 3 * μ ≤ 3) {p : ModelVec}
    (hp : 0 ≤ p.1 0) :
    modelPoint p ∈ (nearBox l μ hμ hb).map '' standardHalfBall ↔
      p.1 0 ≤ 3 / 8 ∧ |p.1 1 - (l - μ / 2)| ≤ 3 * μ ∧ |p.2| ≤ 3 / 4 := by
  rw [(nearBox l μ hμ hb).modelPoint_mem_iff hp]
  constructor
  · rintro ⟨q, ⟨-, hql, hqh⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · show 1 / 8 * q.1 0 ≤ 3 / 8
      linarith [le_of_abs_le (hql 0)]
    · show |l - μ / 2 + μ * q.1 1 - (l - μ / 2)| ≤ 3 * μ
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hμ]
      nlinarith [hql 1]
    · show |(0 : ℝ) + 1 / 4 * q.2| ≤ 3 / 4
      rw [zero_add, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 4 by norm_num)]
      linarith
  · rintro ⟨h0, h1, h2⟩
    refine ⟨(!₂[8 * p.1 0, (p.1 1 - (l - μ / 2)) / μ], 4 * p.2),
      ⟨show 0 ≤ 8 * p.1 0 by positivity, fun i => ?_, ?_⟩, Prod.ext ?_ ?_⟩
    · fin_cases i
      · show |8 * p.1 0| ≤ 3
        rw [abs_of_nonneg (by positivity)]
        linarith
      · show |(p.1 1 - (l - μ / 2)) / μ| ≤ 3
        rw [abs_div, abs_of_pos hμ, div_le_iff₀ hμ]
        exact h1
    · show |4 * p.2| ≤ 3
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
      linarith
    · ext i
      fin_cases i
      · show 1 / 8 * (8 * p.1 0) = p.1 0
        ring
      · show l - μ / 2 + μ * ((p.1 1 - (l - μ / 2)) / μ) = p.1 1
        field_simp
        ring
    · show (0 : ℝ) + 1 / 4 * (4 * p.2) = p.2
      ring

/-- Curves that agree near a time after an affine change of it have proportional velocities. -/
theorem velocity_affine {g G : ℝ → ModelVec} {v w : ModelVec} {α β t : ℝ}
    (hg : HasDerivAt g v t) (hG : HasDerivAt G w (α * t + β))
    (h : g =ᶠ[𝓝 t] fun x => G (α * x + β)) : v = α • w := by
  have h1 : HasDerivAt (fun x : ℝ => α * x + β) α t := by
    simpa using ((hasDerivAt_id t).const_mul α).add_const β
  exact hg.unique ((hG.scomp t h1).congr_of_eventuallyEq h)

/-- The linear part of a small box commutes with scalars. -/
theorem SubBox.linear_smul (B : SubBox) (r : ℝ) (w : ModelVec) :
    B.linear (r • w) = r • B.linear w := by
  refine Prod.ext ?_ (by simp [SubBox.linear, mul_left_comm])
  ext i
  fin_cases i <;> simp [SubBox.linear, mul_left_comm]

variable {l μ : ℝ} (hμ : 0 < μ) (hb : |l - μ / 2| + 3 * μ ≤ 3)

/-- The last part of the bent leg is the cap in the near box. -/
theorem sPoint_capNear {t : ℝ} (ht : -3 ≤ t) :
    sPoint l μ ((t + 23) / 8) = (nearBox l μ hμ hb).toModel (capNearPoint t) := by
  have hu : 5 / 2 ≤ (t + 23) / 8 := by linarith
  refine Prod.ext ?_ ?_
  · ext i
    fin_cases i
    · show sX _ = 1 / 8 * turnProfile t
      rw [sX_of_ge hu, show 8 * ((t + 23) / 8) - 23 = t by ring]
      ring
    · show sY l μ _ = l - μ / 2 + μ * (smoothTransition ((t + 1) / 2) - 1 / 2)
      rw [sY_of_ge l μ hu, show 8 * ((t + 23) / 8) - 23 = t by ring, turnY]
      ring
  · show sH _ = (0 : ℝ) + 1 / 4 * 0
    rw [sH_of_ge (by linarith)]
    ring

/-- Its velocity is that of the cap, rescaled. -/
theorem sVelocity_capNear {t : ℝ} (ht : -3 < t) :
    (nearBox l μ hμ hb).linear (deriv capNearPoint t) =
      (1 / 8 : ℝ) • sVelocity l μ ((t + 23) / 8) := by
  set B := nearBox l μ hμ hb
  have hd : DifferentiableAt ℝ B.toModel (capNearPoint t) :=
    ((B.contDiff_toPlane.differentiable (by simp) _).comp _ differentiableAt_fst).prodMk
      ((differentiableAt_snd.const_mul B.nu).const_add B.h₀)
  have h1 := hd.hasFDerivAt.comp_hasDerivAt t
    (contDiff_capNearPoint.differentiable (by simp) t).hasDerivAt
  rw [B.fderiv_toModel] at h1
  have h2 : HasDerivAt (sPoint l μ) (sVelocity l μ ((t + 23) / 8)) (1 / 8 * t + 23 / 8) := by
    rw [show 1 / 8 * t + 23 / 8 = (t + 23) / 8 by ring]
    exact hasDerivAt_sPoint l μ _
  refine velocity_affine h1 h2 (eventuallyEq_of_mem (Ioi_mem_nhds ht) fun x hx => ?_)
  rw [Function.comp_apply, show 1 / 8 * x + 23 / 8 = (x + 23) / 8 by ring]
  exact (sPoint_capNear hμ hb (le_of_lt hx)).symm

/-- The bent leg and the arc turning back agree away from the second turn. -/
theorem sPoint_eq_turn {u : ℝ} (hu : u ≤ 43 / 16) :
    sPoint l μ u = turnPoint (l - 4 * μ) (l - μ) (-2) (-1 / 8) (u - 3 / 2) := by
  refine Prod.ext ?_ ?_
  · ext i
    fin_cases i
    · exact sX_of_le (by linarith)
    · exact sY_of_le l μ (by linarith)
  · show sH u = turnH (-2) (-1 / 8) (u - 3 / 2)
    rw [sH, turnH, smoothTransition.zero_of_nonpos
      (show 5 / 2 - 8 * (3 / 2 - (u - 3 / 2)) ≤ 0 by linarith)]
    simp

/-- Before the time `43/16` the bent leg moves as a turn. -/
theorem sVelocity_eq_turn {u : ℝ} (hu : u < 43 / 16) :
    sVelocity l μ u = turnVelocity (l - 4 * μ) (l - μ) (-2) (-1 / 8) (u - 3 / 2) := by
  have h2 : HasDerivAt (turnPoint (l - 4 * μ) (l - μ) (-2) (-1 / 8))
      (turnVelocity (l - 4 * μ) (l - μ) (-2) (-1 / 8) (u - 3 / 2)) (1 * u + -(3 / 2)) := by
    rw [show 1 * u + -(3 / 2) = u - 3 / 2 by ring]
    exact hasDerivAt_turnPoint _ _ _ _ _
  rw [velocity_affine (hasDerivAt_sPoint l μ u) h2
    (eventuallyEq_of_mem (Iio_mem_nhds hu) fun x hx => ?_), one_smul]
  rw [show 1 * x + -(3 / 2) = x - 3 / 2 by ring]
  exact sPoint_eq_turn (le_of_lt hx)

/-- The bent leg follows its line beyond the second turn. -/
theorem sPoint_eq_leg {u : ℝ} (hu : 49 / 16 ≤ u) :
    sPoint l μ u = stagePoint (fun _ => l) (nearH (1 / 8)) l (u - 11 / 4) := by
  refine Prod.ext ?_ ?_
  · ext i
    fin_cases i
    · exact sX_of_top (by linarith)
    · show sY l μ u = stageY (fun _ => l) l (u - 11 / 4)
      rw [sY, smoothTransition.one_of_one_le (show 1 ≤ (u - 1 / 2) / 2 by linarith),
        smoothTransition.one_of_one_le (show 1 ≤ 4 * u - 11 by linarith), stageY]
      ring
  · show sH u = stageH (nearH (1 / 8)) (u - 11 / 4)
    rw [sH_of_ge (by linarith), stageH, nearH,
      smoothTransition.zero_of_nonpos (show 5 / 2 - 8 * (u - 11 / 4) ≤ 0 by linarith)]
    simp

/-- After the time `49/16` the bent leg moves as a straight leg. -/
theorem sVelocity_eq_leg {u : ℝ} (hu : 49 / 16 < u) :
    sVelocity l μ u = stageVelocity (fun _ => l) (nearH (1 / 8)) l (u - 11 / 4) := by
  have h2 : HasDerivAt (stagePoint (fun _ => l) (nearH (1 / 8)) l)
      (stageVelocity (fun _ => l) (nearH (1 / 8)) l (u - 11 / 4)) (1 * u + -(11 / 4)) := by
    rw [show 1 * u + -(11 / 4) = u - 11 / 4 by ring]
    exact hasDerivAt_stagePoint contDiff_const (contDiff_nearH _) l _
  rw [velocity_affine (hasDerivAt_sPoint l μ u) h2
    (eventuallyEq_of_mem (Ioi_mem_nhds hu) fun x hx => ?_), one_smul]
  rw [show 1 * x + -(11 / 4) = x - 11 / 4 by ring]
  exact sPoint_eq_leg (le_of_lt hx)

/-- Running a turn backwards reverses its velocity. -/
theorem turnVelocity_neg (a b hA hB t : ℝ) :
    turnVelocity b a hB hA t = (-1 : ℝ) • turnVelocity a b hA hB (-t) := by
  have h2 : HasDerivAt (turnPoint a b hA hB) (turnVelocity a b hA hB (-t)) (-1 * t + 0) := by
    rw [show -1 * t + 0 = -t by ring]
    exact hasDerivAt_turnPoint a b hA hB _
  exact velocity_affine (hasDerivAt_turnPoint b a hB hA t) h2 (Eventually.of_forall fun x => by
    show turnPoint b a hB hA x = turnPoint a b hA hB (-1 * x + 0)
    rw [show -1 * x + 0 = -x by ring, turnPoint_neg])

/-- An arc run backwards has the reversed oriented framed points. -/
theorem iUnion_upPairs_turn (rev : Bool) (a b hA hB : ℝ) :
    (⋃ t ∈ Icc (-3 / 2 : ℝ) (3 / 2),
      upPairs (turnPoint (bif rev then b else a) (bif rev then a else b)
          (bif rev then hB else hA) (bif rev then hA else hB) t)
        (turnVelocity (bif rev then b else a) (bif rev then a else b)
          (bif rev then hB else hA) (bif rev then hA else hB) t)) =
      ⋃ t ∈ Icc (-3 / 2 : ℝ) (3 / 2),
        upPairs (turnPoint a b hA hB t)
          ((bif rev then (-1 : ℝ) else 1) • turnVelocity a b hA hB t) := by
  cases rev
  · simp only [cond_false, one_smul]
  · simp only [cond_true]
    ext y
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨t, ht, hy⟩
      refine ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
      rwa [turnPoint_neg, ← turnVelocity_neg]
    · rintro ⟨t, ht, hy⟩
      refine ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
      rwa [turnPoint_neg a b hA hB (-t) |>.symm.trans (by rw [neg_neg]), turnVelocity_neg, neg_neg]

/-- The time change carries the unit interval onto `[0, 27/4]`. -/
theorem image_sTime : sTime '' Icc 0 1 = Icc 0 (27 / 4) := by
  have h1 : sTime 1 = 27 / 4 := by
    rw [sTime_of_ge (by norm_num)]
    norm_num
  rw [contDiff_sTime.continuous.continuousOn.image_Icc_of_monotoneOn zero_le_one
    (strictMono_sTime.monotone.monotoneOn _), sTime_zero, h1]

variable {n k : ℕ} {side : Fin k → Bool} {line h : Fin k → ℝ} {j : Fin k} {st : Fin k → Fin n}

/-- The oriented framed points of a bent leg and straight ones. -/
theorem frames_sLeg :
    frames (legTangle side line h j (fun d => sPoint l μ (sTime d)) st) =
      (⋃ i ∈ {i | i ≠ j}, ⋃ x ∈ Icc (0 : ℝ) 4,
        upPairs (stagePoint (fun _ => line i) (nearH (h i)) (line i) x)
          ((bif side i then (-1 : ℝ) else 1) •
            stageVelocity (fun _ => line i) (nearH (h i)) (line i) x)) ∪
      ⋃ u ∈ Icc (0 : ℝ) (27 / 4),
        upPairs (sPoint l μ u) ((bif side j then (-1 : ℝ) else 1) • sVelocity l μ u) := by
  have hd : ∀ d, HasDerivAt (fun d => sPoint l μ (sTime d))
      ((4 + 11 / 3 * deriv smoothTransition (4 * d / 3)) • sVelocity l μ (sTime d)) d :=
    fun d => (hasDerivAt_sPoint l μ _).scomp d (hasDerivAt_sTime d)
  rw [frames_leg hd fun d hdm => ?_]
  · refine congrArg _ ?_
    rw [← image_sTime, biUnion_image]
    refine iUnion₂_congr fun d _ => ?_
    rw [smul_comm, upPairs_smul]
    have := smoothTransition.monotone.deriv_nonneg (x := 4 * d / 3)
    linarith
  · have hu := (image_sTime ▸ mem_image_of_mem sTime hdm : sTime d ∈ Icc (0 : ℝ) (27 / 4))
    rcases hu.1.eq_or_lt with h0 | h0
    · show 0 ≤ sX (sTime d)
      rw [← h0, sX_of_bot (by norm_num)]
    · exact (sX_pos h0).le

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {nC nE : ℕ}
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {loc : Fin k → Fin nE × Bool} {δ : Fin k → ℝ}
  {R : Type*} [CommRing R] {v : Rˣ}

/-- A bent leg is expanded over straight legs with an arc turning back: the leg ends on the wall at
the height `1/8` with the state conjugate to `x`, the arc goes between the height `-2` with the
state of the leg and the height `-1/8` with the state `x`. -/
theorem IsBase.mk_plug_sLeg (hbase : IsBase o ψ f n c e loc δ line)
    (s : Fin nE → Bool → Fin n) (hlj : line j = l) (hμ : 0 < μ)
    (hb : |l - μ / 2| + 3 * μ ≤ 3) (hlow : -3 ≤ l - 4 * μ)
    (hgap : ∀ i, i ≠ j → line i < l - 4 * μ)
    (hout : ∀ i, i ≠ j → h i ∉ Icc (-1 / 4 : ℝ) (1 / 4))
    (hW₀ : IsTangle (fun i => (loc i).2) line
      (legTangle (fun i => (loc i).2) line h j (fun d => sPoint l μ (sTime d)) st))
    (hW : ∀ x : Fin n, IsTangle (fun i => (loc i).2) line
      (turnTangle (fun i => (loc i).2) line (Function.update h j (1 / 8))
        (bif (loc j).2 then l - μ else l - 4 * μ) (bif (loc j).2 then l - 4 * μ else l - μ)
        (bif (loc j).2 then -1 / 8 else -2) (bif (loc j).2 then -2 else -1 / 8)
        (Function.update st j (Fin.rev x))
        (bif (loc j).2 then x else st j) (bif (loc j).2 then st j else x))) :
    StatedSLnSkein.mk o R v (hbase.plug s hW₀) =
      ∑ x : Fin n, (((SLnSkein.wallConst v (Fin.rev x))⁻¹ : Rˣ) : R) •
        StatedSLnSkein.mk o R v (hbase.plug s (hW x)) := by
  classical
  set side : Fin k → Bool := fun i => (loc i).2
  set rev : Bool := (loc j).2
  set Λ := nearBox l μ hμ hb
  set K := Λ.map '' standardHalfBall
  set σ : ℝ := bif rev then -1 else 1
  set yE := l - 4 * μ with hyE
  set yA := l - μ with hyA
  have hl3 : |l| ≤ 3 := abs_le.2 ⟨by linarith [neg_abs_le (l - μ / 2)],
    by linarith [le_abs_self (l - μ / 2)]⟩
  have hyE3 : |yE| ≤ 3 := abs_le.2 ⟨by linarith [neg_abs_le (l - μ / 2)],
    by linarith [le_abs_self (l - μ / 2)]⟩
  have hyA3 : |yA| ≤ 3 := abs_le.2 ⟨by linarith [neg_abs_le (l - μ / 2)],
    by linarith [le_abs_self (l - μ / 2)]⟩
  set Lo := ⋃ i ∈ {i | i ≠ j}, ⋃ x ∈ Icc (0 : ℝ) 4,
    upPairs (stagePoint (fun _ => line i) (nearH (h i)) (line i) x)
      ((bif side i then (-1 : ℝ) else 1) •
        stageVelocity (fun _ => line i) (nearH (h i)) (line i) x)
  set Lj := ⋃ x ∈ Icc (0 : ℝ) 4, upPairs (stagePoint (fun _ => l) (nearH (1 / 8)) l x)
    (σ • stageVelocity (fun _ => l) (nearH (1 / 8)) l x)
  set A := ⋃ t ∈ Icc (-3 / 2 : ℝ) (3 / 2),
    upPairs (turnPoint yE yA (-2) (-1 / 8) t) (σ • turnVelocity yE yA (-2) (-1 / 8) t)
  set Sf := ⋃ u ∈ Icc (0 : ℝ) (27 / 4), upPairs (sPoint l μ u) (σ • sVelocity l μ u)
  let st' : Fin n → Fin k → Fin n := fun x => Function.update st j (Fin.rev x)
  let W : ∀ x : Fin n, Data n k 1 := fun x => turnTangle side line (Function.update h j (1 / 8))
    (bif rev then yA else yE) (bif rev then yE else yA)
    (bif rev then -1 / 8 else -2) (bif rev then -2 else -1 / 8) (st' x)
    (bif rev then x else st j) (bif rev then st j else x)
  let W₀ : Data n k 0 := legTangle side line h j (fun d => sPoint l μ (sTime d)) st
  have hf0 : frames W₀ = Lo ∪ Sf := frames_sLeg
  have hf : ∀ x, frames (W x) = Lo ∪ Lj ∪ A := by
    intro x
    have ha : |bif rev then yA else yE| ≤ 3 := by cases rev <;> assumption
    have hb' : |bif rev then yE else yA| ≤ 3 := by cases rev <;> assumption
    have e := frames_turn (side := side) (line := line) (h := Function.update h j (1 / 8))
      (st := st' x) (sA := bif rev then x else st j) (sB := bif rev then st j else x) ha hb'
      (hA := bif rev then -1 / 8 else -2) (hB := bif rev then -2 else -1 / 8)
      (by cases rev <;> norm_num) (by cases rev <;> norm_num)
    refine e.trans ?_
    rw [iUnion_upPairs_turn rev yE yA (-2) (-1 / 8)]
    refine congrArg (· ∪ A) ?_
    refine subset_antisymm (iUnion_subset fun i => ?_) (union_subset ?_ ?_)
    · by_cases hij : i = j
      · subst hij
        rw [Function.update_self, hlj]
        exact subset_union_right
      · rw [Function.update_of_ne hij]
        exact fun y hy => .inl (mem_iUnion₂.2 ⟨i, hij, hy⟩)
    · refine iUnion₂_subset fun i hi => ?_
      intro y hy
      refine mem_iUnion.2 ⟨i, ?_⟩
      rw [Function.update_of_ne hi]
      exact hy
    · intro y hy
      refine mem_iUnion.2 ⟨j, ?_⟩
      rw [Function.update_self, hlj]
      exact hy
  have hmem : ∀ p : ModelVec, 0 ≤ p.1 0 → (modelPoint p ∈ K ↔
      p.1 0 ≤ 3 / 8 ∧ |p.1 1 - (l - μ / 2)| ≤ 3 * μ ∧ |p.2| ≤ 3 / 4) :=
    fun p hp => mem_nearBox hμ hb hp
  have hLo : ∀ y ∈ Lo, y.1 ∉ K := by
    intro y hy hyK
    obtain ⟨i, hi, hy⟩ := mem_iUnion₂.1 hy
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 hy
    rw [fst_of_mem_upPairs hy] at hyK
    have h2 := ((hmem (stagePoint (fun _ => line i) (nearH (h i)) (line i) x) hx.1).1 hyK).2.1
    change |stageY (fun _ => line i) (line i) x - (l - μ / 2)| ≤ 3 * μ at h2
    rw [stageY, sub_self, zero_mul, add_zero, abs_le] at h2
    linarith [hgap i hi, h2.1]
  have hSx : ∀ u ∈ Icc (0 : ℝ) (27 / 4), 0 ≤ (sPoint l μ u).1 0 := fun u hu => by
    rcases hu.1.eq_or_lt with h0 | h0
    · show 0 ≤ sX u
      rw [← h0, sX_of_bot (by norm_num)]
    · exact (sX_pos h0).le
  -- the times at which the bent leg and the arc are in the half-box
  have hSK : ∀ u ∈ Icc (0 : ℝ) (27 / 4), (modelPoint (sPoint l μ u) ∈ K ↔
      u ∈ Icc (21 / 8 : ℝ) (25 / 8)) := by
    intro u hu
    rw [hmem _ (hSx u hu)]
    constructor
    · rintro ⟨hx, hy, -⟩
      change sX u ≤ 3 / 8 at hx
      change |sY l μ u - (l - μ / 2)| ≤ 3 * μ at hy
      constructor
      · by_contra hlo
        rw [not_le] at hlo
        rcases le_total u (1 / 2) with h1 | h1
        · rw [sY_of_le l μ (by linarith), turnY,
            smoothTransition.zero_of_nonpos (show (u - 3 / 2 + 1) / 2 ≤ 0 by linarith)] at hy
          linarith [(abs_le.1 hy).1]
        rw [sX_of_le (by linarith), turnX] at hx
        rcases le_total (u - 3 / 2) 1 with h2 | h2
        · linarith [(turnProfile_mem (t := u - 3 / 2) ⟨by linarith, h2⟩).2]
        · rw [turnProfile_of_ge h2] at hx
          linarith
      · by_contra hhi
        rw [not_le] at hhi
        rw [sX_of_top (by linarith)] at hx
        linarith
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_, ?_⟩
      · show sX u ≤ 3 / 8
        rw [sX_of_ge (by linarith)]
        rcases le_total (8 * u - 23) (-1) with h3 | h3
        · rw [turnProfile_of_le h3]
          linarith
        rcases le_total 1 (8 * u - 23) with h4 | h4
        · rw [turnProfile_of_ge h4]
          linarith
        · linarith [(turnProfile_mem ⟨h3, h4⟩).2]
      · show |sY l μ u - (l - μ / 2)| ≤ 3 * μ
        obtain ⟨m1, m2⟩ := sY_mem l hμ.le u
        rw [sY_of_ge l μ (by linarith), add_sub_cancel_left, abs_mul, abs_of_pos hμ]
        have hm := turnY_mem (a := (-1 / 2 : ℝ)) (b := 1 / 2) (8 * u - 23)
        rw [uIcc_of_le (by norm_num)] at hm
        nlinarith [abs_le.2 ⟨show -(1 / 2 : ℝ) ≤ turnY (-1 / 2) (1 / 2) (8 * u - 23) by
          linarith [hm.1], hm.2⟩]
      · show |sH u| ≤ 3 / 4
        rw [sH_of_ge (by linarith)]
        norm_num
  have hAK : ∀ t ∈ Icc (-3 / 2 : ℝ) (3 / 2),
      (modelPoint (turnPoint yE yA (-2) (-1 / 8) t) ∈ K ↔ 9 / 8 ≤ t) := by
    intro t ht
    rw [hmem (turnPoint yE yA (-2) (-1 / 8) t) (turnX_nonneg ht).1]
    constructor
    · rintro ⟨hx, hy, -⟩
      change turnX t ≤ 3 / 8 at hx
      change |turnY yE yA t - (l - μ / 2)| ≤ 3 * μ at hy
      rw [turnX] at hx
      rcases le_total t (-1) with h1 | h1
      · rw [turnY, smoothTransition.zero_of_nonpos (show (t + 1) / 2 ≤ 0 by linarith)] at hy
        linarith [(abs_le.1 hy).1]
      rcases le_total t 1 with h2 | h2
      · linarith [(turnProfile_mem ⟨h1, h2⟩).2]
      · rw [turnProfile_of_ge h2] at hx
        linarith
    · intro h1
      refine ⟨?_, ?_, ?_⟩
      · show turnX t ≤ 3 / 8
        rw [turnX, turnProfile_of_ge (by linarith)]
        linarith
      · show |turnY yE yA t - (l - μ / 2)| ≤ 3 * μ
        rw [turnY, smoothTransition.one_of_one_le (show 1 ≤ (t + 1) / 2 by linarith), abs_le]
        constructor <;> linarith
      · show |turnH (-2) (-1 / 8) t| ≤ 3 / 4
        rw [turnH, smoothTransition.zero_of_nonpos
          (show 5 / 2 - 8 * (t + 3 / 2) ≤ 0 by linarith)]
        rw [mul_zero, zero_add, abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
        norm_num
        linarith [smoothTransition.le_one (5 / 2 - 8 * (3 / 2 - t))]
  have hLK : ∀ x ∈ Icc (0 : ℝ) 4,
      (modelPoint (stagePoint (fun _ => l) (nearH (1 / 8)) l x) ∈ K ↔ x ≤ 3 / 8) := by
    intro x hx
    rw [hmem _ (show 0 ≤ (stagePoint (fun _ => l) (nearH (1 / 8)) l x).1 0 from hx.1)]
    refine ⟨fun h => h.1, fun h1 => ⟨h1, ?_, ?_⟩⟩
    · show |stageY (fun _ => l) l x - (l - μ / 2)| ≤ 3 * μ
      rw [stageY, sub_self, zero_mul, add_zero, abs_le]
      constructor <;> linarith
    · show |stageH (nearH (1 / 8)) x| ≤ 3 / 4
      rw [stageH, nearH, abs_mul, abs_mul, abs_of_nonneg (smoothTransition.nonneg _),
        abs_of_nonneg (smoothTransition.nonneg _)]
      norm_num
      nlinarith [smoothTransition.le_one (5 / 2 - 8 * x), smoothTransition.le_one (5 / 2 - x),
        smoothTransition.nonneg (5 / 2 - 8 * x), smoothTransition.nonneg (5 / 2 - x)]
  have hσ : (bif !rev then (1 : ℝ) else -1) = σ := by simp only [σ]; cases rev <;> rfl
  -- the picture of the bent leg
  have hcapIn : ∀ t : ℝ, modelPoint (capNearPoint t) ∈ standardHalfBall ↔ t ∈ Icc (-2 : ℝ) 2 := by
    intro t
    have h0 : 0 ≤ (capNearPoint t).1 0 := le_trans zero_le_one (one_le_turnProfile t)
    have hc : (modelPoint (capNearPoint t)).1.1 = (capNearPoint t).1 :=
      congrArg Prod.fst (coe_modelPoint h0)
    constructor
    · rintro ⟨hl, -⟩
      have h1 := hl 0
      rw [hc] at h1
      have h2 : turnProfile t ≤ 3 := le_of_abs_le h1
      constructor
      · by_contra hh
        rw [not_le] at hh
        rw [turnProfile_of_le (by linarith)] at h2
        linarith
      · by_contra hh
        rw [not_le] at hh
        rw [turnProfile_of_ge (by linarith)] at h2
        linarith
    · intro ht
      refine ⟨fun i => ?_, by norm_num [modelPoint, capNearPoint]⟩
      rw [hc]
      fin_cases i
      · show |turnProfile t| ≤ 3
        rw [abs_of_nonneg (show 0 ≤ turnProfile t from h0)]
        rcases le_total t (-1) with h3 | h3
        · rw [turnProfile_of_le h3]
          linarith [ht.1]
        rcases le_total 1 t with h4 | h4
        · rw [turnProfile_of_ge h4]
          linarith [ht.2]
        · linarith [(turnProfile_mem ⟨h3, h4⟩).2]
      · show |smoothTransition ((t + 1) / 2) - 1 / 2| ≤ 3
        rw [abs_le]
        constructor <;> linarith [smoothTransition.nonneg ((t + 1) / 2),
          smoothTransition.le_one ((t + 1) / 2)]
  have hpic0 : (Lo ∪ Sf) ∩ pairsOver K =
      tangentPairMap Λ.map '' (capNearWall (!rev) ∩ pairsOver standardHalfBall) := by
    have key : ∀ t, -3 < t → tangentPairMap Λ.map '' upPairs (capNearPoint t)
        (σ • deriv capNearPoint t) =
        upPairs (sPoint l μ ((t + 23) / 8)) (σ • sVelocity l μ ((t + 23) / 8)) := fun t ht => by
      rw [Λ.image_upPairs (le_trans zero_le_one (one_le_turnProfile t)), SubBox.linear_smul,
        ← sPoint_capNear hμ hb ht.le, sVelocity_capNear hμ hb ht, smul_comm,
        upPairs_smul _ _ (by norm_num : (0 : ℝ) < 1 / 8)]
    rw [oriented_capNearWall, hσ]
    refine subset_antisymm ?_ ?_
    · rintro y ⟨hy | hy, hyK⟩
      · exact absurd hyK (hLo y hy)
      · obtain ⟨u, hu, hy⟩ := mem_iUnion₂.1 hy
        change y.1 ∈ K at hyK
        rw [fst_of_mem_upPairs hy, hSK u hu] at hyK
        have ht : -3 < 8 * u - 23 := by linarith [hyK.1]
        rw [show u = (8 * u - 23 + 23) / 8 by ring, ← key _ ht] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        refine ⟨z, ⟨mem_iUnion.2 ⟨_, hz⟩, ?_⟩, rfl⟩
        show z.1 ∈ standardHalfBall
        rw [fst_of_mem_upPairs hz, hcapIn]
        exact ⟨by linarith [hyK.1], by linarith [hyK.2]⟩
    · rintro _ ⟨z, ⟨hz, hzK⟩, rfl⟩
      obtain ⟨t, hz⟩ := mem_iUnion.1 hz
      change z.1 ∈ standardHalfBall at hzK
      rw [fst_of_mem_upPairs hz, hcapIn] at hzK
      have hu : (t + 23) / 8 ∈ Icc (0 : ℝ) (27 / 4) :=
        ⟨by linarith [hzK.1], by linarith [hzK.2]⟩
      have hy := mem_image_of_mem (tangentPairMap (J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Λ.map) hz
      rw [key t (by linarith [hzK.1])] at hy
      refine ⟨.inr (mem_iUnion₂.2 ⟨_, hu, hy⟩), ?_⟩
      show _ ∈ K
      rw [fst_of_mem_upPairs hy, hSK _ hu]
      exact ⟨by linarith [hzK.1], by linarith [hzK.2]⟩
  -- the picture of the strands
  have hpic : (Lo ∪ Lj ∪ A) ∩ pairsOver K =
      tangentPairMap Λ.map '' (twoAtWall (!!rev) (!rev) ∩ pairsOver standardHalfBall) := by
    have hlow : ∀ t ∈ Icc (-1 : ℝ) 4,
        Λ.toModel (wallStrandPoint (-1 / 2) (-1 / 2) (-1 / 2) t) =
          turnPoint yE yA (-2) (-1 / 8) (3 / 2 - t / 8) := by
      intro t ht
      refine Prod.ext ?_ ?_
      · ext i
        fin_cases i
        · show 1 / 8 * t = turnX (3 / 2 - t / 8)
          rw [turnX, turnProfile_of_ge (by linarith [ht.2])]
          ring
        · show l - μ / 2 + μ * (-1 / 2 + (-1 / 2 - -1 / 2) * smoothTransition (t - 1)) =
            turnY yE yA (3 / 2 - t / 8)
          rw [turnY, smoothTransition.one_of_one_le
            (show 1 ≤ (3 / 2 - t / 8 + 1) / 2 by linarith [ht.2])]
          ring
      · show (0 : ℝ) + 1 / 4 * (-1 / 2 * smoothTransition (5 / 2 - t)) =
          turnH (-2) (-1 / 8) (3 / 2 - t / 8)
        rw [turnH, smoothTransition.zero_of_nonpos
          (show 5 / 2 - 8 * (3 / 2 - t / 8 + 3 / 2) ≤ 0 by linarith [ht.2]),
          show 5 / 2 - 8 * (3 / 2 - (3 / 2 - t / 8)) = 5 / 2 - t by ring]
        ring
    have hhigh : ∀ t ∈ Icc (-1 : ℝ) 4,
        Λ.toModel (wallStrandPoint (1 / 2) (1 / 2) (1 / 2) t) =
          stagePoint (fun _ => l) (nearH (1 / 8)) l (t / 8) := by
      intro t ht
      refine Prod.ext ?_ ?_
      · ext i
        fin_cases i
        · show 1 / 8 * t = t / 8
          ring
        · show l - μ / 2 + μ * (1 / 2 + (1 / 2 - 1 / 2) * smoothTransition (t - 1)) =
            stageY (fun _ => l) l (t / 8)
          rw [stageY]
          ring
      · show (0 : ℝ) + 1 / 4 * (1 / 2 * smoothTransition (5 / 2 - t)) =
          stageH (nearH (1 / 8)) (t / 8)
        rw [stageH_of_le (by linarith [ht.2]), nearH, show 8 * (t / 8) = t by ring]
        ring
    have hvel : ∀ (g g' : ℝ → ModelVec) (a r β : ℝ), (∀ x, HasDerivAt g (g' x) x) →
        (∀ t ∈ Ioo (-1 : ℝ) 4, Λ.toModel (wallStrandPoint a a a t) = g (r * t + β)) →
        ∀ t ∈ Icc (0 : ℝ) 3,
          Λ.linear (deriv (wallStrandPoint a a a) t) = r • g' (r * t + β) := by
      intro g g' a r β hd hg t ht
      have h0 : DifferentiableAt ℝ Λ.toModel (wallStrandPoint a a a t) :=
        ((Λ.contDiff_toPlane.differentiable (by simp) _).comp _ differentiableAt_fst).prodMk
          ((differentiableAt_snd.const_mul Λ.nu).const_add Λ.h₀)
      have h1 := h0.hasFDerivAt.comp_hasDerivAt t
        ((contDiff_wallStrandPoint a a a).differentiable (by simp) t).hasDerivAt
      rw [Λ.fderiv_toModel] at h1
      exact velocity_affine h1 (hd _) (eventuallyEq_of_mem
        (Ioo_mem_nhds (show (-1 : ℝ) < t by linarith [ht.1]) (show t < 4 by linarith [ht.2]))
        fun x hx => hg x hx)
    have elow : ∀ t ∈ Icc (0 : ℝ) 3,
        upPairs (Λ.toModel (wallStrandPoint (-1 / 2) (-1 / 2) (-1 / 2) t))
          ((bif !!rev then (1 : ℝ) else -1) •
            Λ.linear (deriv (wallStrandPoint (-1 / 2) (-1 / 2) (-1 / 2)) t)) =
        upPairs (turnPoint yE yA (-2) (-1 / 8) (3 / 2 - t / 8))
          (σ • turnVelocity yE yA (-2) (-1 / 8) (3 / 2 - t / 8)) := by
      intro t ht
      rw [hvel (turnPoint yE yA (-2) (-1 / 8)) (turnVelocity yE yA (-2) (-1 / 8)) (-1 / 2) (-1 / 8)
        (3 / 2) (hasDerivAt_turnPoint _ _ _ _) (fun x hx => ?_) t ht,
        hlow t ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        show -1 / 8 * t + 3 / 2 = 3 / 2 - t / 8 by ring, smul_smul,
        show (bif !!rev then (1 : ℝ) else -1) * (-1 / 8) = 1 / 8 * σ by
          simp only [σ]; cases rev <;> norm_num,
        mul_smul, upPairs_smul _ _ (by norm_num : (0 : ℝ) < 1 / 8)]
      rw [show -1 / 8 * x + 3 / 2 = 3 / 2 - x / 8 by ring]
      exact hlow x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have ehigh : ∀ t ∈ Icc (0 : ℝ) 3,
        upPairs (Λ.toModel (wallStrandPoint (1 / 2) (1 / 2) (1 / 2) t))
          ((bif !rev then (1 : ℝ) else -1) •
            Λ.linear (deriv (wallStrandPoint (1 / 2) (1 / 2) (1 / 2)) t)) =
        upPairs (stagePoint (fun _ => l) (nearH (1 / 8)) l (t / 8))
          (σ • stageVelocity (fun _ => l) (nearH (1 / 8)) l (t / 8)) := by
      intro t ht
      rw [hvel (stagePoint (fun _ => l) (nearH (1 / 8)) l)
        (stageVelocity (fun _ => l) (nearH (1 / 8)) l) (1 / 2) (1 / 8) 0
        (hasDerivAt_stagePoint contDiff_const (contDiff_nearH _) l) (fun x hx => ?_) t ht,
        hhigh t ⟨by linarith [ht.1], by linarith [ht.2]⟩, show 1 / 8 * t + 0 = t / 8 by ring,
          smul_comm, hσ,
        upPairs_smul _ _ (by norm_num : (0 : ℝ) < 1 / 8)]
      rw [show 1 / 8 * x + 0 = x / 8 by ring]
      exact hhigh x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    simp only [twoAtWall, union_inter_distrib_right, image_union]
    rw [Λ.image_oriented_wallStrand (by norm_num) (by norm_num) (by norm_num),
      Λ.image_oriented_wallStrand (by norm_num) (by norm_num) (by norm_num)]
    refine subset_antisymm ?_ ?_
    · rintro y ((⟨hy, hyK⟩ | ⟨hy, hyK⟩) | ⟨hy, hyK⟩)
      · exact absurd hyK (hLo y hy)
      · obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 hy
        change y.1 ∈ K at hyK
        rw [fst_of_mem_upPairs hy, hLK x hx] at hyK
        refine .inr (mem_iUnion₂.2 ⟨8 * x, ⟨by linarith [hx.1], by linarith⟩, ?_⟩)
        rw [ehigh _ ⟨by linarith [hx.1], by linarith⟩, show 8 * x / 8 = x by ring]
        exact hy
      · obtain ⟨t, ht, hy⟩ := mem_iUnion₂.1 hy
        change y.1 ∈ K at hyK
        rw [fst_of_mem_upPairs hy, hAK t ht] at hyK
        refine .inl (mem_iUnion₂.2 ⟨8 * (3 / 2 - t), ⟨by linarith [ht.2], by linarith⟩, ?_⟩)
        rw [elow _ ⟨by linarith [ht.2], by linarith⟩,
          show 3 / 2 - 8 * (3 / 2 - t) / 8 = t by ring]
        exact hy
    · rintro y (hy | hy) <;> obtain ⟨t, ht, hy⟩ := mem_iUnion₂.1 hy
      · rw [elow t ht] at hy
        have ht' : 3 / 2 - t / 8 ∈ Icc (-3 / 2 : ℝ) (3 / 2) :=
          ⟨by linarith [ht.2], by linarith [ht.1]⟩
        refine .inr ⟨mem_iUnion₂.2 ⟨_, ht', hy⟩, ?_⟩
        show y.1 ∈ K
        rw [fst_of_mem_upPairs hy, hAK _ ht']
        linarith [ht.2]
      · rw [ehigh t ht] at hy
        have hx : t / 8 ∈ Icc (0 : ℝ) 4 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        refine .inl (.inr ⟨mem_iUnion₂.2 ⟨_, hx, hy⟩, ?_⟩)
        show y.1 ∈ K
        rw [fst_of_mem_upPairs hy, hLK _ hx]
        linarith [ht.2]
  -- outside the half-box
  have hdiff : (Lo ∪ Sf) \ pairsOver K = (Lo ∪ Lj ∪ A) \ pairsOver K := by
    refine subset_antisymm ?_ ?_
    · rintro y ⟨hy | hy, hyK⟩
      · exact ⟨.inl (.inl hy), hyK⟩
      refine ⟨?_, hyK⟩
      obtain ⟨u, hu, hy⟩ := mem_iUnion₂.1 hy
      change y.1 ∉ K at hyK
      rw [fst_of_mem_upPairs hy, hSK u hu, mem_Icc, not_and_or, not_le, not_le] at hyK
      rcases hyK with h1 | h1
      · refine .inr (mem_iUnion₂.2 ⟨u - 3 / 2, ⟨by linarith [hu.1], by linarith⟩, ?_⟩)
        rwa [← sPoint_eq_turn (show u ≤ 43 / 16 by linarith),
          ← sVelocity_eq_turn (show u < 43 / 16 by linarith)]
      · refine .inl (.inr (mem_iUnion₂.2 ⟨u - 11 / 4, ⟨by linarith, by linarith [hu.2]⟩, ?_⟩))
        rwa [← sPoint_eq_leg (show 49 / 16 ≤ u by linarith),
          ← sVelocity_eq_leg (show 49 / 16 < u by linarith)]
    · rintro y ⟨(hy | hy) | hy, hyK⟩
      · exact ⟨.inl hy, hyK⟩
      · refine ⟨.inr ?_, hyK⟩
        obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 hy
        change y.1 ∉ K at hyK
        rw [fst_of_mem_upPairs hy, hLK x hx, not_le] at hyK
        refine mem_iUnion₂.2 ⟨x + 11 / 4, ⟨by linarith, by linarith [hx.2]⟩, ?_⟩
        rw [sPoint_eq_leg (show 49 / 16 ≤ x + 11 / 4 by linarith),
          sVelocity_eq_leg (show 49 / 16 < x + 11 / 4 by linarith), add_sub_cancel_right]
        exact hy
      · refine ⟨.inr ?_, hyK⟩
        obtain ⟨t, ht, hy⟩ := mem_iUnion₂.1 hy
        change y.1 ∉ K at hyK
        rw [fst_of_mem_upPairs hy, hAK t ht, not_le] at hyK
        refine mem_iUnion₂.2 ⟨t + 3 / 2, ⟨by linarith [ht.1], by linarith⟩, ?_⟩
        rw [sPoint_eq_turn (show t + 3 / 2 ≤ 43 / 16 by linarith),
          sVelocity_eq_turn (show t + 3 / 2 < 43 / 16 by linarith), add_sub_cancel_right]
        exact hy
  -- the ends
  let O : Fin n → Set (EuclideanHalfSpace 2 × ℝ) := fun q =>
    {p | ∃ i, i ≠ j ∧ st i = q ∧ p = modelPoint (!₂[0, line i], h i)} ∪
      {p | st j = q ∧ p = modelPoint (!₂[0, yE], -2)}
  have hS0 : sPoint l μ (sTime 0) = (!₂[0, yE], -2) := by
    rw [sTime_zero, sPoint, sX_of_bot (by norm_num), sY_of_le l μ (by norm_num), sH, turnY,
      smoothTransition.zero_of_nonpos (show ((0 : ℝ) - 3 / 2 + 1) / 2 ≤ 0 by norm_num)]
    norm_num [hyE, smoothTransition.one_of_one_le]
  have hOK : ∀ q, ∀ p ∈ O q, p ∉ K := by
    rintro q p (⟨i, hi, -, rfl⟩ | ⟨-, rfl⟩) hK' <;>
      have h2 := ((hmem _ (by simp)).1 hK').2.1 <;> rw [abs_le] at h2
    · simp at h2
      linarith [hgap i hi, h2.1]
    · simp [hyE] at h2
      linarith [h2.1]
  have hwall : ∀ (a : ℝ), |a| ≤ 1 / 2 →
      Λ.map (wallPoint a) = modelPoint (!₂[0, l - μ / 2 + μ * a], 1 / 4 * a) ∧
        wallPoint a ∈ standardHalfBall := by
    intro a ha
    refine ⟨?_, fun i => ?_, ?_⟩
    · rw [show wallPoint a = modelPoint (!₂[0, a], a) from rfl, Λ.map_modelPoint le_rfl]
      simp [Λ, nearBox, SubBox.toModel]
    · rw [show (wallPoint a).1.1 = (!₂[0, a] : EuclideanSpace ℝ (Fin 2)) from
        congrArg Prod.fst (coe_modelPoint (x := (!₂[0, a], a)) le_rfl)]
      fin_cases i
      · norm_num
      · show |a| ≤ 3
        linarith
    · exact abs_le.1 (show |a| ≤ 3 by linarith)
  have hs0 : ∀ q, states side W₀ q = O q := by
    intro q
    rw [states_leg (by rw [hS0]; rfl)]
    ext p
    simp only [O, mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨i, rfl, rfl⟩
      by_cases hij : i = j
      · subst hij
        exact .inr ⟨rfl, by rw [if_pos rfl, hS0]⟩
      · exact .inl ⟨i, hij, rfl, by rw [if_neg hij]⟩
    · rintro (⟨i, hij, rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨i, rfl, by rw [if_neg hij]⟩
      · exact ⟨j, rfl, by rw [if_pos rfl, hS0]⟩
  have hs : ∀ x q, states side (W x) q = O q ∪ Λ.map '' wallStates ![x, Fin.rev x] q := by
    intro x q
    obtain ⟨e0, -⟩ := hwall (-1 / 2) (by norm_num)
    obtain ⟨e1, -⟩ := hwall (1 / 2) (by norm_num)
    rw [states_turn]
    have hlo : wallPoint (strandPos 2 0) = wallPoint (-1 / 2) := by norm_num [strandPos]
    have hhi : wallPoint (strandPos 2 1) = wallPoint (1 / 2) := by norm_num [strandPos]
    ext p
    simp only [O, mem_union, mem_ofPred_eq, mem_image, wallStates, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, hlo, hhi]
    constructor
    · rintro ⟨i, hi, rfl⟩
      induction i using Fin.addCases with
      | left i =>
        simp only [Fin.append_left] at hi ⊢
        by_cases hij : i = j
        · subst hij
          simp only [st', Function.update_self] at hi ⊢
          refine .inr ⟨_, .inr ⟨hi, rfl⟩, ?_⟩
          rw [e1, hlj]
          norm_num
          ring_nf
        · simp only [st', Function.update_of_ne hij] at hi ⊢
          exact .inl (.inl ⟨i, hij, hi, rfl⟩)
      | right i =>
        simp only [Fin.append_right] at hi ⊢
        have eA : Λ.map (wallPoint (-1 / 2)) = modelPoint (!₂[0, yA], -1 / 8) := by
          rw [e0, hyA]
          norm_num
          ring_nf
        cases hr : rev <;> fin_cases i <;> simp [hr] at hi ⊢
        · exact .inl (.inr hi)
        · exact .inr ⟨_, _, .inl ⟨hi, rfl⟩, eA⟩
        · exact .inr ⟨_, _, .inl ⟨hi, rfl⟩, eA⟩
        · exact .inl (.inr hi)
    · rintro ((⟨i, hij, rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl⟩)
      · exact ⟨Fin.castAdd 2 i, by simp [st', hij], by simp [hij]⟩
      · refine ⟨Fin.natAdd k (bif rev then 1 else 0), ?_, ?_⟩ <;> cases hr : rev <;> simp
      · refine ⟨Fin.natAdd k (bif rev then 0 else 1), ?_, ?_⟩ <;> cases hr : rev <;>
          simp [e0, hyA] <;> ring_nf
      · refine ⟨Fin.castAdd 2 j, by simp [st'], ?_⟩
        rw [e1, Fin.append_left, Fin.append_left, Function.update_self, hlj]
        norm_num
        ring_nf
  have hwP : ∀ (x q : Fin n), wallStates ![x, Fin.rev x] q ⊆ standardHalfBall := by
    rintro x q _ ⟨w, -, rfl⟩
    refine (hwall _ ?_).2
    fin_cases w <;> norm_num [strandPos]
  let m : Option (Fin n) → ℕ := fun i => i.elim 0 fun _ => 1
  let T : ∀ i, Data n k (m i) := fun i => match i with
    | none => W₀
    | some x => W x
  have hTw : ∀ i, IsTangle side line (T i) := fun i => match i with
    | none => hW₀
    | some x => hW x
  have hv0 : vertices side W₀ = ∅ := vertices_leg (by rw [hS0]; rfl)
  have hv : ∀ i, vertices side (T i) = ∅ := fun i => match i with
    | none => hv0
    | some x => vertices_turn
  have hTdiff : ∀ i, frames (T i) \ pairsOver K = (Lo ∪ Sf) \ pairsOver K := fun i => match i with
    | none => by rw [show frames (T none) = Lo ∪ Sf from hf0]
    | some x => by rw [show frames (T (some x)) = Lo ∪ Lj ∪ A from hf x, hdiff]
  have hPdiff : ∀ i q, states side (T i) q \ K = O q := by
    intro i q
    rcases i with _ | x
    · rw [show states side (T none) q = O q from hs0 q]
      exact sdiff_eq_left.2 (disjoint_left.2 (hOK q))
    · rw [show states side (T (some x)) q = _ from hs x q, union_sdiff_distrib,
        sdiff_eq_left.2 (disjoint_left.2 (hOK q))]
      refine union_eq_left.2 ?_
      rintro _ ⟨⟨z, hz, rfl⟩, hzK⟩
      exact absurd ⟨z, hwP x q hz, rfl⟩ hzK
  have hmove := hbase.isWallMove_plug s hTw Λ
    (A := fun i : Option (Fin n) =>
      i.elim (capNearWall (!rev)) fun _ => twoAtWall (!!rev) (!rev))
    (V := fun _ => ∅) (P := fun i : Option (Fin n) =>
      i.elim (fun _ => ∅) fun x => wallStates ![x, Fin.rev x])
    (fun i => ?_) (fun i => ?_) (fun i q => ?_) (fun i i' => (hTdiff i).trans (hTdiff i').symm)
    (fun i i' => ?_) (fun i i' q => (hPdiff i q).trans (hPdiff i' q).symm) (fun i => ?_)
  · have h := StatedSLnSkein.mk_capNearWall (o := o) (R := R) (v := v) (b := !rev)
      (W₀ := hbase.plug s hW₀) (W := fun x => hbase.plug s (hW x))
    refine h ?_
    convert hmove using 1
    · funext i
      cases i <;> rfl
  · rcases i with _ | x
    · show frames W₀ ∩ _ = _
      rw [hf0]
      exact hpic0
    · show frames (W x) ∩ _ = _
      rw [hf x]
      exact hpic
  · rw [show vertices _ (T i) = ∅ from hv i]
    simp
  · rcases i with _ | x
    · show states side W₀ q ∩ K = _
      rw [hs0]
      simp only [Option.elim_none, empty_inter, image_empty]
      exact eq_empty_iff_forall_notMem.2 fun p hp => hOK q p hp.1 hp.2
    · show states side (W x) q ∩ K = _
      rw [hs, union_inter_distrib_right, Option.elim_some, inter_eq_left.2 (hwP x q)]
      refine (union_eq_right.2 fun p hp => absurd hp.2 (hOK q p hp.1)).trans
        (inter_eq_left.2 ?_)
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨z, hwP x q hz, rfl⟩
  · rw [show vertices _ (T i) = ∅ from hv i, show vertices _ (T i') = ∅ from hv i']
  · have hr : Icc (Λ.toHeight (-1)) (Λ.toHeight 1) = Icc (-1 / 4 : ℝ) (1 / 4) := by
      norm_num [Λ, nearBox, SubBox.toHeight]
    rcases i with _ | x
    · show ∀ z : (Fin k ⊕ Fin 0) × Bool, InnerEnd side z → (W₀.endPos z).1 0 = 0 →
        modelPoint (W₀.endPos z) ∈ K ∨ (W₀.endPos z).2 ∉ Icc (Λ.toHeight (-1)) (Λ.toHeight 1)
      rintro ⟨i | d, e⟩ he -
      swap
      · exact d.elim0
      obtain rfl : e = side i := he
      refine .inr ?_
      rw [endPos_leg, hr]
      split_ifs with hij
      · rw [hS0]
        norm_num
      · exact hout i hij
    · show ∀ z : (Fin k ⊕ Fin 1) × Bool, InnerEnd side z → ((W x).endPos z).1 0 = 0 →
        modelPoint ((W x).endPos z) ∈ K ∨ ((W x).endPos z).2 ∉ Icc (Λ.toHeight (-1)) (Λ.toHeight 1)
      rintro ⟨i | d, e⟩ he -
      · obtain rfl : e = side i := he
        simp only [W, turnTangle]
        rw [endPos_arc_inl, hr]
        by_cases hij : i = j
        · subst hij
          refine .inl ((hmem _ (by simp)).2 ?_)
          refine ⟨by norm_num, ?_, by norm_num⟩
          simp [hlj, abs_of_pos (show (0 : ℝ) < μ / 2 by linarith)]
          linarith
        · refine .inr ?_
          simp only [Function.update_of_ne hij]
          exact hout i hij
      · simp only [W, turnTangle]
        rw [endPos_arc_inr, turnPoint_start, turnPoint_end, hr]
        have hA : modelPoint (!₂[(0 : ℝ), yA], -1 / 8) ∈ K := by
          refine (hmem _ (by simp)).2 ⟨by norm_num, ?_, by norm_num⟩
          simp [hyA, abs_le]
          constructor <;> linarith
        cases e <;> cases hrv : rev
        · exact .inr (by norm_num)
        · exact .inl hA
        · exact .inl hA
        · exact .inr (by norm_num)

end WallTangle

end Skein
