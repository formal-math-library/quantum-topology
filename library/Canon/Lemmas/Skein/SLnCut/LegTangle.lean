/-
Straight legs and one leg along an arbitrary curve.
-/
import Canon.Lemmas.Skein.SLnCut.TurnTangle
import Canon.Lemmas.Skein.SLnCut.LevelClass

/-!
# One curved leg among straight ones

One leg follows a curve, given as a function of the depth, which stays off the lines of the other
legs; these are straight.  Families of such curves give isotopic webs.

## Main definitions

* `Skein.WallTangle.legTangle`: straight legs and one curved leg.

## Main results

* `Skein.WallTangle.isTangle_leg`, `frames_leg`, `states_leg`.
* `Skein.WallTangle.IsBase.mk_plug_leg_congr`: families of curves.
* `Skein.WallTangle.IsBase.mk_plug_near_level`: straight legs and level legs.
-/

open scoped Manifold ContDiff Topology
open Set Real

universe u

noncomputable section

namespace Skein

namespace WallTangle

open WebPicture

variable {n k : ℕ}

/-- Straight legs, except that the leg `j` follows the curve `P`, a function of the depth. -/
def legTangle (side : Fin k → Bool) (line h : Fin k → ℝ) (j : Fin k) (P : ℝ → ModelVec)
    (st : Fin k → Fin n) : Data n k 0 :=
  vertical
    (Sum.elim (fun l τ => if l = j then P (depth (side l) τ)
      else stagePoint (fun _ => line l) (nearH (h l)) (line l) (4 * depth (side l) τ))
      fun a => a.elim0)
    (Sum.elim (fun l _ => st l) fun a => a.elim0)

variable {side : Fin k → Bool} {line h : Fin k → ℝ} {j : Fin k} {P P' : ℝ → ModelVec}
  {st : Fin k → Fin n}

/-- The velocity of a leg given as a function of depth. -/
theorem hasDerivAt_legCurve (hd : ∀ d, HasDerivAt P (P' d) d) (b : Bool) (τ : ℝ) :
    HasDerivAt (fun τ => P (depth b τ))
      ((bif b then (-1 : ℝ) else 1) • P' (depth b τ)) τ := by
  refine (hd _).scomp τ ?_
  cases b
  · exact hasDerivAt_id τ
  · simp only [cond_true]
    exact (hasDerivAt_id τ).const_sub (1 : ℝ)

/-- The ends of the legs are those of the curve and of the straight lines. -/
theorem endPos_leg (l : Fin k) :
    (legTangle side line h j P st).endPos (.inl l, side l) =
      if l = j then P 0 else (!₂[0, line l], h l) := by
  show (if l = j then P (depth (side l) (endTime (side l)))
      else stagePoint (fun _ => line l) (nearH (h l)) (line l)
        (4 * depth (side l) (endTime (side l)))) = _
  rw [depth_endTime]
  congr 1
  norm_num [stagePoint, stageY, stageH, nearH, smoothTransition.one_of_one_le]

/-- A curve with the germ of a straight leg, off the lines of the others, gives a tangle. -/
theorem isTangle_leg (hl : ∀ l, |line l| ≤ 3) (hline : Function.Injective line)
    (hh : ∀ l, |h l| ≤ 3) (hP : ContDiff ℝ ∞ P) (hd : ∀ d, HasDerivAt P (P' d) d)
    (hne : ∀ d ∈ Icc (0 : ℝ) 1, (P' d).1 ≠ 0)
    (hgerm : ∀ d, 3 / 4 ≤ d → P d = (!₂[4 * d, line j], 0))
    (hbox : ∀ d ∈ Icc (0 : ℝ) (3 / 4), P d ∈ box)
    (hwall : (P 0).1 0 = 0) (hpos : ∀ d ∈ Ioc (0 : ℝ) 1, 0 < (P d).1 0)
    (hPi : InjOn P (Icc (0 : ℝ) 1))
    (hgap : ∀ l, l ≠ j → ∀ d ∈ Icc (0 : ℝ) 1, (P d).1 1 ≠ line l)
    (hinj : Function.Injective (Function.update h j (P 0).2)) :
    IsTangle side line (legTangle side line h j P st) := by
  have hstr : ∀ l τ, HasDerivAt
      (fun τ => stagePoint (fun _ => line l) (nearH (h l)) (line l) (4 * depth (side l) τ))
      ((bif side l then (-4 : ℝ) else 4) •
        stageVelocity (fun _ => line l) (nearH (h l)) (line l) (4 * depth (side l) τ)) τ :=
    fun l τ => hasDerivAt_stagedLeg contDiff_const (contDiff_nearH (h l)) (line l) (side l) τ
  have hY : ∀ l x, stageY (fun _ => line l) (line l) x = line l := fun l x => by simp [stageY]
  have hdep : ∀ b : Bool, ContDiff ℝ ∞ (depth b) := fun b => by
    cases b
    · exact contDiff_id
    · exact contDiff_const.sub contDiff_id
  refine isTangle_vertical (fun a => ?_) (fun a t ht => ?_) (fun a t ht => ?_)
    (fun l t ht hd => ?_) (fun l t ht hd => ?_) (fun a => a.elim0)
    (fun a a' t ht t' ht' he => ?_) (fun x hx => ?_) fun x y hx hy he => ?_
  · rcases a with l | a
    swap
    · exact a.elim0
    by_cases hlj : l = j
    · simp only [Sum.elim_inl, if_pos hlj]
      exact (hP.comp (hdep _)).contDiffOn
    · simp only [Sum.elim_inl, if_neg hlj]
      exact ((contDiff_stagePoint contDiff_const (contDiff_nearH (h l)) (line l)).comp
        (contDiff_const.mul (hdep _))).contDiffOn
  · rcases a with l | a
    swap
    · exact a.elim0
    by_cases hlj : l = j
    · simp only [Sum.elim_inl, if_pos hlj]
      rw [(hasDerivAt_legCurve hd (side l) t).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc one_pos t ht)]
      cases side l <;> simpa using hne _ (depth_mem ht)
    · simp only [Sum.elim_inl, if_neg hlj]
      rw [(hstr l t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc one_pos t ht)]
      intro hz
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hz
      cases hs : side l <;> simp [stageVelocity, hs] at h0
  · rcases a with l | a
    swap
    · exact a.elim0
    have hd0 : 0 < depth (side l) t := by cases side l <;> simp [depth] <;> linarith [ht.1, ht.2]
    by_cases hlj : l = j
    · simp only [Sum.elim_inl, if_pos hlj]
      exact hpos _ ⟨hd0, (depth_mem (Ioo_subset_Icc_self ht)).2⟩
    · simp only [Sum.elim_inl, if_neg hlj]
      show 0 < 4 * depth (side l) t
      linarith
  · by_cases hlj : l = j
    · simp only [Sum.elim_inl, if_pos hlj, hgerm _ hd]
      subst hlj
      rfl
    · simp only [Sum.elim_inl, if_neg hlj]
      rw [stagePoint, hY, stageH_of_ge (by linarith)]
  · by_cases hlj : l = j
    · simp only [Sum.elim_inl, if_pos hlj]
      exact hbox _ ⟨(depth_mem ht).1, hd⟩
    · simp only [Sum.elim_inl, if_neg hlj]
      have hx0 : 0 ≤ 4 * depth (side l) t := by linarith [(depth_mem (b := side l) ht).1]
      refine ⟨hx0, fun i => ?_, ?_⟩
      · fin_cases i
        · show |4 * depth (side l) t| ≤ 3
          rw [abs_of_nonneg hx0]
          linarith
        · show |stageY (fun _ => line l) (line l) _| ≤ 3
          rw [hY]
          exact hl l
      · show |stageH (nearH (h l)) _| ≤ 3
        rw [stageH, nearH, abs_mul, abs_mul, abs_of_nonneg (smoothTransition.nonneg _),
          abs_of_nonneg (smoothTransition.nonneg _)]
        exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (smoothTransition.nonneg _))
          (smoothTransition.le_one _)).trans
            ((mul_le_of_le_one_right (abs_nonneg _) (smoothTransition.le_one _)).trans (hh l))
  · rcases a with l | a
    swap
    · exact a.elim0
    rcases a' with l' | a'
    swap
    · exact a'.elim0
    simp only [Sum.elim_inl] at he
    by_cases hlj : l = j <;> by_cases hlj' : l' = j
    · subst hlj hlj'
      simp only [if_true] at he
      exact ⟨rfl, depth_injective _ (hPi (depth_mem ht) (depth_mem ht') he)⟩
    · rw [if_pos hlj, if_neg hlj'] at he
      refine absurd ?_ (hgap l' hlj' _ (depth_mem (b := side l) ht))
      rw [he]
      exact hY l' _
    · rw [if_neg hlj, if_pos hlj'] at he
      refine absurd ?_ (hgap l hlj _ (depth_mem (b := side l') ht'))
      rw [← he]
      exact hY l _
    · rw [if_neg hlj, if_neg hlj'] at he
      have h1 : stageY (fun _ => line l) (line l) (4 * depth (side l) t) =
          stageY (fun _ => line l') (line l') (4 * depth (side l') t') :=
        congrArg (fun v : ModelVec => v.1 1) he
      rw [hY, hY] at h1
      obtain rfl := hline h1
      exact ⟨rfl, depth_injective _ (mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0)
        (congrArg (fun v : ModelVec => v.1 0) he))⟩
  · obtain ⟨l | a, b⟩ := x
    swap
    · exact a.elim0
    obtain rfl : b = side l := hx
    show ((legTangle side line h j P st).endPos (.inl l, side l)).1 0 = 0
    rw [endPos_leg]
    split_ifs
    · exact hwall
    · rfl
  · obtain ⟨l | a, b⟩ := x
    swap
    · exact a.elim0
    obtain ⟨l' | a', b'⟩ := y
    swap
    · exact a'.elim0
    obtain rfl : b = side l := hx
    obtain rfl : b' = side l' := hy
    have hval : ∀ l, ((legTangle side line h j P st).endPos (.inl l, side l)).2 =
        Function.update h j (P 0).2 l := fun l => by
      rw [endPos_leg]
      by_cases hlj : l = j <;> simp [hlj]
    obtain rfl := hinj ((hval l).symm.trans (he.trans (hval l')))
    rfl

/-- The oriented framed points of straight legs and a curved one. -/
theorem frames_leg (hd : ∀ d, HasDerivAt P (P' d) d) (hx : ∀ d ∈ Icc (0 : ℝ) 1, 0 ≤ (P d).1 0) :
    frames (legTangle side line h j P st) =
      (⋃ l ∈ {l | l ≠ j}, ⋃ x ∈ Icc (0 : ℝ) 4,
        upPairs (stagePoint (fun _ => line l) (nearH (h l)) (line l) x)
          ((bif side l then (-1 : ℝ) else 1) •
            stageVelocity (fun _ => line l) (nearH (h l)) (line l) x)) ∪
      ⋃ d ∈ Icc (0 : ℝ) 1, upPairs (P d) ((bif side j then (-1 : ℝ) else 1) • P' d) := by
  have hstaged : ∀ l, framedPoints ((stagedTangle side line (fun l _ => line l)
      (fun l => nearH (h l)) st).curve (.inl l)) (Icc 0 1) = ⋃ x ∈ Icc (0 : ℝ) 4,
        upPairs (stagePoint (fun _ => line l) (nearH (h l)) (line l) x)
          ((bif side l then (-1 : ℝ) else 1) •
            stageVelocity (fun _ => line l) (nearH (h l)) (line l) x) := fun l => by
    have e : frames (stagedTangle (fun _ : Fin 1 => side l) (fun _ => line l) (fun _ _ => line l)
        (fun _ => nearH (h l)) fun _ => st l) = framedPoints ((stagedTangle side line
          (fun l _ => line l) (fun l => nearH (h l)) st).curve (.inl l)) (Icc 0 1) := by
      simp only [frames, iUnion_sum, iUnion_of_empty (s := fun p : Fin 0 => _), union_empty]
      exact (iSup_unique _).trans rfl
    rw [← e, frames_staged (fun _ => contDiff_const) (fun _ => contDiff_nearH (h l))]
    exact (iSup_unique _).trans rfl
  have hcurve : framedPoints ((legTangle side line h j P st).curve (.inl j)) (Icc 0 1) =
      ⋃ d ∈ Icc (0 : ℝ) 1, upPairs (P d) ((bif side j then (-1 : ℝ) else 1) • P' d) := by
    have e : (legTangle side line h j P st).curve (.inl j) =
        modelCurve (fun τ => P (depth (side j) τ)) fun _ => (0, 1) := by
      funext τ
      exact congrArg (fun p : ModelVec => (⟨modelPoint p, ((0, 1) : ModelVec)⟩ :
        TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))) (if_pos rfl)
    rw [e, framedPoints_modelCurve_up
      (fun τ _ => (hasDerivAt_legCurve hd (side j) τ).hasDerivWithinAt)
      (fun τ hτ => hx _ (depth_mem hτ)) (uniqueDiffOn_Icc one_pos)]
    refine subset_antisymm (iUnion₂_subset fun τ hτ => ?_) (iUnion₂_subset fun d hd => ?_)
    · exact fun p hp => mem_iUnion₂.2 ⟨_, depth_mem hτ, hp⟩
    · refine fun p hp => mem_iUnion₂.2 ⟨depth (side j) d, depth_mem hd, ?_⟩
      rw [show depth (side j) (depth (side j) d) = d by cases side j <;> simp [depth]]
      exact hp
  have hcurveEq : ∀ l, l ≠ j → (legTangle side line h j P st).curve (.inl l) =
      (stagedTangle side line (fun l _ => line l) (fun l => nearH (h l)) st).curve (.inl l) :=
    fun l hl => by
      funext τ
      exact congrArg (fun p : ModelVec => (⟨modelPoint p, ((0, 1) : ModelVec)⟩ :
        TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))) (if_neg hl)
  rw [← hcurve]
  simp only [frames, iUnion_sum, iUnion_of_empty (s := fun p : Fin 0 => _), union_empty]
  refine subset_antisymm (iUnion_subset fun l => ?_)
    (union_subset (iUnion₂_subset fun l hl => ?_) fun y hy => mem_iUnion.2 ⟨j, hy⟩)
  · by_cases hlj : l = j
    · subst hlj
      exact subset_union_right
    · refine fun y hy => .inl (mem_iUnion₂.2 ⟨l, hlj, ?_⟩)
      rw [← hstaged]
      rwa [← hcurveEq l hlj]
  · rw [← hstaged]
    refine fun y hy => mem_iUnion.2 ⟨l, ?_⟩
    rwa [hcurveEq l hl]

/-- The end points of straight legs and a curved one with the state `q`. -/
theorem states_leg (hwall : (P 0).1 0 = 0) (q : Fin n) :
    states side (legTangle side line h j P st) q =
      {p | ∃ l, st l = q ∧ p = modelPoint (if l = j then P 0 else (!₂[0, line l], h l))} := by
  ext p
  constructor
  · rintro ⟨⟨l | a, b⟩, hb, -, rfl, rfl⟩
    · obtain rfl : b = side l := hb
      exact ⟨l, rfl, by rw [endPos_leg]⟩
    · exact a.elim0
  · rintro ⟨l, rfl, rfl⟩
    refine ⟨(.inl l, side l), rfl, ?_, by rw [endPos_leg], rfl⟩
    rw [endPos_leg]
    split_ifs
    · exact hwall
    · rfl

/-- Straight legs and a curved one have no vertices. -/
theorem vertices_leg (hwall : (P 0).1 0 = 0) :
    vertices side (legTangle side line h j P st) = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun p => ?_
  rintro ⟨⟨l | a, b⟩, hb, hpos, -⟩
  · obtain rfl : b = side l := hb
    rw [endPos_leg] at hpos
    split_ifs at hpos
    · exact hpos.ne' hwall
    · exact lt_irrefl (0 : ℝ) hpos
  · exact a.elim0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {nC nE : ℕ}
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {loc : Fin k → Fin nE × Bool} {δ : Fin k → ℝ}
  {R : Type*} [CommRing R] {v : Rˣ}

/-- Straight legs that descend to the height `0` close to the wall form a tangle. -/
theorem isTangle_near (hl : ∀ l, |line l| ≤ 3) (hline : Function.Injective line)
    (hh : ∀ l, |h l| ≤ 3) (hinj : Function.Injective h) :
    IsTangle side line (stagedTangle side line (fun l _ => line l) (fun l => nearH (h l)) st) := by
  refine isTangle_staged (fun _ => contDiff_const) (fun l => contDiff_nearH (h l)) hl
    (fun l _ _ => hl l) (fun l x _ => ?_) hline ?_ fun l l' hne x _ => .inr ?_
  · rw [nearH, abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (smoothTransition.le_one _)).trans (hh l)
  · intro l l' he
    simp only [nearH, smoothTransition.one_of_one_le
      (show 1 ≤ (5 : ℝ) / 2 - 8 * 0 by norm_num), mul_one] at he
    exact hinj he
  · exact mul_self_pos.2 (sub_ne_zero.2 (hline.ne hne))

/-- The place where straight legs descend to the height `0` does not matter. -/
theorem IsBase.mk_plug_near_level (hbase : IsBase o ψ f n c e loc δ line)
    (s : Fin nE → Bool → Fin n) (hl : ∀ l, |line l| ≤ 3) (hline : Function.Injective line)
    (hh : ∀ l, |h l| ≤ 3) (hinj : Function.Injective h)
    (hT : IsTangle (fun l => (loc l).2) line
      (stagedTangle (fun l => (loc l).2) line (fun l _ => line l) (fun l => nearH (h l)) st))
    (hL : IsTangle (fun l => (loc l).2) line (levelTangle (fun l => (loc l).2) line line h st)) :
    StatedSLnSkein.mk o R v (hbase.plug s hT) = StatedSLnSkein.mk o R v (hbase.plug s hL) := by
  refine hbase.mk_plug_staged_congr s (fun _ => contDiff_const) (fun l => contDiff_nearH (h l))
    (fun _ => contDiff_const) (fun _ => contDiff_const) hl hline (fun l _ _ => ⟨hl l, hl l⟩)
    (fun l x _ => ⟨?_, hh l⟩) (fun r _ l l' he => ?_) (fun r _ l l' hne x _ => .inr ?_) hT hL
  · rw [nearH, abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (smoothTransition.le_one _)).trans (hh l)
  · refine hinj ?_
    simp only [nearH, smoothTransition.one_of_one_le
      (show 1 ≤ (5 : ℝ) / 2 - 8 * 0 by norm_num), mul_one] at he
    linear_combination he
  · rw [show (1 - r) * line l + r * line l - ((1 - r) * line l' + r * line l') = line l - line l'
      by ring]
    exact mul_self_pos.2 (sub_ne_zero.2 (hline.ne hne))

/-- A family of curved legs gives isotopic webs. -/
theorem IsBase.mk_plug_leg_congr (hbase : IsBase o ψ f n c e loc δ line)
    (s : Fin nE → Bool → Fin n) {Q : ℝ → ℝ → ModelVec}
    (hQ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Q p.1 p.2)
    (hT : ∀ r ∈ Icc (0 : ℝ) 1, IsTangle (fun l => (loc l).2) line
      (legTangle (fun l => (loc l).2) line h j (Q r) st)) :
    StatedSLnSkein.mk o R v (hbase.plug s (hT 0 ⟨le_rfl, zero_le_one⟩)) =
      StatedSLnSkein.mk o R v (hbase.plug s (hT 1 ⟨zero_le_one, le_rfl⟩)) := by
  refine StatedSLnSkein.mk_eq_of_isotopic (.rel _ _ (hbase.deformation_plug s hT (fun a => ?_)
    (fun a => continuousOn_const) rfl))
  rcases a with l | a
  swap
  · exact a.elim0
  by_cases hlj : l = j
  · subst hlj
    refine ContDiff.contDiffOn ?_
    simp only [legTangle, vertical, Sum.elim_inl, if_true]
    have hd : ContDiff ℝ ∞ fun p : ℝ × ℝ => depth (loc l).2 p.2 := by
      cases (loc l).2
      · exact contDiff_snd
      · exact contDiff_const.sub contDiff_snd
    exact hQ.comp (contDiff_fst.prodMk hd)
  · have h0 := (hT 0 ⟨le_rfl, zero_le_one⟩).smooth (.inl l)
    simp only [legTangle, vertical, Sum.elim_inl, if_neg hlj] at h0 ⊢
    exact h0.comp contDiffOn_snd fun x hx => hx.2

end WallTangle

end Skein
