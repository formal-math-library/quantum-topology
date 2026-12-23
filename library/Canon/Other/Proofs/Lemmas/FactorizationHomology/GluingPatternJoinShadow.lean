import Canon.Other.Proofs.FactorizationHomology.PushOffDisc
import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternAppend

/-!
# The shadow of the marked disc and a pushed family

The push of the marked disc only lifts positions. So the shadow of the marked disc and a pushed
family is homotopic, naturally in the family, to the shadow of the family with the marked point
appended: first the pushed points are squeezed to the left of the marked disc, then the push is
undone there.

## Main definitions

* `Canon.GluingPattern.shadowPushed`: the shadow of a family at a stage of the push.
* `Canon.GluingPattern.joinShadow`: the homotopy.

## Main results

* `Canon.GluingPattern.position_pushBy`: the push in positions.
-/

open Set Topology Filter Complex
open scoped unitInterval

noncomputable section

namespace Canon

/-- The stages of a push act continuously on families of discs. -/
theorem PushOffDisc.continuous_pushStage {M : Type*} [TopologicalSpace M] {o : SurfaceOrientation M}
    (I₀ : PushOffDisc o) (r : ℕ) :
    Continuous fun q : I × DiscEmbeddings o r => I₀.pushStage q.1 q.2 := by
  have : LocallyCompactSpace PlaneDisc := Metric.isOpen_ball.locallyCompactSpace
  refine continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
  exact I₀.pushBy.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
    (continuous_eval.comp (((continuous_subtype_val.comp continuous_snd).comp continuous_fst).prodMk
      continuous_snd)))

theorem PushOffDisc.pushStage_zero {M : Type*} [TopologicalSpace M] {o : SurfaceOrientation M}
    (I₀ : PushOffDisc o) {r : ℕ} (e : DiscEmbeddings o r) : I₀.pushStage 0 e = e :=
  Subtype.ext (ContinuousMap.ext fun q => I₀.pushBy_zero (e.1 q))

namespace GluingPattern

variable {n : ℕ} (P : GluingPattern n) {r : ℕ}

/-- The push in positions: it only lifts. -/
theorem position_pushBy (t : I) (x : P.Surface) :
    P.position (P.markedPush.pushBy (t, x)) = pushPlane n t (P.position x) := by
  rcases P.exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨i, w, rfl⟩
  · rfl
  · have := P.re_position_bandMap_le (i, w)
    show P.position (P.bandMap (i, w)) = _
    rw [pushPlane_apply, max_eq_left (sub_nonpos.2 this)]
    simp

/-- Right of all places there are positions above the real axis only. -/
theorem im_position_pos_of_lt {x : P.Surface} (h : 4 * n < (P.position x).re) :
    0 < (P.position x).im := by
  rcases P.exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨i, w, rfl⟩
  · rcases z.2 with hz | hz
    · exact hz
    · obtain ⟨k, ⟨-, h₂⟩, -⟩ := mem_iUnion.1 hz
      have hk : ((k : ℕ) : ℝ) + 1 ≤ 2 * n := by exact_mod_cast k.2
      simp at h
      linarith
  · linarith [P.re_position_bandMap_le (i, w)]

/-- The pushed and squeezed surface misses the marked point. -/
theorem squeezeBy_push_ne (s : I) (x : P.Surface) :
    P.squeezeBy (s, P.markedPush.pushBy (1, x)) ≠ P.markedPoint.1 := fun h => by
  have h' := congrArg P.position h
  rw [position_squeezeBy, position_markedPoint, position_pushBy] at h'
  have hr := congrArg Complex.re h'
  have hi := congrArg Complex.im h'
  have e : ((1 : I) : ℝ) = 1 := rfl
  simp only [squeezePlane, pushPlane_apply, e, one_mul, add_re, add_im, mul_re, mul_im, ofReal_re,
    ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add, re_ofNat, im_ofNat,
    natCast_re, natCast_im] at hr hi
  have hle := squeezeRight_le (4 * n + 1) (P.position x).re s.2.1
  have := P.im_position_pos_of_lt (x := x) (by linarith)
  have := le_max_right (0 : ℝ) ((P.position x).re - 4 * n)
  linarith

/-- The shadow of a family at a stage of the push. -/
def shadowPushed (r : ℕ) : C(I × DiscEmbeddings P.orientation r, P.PointFamily r) :=
  (P.shadow r).comp ⟨_, P.markedPush.continuous_pushStage r⟩

theorem shadowPushed_point (t : I) (e : DiscEmbeddings P.orientation r) (i : Fin r) :
    (P.shadowPushed r (t, e)).point i = P.markedPush.pushBy (t, e.centres i) :=
  rfl

@[simp]
theorem shadowPushed_zero (e : DiscEmbeddings P.orientation r) :
    P.shadowPushed r (0, e) = P.shadow r e :=
  congrArg (P.shadow r) (P.markedPush.pushStage_zero e)

theorem shadow_join_succ (e : DiscEmbeddings P.orientation r) (i : Fin r) :
    (P.shadow (r + 1) (P.markedPush.join r e)).1 i.succ = (P.shadowPushed r (1, e)).1 i :=
  P.shadow_apply_eq (e' := P.markedPush.pushStage 1 e) fun _ => rfl

theorem shadow_join_zero (e : DiscEmbeddings P.orientation r) :
    (P.shadow (r + 1) (P.markedPush.join r e)).1 0 = P.markedPoint :=
  P.shadow_apply_eq (e' := P.markedEmbedding) fun _ => rfl

/-- The pushed family squeezed to a stage, after the marked point. -/
def squeezeJoin (r : ℕ) : C(I × DiscEmbeddings P.orientation r, P.PointFamily (r + 1)) where
  toFun q := P.appendMarked
    (fun i => (P.squeezeBy (q.1, (P.shadowPushed r (1, q.2)).point i),
      (P.shadowPushed r (1, q.2)).framing i))
    (fun _ _ h => (P.shadowPushed r (1, q.2)).2.1 (P.injective_squeezeBy q.1 h))
    (fun i => P.squeezeBy_push_ne q.1 _)
    (P.shadowPushed r (1, q.2)).2.2
  continuous_toFun := by
    have hc : Continuous fun q : I × DiscEmbeddings P.orientation r =>
        P.shadowPushed r (1, q.2) :=
      (P.shadowPushed r).continuous.comp (continuous_const.prodMk continuous_snd)
    exact P.continuous_appendMarked (continuous_pi fun i => (P.squeezeBy.continuous.comp
      (continuous_fst.prodMk ((PointFamily.continuous_point i).comp hc))).prodMk
        ((PointFamily.continuous_framing i).comp hc))

theorem squeezeJoin_zero (e : DiscEmbeddings P.orientation r) :
    P.squeezeJoin r (0, e) = P.shadow (r + 1) (P.markedPush.join r e) := by
  refine Subtype.ext (funext fun i => ?_)
  induction i using Fin.cases with
  | zero => exact (P.shadow_join_zero e).symm
  | succ i =>
    rw [P.shadow_join_succ]
    exact Prod.ext (P.squeezeBy_zero _) rfl

theorem squeezeJoin_one (e : DiscEmbeddings P.orientation r) :
    P.squeezeJoin r (1, e) = P.appendLast r (P.shadowPushed r (1, e)) :=
  rfl

/-- The shadow of the marked disc and a pushed family, deformed into the shadow of the family with
the marked point appended. -/
def joinShadow (r : ℕ) : ContinuousMap.Homotopy ((P.shadow (r + 1)).comp (P.markedPush.join r))
    ((P.appendLast r).comp (P.shadow r)) :=
  ({ toContinuousMap := P.squeezeJoin r
     map_zero_left := P.squeezeJoin_zero
     map_one_left := P.squeezeJoin_one } :
    ContinuousMap.Homotopy _ ((P.appendLast r).comp ((P.shadowPushed r).comp
      ⟨fun e => (1, e), continuous_const.prodMk continuous_id⟩))).trans
  { toFun := fun q => P.appendLast r (P.shadowPushed r (σ q.1, q.2))
    continuous_toFun := (P.appendLast r).continuous.comp ((P.shadowPushed r).continuous.comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))
    map_zero_left := fun e => by simp
    map_one_left := fun e => by simp }

end GluingPattern

end Canon

end
