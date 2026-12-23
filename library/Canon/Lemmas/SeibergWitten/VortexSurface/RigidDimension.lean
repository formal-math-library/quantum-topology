/-
The dimension of a solution for a moving one-form with its clock.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ConstantPerturbation
import Canon.Lemmas.MonopoleFloer.Levels.DegreeExists
import Canon.Lemmas.MonopoleFloer.Levels.LineDimension
import Canon.Lemmas.MonopoleFloer.Levels.MovingEquation
import Canon.Lemmas.MonopoleFloer.Levels.RigidValue
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Rest
import Canon.Lemmas.SeibergWitten.VortexSurface.RigidLine

/-!
# The dimension of a rigid line

A solution for a moving one-form may be isolated for some clocks.  It tends to its ends
exponentially.  So with the clocks as a condition it has the dimension zero, as a solution of the
official equations without further perturbations.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_hasDimension`
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- **Trajectories on an end that tend to a nondegenerate pair** do so exponentially. -/
theorem SpincBundle.End.exists_isAsymptotic_of_isNondegenerate {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} (e : S.End)
    {x : MonopoleFloer.Field e.datum.Slice} (hx : e.datum.IsNondegenerate x)
    {v : M → PairSpace} {z : ℝ → MonopoleFloer.Field e.datum.Slice} (hz : IsSmoothFamily z) {r : ℝ}
    (h : ∀ t, r < e.sign * t → (e.time v t = 0 ∧ e.slice v t = z t) ∧ timeDeriv 1 z t =
      -MonopoleFloer.gradient e.datum.isLocalFrameOn e.datum.field e.datum.perturbation (z t))
    (hzx : TendsToField e.datum.frame atTop (fun t => z (e.sign * t)) x) :
    ∃ r, ∃ δ > 0, e.IsAsymptotic v x r δ := by
  have hσ (t : ℝ) : e.sign * (e.sign * t) = t := by rw [← mul_assoc, e.sign_mul_self, one_mul]
  obtain ⟨δ, hδ, h1⟩ := hx.isMorseAt.exists_pathNormNat_sub_le_of_tendsToField
    e.datum.contMDiff_field e.datum.field_ne_zero e.datum.isTame e.sign_mul_self (T := r + 1)
    (isSmoothFamily_comp hz (contDiff_const.mul contDiff_id)) (by
      simp only [id, hσ]
      exact ⟨hz, fun t ht => (h t ((lt_add_one r).trans_le ht)).2⟩) hzx
  refine ⟨r + 1, δ, hδ, fun t ht => (h t (by linarith)).1.1, fun k => ?_⟩
  obtain ⟨C, hC⟩ := h1 k (r + 1)
  refine ⟨C, fun s hs => (pathNormNat_congr k fun t ht => ?_).trans_le (hC s hs.le)⟩
  filter_upwards [isOpen_Ioi.mem_nhds (show -1 < t by linarith [ht.1])] with t ht
  rw [(h _ (by rw [hσ]; linarith [mem_Ioi.1 ht])).1.2]
  rfl

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}

/-- **The dimension of a rigid line** with its clocks is zero, for exact equations. -/
theorem exists_hasDimension (hP : ∀ t, P.frame t = P.frame 0) {s s' : ℝ} {L : TimeLine s s'}
    {m : ℕ} {b : Fin m → ℝ → ℝ} {η : Fin m → Y → Fin 3 → ℝ} {x y : MonopoleFloer.Field Y}
    {z : ℝ → MonopoleFloer.Field Y}
    (h : (P.datum 0).IsRigidLine (fun t => P.form (L.toFun t)) (L.bound + 21) b η x y z)
    {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ]
    (hΦ : Module.finrank ℝ Φ = m) {C : Unit → (ℝ × Y → PairSpace) → Φ}
    (hC : (P.line L).theory.IsCondition C) :
    ∃ F : (P.line L).Family Unit, F.metric () = 1 ∧
      F.IsTermDeriv () ((P.datum 0).pathEquiv (0, z)) 0 ∧
        (F.problem C).HasDimension ((), (P.datum 0).pathEquiv (0, z)) 0 := by
  obtain ⟨frame, hframe, h1, direction, h2, h3, form, h4, h5⟩ := P
  obtain ⟨e, rfl⟩ : ∃ e, frame = fun _ => e := ⟨frame 0, funext hP⟩
  set P : DataPath Y := ⟨fun _ => e, hframe, h1, direction, h2, h3, form, h4, h5⟩ with hPdef
  have hs : ∀ τ < -L.bound, (P.comp L.contDiff).frame τ = P.frame s := fun _ _ => rfl
  have hs' : ∀ τ > L.bound, (P.comp L.contDiff).frame τ = P.frame s' := fun _ _ => rfl
  let W := (P.comp L.contDiff).lineEnds (Q := P) rfl L.one_le_bound hs hs' (P.isTame s)
    (P.isTame s')
  obtain ⟨F, hF, hG, -, hk⟩ := SpincBundle.Ends.exists_isOver W Unit (G := 1)
    (fun _ => Matrix.PosDef.one) fun _ _ => .of_forall fun _ => rfl
  have key {r : ℝ} {x : MonopoleFloer.Field Y} {f : Y → Fin 3 → ℝ} (hf : f = P.form r)
      (ht : IsTame (P.datum 0).isLocalFrameOn (P.datum 0).field fun _ => (f, 0))
      (hx : ((P.datum 0).perturb ht).IsNondegenerate x) :
      ((P.datum r).perturb (P.isTame r)).IsNondegenerate x := by
    subst hf
    exact hx
  have hl {t : ℝ} (ht : t < -L.bound) : P.form (L.toFun t) = P.form s := by rw [L.eq_left t ht]
  have hr {t : ℝ} (ht : L.bound < t) : P.form (L.toFun t) = P.form s' := by rw [L.eq_right t ht]
  have hx := key (hl (by linarith)) _ h.isNondegenerate_left
  have hy := key (hr (by linarith)) _ h.isNondegenerate_right
  have ht (v v' : ℝ × Y → PairSpace) : F.term () v = F.term () v' := by
    funext p
    refine congrArg (F.form () p + ·) (Finset.sum_congr rfl fun m _ => congrArg _ ?_)
    obtain ⟨k, hk⟩ := hk m
    rw [hk]
    rcases k with k | k <;> rfl
  refine ⟨F, hG (), fun J w _ => ?_, ?_⟩
  · filter_upwards [Lp.coeFn_zero PairSpace 2 (P.lineFrame L).volume] with p hp
    exact ((hasDerivAt_const (0 : ℝ) (F.term () 0 p)).congr_of_eventuallyEq
      (.of_forall fun s => congrFun (ht _ 0) p)).congr_deriv hp.symm
  have hxs := hx.1.smooth
  have hys := hy.1.smooth
  obtain ⟨k, hk⟩ := SliceDatum.exists_hasFlow (D := (P.datum s).perturb (P.isTame s))
    (SliceDatum.zeroPart_mem_symmOps hxs)
  obtain ⟨k', hk'⟩ := SliceDatum.exists_hasFlow (D := (P.datum s').perturb (P.isTame s'))
    (SliceDatum.zeroPart_mem_symmOps hys)
  have h6 : k - k' = m :=
    (((SliceDatum.hasDegree_iff_of_const (D := P.datum 0) rfl (P.isTame s) hxs).1 hk).sub_eq_flow
      ((SliceDatum.hasDegree_iff_of_const (D := P.datum 0) rfl (P.isTame s') hys).1 hk') hxs
        hys).trans ((SliceDatum.flow_eq_of_const (D := P.datum 0) rfl (h.isTame 0) hxs
          hys).symm.trans h.flow_eq)
  have hz (a : ℝ) : IsSmoothFamily fun t => z (t + a) :=
    isSmoothFamily_comp h.isMovingLine.smooth (contDiff_id.add contDiff_const)
  have h7 := (P.comp L.contDiff).hasDimension_of_hasDegree (Q := P) rfl (P.isTame s) (P.isTame s')
    L.one_le_bound hs hs' (F := F) hF.isCylindrical hC (l := ())
    (v := (P.datum 0).pathEquiv (0, z)) hx hy hk hk' ?_
  · convert h7 using 1
    simp [h6, hΦ, Module.finrank_zero_of_subsingleton]
  · refine ⟨SpincBundle.isSmooth_pairs_stretch.2 (SliceDatum.isSmooth_path.2
      ⟨contMDiff_const, h.isMovingLine.smooth⟩), ?_⟩
    have h8 {a : ℝ} {r : ℝ} {t : ℝ} (hr : P.form (L.toFun (t + a)) = P.form r) :
        timeDeriv 1 (fun t => z (t + a)) t = -MonopoleFloer.gradient (P.datum r).isLocalFrameOn
          (P.datum r).field (P.datum r).perturbation (z (t + a)) := by
      rw [timeDeriv_shift]
      refine (h.isMovingLine.flow (t + a)).trans (congrArg Neg.neg ?_)
      show MonopoleFloer.gradient _ _ (fun _ => (P.form (L.toFun (t + a)), 0)) _ = _
      rw [hr]
      rfl
    rintro (k | k)
    · refine SpincBundle.End.exists_isAsymptotic_of_isNondegenerate
        (SpincBundle.Ends.toEnd W (.inl k)) hx
        (z := fun t => z (t + -1 * L.bound)) (hz _) (r := 0) (fun t ht =>
          ⟨SpincBundle.Neck.time_slice_eq (SpincBundle.Ends.toEnd W (.inl k)).toNeck (c := 0)
            (z := fun t => z (t + -1 * L.bound)) fun y => rfl, h8 (hl ?_)⟩) ?_
      · linarith [show 0 < -1 * t from ht]
      · have h9 : Tendsto (fun t : ℝ => -1 * t + -1 * L.bound) atTop atBot := by
          simp only [neg_one_mul]
          exact tendsto_atBot_add_const_right _ _ tendsto_neg_atTop_atBot
        exact ⟨fun l ε hε => h9.eventually (h.isMovingLine.tendsto_atBot.1 l ε hε),
          fun l ε hε => h9.eventually (h.isMovingLine.tendsto_atBot.2 l ε hε)⟩
    · refine SpincBundle.End.exists_isAsymptotic_of_isNondegenerate
        (SpincBundle.Ends.toEnd W (.inr k)) hy
        (z := fun t => z (t + 1 * L.bound)) (hz _) (r := 0) (fun t ht =>
          ⟨SpincBundle.Neck.time_slice_eq (SpincBundle.Ends.toEnd W (.inr k)).toNeck (c := 0)
            (z := fun t => z (t + 1 * L.bound)) fun y => rfl, h8 (hr ?_)⟩) ?_
      · linarith [show 0 < 1 * t from ht]
      · have h9 : Tendsto (fun t : ℝ => 1 * t + 1 * L.bound) atTop atTop := by
          simp only [one_mul]
          exact tendsto_atTop_add_const_right _ _ tendsto_id
        exact ⟨fun l ε hε => h9.eventually (h.tendsto_atTop.1 l ε hε),
          fun l ε hε => h9.eventually (h.tendsto_atTop.2 l ε hε)⟩

end DataPath

end FurtherProofs.MonopoleKnot
