import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Associativity.Slides

/-!
# The slide of an empty disc

When one of two discs slid down at a puncture is forgotten, what is left is a loop through stacks
of one disc, so it is contractible. This is the geometry of the unit laws for the action.
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace Canon

universe u

namespace MarkedInterval

variable {M : Type u} [TopologicalSpace M] {o : SurfaceOrientation M} (I₀ : MarkedInterval o)
  {r : ℕ}

theorem drop_join (e : DiscEmbeddings o r) :
    (DiscConfiguration.drop r).precomp (I₀.join r e) = I₀.pushStage 1 e := by
  refine DiscEmbeddings.ext fun i z => ?_
  refine congrArg (fun u => I₀.pushBy (1, e.1 (i, u))) (Subtype.ext ?_)
  simp [DiscConfiguration.drop, DiscConfiguration.toFun]

/-- The push of a family to the family next to the marked disc. -/
def pushPath (e : DiscEmbeddings o r) :
    Path e ((DiscConfiguration.drop r).precomp (I₀.join r e)) where
  toFun t := I₀.pushStage t e
  continuous_toFun := by
    refine continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    exact I₀.pushBy.continuous.comp
      (continuous_fst.prodMk (e.1.continuous.comp continuous_snd))
  source' := DiscEmbeddings.ext fun _ _ => I₀.pushBy_zero _
  target' := (I₀.drop_join e).symm

end MarkedInterval

namespace DiscEmbeddings

variable {S : Type u} [TopologicalSpace S] [T2Space S] {o : SurfaceOrientation S}
  (d : DiscEmbeddings o 1) {r : ℕ}
  (e : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r)

theorem pushBy_comm (t t' : I) (y : ({d.centrePoint}ᶜ : Set S)) :
    d.punctureInterval.pushBy (t', d.punctureInterval.pushBy (t, y)) =
      d.punctureInterval.pushBy (t, d.punctureInterval.pushBy (t', y)) := by
  rw [d.pushBy_eq_scalePush t y, d.pushBy_eq_scalePush t' y,
    d.pushBy_scalePush (by linarith [t.2.2]) (by linarith [t.2.1]),
    d.pushBy_scalePush (by linarith [t'.2.2]) (by linarith [t'.2.1]), mul_comm]

/-- The numbering of one disc of a stack and the family beyond. -/
def oneNumbering (r : ℕ) : Fin (r + 1) → Fin 1 ⊕ Fin r :=
  Fin.cons (.inl 0) .inr

theorem injective_oneNumbering (r : ℕ) : Function.Injective (oneNumbering r) := by
  simp [oneNumbering, Fin.cons_injective_iff, Sum.inr_injective]

/-- A stack of one disc. -/
def oneStack (a : ℝ × ℝ × ℝ) (l : ℝ) (hl : 1 / 4 ≤ l ∧ l ≤ 1)
    (h : 1 / 4 ≤ a.1 ∧ a.1 ≤ 1 ∧ 0 < a.2.2 ∧ a.2.1 + a.2.2 ≤ a.1 ∧
      a.2.2 - a.2.1 ≤ a.1 ∧ 3 * l / 8 ≤ a.1 / 2 + (a.2.1 - a.2.2) / 8) : stackSet 1 :=
  ⟨(fun _ => a, l), hl, fun _ => h,
    fun i j hij => absurd (Subsingleton.elim i j) hij.ne⟩

/-- The marked disc beside a pushed family. -/
def markedBeside : stackSet 1 :=
  oneStack (1, 0, 1) (1) (by norm_num) (by norm_num)

/-- The marked disc beside a family pushed again. -/
def markedBesideFar : stackSet 1 :=
  oneStack (1, 0, 1) (1/2) (by norm_num) (by norm_num)

/-- The half of the marked disc nearer to the puncture. -/
def nearHalf : stackSet 1 :=
  oneStack (1, 1/2, 1/2) (1) (by norm_num) (by norm_num)

/-- The nearer half beside a family pushed again. -/
def nearHalfFar : stackSet 1 :=
  oneStack (1, 1/2, 1/2) (1/2) (by norm_num) (by norm_num)

/-- The half of the marked disc farther from the puncture. -/
def farHalf : stackSet 1 :=
  oneStack (1, -1/2, 1/2) (1) (by norm_num) (by norm_num)

/-- The farther half pushed, with the family. -/
def farHalfFar : stackSet 1 :=
  oneStack (1/2, -1/4, 1/4) (1/2) (by norm_num) (by norm_num)

/-- The marked disc pushed, with the family. -/
def markedFar : stackSet 1 :=
  oneStack (1/2, 0, 1/2) (1/2) (by norm_num) (by norm_num)

theorem follows_join_pushPath :
    d.Follows e (injective_oneNumbering r) (d.punctureInterval.join r)
      (d.punctureInterval.pushPath e) (stackSegment markedBeside markedBesideFar) := by
  refine fun t => DiscEmbeddings.ext ?_
  refine Fin.cases (fun z => ?_) fun i z => ?_
  · refine d.disc_eq_stackPoint e _ 0 _ z ?_ ?_ <;> rw [stackSegment_apply] <;>
      simp [markedBeside, markedBesideFar, oneStack]
  · refine (d.pushBy_comm t 1 _).trans (d.pushed_rest_eq_stackPoint e _ i t z z rfl ?_)
    rw [stackSegment_apply]
    simp [markedBeside, markedBesideFar, oneStack]
    ring

theorem follows_drop_motionAt :
    d.Follows e (injective_oneNumbering r) (DiscConfiguration.drop (r + 1)).precomp
      (d.punctureInterval.motionAt e)
      ((stackSegment nearHalf nearHalfFar).trans (stackSegment nearHalfFar markedBesideFar)) := by
  refine Follows.trans (fun t => DiscEmbeddings.ext ?_) (fun t => DiscEmbeddings.ext ?_) <;>
    refine Fin.cases (fun z => ?_) fun i z => ?_
  · refine d.pushed_disc_eq_stackPoint e _ 0 0 _ z ?_ ?_ <;> rw [stackSegment_apply] <;>
      simp [nearHalf, nearHalfFar, oneStack, DiscConfiguration.toFun, DiscConfiguration.pair,
        DiscConfiguration.drop]
    ring
  · refine d.pushed_rest_eq_stackPoint e _ i t _ z ?_ ?_ <;> (try rw [stackSegment_apply]) <;>
      simp [nearHalf, nearHalfFar, oneStack, DiscConfiguration.toFun, DiscConfiguration.pair,
        DiscConfiguration.drop]
    ring
  · refine d.disc_eq_stackPoint e _ 0 _ z ?_ ?_ <;> rw [stackSegment_apply] <;>
      simp [nearHalfFar, markedBesideFar, oneStack, DiscConfiguration.toFun,
        DiscConfiguration.drop, DiscConfiguration.relabel, swapFirst, MarkedInterval.growHalves]
    ring
  · refine d.pushed_rest_eq_stackPoint e _ i 1 _ z ?_ ?_ <;> (try rw [stackSegment_apply]) <;>
      simp [nearHalfFar, markedBesideFar, oneStack, DiscConfiguration.toFun,
        DiscConfiguration.drop, DiscConfiguration.relabel, swapFirst, MarkedInterval.growHalves]
    ring

theorem follows_grow_one :
    d.Follows e (injective_oneNumbering r) id
      ((DiscMotion.grow r 1 norm_one).path (d.punctureInterval.join r e)
        (DiscMotion.grow_one_zero _) (DiscMotion.grow_one 1 norm_one _))
      (stackSegment nearHalf markedBeside) := by
  refine fun t => DiscEmbeddings.ext ?_
  refine Fin.cases (fun z => ?_) fun i z => ?_
  · refine d.disc_eq_stackPoint e _ 0 _ z ?_ ?_ <;> rw [stackSegment_apply] <;>
      simp [nearHalf, markedBeside, oneStack, DiscConfiguration.toFun, DiscMotion.grow]
    ring
  · refine d.rest_eq_stackPoint e _ i _ z ?_ ?_ <;> (try rw [stackSegment_apply]) <;>
      simp [nearHalf, markedBeside, oneStack, DiscConfiguration.toFun, DiscMotion.grow]

theorem follows_pushPath_join :
    d.Follows e (injective_oneNumbering r) id
      (d.punctureInterval.pushPath (d.punctureInterval.join r e))
      (stackSegment markedBeside markedFar) := by
  refine fun t => DiscEmbeddings.ext ?_
  refine Fin.cases (fun z => ?_) fun i z => ?_
  · refine d.pushed_disc_eq_stackPoint e _ 0 t _ z ?_ ?_ <;> rw [stackSegment_apply] <;>
      simp [markedBeside, markedFar, oneStack] <;> ring_nf
    simp
  · refine d.pushed_rest_eq_stackPoint e _ i t _ z ?_ ?_ <;> (try rw [stackSegment_apply]) <;>
      simp [markedBeside, markedFar, oneStack]
    ring

theorem follows_drop_swap_motionAt :
    d.Follows e (injective_oneNumbering r)
      (fun y => (DiscConfiguration.drop (r + 1)).precomp
        ((DiscConfiguration.relabel (swapFirst r)).precomp y))
      (d.punctureInterval.motionAt e)
      ((stackSegment farHalf farHalfFar).trans (stackSegment farHalfFar markedFar)) := by
  refine Follows.trans (fun t => DiscEmbeddings.ext ?_) (fun t => DiscEmbeddings.ext ?_) <;>
    refine Fin.cases (fun z => ?_) fun i z => ?_
  · refine d.pushed_disc_eq_stackPoint e _ 0 t _ z ?_ ?_ <;> rw [stackSegment_apply] <;>
      simp [farHalf, farHalfFar, oneStack, DiscConfiguration.toFun, DiscConfiguration.pair,
        DiscConfiguration.drop, DiscConfiguration.relabel, swapFirst, cases_one] <;> ring
  · refine d.pushed_rest_eq_stackPoint e _ i t _ z ?_ ?_ <;> (try rw [stackSegment_apply]) <;>
      simp [farHalf, farHalfFar, oneStack, DiscConfiguration.toFun, DiscConfiguration.pair,
        DiscConfiguration.drop, DiscConfiguration.relabel, swapFirst]
    ring
  · refine d.pushed_disc_eq_stackPoint e _ 0 1 _ z ?_ ?_ <;> rw [stackSegment_apply] <;>
      simp [farHalfFar, markedFar, oneStack, DiscConfiguration.toFun, DiscConfiguration.drop,
        DiscConfiguration.relabel, swapFirst, MarkedInterval.growHalves, cases_one] <;> ring
  · refine d.pushed_rest_eq_stackPoint e _ i 1 _ z ?_ ?_ <;> (try rw [stackSegment_apply]) <;>
      simp [farHalfFar, markedFar, oneStack, DiscConfiguration.toFun, DiscConfiguration.drop,
        DiscConfiguration.relabel, swapFirst, MarkedInterval.growHalves]
    ring

theorem follows_grow_neg_one :
    d.Follows e (injective_oneNumbering r) id
      ((DiscMotion.grow r (-1) (by simp)).path (d.punctureInterval.join r e)
        (DiscMotion.grow_neg_one_zero _) (DiscMotion.grow_one (-1) (by simp) _))
      (stackSegment farHalf markedBeside) := by
  refine fun t => DiscEmbeddings.ext ?_
  refine Fin.cases (fun z => ?_) fun i z => ?_
  · refine d.disc_eq_stackPoint e _ 0 _ z ?_ ?_ <;> rw [stackSegment_apply] <;>
      simp [farHalf, markedBeside, oneStack, DiscConfiguration.toFun, DiscMotion.grow]
    ring
  · refine d.rest_eq_stackPoint e _ i _ z ?_ ?_ <;> (try rw [stackSegment_apply]) <;>
      simp [farHalf, markedBeside, oneStack, DiscConfiguration.toFun, DiscMotion.grow]

theorem join_eq_stack :
    d.punctureInterval.join r e = d.stack e (injective_oneNumbering r) markedBeside := by
  have h := d.follows_grow_one e 1
  rw [Path.target, Path.target] at h
  exact h

/-- Joined to the push, the slide of an empty disc under another and the growth of that one is a
contractible loop. -/
theorem homotopic_unit_left :
    (((d.punctureInterval.pushPath e).map (d.punctureInterval.join r).continuous).trans
      (((((d.punctureInterval.motionAt e).symm.map
          (DiscConfiguration.drop (r + 1)).precomp.continuous).cast
            ((d.punctureInterval.join_drop (d.punctureInterval.join r e))) rfl)).trans
        ((DiscMotion.grow r 1 norm_one).path (d.punctureInterval.join r e)
          (DiscMotion.grow_one_zero _) (DiscMotion.grow_one 1 norm_one _)))).Homotopic
      (Path.refl _) :=
  homotopic_of_follows
    (Follows.trans (fun t => d.follows_join_pushPath e t)
      (Follows.trans (fun t => (d.follows_drop_motionAt e).symm t) (d.follows_grow_one e)))
    (s' := Path.refl markedBeside) fun _ => d.join_eq_stack e

/-- The push, the slide of an empty disc over another and the growth of that one is a contractible
loop. -/
theorem homotopic_unit_right :
    ((d.punctureInterval.pushPath (d.punctureInterval.join r e)).trans
      (((((d.punctureInterval.motionAt e).symm.map
          ((DiscConfiguration.drop (r + 1)).precomp.continuous.comp
            (DiscConfiguration.relabel (swapFirst r)).precomp.continuous))).cast
              (congrArg (DiscConfiguration.drop (r + 1)).precomp
                (d.relabel_swapFirst_relabel_swapFirst
                  (d.punctureInterval.join (r + 1) (d.punctureInterval.join r e))).symm) rfl).trans
        ((DiscMotion.grow r (-1) (by simp)).path (d.punctureInterval.join r e)
          (DiscMotion.grow_neg_one_zero _) (DiscMotion.grow_one (-1) (by simp) _)))).Homotopic
      (Path.refl _) :=
  homotopic_of_follows
    (Follows.trans (fun t => d.follows_pushPath_join e t)
      (Follows.trans (fun t => (d.follows_drop_swap_motionAt e).symm t) (d.follows_grow_neg_one e)))
    (s' := Path.refl markedBeside) fun _ => d.join_eq_stack e

end DiscEmbeddings

end Canon

end
