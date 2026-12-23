import Canon.Other.Proofs.FactorizationHomology.PushOffDisc
import Canon.Other.Proofs.FactorizationHomology.StandardConfigurations
import Canon.Other.Proofs.Lemmas.FactorizationHomology.DiscJoining

/-!
# Marked intervals

When the push of a marked disc keeps its two halves apart, and what is pushed off it stays off,
these halves move to the disc and its push beside any pushed family. This is what is needed to let
discs act at an interval of the boundary, or of the end at a puncture.

## Main definitions

* `Canon.MarkedInterval`: a disc with a push off it which keeps things apart.
* `Canon.MarkedInterval.motion`: the motion of two discs at it, `motionAt` beside any family.
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace Canon

universe u

variable {M : Type u} [TopologicalSpace M]

/-- The push of a marked disc keeps things apart: no stage of the pushed left half meets the right
half, and what has been pushed off the disc stays off it when pushed again. Then pushing the left
half and growing both halves afterwards is an isotopy from the two halves, side by side, to the disc
and its push, the pushed disc first, beside any family pushed off the disc. -/
def PushOffDisc.KeepsApart {o : SurfaceOrientation M} (I₀ : PushOffDisc o) : Prop :=
  (∀ t z w, I₀.pushBy (t, ((DiscConfiguration.pair 0).precomp I₀.disc).1 (0, z)) ≠
      ((DiscConfiguration.pair 0).precomp I₀.disc).1 (1, w)) ∧
    ∀ t x z, I₀.pushBy (t, I₀.pushBy (1, x)) ≠ I₀.disc.1 (0, z)

/-- The data by which discs act at an interval of the boundary, or of the end at a puncture: a disc
there and a push of the surface off it which keeps things apart. The left half is the one pushed,
which fixes the associativity of the action. -/
def MarkedInterval (o : SurfaceOrientation M) : Type u :=
  {I₀ : PushOffDisc o // I₀.KeepsApart}

namespace MarkedInterval

variable {o : SurfaceOrientation M} (I₀ : MarkedInterval o) {r : ℕ}

/-- The disc with its push. -/
abbrev toPushOffDisc : PushOffDisc o := I₀.1

/-- The marked disc. -/
abbrev disc : DiscEmbeddings o 1 := I₀.1.disc

/-- The isotopy pushing the surface off the disc. -/
abbrev pushBy : C(I × M, M) := I₀.1.pushBy

/-- The push of the surface off the disc. -/
abbrev push : C(M, M) := I₀.1.push

/-- A family of discs moved to a stage of the push. -/
abbrev pushStage (t : I) {r : ℕ} (e : DiscEmbeddings o r) : DiscEmbeddings o r :=
  I₀.1.pushStage t e

/-- The marked disc followed by a pushed family of discs. -/
abbrev join (r : ℕ) : C(DiscEmbeddings o r, DiscEmbeddings o (r + 1)) := I₀.1.join r

/-- The marked disc with the push, as a joining. -/
abbrev toJoining : DiscJoining o o := I₀.1.toJoining

theorem pushBy_zero (x : M) : I₀.pushBy (0, x) = x :=
  I₀.1.pushBy_zero x

theorem isOpenEmbedding_pushBy (t : I) : IsOpenEmbedding fun x => I₀.pushBy (t, x) :=
  I₀.1.isOpenEmbedding_pushBy t

theorem isPositiveAt_pushBy_comp (t : I) {h : ℂ → M} {p : ℂ} (hh : o.IsPositiveAt h p) :
    o.IsPositiveAt (fun z => I₀.pushBy (t, h z)) p :=
  I₀.1.isPositiveAt_pushBy_comp t hh

theorem pushBy_one_ne (x : M) (z : PlaneDisc) : I₀.pushBy (1, x) ≠ I₀.disc.1 (0, z) :=
  I₀.1.pushBy_one_ne x z

theorem join_succ (e : DiscEmbeddings o r) (i : Fin r) (z : PlaneDisc) :
    (I₀.join r e).1 (i.succ, z) = I₀.push (e.1 (i, z)) :=
  rfl

theorem push_halves_ne (t : I) (z w : PlaneDisc) :
    I₀.pushBy (t, ((DiscConfiguration.pair 0).precomp I₀.disc).1 (0, z)) ≠
      ((DiscConfiguration.pair 0).precomp I₀.disc).1 (1, w) :=
  I₀.2.1 t z w

theorem push_push_ne (t : I) (x : M) (z : PlaneDisc) :
    I₀.pushBy (t, I₀.pushBy (1, x)) ≠ I₀.disc.1 (0, z) :=
  I₀.2.2 t x z

/-- How far the discs of the two halves and a pushed family are pushed at a time: all the way,
except the right half, which rests. -/
def halfTime (r : ℕ) (t : I) : Fin (r + 2) → I :=
  Fin.cons t (Fin.cons 0 fun _ => t)

/-- The two halves and a pushed family, all but the right half pushed for some time, form an
embedding preserving orientation. -/
theorem isPositiveEmbedding_halfPush (t : I) (e : DiscEmbeddings o r)
    (h : Continuous fun q => (I₀.pushStage (halfTime r t q.1)
      ((DiscConfiguration.pair r).precomp (I₀.join r e))).1 q) :
    IsPositiveEmbedding o ⟨_, h⟩ := by
  have hne : ∀ i : Fin (r + 2), i ≠ Fin.succ 0 → halfTime r t i = t :=
    Fin.cases (fun _ => rfl) (Fin.cases (fun h => absurd rfl h) fun _ _ => rfl)
  have hoff : ∀ (i : Fin (r + 2)) (z w : PlaneDisc), i ≠ Fin.succ 0 →
      (I₀.pushStage (halfTime r t i) ((DiscConfiguration.pair r).precomp (I₀.join r e))).1 (i, z) ≠
        (I₀.pushStage (halfTime r t (Fin.succ 0))
          ((DiscConfiguration.pair r).precomp (I₀.join r e))).1 (Fin.succ 0, w) :=
    Fin.cases (fun z w _ h => I₀.push_halves_ne t z w (h.trans (I₀.pushBy_zero _)))
      (Fin.cases (fun _ _ h => absurd rfl h) fun _ _ _ _ h =>
        I₀.push_push_ne t _ _ (h.trans (I₀.pushBy_zero _)))
  refine isPositiveEmbedding_of_slices
    (fun i => isOpenEmbedding_slice (I₀.pushStage (halfTime r t i) _) i) ?_
    fun i z hz => (I₀.pushStage (halfTime r t i) _).2.2 i z hz
  rintro ⟨i, z⟩ ⟨j, w⟩ h
  by_cases hij : i = j
  · subst hij
    exact (I₀.pushStage (halfTime r t i) _).2.1.injective h
  by_cases hi : i = Fin.succ 0
  · subst hi
    exact absurd h.symm (hoff j w z (Ne.symm hij))
  by_cases hj : j = Fin.succ 0
  · subst hj
    exact absurd h (hoff i z w hi)
  simp only [ContinuousMap.coe_mk, hne i hi, hne j hj] at h
  exact (I₀.pushStage t _).2.1.injective h

/-- The two halves and a pushed family, all but the right half pushed for some time. -/
def halfPushStage (t : I) (e : DiscEmbeddings o r) : DiscEmbeddings o (r + 2) :=
  ⟨⟨fun q => (I₀.pushStage (halfTime r t q.1)
      ((DiscConfiguration.pair r).precomp (I₀.join r e))).1 q,
    continuous_prod_of_discrete_left.2 fun i =>
      (I₀.pushStage (halfTime r t i) _).1.continuous.comp (Continuous.prodMk_right i)⟩,
    I₀.isPositiveEmbedding_halfPush t e _⟩

/-- The push of the left half and of a pushed family, as an isotopy. -/
def halfPushPath (e : DiscEmbeddings o r) :
    Path ((DiscConfiguration.pair r).precomp (I₀.join r e)) (I₀.halfPushStage 1 e) where
  toFun t := I₀.halfPushStage t e
  continuous_toFun := by
    refine continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    have h : Continuous fun p : I × (Fin (r + 2) × PlaneDisc) => halfTime r p.1 p.2.1 := by
      have h' : Continuous fun p : Fin (r + 2) × I => halfTime r p.2 p.1 :=
        continuous_prod_of_discrete_left.2
          (Fin.cases continuous_id (Fin.cases continuous_const fun _ => continuous_id))
      exact h'.comp ((continuous_fst.comp continuous_snd).prodMk continuous_fst)
    exact I₀.pushBy.continuous.comp (h.prodMk
      (((DiscConfiguration.pair r).precomp (I₀.join r e)).1.continuous.comp continuous_snd))
  source' := DiscEmbeddings.ext fun i z => by
    revert i
    exact Fin.cases (I₀.pushBy_zero _) (Fin.cases (I₀.pushBy_zero _) fun _ => I₀.pushBy_zero _)
  target' := rfl

/-- Two halves of two different discs, on the left in the first and on the right in the second,
growing to the whole discs, the other discs resting. -/
def growHalves (r : ℕ) : DiscMotion (r + 2) (r + 2) where
  config t :=
    { target := id
      centre := Fin.cons (((-(1 - (t : ℝ)) / 2 : ℝ) : ℂ))
        (Fin.cons ((((1 - (t : ℝ)) / 2 : ℝ) : ℂ)) 0)
      scale := Fin.cons (((1 + (t : ℝ)) / 2 : ℝ) : ℂ)
        (Fin.cons (((1 + (t : ℝ)) / 2 : ℝ) : ℂ) 1)
      scale_ne_zero := Fin.cases (Complex.ofReal_ne_zero.2 (by linarith [t.2.1]))
        (Fin.cases (Complex.ofReal_ne_zero.2 (by linarith [t.2.1])) fun _ => one_ne_zero)
      inside := by
        have := t.2.1; have := t.2.2
        refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) <;>
          simp only [Fin.cons_zero, Fin.cons_succ, Complex.norm_real, Real.norm_eq_abs]
        · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · simp
      separated := fun i j h ht => absurd ht h }
  target := id
  target_eq _ := rfl
  continuous_centre := continuous_pi (Fin.cases (by simp only [Fin.cons_zero]; fun_prop)
    (Fin.cases (by simp only [Fin.cons_succ, Fin.cons_zero]; fun_prop) fun i => by
      simp only [Fin.cons_succ]; exact continuous_const))
  continuous_scale := continuous_pi (Fin.cases (by simp only [Fin.cons_zero]; fun_prop)
    (Fin.cases (by simp only [Fin.cons_succ, Fin.cons_zero]; fun_prop) fun i => by
      simp only [Fin.cons_succ]; exact continuous_const))

/-- The growing halves start where the push of the left half ends. -/
theorem precomp_growHalves_zero (e : DiscEmbeddings o r) :
    ((growHalves r).config 0).precomp
      ((DiscConfiguration.relabel (swapFirst r)).precomp (I₀.join (r + 1) (I₀.join r e))) =
        I₀.halfPushStage 1 e :=
  DiscEmbeddings.ext fun i z => by
    revert i
    refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_)
    · refine congrArg (fun u => I₀.pushBy (1, I₀.disc.1 (0, u))) (Subtype.ext ?_)
      simp [growHalves, DiscConfiguration.toFun, DiscConfiguration.pair,
        DiscConfiguration.relabel]
    · refine Eq.trans (congrArg (fun u => I₀.disc.1 (0, u)) (Subtype.ext ?_))
        (I₀.pushBy_zero _).symm
      simp [growHalves, DiscConfiguration.toFun, DiscConfiguration.pair,
        DiscConfiguration.relabel]
    · refine congrArg (fun u => I₀.pushBy (1, I₀.pushBy (1, e.1 (i, u)))) (Subtype.ext ?_)
      simp [growHalves, DiscConfiguration.toFun, DiscConfiguration.pair,
        DiscConfiguration.relabel]

/-- The halves grow to the whole discs. -/
theorem precomp_growHalves_one (e : DiscEmbeddings o r) :
    ((growHalves r).config 1).precomp
      ((DiscConfiguration.relabel (swapFirst r)).precomp (I₀.join (r + 1) (I₀.join r e))) =
        (DiscConfiguration.relabel (swapFirst r)).precomp (I₀.join (r + 1) (I₀.join r e)) :=
  DiscEmbeddings.ext fun i z => by
    revert i
    refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_)
    · refine congrArg (fun u => I₀.pushBy (1, I₀.disc.1 (0, u))) (Subtype.ext ?_)
      simp [growHalves, DiscConfiguration.toFun, DiscConfiguration.relabel]
    · refine congrArg (fun u => I₀.disc.1 (0, u)) (Subtype.ext ?_)
      simp [growHalves, DiscConfiguration.toFun, DiscConfiguration.relabel]
    · refine congrArg (fun u => I₀.pushBy (1, I₀.pushBy (1, e.1 (i, u)))) (Subtype.ext ?_)
      simp [growHalves, DiscConfiguration.toFun, DiscConfiguration.relabel]

/-- The isotopy, beside a family pushed off the disc, from the two halves to the disc and its push:
all but the right half are pushed, then both halves grow. -/
def motionAt (e : DiscEmbeddings o r) : Path ((DiscConfiguration.pair r).precomp (I₀.join r e))
    ((DiscConfiguration.relabel (swapFirst r)).precomp (I₀.join (r + 1) (I₀.join r e))) :=
  (I₀.halfPushPath e).trans
    ((growHalves r).path _ (I₀.precomp_growHalves_zero e) (I₀.precomp_growHalves_one e))

/-- The isotopy from the two halves to the disc and its push, beside no discs. -/
def motion : Path ((DiscConfiguration.pair 0).precomp I₀.disc)
    ((DiscConfiguration.relabel (swapFirst 0)).precomp (I₀.join 1 I₀.disc)) :=
  have h : I₀.join 0 ((DiscConfiguration.drop 0).precomp I₀.disc) = I₀.disc :=
    DiscEmbeddings.ext fun i _ => Fin.cases rfl (fun i => i.elim0) i
  (I₀.motionAt ((DiscConfiguration.drop 0).precomp I₀.disc)).cast (by rw [h]) (by rw [h])

/-- Joining the marked disc commutes with renumbering. -/
theorem join_relabel (τ : Equiv.Perm (Fin r)) (e : DiscEmbeddings o r) :
    I₀.join r ((DiscConfiguration.relabel τ).precomp e) =
      (DiscConfiguration.relabel (fixFirst τ)).precomp (I₀.join r e) :=
  I₀.toJoining.join_relabel τ e

/-- Joining the marked disc commutes with splitting. -/
theorem join_pair (e : DiscEmbeddings o (r + 1)) :
    I₀.join (r + 2) ((DiscConfiguration.pair r).precomp e) =
      (DiscConfiguration.relabel (rotateThree r)).precomp ((DiscConfiguration.pair (r + 1)).precomp
        ((DiscConfiguration.relabel (swapFirst r)).precomp (I₀.join (r + 1) e))) :=
  I₀.toJoining.join_pair e

/-- Joining the marked disc commutes with forgetting. -/
theorem join_drop (e : DiscEmbeddings o (r + 1)) :
    I₀.join r ((DiscConfiguration.drop r).precomp e) =
      (DiscConfiguration.drop (r + 1)).precomp
        ((DiscConfiguration.relabel (swapFirst r)).precomp (I₀.join (r + 1) e)) :=
  I₀.toJoining.join_drop e

/-- The marked disc joined to no discs. -/
theorem join_zero_discs (e : DiscEmbeddings o 0) : I₀.join 0 e = I₀.disc :=
  DiscEmbeddings.ext fun i _ => by
    induction i using Fin.cases with
    | zero => rfl
    | succ i => exact i.elim0

end MarkedInterval

end Canon

end
