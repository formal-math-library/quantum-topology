import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Riemannian.Surgery.Existence.History
import Canon.Published3.RicciFlow.WithSurgery

/-!
# Histories of Ricci flows with surgery

A history is a sequence of Ricci flows on closed orientable three-manifolds, with an identification
of an open part of each manifold with an open part of the one before. If these identifications are
smooth isometries, the history is a Ricci flow with surgery in the official sense.

## Main results

* `Published3.Links.WithSurgery.ofStage`, `ofSurgery`, `ofHistory`: the official stage, surgery and
  Ricci flow with surgery.
* `Published3.Links.WithSurgery.isHistory_of_isBubblingOff`: solutions by bubbling-off are such
  histories.
* `Published3.Links.WithSurgery.forallTimes_iff`: conditions on all times.
-/

open scoped Manifold ContDiff Topology
open Set Riemannian.Surgery

noncomputable section

namespace Published3.Links.WithSurgery

universe u

variable {A B S : Stage.{u}}

/-- The official stage. -/
def ofStage (S : Stage.{u}) : RicciFlow.Stage.{u} where
  carrier := S.space.carrier
  start := S.start
  finish := S.finish
  metric := S.metric
  isRicciFlowOn := S.flow

/-- The identification of a part of the manifold `B` with a part of the previous manifold `A` is a
smooth isometry, and `B` begins when `A` ends. -/
structure IsIsometry (A B : Stage.{u})
    (old : OpenPartialHomeomorph B.space.carrier A.space.carrier) : Prop where
  /-- The new stage starts when the old one ends. -/
  time_eq : B.start = A.finish
  /-- The identification is smooth. -/
  contMDiffOn_old : ContMDiffOn (𝓡 3) (𝓡 3) ∞ old old.source
  /-- So is its inverse. -/
  contMDiffOn_old_symm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ old.symm old.target
  /-- It is an isometry. -/
  isometry : ∀ x ∈ old.source, ∀ v w, (A.metric A.finish).inner (old x)
    (mfderiv (𝓡 3) (𝓡 3) old x v) (mfderiv (𝓡 3) (𝓡 3) old x w) = (B.metric B.start).inner x v w

variable {old : OpenPartialHomeomorph B.space.carrier A.space.carrier}

/-- The inverse of the identification is an isometry as well. -/
theorem IsIsometry.inner_symm (h : IsIsometry A B old) {x : A.space.carrier} (hx : x ∈ old.target)
    (v w : TangentSpace (𝓡 3) x) :
    (B.metric B.start).inner (old.symm x) (mfderiv (𝓡 3) (𝓡 3) old.symm x v)
      (mfderiv (𝓡 3) (𝓡 3) old.symm x w) = (A.metric A.finish).inner x v w := by
  have h1 : MDifferentiableAt (𝓡 3) (𝓡 3) old.symm x :=
    (h.contMDiffOn_old_symm.contMDiffAt (old.open_target.mem_nhds hx)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 3) (𝓡 3) old (old.symm x) :=
    (h.contMDiffOn_old.contMDiffAt (old.open_source.mem_nhds (old.map_target hx))
      ).mdifferentiableAt (by simp)
  have h3 : mfderiv (𝓡 3) (𝓡 3) (old ∘ old.symm) x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (Filter.EventuallyEq.mfderiv_eq (f := id) (Filter.eventually_of_mem
      (old.open_target.mem_nhds hx) fun z hz => old.right_inv hz)).trans mfderiv_id
  have h4 : ∀ z, z = x → ∀ a b : EuclideanSpace ℝ (Fin 3),
      (A.metric A.finish).inner z a b = (A.metric A.finish).inner x a b := by
    rintro _ rfl a b
    rfl
  rw [← h.isometry _ (old.map_target hx), ← mfderiv_comp_apply x h2 h1,
    ← mfderiv_comp_apply x h2 h1, h3]
  exact h4 _ (old.right_inv hx) v w

/-- The same for the tangent vectors of an open subset. -/
theorem IsIsometry.inner_symm_val (h : IsIsometry A B old)
    (U : TopologicalSpace.Opens A.space.carrier) (hU : ∀ x ∈ U, x ∈ old.target) (x : U)
    (v w : TangentSpace (𝓡 3) x) :
    (B.metric B.start).inner (old.symm x) (mfderiv (𝓡 3) (𝓡 3) (fun y : U => old.symm y) x v)
      (mfderiv (𝓡 3) (𝓡 3) (fun y : U => old.symm y) x w) =
    (A.metric A.finish).inner x (mfderiv (𝓡 3) (𝓡 3) Subtype.val x v)
      (mfderiv (𝓡 3) (𝓡 3) Subtype.val x w) := by
  have h1 : MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : U → A.space.carrier) x :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have h2 : MDifferentiableAt (𝓡 3) (𝓡 3) old.symm x.1 := (h.contMDiffOn_old_symm.contMDiffAt
    (old.open_target.mem_nhds (hU _ x.2))).mdifferentiableAt (by simp)
  rw [← h.inner_symm (hU _ x.2), ← mfderiv_comp_apply x h2 h1, ← mfderiv_comp_apply x h2 h1]
  rfl

/-- The official surgery. -/
def ofSurgery (old : OpenPartialHomeomorph B.space.carrier A.space.carrier)
    (h : IsIsometry A B old) : RicciFlow.Surgery (ofStage A) (ofStage B) where
  finish_eq_start := h.time_eq.symm
  kept := ⟨old.target, old.open_target⟩
  embed x := old.symm x.1
  isOpenEmbedding_embed := old.symm.isOpenEmbedding_restrict
  contMDiff_embed := h.contMDiffOn_old_symm.comp_contMDiff contMDiff_subtype_val fun x => x.2
  inner_embed := h.inner_symm_val ⟨old.target, old.open_target⟩ fun _ hx => hx

/-- Each identification of the history is a smooth isometry at the time at which the one stage ends
and the next one begins. -/
def IsHistory : {S : Stage.{u}} → History S → Prop
  | _, .start _ => True
  | _, .surgery (A := A) H B old => IsHistory H ∧ IsIsometry A B old

/-- Solutions by bubbling-off are such histories. -/
theorem isHistory_of_isBubblingOff {P : SurgeryParams} :
    {S : Stage.{u}} → (H : History S) → H.IsBubblingOff P → IsHistory H
  | _, .start _, _ => trivial
  | _, .surgery H _ _, h => ⟨isHistory_of_isBubblingOff H h.1, h.2.1.time_eq,
      h.2.1.contMDiffOn_old, h.2.1.contMDiffOn_old_symm, h.2.1.isometry⟩

/-- **The official Ricci flow with surgery.** -/
def ofHistory : {S : Stage.{u}} → (H : History S) → IsHistory H → RicciFlow.WithSurgery (ofStage S)
  | _, .start S, _ => .smooth (ofStage S)
  | _, .surgery H _ old, h => .surgery (ofHistory H h.1) (ofSurgery old h.2)

/-- **Conditions on all times** of a history. -/
theorem forallTimes_iff {p : Stage.{u} → ℝ → Prop} {q : RicciFlow.Stage.{u} → ℝ → Prop}
    (hpq : ∀ S t, p S t ↔ q (ofStage S) t) : {S : Stage.{u}} → (H : History S) → (h : IsHistory H) →
    (H.ForallTimes p ↔ ∀ G ∈ (ofHistory H h).parts, ∀ t ∈ Icc G.1.start G.1.finish, q G.1 t)
  | _, .start S, _ => by
    simp only [History.ForallTimes, ofHistory, RicciFlow.WithSurgery.parts, List.mem_singleton,
      forall_eq, hpq]
    rfl
  | _, .surgery H B _, h => by
    simp only [History.ForallTimes, ofHistory, RicciFlow.WithSurgery.parts, List.forall_mem_cons,
      hpq, forallTimes_iff hpq H h.1]
    exact and_comm

end Published3.Links.WithSurgery
