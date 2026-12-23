import Canon.Other.Proofs.FactorizationHomology.MarkedInterval
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Associativity.UnitSlides
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# The motion at the marked interval, in families

The motion of the two halves of the marked disc and the push off it depend continuously on the
family of discs beside them, so they commute with isotopies of it up to homotopy, and they commute
with renumbering, splitting and forgetting in the family.

## Main definitions

* `Canon.MarkedInterval.motionHomotopy`: the motions beside all families.
* `Canon.MarkedInterval.pushHomotopy`: the pushes of all families.
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace Canon

universe u

variable {M : Type u} [TopologicalSpace M] {o : SurfaceOrientation M}

/-- A motion of small discs moves all families continuously. -/
theorem DiscMotion.continuous_config_precomp {s r : ℕ} (m : DiscMotion s r) :
    Continuous fun z : I × DiscEmbeddings o r => (m.config z.1).precomp z.2 := by
  have : LocallyCompactSpace PlaneDisc := isOpen_ball.locallyCompactSpace
  refine continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
  exact (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).eval
    (m.continuous_toFun.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))

/-- A motion of small discs, as a homotopy of the maps of all families. -/
def DiscMotion.homotopy {s r : ℕ} (m : DiscMotion s r) : ContinuousMap.Homotopy
    (m.config 0).precomp ((m.config 1).precomp : C(DiscEmbeddings o r, DiscEmbeddings o s)) where
  toFun z := (m.config z.1).precomp z.2
  continuous_toFun := m.continuous_config_precomp
  map_zero_left _ := rfl
  map_one_left _ := rfl

namespace MarkedInterval

variable (I₀ : MarkedInterval o) (r : ℕ)

variable {r} in
/-- At the end both halves are grown to whole discs. -/
theorem growHalves_one (x : DiscEmbeddings o (r + 2)) :
    ((growHalves r).config 1).precomp x = x := by
  refine DiscEmbeddings.ext fun i z => congrArg x.1 (Prod.ext rfl (Subtype.ext ?_))
  revert i
  refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) <;> simp [growHalves, DiscConfiguration.toFun]

/-- The pushes of all families. -/
def pushHomotopy : ContinuousMap.Homotopy (ContinuousMap.id (DiscEmbeddings o r))
    ((DiscConfiguration.drop r).precomp.comp (I₀.join r)) where
  toFun z := I₀.pushStage z.1 z.2
  continuous_toFun := by
    have : LocallyCompactSpace PlaneDisc := isOpen_ball.locallyCompactSpace
    refine continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    exact I₀.pushBy.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).eval continuous_snd))
  map_zero_left e := DiscEmbeddings.ext fun _ _ => I₀.pushBy_zero _
  map_one_left e := (I₀.drop_join e).symm

theorem pushHomotopy_evalAt (e : DiscEmbeddings o r) :
    (I₀.pushHomotopy r).evalAt e = I₀.pushPath e :=
  Path.ext rfl

/-- The stages of the first part of the motion, beside all families. -/
def halfPushHomotopy : ContinuousMap.Homotopy
    ((DiscConfiguration.pair r).precomp.comp (I₀.join r))
    ((((growHalves r).config 0).precomp).comp
      ((DiscConfiguration.relabel (swapFirst r)).precomp.comp
        ((I₀.join (r + 1)).comp (I₀.join r)))) where
  toFun z := I₀.halfPushStage z.1 z.2
  continuous_toFun := by
    have : LocallyCompactSpace PlaneDisc := isOpen_ball.locallyCompactSpace
    refine continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    have h : Continuous fun p : (I × DiscEmbeddings o r) × (Fin (r + 2) × PlaneDisc) =>
        halfTime r p.1.1 p.2.1 := by
      have h' : Continuous fun p : Fin (r + 2) × I => halfTime r p.2 p.1 :=
        continuous_prod_of_discrete_left.2
          (Fin.cases continuous_id (Fin.cases continuous_const fun _ => continuous_id))
      exact h'.comp ((continuous_fst.comp continuous_snd).prodMk
        (continuous_fst.comp continuous_fst))
    exact I₀.pushBy.continuous.comp (h.prodMk
      ((continuous_subtype_val.comp (((DiscConfiguration.pair r).precomp.comp
        (I₀.join r)).continuous.comp (continuous_snd.comp continuous_fst))).eval continuous_snd))
  map_zero_left e := (I₀.halfPushPath e).source
  map_one_left e := DiscEmbeddings.ext fun i z => by
    revert i
    refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_)
    · refine congrArg (fun u => I₀.pushBy (1, I₀.disc.1 (0, u))) (Subtype.ext ?_)
      simp [growHalves, DiscConfiguration.toFun, DiscConfiguration.pair,
        DiscConfiguration.relabel]
    · refine (I₀.pushBy_zero _).trans (congrArg (fun u => I₀.disc.1 (0, u)) (Subtype.ext ?_))
      simp [growHalves, DiscConfiguration.toFun, DiscConfiguration.pair,
        DiscConfiguration.relabel]
    · refine congrArg (fun u => I₀.pushBy (1, I₀.pushBy (1, e.1 (i, u)))) (Subtype.ext ?_)
      simp [growHalves, DiscConfiguration.toFun, DiscConfiguration.pair,
        DiscConfiguration.relabel]

/-- The stages of the second part of the motion, beside all families. -/
def growHomotopy : ContinuousMap.Homotopy
    ((((growHalves r).config 0).precomp).comp
      ((DiscConfiguration.relabel (swapFirst r)).precomp.comp
        ((I₀.join (r + 1)).comp (I₀.join r))))
    ((DiscConfiguration.relabel (swapFirst r)).precomp.comp
      ((I₀.join (r + 1)).comp (I₀.join r))) :=
  (((growHalves r).homotopy (o := o)).compContinuousMap _).cast rfl
    (ContinuousMap.ext fun _ => growHalves_one _)

/-- The motions beside all families. -/
def motionHomotopy : ContinuousMap.Homotopy
    ((DiscConfiguration.pair r).precomp.comp (I₀.join r))
    ((DiscConfiguration.relabel (swapFirst r)).precomp.comp
      ((I₀.join (r + 1)).comp (I₀.join r))) :=
  (I₀.halfPushHomotopy r).trans (I₀.growHomotopy r)

theorem motionHomotopy_evalAt (e : DiscEmbeddings o r) :
    (I₀.motionHomotopy r).evalAt e = I₀.motionAt e := by
  refine Path.ext (funext fun t => ?_)
  show (I₀.motionHomotopy r) (t, e) = _
  rw [motionHomotopy, ContinuousMap.Homotopy.trans_apply, motionAt, Path.trans_apply]
  split_ifs <;> rfl

variable {r}

/-- The second stage of the motion: both halves grow. -/
abbrev growStage (t : I) (e : DiscEmbeddings o r) : DiscEmbeddings o (r + 2) :=
  ((growHalves r).config t).precomp
    ((DiscConfiguration.relabel (swapFirst r)).precomp (I₀.join (r + 1) (I₀.join r e)))

/-- The push commutes with every configuration. -/
theorem pushPath_precomp {s : ℕ} (c : DiscConfiguration s r) (e : DiscEmbeddings o r) (t : I) :
    I₀.pushPath (c.precomp e) t = c.precomp (I₀.pushPath e t) :=
  DiscEmbeddings.ext fun _ _ => rfl

/-- The first stage of the motion beside a renumbered family. -/
theorem halfPushStage_relabel (τ : Equiv.Perm (Fin r)) (e : DiscEmbeddings o r) (t : I) :
    I₀.halfPushStage t ((DiscConfiguration.relabel τ).precomp e) =
      (DiscConfiguration.relabel (fixFirst (fixFirst τ))).precomp (I₀.halfPushStage t e) := by
  refine DiscEmbeddings.ext fun i z => ?_
  revert i
  refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) <;>
    simp only [halfPushStage, halfTime, DiscConfiguration.precomp_apply, DiscConfiguration.toFun,
      DiscConfiguration.relabel, DiscConfiguration.pair, fixFirst, PushOffDisc.pushStage,
          ContinuousMap.comp_apply, ContinuousMap.curry_apply,
      PushOffDisc.join_zero, PushOffDisc.join_succ,
        Equiv.coe_fn_mk, ContinuousMap.coe_mk, Fin.cons_zero, Fin.cons_succ,
        Fin.cases_zero, Fin.cases_succ, id_eq, Pi.zero_apply, Pi.one_apply, zero_add, one_mul,
        Subtype.coe_eta]

/-- The first stage of the motion beside a split family. -/
theorem halfPushStage_pair (e : DiscEmbeddings o (r + 1)) (t : I) :
    I₀.halfPushStage t ((DiscConfiguration.pair r).precomp e) =
      (DiscConfiguration.relabel (rotateThree (r + 1) * fixFirst (rotateThree r))).precomp
        ((DiscConfiguration.pair (r + 2)).precomp
          ((DiscConfiguration.relabel (rotateThree r)).precomp (I₀.halfPushStage t e))) := by
  refine DiscEmbeddings.ext fun i z => ?_
  revert i
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => ?_))) <;>
    simp only [halfPushStage, halfTime, DiscConfiguration.precomp_apply, DiscConfiguration.toFun,
      DiscConfiguration.relabel, DiscConfiguration.pair, fixFirst, rotateThree,
      PushOffDisc.pushStage, ContinuousMap.comp_apply, ContinuousMap.curry_apply,
          PushOffDisc.join_zero, PushOffDisc.join_succ,
        Equiv.Perm.mul_apply, Equiv.coe_fn_mk, ContinuousMap.coe_mk, Fin.cons_zero, Fin.cons_succ,
        Fin.cases_zero, Fin.cases_succ, id_eq, Pi.zero_apply, Pi.one_apply, zero_add, one_mul,
        Subtype.coe_eta]

/-- The first stage of the motion beside a family with the first disc forgotten. -/
theorem halfPushStage_drop (e : DiscEmbeddings o (r + 1)) (t : I) :
    I₀.halfPushStage t ((DiscConfiguration.drop r).precomp e) =
      (DiscConfiguration.drop (r + 2)).precomp
        ((DiscConfiguration.relabel (rotateThree r)).precomp (I₀.halfPushStage t e)) := by
  refine DiscEmbeddings.ext fun i z => ?_
  revert i
  refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) <;>
    simp only [halfPushStage, halfTime, DiscConfiguration.precomp_apply, DiscConfiguration.toFun,
      DiscConfiguration.relabel, DiscConfiguration.pair, DiscConfiguration.drop, rotateThree,
      PushOffDisc.pushStage, ContinuousMap.comp_apply, ContinuousMap.curry_apply,
          PushOffDisc.join_zero, PushOffDisc.join_succ,
        Equiv.coe_fn_mk, ContinuousMap.coe_mk, Fin.cons_zero, Fin.cons_succ,
        Fin.cases_zero, Fin.cases_succ, id_eq, Pi.zero_apply, Pi.one_apply, zero_add, one_mul,
        Subtype.coe_eta]

/-- The second stage of the motion beside a renumbered family. -/
theorem growStage_relabel (τ : Equiv.Perm (Fin r)) (e : DiscEmbeddings o r) (t : I) :
    I₀.growStage t ((DiscConfiguration.relabel τ).precomp e) =
      (DiscConfiguration.relabel (fixFirst (fixFirst τ))).precomp
        (I₀.growStage t e) := by
  refine DiscEmbeddings.ext fun i z => ?_
  revert i
  refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) <;>
    simp only [growStage, growHalves, DiscConfiguration.precomp_apply, DiscConfiguration.toFun,
      DiscConfiguration.relabel, fixFirst, swapFirst, PushOffDisc.join_zero,
      PushOffDisc.join_succ,
      Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ,
      Fin.cases_zero, Fin.cases_succ, id_eq, Pi.zero_apply, Pi.one_apply, zero_add, one_mul,
      Subtype.coe_eta]

/-- The second stage of the motion beside a split family. -/
theorem growStage_pair (e : DiscEmbeddings o (r + 1)) (t : I) :
    I₀.growStage t ((DiscConfiguration.pair r).precomp e) =
      (DiscConfiguration.relabel (rotateThree (r + 1) * fixFirst (rotateThree r))).precomp
        ((DiscConfiguration.pair (r + 2)).precomp
          ((DiscConfiguration.relabel (rotateThree r)).precomp (I₀.growStage t e))) := by
  refine DiscEmbeddings.ext fun i z => ?_
  revert i
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => ?_))) <;>
    simp only [growStage, growHalves, DiscConfiguration.precomp_apply, DiscConfiguration.toFun,
      DiscConfiguration.relabel, DiscConfiguration.pair, fixFirst, rotateThree, swapFirst,
      PushOffDisc.join_zero, PushOffDisc.join_succ,
      Equiv.Perm.mul_apply, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ,
      Fin.cases_zero, Fin.cases_succ, id_eq, Pi.zero_apply, Pi.one_apply, zero_add, one_mul,
      Subtype.coe_eta]

/-- The second stage of the motion beside a family with the first disc forgotten. -/
theorem growStage_drop (e : DiscEmbeddings o (r + 1)) (t : I) :
    I₀.growStage t ((DiscConfiguration.drop r).precomp e) =
      (DiscConfiguration.drop (r + 2)).precomp
        ((DiscConfiguration.relabel (rotateThree r)).precomp (I₀.growStage t e)) := by
  refine DiscEmbeddings.ext fun i z => ?_
  revert i
  refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) <;>
    simp only [growStage, growHalves, DiscConfiguration.precomp_apply, DiscConfiguration.toFun,
      DiscConfiguration.relabel, DiscConfiguration.drop, rotateThree, swapFirst,
      PushOffDisc.join_zero, PushOffDisc.join_succ,
      Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ,
      Fin.cases_zero, Fin.cases_succ, id_eq, Pi.zero_apply, Pi.one_apply, zero_add, one_mul,
      Subtype.coe_eta]

/-- The motion beside a renumbered family. -/
theorem motionAt_relabel (τ : Equiv.Perm (Fin r)) (e : DiscEmbeddings o r) (t : I) :
    I₀.motionAt ((DiscConfiguration.relabel τ).precomp e) t =
      (DiscConfiguration.relabel (fixFirst (fixFirst τ))).precomp (I₀.motionAt e t) := by
  simp only [motionAt, Path.trans_apply]
  split_ifs
  · exact I₀.halfPushStage_relabel τ e _
  · exact I₀.growStage_relabel τ e _

/-- The motion beside a split family. -/
theorem motionAt_pair (e : DiscEmbeddings o (r + 1)) (t : I) :
    I₀.motionAt ((DiscConfiguration.pair r).precomp e) t =
      (DiscConfiguration.relabel (rotateThree (r + 1) * fixFirst (rotateThree r))).precomp
        ((DiscConfiguration.pair (r + 2)).precomp
          ((DiscConfiguration.relabel (rotateThree r)).precomp (I₀.motionAt e t))) := by
  simp only [motionAt, Path.trans_apply]
  split_ifs
  · exact I₀.halfPushStage_pair e _
  · exact I₀.growStage_pair e _

/-- The motion beside a family with the first disc forgotten. -/
theorem motionAt_drop (e : DiscEmbeddings o (r + 1)) (t : I) :
    I₀.motionAt ((DiscConfiguration.drop r).precomp e) t =
      (DiscConfiguration.drop (r + 2)).precomp
        ((DiscConfiguration.relabel (rotateThree r)).precomp (I₀.motionAt e t)) := by
  simp only [motionAt, Path.trans_apply]
  split_ifs
  · exact I₀.halfPushStage_drop e _
  · exact I₀.growStage_drop e _

end MarkedInterval

end Canon

end
