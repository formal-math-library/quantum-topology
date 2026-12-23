import Canon.Other.Proofs.FactorizationHomology.PunctureInterval
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.Cocone
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# The loop round a puncture beside all families of discs

The loops of the marked disc round a puncture are a homotopy from joining it to itself. So they
commute with isotopies of the other discs and, being the same on all of these, with renumbering,
splitting and forgetting: they are an automorphism of the shifted cocone.

## Main definitions

* `Canon.DiscEmbeddings.punctureLoopHomotopy`: the loop beside all families of discs.
* `Canon.DiscEmbeddings.shiftLoopHom`: the loop as an automorphism of a shifted cocone.
-/

open CategoryTheory MonoidalCategory
open Topology

noncomputable section

namespace Canon.DiscEmbeddings

universe w v u vE uE uS

variable {S : Type uS} [TopologicalSpace S] [T2Space S] {o : SurfaceOrientation S}
  (d : DiscEmbeddings o 1) {r : ℕ}

/-- The loop round the puncture beside every family of discs, as a homotopy from joining the marked
disc to itself. -/
def punctureLoopHomotopy (r : ℕ) :
    (d.punctureInterval.join r).Homotopy (d.punctureInterval.join r) where
  toFun p := d.punctureLoop p.2 p.1
  continuous_toFun := by
    have : LocallyCompactSpace PlaneDisc := Metric.isOpen_ball.locallyCompactSpace
    let P := DiscEmbeddings
      (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r
    refine continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    let pt : unitInterval × PlaneDisc → ({d.centrePoint}ᶜ : Set S) := fun p => ⟨d.coord.symm
      (-(1 / 4 * Complex.exp ((2 * Real.pi * (p.1 : ℝ) : ℝ) * Complex.I)) + 1 / 8 * (p.2 : ℂ)),
      d.coord_symm_ne_centrePoint
        (orbitPoint_mem (Complex.norm_exp_ofReal_mul_I _) p.2.2).1
        (orbitPoint_mem (Complex.norm_exp_ofReal_mul_I _) p.2.2).2⟩
    have h₀ : Continuous pt :=
      Continuous.subtype_mk (d.continuousOn_coord_symm.comp_continuous (by fun_prop)
        fun p => (orbitPoint_mem (Complex.norm_exp_ofReal_mul_I _) p.2.2).1) _
    have h : Continuous fun q : Fin (r + 1) × ((unitInterval × P) × PlaneDisc) =>
        (Fin.cases (pt (q.2.1.1, q.2.2))
          (fun i => d.punctureInterval.push (q.2.1.2.1 (i, q.2.2))) q.1 :
          ({d.centrePoint}ᶜ : Set S)) :=
      continuous_prod_of_discrete_left.2 <| Fin.cases
        (h₀.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)) fun i =>
        d.punctureInterval.push.continuous.comp (continuous_eval.comp
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
            (continuous_const.prodMk continuous_snd)))
    refine (h.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).congr ?_
    rintro ⟨⟨t, e⟩, i, z⟩
    induction i using Fin.cases with
    | zero => rfl
    | succ i => rfl
  map_zero_left e := (d.punctureLoop e).source
  map_one_left e := (d.punctureLoop e).target

variable (e : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r)

theorem evalAt_punctureLoopHomotopy :
    (d.punctureLoopHomotopy r).evalAt e = d.punctureLoop e :=
  Path.ext rfl

theorem punctureLoop_apply (t : unitInterval) :
    d.punctureLoop e t = (d.orbitDisc (Complex.exp ((2 * Real.pi * (t : ℝ) : ℝ) * Complex.I))
      (Complex.norm_exp_ofReal_mul_I _)).join r e :=
  rfl

theorem punctureLoop_relabel (τ : Equiv.Perm (Fin r)) (t : unitInterval) :
    d.punctureLoop ((DiscConfiguration.relabel τ).precomp e) t =
      (DiscConfiguration.relabel (fixFirst τ)).precomp (d.punctureLoop e t) := by
  rw [punctureLoop_apply, punctureLoop_apply]
  refine DiscEmbeddings.ext fun i z => ?_
  induction i using Fin.cases <;>
    simp [DiscConfiguration.precomp_apply, DiscConfiguration.toFun,
      DiscConfiguration.relabel, PushOffDisc.join_zero, PushOffDisc.join_succ]

theorem punctureLoop_pair (e : DiscEmbeddings
      (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) (r + 1))
    (t : unitInterval) :
    d.punctureLoop ((DiscConfiguration.pair r).precomp e) t =
      (DiscConfiguration.relabel (rotateThree r)).precomp ((DiscConfiguration.pair (r + 1)).precomp
        ((DiscConfiguration.relabel (swapFirst r)).precomp (d.punctureLoop e t))) := by
  rw [punctureLoop_apply, punctureLoop_apply]
  refine DiscEmbeddings.ext fun i z => ?_
  revert i
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => ?_)) <;>
    simp only [DiscConfiguration.precomp_apply, DiscConfiguration.toFun,
      DiscConfiguration.relabel, DiscConfiguration.pair, rotateThree, swapFirst,
      Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, Fin.cases_zero, Fin.cases_succ, id_eq,
      Pi.zero_apply, Pi.one_apply, zero_add, one_mul, Subtype.coe_eta, PushOffDisc.join_zero,
      PushOffDisc.join_succ]

theorem punctureLoop_drop (e : DiscEmbeddings
      (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) (r + 1))
    (t : unitInterval) :
    d.punctureLoop ((DiscConfiguration.drop r).precomp e) t =
      (DiscConfiguration.drop (r + 1)).precomp
        ((DiscConfiguration.relabel (swapFirst r)).precomp (d.punctureLoop e t)) := by
  rw [punctureLoop_apply, punctureLoop_apply]
  refine DiscEmbeddings.ext fun i z => ?_
  revert i
  refine Fin.cases ?_ fun i => ?_ <;>
    simp only [DiscConfiguration.precomp_apply, DiscConfiguration.toFun,
      DiscConfiguration.relabel, DiscConfiguration.drop, swapFirst,
      Equiv.coe_fn_mk, Fin.cases_zero, Fin.cases_succ, Pi.zero_apply, Pi.one_apply, zero_add,
      one_mul, Subtype.coe_eta, PushOffDisc.join_zero, PushOffDisc.join_succ]

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  (σ : DiscCocone k A E (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl))

/-- The transport along the loop, natural in the family of discs. -/
def loopTransport (r : ℕ) :
    FundamentalGroupoid.map (d.punctureInterval.join r) ⋙ σ.value (r + 1) ≅
      FundamentalGroupoid.map (d.punctureInterval.join r) ⋙ σ.value (r + 1) :=
  NatIso.ofComponents (fun e => (σ.value (r + 1)).mapIso
      (asIso (X := FundamentalGroupoid.mk (d.punctureInterval.join r e.as))
        (Y := FundamentalGroupoid.mk (d.punctureInterval.join r e.as))
        (Path.Homotopic.Quotient.mk (d.punctureLoop e.as))))
    fun {e e'} p => by
      induction p using Quotient.inductionOn with
      | _ p =>
        refine ((σ.value (r + 1)).map_comp _ _).symm.trans
          ((congrArg (σ.value (r + 1)).map ?_).trans
          ((σ.value (r + 1)).map_comp _ _))
        refine Quotient.sound ?_
        show Path.Homotopic _ _
        have h := Path.Homotopic.map_trans_evalAt (d.punctureLoopHomotopy r) p
        rw [evalAt_punctureLoopHomotopy, evalAt_punctureLoopHomotopy] at h
        exact h

/-- The loop of the marked disc labelled by `a`, as an automorphism of the shifted cocone. -/
def shiftLoopHom (a : A) :
    (d.punctureInterval.toJoining.shiftCocone σ a).Hom
        (d.punctureInterval.toJoining.shiftCocone σ a) where
  iso r := Functor.isoWhiskerRight (d.loopTransport σ r)
    ((Functor.whiskeringLeft _ _ E).obj ((DiscTuple.prepend A r).obj a))
  relabel_comm {r} τ := by
    ext e X
    exact (congrArg Iso.hom (σ.transport_move (fixFirst τ) (d.punctureLoop e.as)
      (d.punctureLoop ((DiscConfiguration.relabel τ).precomp e.as))
      (d.punctureLoop_relabel e.as τ) (d.punctureInterval.join_relabel τ e.as)
      (d.punctureInterval.join_relabel τ e.as) (DiscTuple.cons_fixFirst A a τ X))).symm
  fuse_comm r := by
    ext e X
    exact (congrArg Iso.hom (DiscJoining.transport_shiftFuseAt d.punctureInterval.toJoining σ a
      (d.punctureLoop e.as) (d.punctureLoop ((DiscConfiguration.pair r).precomp e.as))
      (d.punctureLoop_pair e.as) X)).symm
  unit_comm r := by
    ext e X
    exact (congrArg Iso.hom (DiscJoining.transport_shiftUnitAt d.punctureInterval.toJoining σ a
      (d.punctureLoop e.as) (d.punctureLoop ((DiscConfiguration.drop r).precomp e.as))
      (d.punctureLoop_drop e.as) X)).symm

end Canon.DiscEmbeddings

end
