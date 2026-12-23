import Canon.Lemmas.Links3.Proofs.QuantumGroup.WeightRep
import Canon.Other.Proofs.QuantumGroup.WeightRepresentation.DualRepresentation
import Canon.Published3.QuantumGroup.WeightRepDual

/-!
# The duals of weight representations

The duals of the proofs are the official duals: the same functionals with the same weights and the
same operators. The official dual on the other side is given by the transposes of the operators
`-K_i⁻¹ E_i` and `-F_i K_i`; in the proofs it is the dual with its operators multiplied by
constants.

## Main results

* `dualWeight_ofCanon`, `dualE_ofCanon`, `dualF_ofCanon`: the weight spaces and the operators.
* `ofCanon_dual`, `ofCanon_rescale`, `ofCanon_leftDual`: the representations.
-/

noncomputable section

universe u

namespace Published3.Links.WeightRep

open RootDatum Published3.QuantumGroup

variable {I X : Type*} [AddCommGroup X] {D : Canon.CartanDatum I} {R : Canon.RootDatum D X}
  {S : Type u} [CommRing S] {q : Sˣ} (V : Canon.WeightRepresentation R q)

instance finite_ofCanon : Module.Finite S (ofCanon V).V := V.finite

/-- The values of the coweight `d_i h_i`. -/
theorem zpow_coroot (i : I) (x : X) :
    q ^ (D.d i • coroot R i) x = Canon.WeightRepresentation.KValue R q i x := by
  rw [Canon.WeightRepresentation.KValue, ← zpow_natCast, ← zpow_mul]
  simp [coroot]

/-- The element `K_i` is the one of the coweight `d_i h_i`. -/
theorem K_ofCanon (i : I) : (ofCanon V).K (D.d i • coroot R i) = V.K i :=
  (ofCanon V).linearMap_ext fun x v hv => by
    have h := (ofCanon V).K_apply (D.d i • coroot R i) hv
    rw [zpow_coroot] at h
    exact h.trans (V.K_apply i hv).symm

/-- The element `K_i⁻¹` is the one of the coweight `-d_i h_i`. -/
theorem K_neg_ofCanon (i : I) : (ofCanon V).K (-(D.d i • coroot R i)) = V.Kinv i :=
  (ofCanon V).linearMap_ext fun x v hv => by
    have h := (ofCanon V).K_apply (-(D.d i • coroot R i)) hv
    rw [AddMonoidHom.neg_apply, zpow_neg, zpow_coroot] at h
    exact h.trans (V.Kinv_apply i hv).symm

/-- **Weights of functionals.** -/
theorem dualWeight_ofCanon (x : X) : (ofCanon V).dualWeight x = V.dualWeightSpace x :=
  Submodule.ext fun _ => WeightRep.mem_dualWeight.trans V.mem_dualWeightSpace.symm

/-- **The operator of `E_i` on functionals.** -/
theorem dualE_ofCanon (i : I) : (ofCanon V).dualE i = V.dualE i :=
  congrArg (fun k : Module.End S V.space => (-(V.E i * k)).dualMap) (K_neg_ofCanon V i)

/-- **The operator of `F_i` on functionals.** -/
theorem dualF_ofCanon (i : I) : (ofCanon V).dualF i = V.dualF i :=
  congrArg (fun k : Module.End S V.space => (-(k * V.F i)).dualMap) (K_ofCanon V i)

/-- Weight representations on the same module with the same weight spaces and operators are
equal. -/
theorem mk_eq_mk {M : Type u} [AddCommGroup M] [Module S M] {w w' : X → Submodule S M}
    {E E' F F' : I → Module.End S M} (hw : w = w') (hE : E = E') (hF : F = F')
    {h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₁' h₂' h₃' h₄' h₅' h₆' h₇' h₈'} :
    (⟨M, w, h₁, h₂, E, F, h₃, h₄, h₅, h₆, h₇, h₈⟩ : WeightRep (coroot_root R) S q) =
      ⟨M, w', h₁', h₂', E', F', h₃', h₄', h₅', h₆', h₇', h₈'⟩ := by
  subst hw hE hF
  rfl

/-- **The dual** of a weight representation. -/
theorem ofCanon_dual : ofCanon V.dual = (ofCanon V).dual :=
  mk_eq_mk (funext fun x => (dualWeight_ofCanon V x).symm)
    (funext fun i => (dualE_ofCanon V i).symm) (funext fun i => (dualF_ofCanon V i).symm)

/-- **The rescaling** of a weight representation. -/
theorem ofCanon_rescale (c : I → Sˣ) : ofCanon (V.rescale c) = (ofCanon V).rescale c :=
  rfl

/-- The constants that turn the dual into the dual on the other side. -/
theorem zpow_neg_coroot_root (i : I) :
    q ^ (-(D.d i • coroot R i)) (R.root i) = (q ^ D.d i) ^ (-D.a i i) := by
  rw [AddMonoidHom.neg_apply, zpow_neg, zpow_coroot, Canon.WeightRepresentation.KValue_root,
    zpow_neg]

/-- **The dual on the other side** of a weight representation. -/
theorem ofCanon_leftDual : ofCanon V.leftDual = (ofCanon V).leftDual := by
  refine mk_eq_mk (funext fun x => (dualWeight_ofCanon V x).symm) (funext fun i => ?_)
    (funext fun i => ?_)
  · have h := (ofCanon V).dualMap_neg_K_mul_E i
    rw [dualE_ofCanon] at h
    refine Eq.trans ?_ h.symm
    exact congrArg (fun u : Sˣ => (u : S) • V.dualE i) (zpow_neg_coroot_root i).symm
  · have h := (ofCanon V).dualMap_neg_F_mul_K i
    rw [dualF_ofCanon] at h
    refine Eq.trans ?_ h.symm
    exact congrArg (fun u : Sˣ => ((u⁻¹ : Sˣ) : S) • V.dualF i) (zpow_neg_coroot_root i).symm

end Published3.Links.WeightRep
