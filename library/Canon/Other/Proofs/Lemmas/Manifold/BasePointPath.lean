import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Change of base point along paths

The isomorphisms of fundamental groups given by paths are functorial in the path and in the
space, and a loop acts by conjugation.
-/

noncomputable section

open CategoryTheory

namespace Canon

open FundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {a b c : X}

theorem equivOfPath_trans (p : Path a b) (q : Path b c) (g : FundamentalGroup X a) :
    fundamentalGroupMulEquivOfPath (p.trans q) g =
      fundamentalGroupMulEquivOfPath q (fundamentalGroupMulEquivOfPath p g) := by
  refine Eq.trans ?_ (Iso.trans_conj _ _ g)
  exact congrArg (fun e => Iso.conj e g) (Iso.ext rfl)

theorem equivOfPath_refl (g : FundamentalGroup X a) :
    fundamentalGroupMulEquivOfPath (Path.refl a) g = g :=
  (congrArg (fun e => Iso.conj e g) (Iso.ext rfl :
      (Groupoid.isoEquivHom _ _).symm
          (show FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk a from ⟦Path.refl a⟧) =
        Iso.refl (FundamentalGroupoid.mk a))).trans
    (Iso.refl_conj (X := FundamentalGroupoid.mk a) g)

theorem equivOfPath_symm (p : Path a b) (g : FundamentalGroup X b) :
    fundamentalGroupMulEquivOfPath p.symm g = (fundamentalGroupMulEquivOfPath p).symm g := by
  refine (MulEquiv.eq_symm_apply _).2 ?_
  refine Eq.trans ?_ (Iso.self_symm_conj ((Groupoid.isoEquivHom
    (FundamentalGroupoid.mk a) (FundamentalGroupoid.mk b)).symm ⟦p⟧) g)
  exact congrArg (fundamentalGroupMulEquivOfPath p)
    (congrArg (fun e => Iso.conj e g) (Iso.ext rfl))

theorem equivOfPath_loop (p : Path a a) (g : FundamentalGroup X a) :
    fundamentalGroupMulEquivOfPath p g = fromPath ⟦p⟧ * g * (fromPath ⟦p⟧)⁻¹ := by
  induction g using Quotient.inductionOn with | _ q
  rfl

theorem exists_loop (g : FundamentalGroup X a) : ∃ p : Path a a, fromPath ⟦p⟧ = g :=
  Quotient.inductionOn g fun p => ⟨p, rfl⟩

theorem map_equivOfPath (f : C(X, Y)) (p : Path a b) (g : FundamentalGroup X a) :
    FundamentalGroup.map f b (fundamentalGroupMulEquivOfPath p g) =
      fundamentalGroupMulEquivOfPath (p.map f.continuous) (FundamentalGroup.map f a g) := by
  refine Eq.trans ?_ (congrArg (fun e => Iso.conj e _) (Iso.ext rfl))
  exact (FundamentalGroupoid.map f).map_conj _ g

theorem fundamentalGroup_map_comp {Z : Type*} [TopologicalSpace Z] (h : C(Y, Z)) (f : C(X, Y))
    (g : FundamentalGroup X a) :
    FundamentalGroup.map (h.comp f) a g =
      FundamentalGroup.map h (f a) (FundamentalGroup.map f a g) := by
  induction g using Quotient.inductionOn with | _ q
  rfl

theorem fundamentalGroup_map_id (g : FundamentalGroup X a) :
    FundamentalGroup.map (ContinuousMap.id X) a g = g := by
  induction g using Quotient.inductionOn with | _ q
  rfl

end Canon

end
