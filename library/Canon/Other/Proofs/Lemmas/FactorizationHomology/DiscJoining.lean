import Canon.Other.Proofs.FactorizationHomology.PushOffDisc
import Canon.Other.Proofs.FactorizationHomology.StandardConfigurations

/-!
# Joining a disc to families of discs

A disc of a surface is joined in front to the families of discs of a surface, the same or another,
carried beside it by a map: the marked disc and the push off it are one example, and a disc outside
an open subsurface with the inclusion is another. Joining commutes with renumbering, splitting and
forgetting.

## Main definitions

* `Canon.DiscJoining`: a disc and a map under which families of discs are carried beside it.
* `Canon.PushOffDisc.toJoining`: the joining of a marked disc with the push off it.
-/

noncomputable section

namespace Canon

universe u u'

variable {M : Type u} [TopologicalSpace M] {U : Type u'} [TopologicalSpace U]

/-- A disc of one surface and a map into it of a surface, along which every family of discs is
carried to a family which the disc precedes. -/
structure DiscJoining (o' : SurfaceOrientation U) (o : SurfaceOrientation M) where
  /-- The disc joined in front. -/
  disc : DiscEmbeddings o 1
  /-- The map carrying the discs. -/
  map : C(U, M)
  /-- The disc followed by a family carried along the map. -/
  join (r : ℕ) : C(DiscEmbeddings o' r, DiscEmbeddings o (r + 1))
  join_zero {r : ℕ} (e : DiscEmbeddings o' r) (z : PlaneDisc) :
    (join r e).1 (0, z) = disc.1 (0, z)
  join_succ {r : ℕ} (e : DiscEmbeddings o' r) (i : Fin r) (z : PlaneDisc) :
    (join r e).1 (i.succ, z) = map (e.1 (i, z))

/-- The marked disc, joined to families pushed off it. -/
abbrev PushOffDisc.toJoining {o : SurfaceOrientation M} (I₀ : PushOffDisc o) : DiscJoining o o where
  disc := I₀.disc
  map := I₀.push
  join := I₀.join
  join_zero := I₀.join_zero
  join_succ := I₀.join_succ

namespace DiscJoining

variable {o' : SurfaceOrientation U} {o : SurfaceOrientation M} (J : DiscJoining o' o) {r : ℕ}

/-- Joining commutes with renumbering. -/
theorem join_relabel (τ : Equiv.Perm (Fin r)) (e : DiscEmbeddings o' r) :
    J.join r ((DiscConfiguration.relabel τ).precomp e) =
      (DiscConfiguration.relabel (fixFirst τ)).precomp (J.join r e) := by
  refine DiscEmbeddings.ext fun i z => ?_
  induction i using Fin.cases with
  | zero =>
    simp [DiscConfiguration.precomp_apply, DiscConfiguration.toFun, DiscConfiguration.relabel,
      J.join_zero]
  | succ i =>
    simp [DiscConfiguration.precomp_apply, DiscConfiguration.toFun, DiscConfiguration.relabel,
      J.join_succ]

/-- Joining commutes with splitting. -/
theorem join_pair (e : DiscEmbeddings o' (r + 1)) :
    J.join (r + 2) ((DiscConfiguration.pair r).precomp e) =
      (DiscConfiguration.relabel (rotateThree r)).precomp ((DiscConfiguration.pair (r + 1)).precomp
        ((DiscConfiguration.relabel (swapFirst r)).precomp (J.join (r + 1) e))) := by
  refine DiscEmbeddings.ext fun i z => ?_
  revert i
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => ?_)) <;>
    simp only [DiscConfiguration.precomp_apply, DiscConfiguration.toFun, DiscConfiguration.relabel,
      DiscConfiguration.pair, rotateThree, swapFirst, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ,
      Fin.cases_zero, Fin.cases_succ, id_eq, Pi.zero_apply, Pi.one_apply, zero_add, one_mul,
      Subtype.coe_eta, J.join_zero, J.join_succ]

/-- Joining commutes with forgetting. -/
theorem join_drop (e : DiscEmbeddings o' (r + 1)) :
    J.join r ((DiscConfiguration.drop r).precomp e) =
      (DiscConfiguration.drop (r + 1)).precomp
        ((DiscConfiguration.relabel (swapFirst r)).precomp (J.join (r + 1) e)) := by
  refine DiscEmbeddings.ext fun i z => ?_
  revert i
  refine Fin.cases ?_ fun i => ?_ <;>
    simp only [DiscConfiguration.precomp_apply, DiscConfiguration.toFun, DiscConfiguration.relabel,
      DiscConfiguration.drop, swapFirst, Equiv.coe_fn_mk, Fin.cases_zero, Fin.cases_succ,
      Pi.zero_apply, Pi.one_apply, zero_add, one_mul, Subtype.coe_eta, J.join_zero, J.join_succ]

end DiscJoining

end Canon

end
