/-
The discs without marked point among the marked discs.
-/
import Canon.FactorizationHomology.MarkedPointSurface
import Canon.Lemmas.SharedLemmasB.SurfaceDiscs.Discs

/-!
# Discs without marked point

The marked discs `FactorizationHomology.Disk2MkdOp` are planes with or without a marked origin.  A
surface without marked points is a disjoint union of marked discs exactly when it is one of discs.
So the two categories of oriented discs, `FactorizationHomology.Disk2Op` among the surfaces and
`OrientedMfld.discOp` among the manifolds, are the parts of the marked discs without marked point.

## Main results

* `SharedLemmasB.SurfaceDiscs.disk2Op_eq_preimage`: the discs among the surfaces.
* `SharedLemmasB.SurfaceDiscs.discOp_eq_preimage_marked`: the discs among the manifolds.
-/

open CategoryTheory FactorizationHomology

universe u

namespace SharedLemmasB.SurfaceDiscs

/-- A surface without marked points is a disjoint union of marked discs exactly when it is a
disjoint union of discs. -/
theorem isDiskUnion_unmarked_iff (S : Surface.{u} false) :
    (MarkedPointSurface.unmarked S).IsDiskUnion ↔ S.IsDiskUnion false := by
  constructor
  · rintro ⟨k, P, φ, hP, hd, hc⟩
    have hP' (a : Fin k) : P a = MarkedPointSurface.plane := (hP a).resolve_right fun h => by
      have := φ a
      rw [h] at this
      exact absurd ((this.2 (ModelDisk.ofPlane 0)).2 (Finset.mem_singleton_self _))
        (Finset.notMem_empty _)
    obtain rfl : P = fun _ => MarkedPointSurface.plane := funext hP'
    exact ⟨k, fun _ => ∅, fun a => (φ a).1, fun _ => Finset.mem_singleton_self _, fun _ => trivial,
      hd, hc⟩
  · rintro ⟨k, σ, φ, hσ, -, hd, hc⟩
    obtain rfl : σ = fun _ => ∅ := funext fun a => Finset.mem_singleton.1 (hσ a)
    exact ⟨k, fun _ => MarkedPointSurface.plane,
      fun a => MarkedPointSurface.unmarkedFunctor.map (φ a), fun _ => Or.inl rfl, hd, hc⟩

/-- The discs among the oriented surfaces are the marked discs without marked point. -/
theorem disk2Op_eq_preimage :
    Disk2Op.{u} false false = (Disk2MkdOp.{u}).preimage Mkd2Op.unmarked := by
  ext Δ x
  refine forall_congr' fun v => ?_
  rw [← NatTrans.naturality_apply Mkd2Op.unmarked v.op x]
  exact forall_congr' fun i => (isDiskUnion_unmarked_iff _).symm

/-- The discs among the oriented manifolds of dimension two are the marked discs without marked
point. -/
theorem discOp_eq_preimage_marked : OrientedMfld.discOp 2 =
    (Disk2MkdOp.{0}).preimage (mfldOpToSurface ≫ Mkd2Op.unmarked) := by
  rw [discOp_eq_preimage, disk2Op_eq_preimage]
  rfl

end SharedLemmasB.SurfaceDiscs
