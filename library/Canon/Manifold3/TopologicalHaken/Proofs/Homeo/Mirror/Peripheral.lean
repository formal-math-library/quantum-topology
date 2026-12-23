/-
Isomorphisms of doubles and the peripheral classes of the spaces doubled.
-/
import Canon.Lemmas.FundamentalGroup.PeripheralIso
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Mirror.FoldKernel
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Mirror.Reflection

/-!
# From the double back to the space with its seam

The fold is surjective on fundamental groups, and it carries the twisted centraliser of a
crossing onto the peripheral subgroup of the seam.

## Main results

* `LowDimensionalTopology.Doubling.map_fold_crossingStabiliser`: the image of a twisted centraliser.
-/

noncomputable section

open Set Topology
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology

namespace Doubling

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] (D : Doubling X M) (a₀ : D.seam)

/-- The twisted centraliser of an element. -/
def crossingStabiliser (c : FundamentalGroup M (D.base a₀)) :
    Subgroup (FundamentalGroup M (D.base a₀)) where
  carrier := {g | g * c = c * D.flipHom a₀ g}
  mul_mem' {g h} (hg : _ = _) (hh : _ = _) := by
    show _ = _
    rw [map_mul, mul_assoc, hh, ← mul_assoc, hg, mul_assoc]
  one_mem' := show _ = _ by rw [map_one, one_mul, mul_one]
  inv_mem' {g} (hg : _ = _) := by
    show _ = _
    rw [map_inv, eq_mul_inv_iff_mul_eq, mul_assoc, ← hg, inv_mul_cancel_left]

/-- The fold is onto on fundamental groups. -/
theorem surjective_map_fold : Function.Surjective (FundamentalGroup.map D.fold (D.base a₀)) := by
  intro g
  induction g using Path.Homotopic.Quotient.ind with | mk l => ?_
  refine ⟨FundamentalGroup.fromPath (qmk ((l.map (D.copy false).continuous).cast
    (D.base_eq a₀ false) (D.base_eq a₀ false))), ?_⟩
  exact congrArg qmk (Path.ext (funext fun t => D.fold_copy false (l t)))

variable {D a₀} {C : Canon.TwoSidedCut M}

/-- **The fold carries the twisted centraliser of a crossing onto a peripheral subgroup.** -/
theorem map_fold_crossingStabiliser [T2Space M] [PathConnectedSpace M]
    [LocallyPathConnectedSpace M] (hC : D.IsFlipCut a₀ C) {a : D.seam}
    (p : Quotient (D.base a₀) (D.copy false a)) (γ : Path (a : X) (D.fold (D.base a₀)))
    (hp : (p.map D.fold).cast rfl (D.fold_copy false a).symm = (qmk γ).symm) :
    (D.crossingStabiliser a₀ (D.crossing a₀ p)).map (FundamentalGroup.map D.fold (D.base a₀)) =
      FundamentalGroup.peripheralSubgroupB D.seam a γ := by
  have hfold : ∀ l : Path (D.copy false a) (D.copy false a),
      FundamentalGroup.map D.fold (D.base a₀)
        (FundamentalGroup.fromPath (p.trans ((qmk l).trans p.symm))) =
      FundamentalGroup.fromPath ((qmk γ).symm.trans
        ((qmk ((l.map D.fold.continuous).cast (D.fold_copy false a).symm
          (D.fold_copy false a).symm)).trans (qmk γ))) := fun l => by
    show FundamentalGroup.fromPath ((p.trans ((qmk l).trans p.symm)).map D.fold) = _
    refine congrArg FundamentalGroup.fromPath ?_
    rw [map_trans_quotient, map_trans_quotient, map_symm_quotient,
      ← Path.Homotopic.Quotient.cast_rfl_rfl (Quotient.trans (p.map D.fold) _),
      trans_cast rfl (D.fold_copy false a).symm rfl,
      trans_cast (D.fold_copy false a).symm (D.fold_copy false a).symm rfl, ← symm_cast, hp,
      Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_map]
    congr 2
    rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]
  ext h
  rw [Subgroup.mem_map, FundamentalGroup.mem_peripheralSubgroup_iff_exists_loop]
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨l, hl, hg'⟩ := (hC.mul_crossing_eq_iff p g).1 hg
    have hl' : ∀ t, D.fold (l t) ∈ D.seam := fun t => by
      obtain ⟨x, hx, he⟩ : l t ∈ D.copy false '' D.seam := hC.surface_eq ▸ hl t
      rw [← he, D.fold_copy]
      exact hx
    let m : Path a a := ⟨⟨fun t => ⟨D.fold (l t), hl' t⟩, by fun_prop⟩,
      Subtype.ext (by simp [D.fold_copy]), Subtype.ext (by simp [D.fold_copy])⟩
    refine ⟨m, ?_⟩
    rw [show g = FundamentalGroup.fromPath (p.trans ((qmk l).trans p.symm)) from hg', hfold]
    simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
    rfl
  · rintro ⟨m, rfl⟩
    let l : Path (D.copy false a) (D.copy false a) :=
      (m.map continuous_subtype_val).map (D.copy false).continuous
    refine ⟨FundamentalGroup.fromPath (p.trans ((qmk l).trans p.symm)),
      (hC.mul_crossing_eq_iff p _).2 ⟨l, fun t => hC.surface_eq ▸ mem_image_of_mem _ (m t).2, rfl⟩,
      ?_⟩
    rw [hfold]
    simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
    congr 2
    refine Path.ext (funext fun t => ?_)
    simp [l, Path.trans_apply, D.fold_copy]

/-- Each path class to the seam has a folded path. -/
theorem exists_folded {a : D.seam} (p : Quotient (D.base a₀) (D.copy false a)) :
    ∃ γ : Path (a : X) (D.fold (D.base a₀)),
      (p.map D.fold).cast rfl (D.fold_copy false a).symm = (qmk γ).symm := by
  induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
  refine ⟨((p.map D.fold.continuous).cast rfl (D.fold_copy false a).symm).symm, ?_⟩
  rw [← Path.Homotopic.Quotient.mk_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_cast,
    Path.Homotopic.Quotient.mk_map]

variable {Y N : Type*} [TopologicalSpace Y] [TopologicalSpace N] {E : Doubling Y N} {b₀ : E.seam}
  {C' : Canon.TwoSidedCut N}

variable [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]
  [T2Space N] [PathConnectedSpace N] [LocallyPathConnectedSpace N]

end Doubling

end LowDimensionalTopology

end
