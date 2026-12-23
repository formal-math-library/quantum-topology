/-
The space of a framed flow category is a CW complex.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.CWComplex
import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.Realization

/-!
# The CW complex of a framed flow category

The space that Cohen, Jones and Segal build from a framed flow category is a CW complex relative to
its base point.  It has one cell for every object.

* `StatementNotions.FlowFraming.exists_relCWComplex`.
-/

universe v u

open CategoryTheory Set Topology

namespace StatementNotions.FlowFraming

/-- **The CW complex of a framed flow category.**  Relative to the base point the space of a framed
flow category is a CW complex whose cells are the images of the boxes of the objects.  The dimension
of the cell of an object of level `m` is `m + d₀ + ⋯ + d_{N-1}`. -/
theorem exists_relCWComplex {C : Type u} [Category.{v} C] [∀ x y : C, TopologicalSpace (x ⟶ y)]
    {g : C → ℕ} {N : ℕ} {d : Fin N → ℕ} (I : FlowFraming C g d) (T : I.Thickening) :
    ∃ W : RelCWComplex
        (univ : Set (flowRealization g I.immersion I.frame T.radius T.bound).right)
        {(flowRealization g I.immersion I.frame T.radius T.bound).pt},
      ∀ n, ∃ e : W.cell n ≃ {x : C // g x + ∑ i, d i = n}, ∀ c, W.closedCell n c =
        range (flowPoint g I.immersion I.frame T.radius T.bound (e c)) := by
  have := I.finite
  have hc (x : C) : Fintype.card (KhovanovFlow.BoxCoordinate d (g x)) = g x + ∑ i, d i := by
    simp [Fintype.card_subtype, Fin.card_filter_val_lt, I.level_le x]
  let i (x : C) := Fintype.equivFinOfCardEq (hc x)
  let e (x : C) : (Fin (g x + ∑ i, d i) → unitInterval) ≃ₜ T.cell (g x) :=
    (Homeomorph.piCongrLeft (Y := fun _ => unitInterval) (i x)).symm.trans
      (KhovanovFlow.cellHomeomorph T (g x))
  refine ⟨(KhovanovFlow.isCellular_realization T).relCWComplex e fun x s => ?_, fun n =>
    ⟨Equiv.refl _, fun x => KhovanovFlow.IsCellular.cubeMap_image (q := T.point) (e := e) x⟩⟩
  exact not_not.trans ((KhovanovFlow.boxPoint_mem_interior_iff T.bound_pos T.radius_pos _ _).trans
    ((i x).forall_congr_right (q := fun j => s j ≠ 0 ∧ s j ≠ 1)))

end StatementNotions.FlowFraming
