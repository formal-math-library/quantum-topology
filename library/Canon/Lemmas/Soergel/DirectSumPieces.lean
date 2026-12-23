import Canon.Lemmas.Soergel.Internal

/-!
# The summands of a direct sum as internal pieces

The images of the summands of a direct sum of modules decompose it internally.
-/

namespace Soergel

namespace Internal

open DirectSum

/-- A direct sum of modules is the internal direct sum of the images of its summands. -/
theorem isInternal_range_lof {k : Type} [CommRing k] {ι : Type} [DecidableEq ι] (V : ι → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] :
    DirectSum.IsInternal (fun i => LinearMap.range (DirectSum.lof k ι V i)) := by
  refine isInternal_of_proj _ (eq_top_iff.mpr fun x _ => ?_)
    (fun i => DirectSum.lof k ι V i ∘ₗ DirectSum.component k ι V i) ?_ ?_
  · induction x using DirectSum.induction_on with
    | zero => exact zero_mem _
    | of i v => exact Submodule.mem_iSup_of_mem i ⟨v, rfl⟩
    | add x y hx hy => exact add_mem (hx Submodule.mem_top) (hy Submodule.mem_top)
  · rintro i _ ⟨v, rfl⟩
    simp
  · rintro i j hij _ ⟨v, rfl⟩
    rw [LinearMap.comp_apply, DirectSum.component.of, dif_neg (Ne.symm hij), map_zero]

/-- The inclusion of a summand of a direct sum of modules is injective. -/
theorem lof_injective {k : Type} [CommRing k] {ι : Type} [DecidableEq ι] (V : ι → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] (i : ι) :
    Function.Injective (DirectSum.lof k ι V i) :=
  fun _ _ h => DFinsupp.single_injective h

end Internal

end Soergel
