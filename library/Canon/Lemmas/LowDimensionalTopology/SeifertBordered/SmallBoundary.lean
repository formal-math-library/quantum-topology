/-
The boundary subgroups of discs with one cone.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Small
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Realisation

/-!
# Boundary subgroups that are the whole group

Over a disc with at most one cone the boundary subgroup is the whole bordered group, and every
boundary subgroup is commutative.

## Main results

* `LowDimensionalTopology.SeifertBordered.peripheralSubgroup_eq_top_of_disc`,
  `LowDimensionalTopology.SeifertBordered.commute_of_mem_peripheralSubgroup`.
-/

open NormalSurfaces.SeifertClass

namespace LowDimensionalTopology.SeifertBordered

variable {ε : Bool} {g r n : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ}

/-- The relator of the base in the bordered group. -/
theorem lift_baseWord_eq_one : FreeGroup.lift
    (fun a => (PresentedGroup.of (some a) : BorderedGroup ε g n α β))
      (baseWord ε g (r + n)) = 1 := by
  rw [← mk_liftWord_baseWord (ε := ε) (g := g) (n := n) (α := α) (β := β)]
  exact DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift _)
    ((PresentedGroup.mk _).comp liftWord) fun _ => by simp [liftWord, PresentedGroup.of]) _

/-- The boundary subgroup of a disc with at most one cone is the whole group. -/
theorem peripheralSubgroup_eq_top_of_disc (hr : r ≤ 1) (j : Fin 1) :
    (peripheralSubgroup j : Subgroup (BorderedGroup true 0 1 α β)) = ⊤ := by
  obtain rfl := Subsingleton.elim j 0
  rw [eq_top_iff, ← PresentedGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨_ | a, rfl⟩
  · exact Subgroup.subset_closure (Or.inr rfl)
  rcases a with i | ⟨k, _⟩
  swap
  · exact k.elim0
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · obtain rfl : r = 1 := by have := k.isLt; omega
    have hrel : PresentedGroup.of (some (cone (Fin.castAdd 1 (0 : Fin 1)))) * periph 0 =
        (1 : BorderedGroup true 0 1 α β) := by
      simpa [baseWord, surfaceWord, List.finRange, periph] using
        lift_baseWord_eq_one (ε := true) (g := 0) (n := 1) (α := α) (β := β)
    rw [Subsingleton.elim k 0]
    exact eq_inv_of_mul_eq_one_left hrel ▸ inv_mem ((Subgroup.subset_closure (Or.inl rfl)))
  · rw [Subsingleton.elim k 0]
    exact (Subgroup.subset_closure (Or.inl rfl))

/-- Two elements of a boundary subgroup commute. -/
theorem commute_of_mem_peripheralSubgroup {j : Fin n} {x y : BorderedGroup ε g n α β}
    (hx : x ∈ peripheralSubgroup j) (hy : y ∈ peripheralSubgroup j) : Commute x y := by
  obtain ⟨p, q, rfl⟩ := mem_peripheralSubgroup.1 hx
  obtain ⟨p', q', rfl⟩ := mem_peripheralSubgroup.1 hy
  have hc := commute_periph_fibre (ε := ε) (g := g) (α := α) (β := β) j
  exact (((Commute.refl _).zpow_zpow p p').mul_right (hc.zpow_zpow p q')).mul_left
    ((hc.symm.zpow_zpow q p').mul_right ((Commute.refl _).zpow_zpow q q'))

end LowDimensionalTopology.SeifertBordered
