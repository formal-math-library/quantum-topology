import Canon.Other.Proofs.Lemmas.LinkHomology.TriangleSplitting

/-!
# Comparing the essential summands of two triangle splittings

Suppose that the blocks `C` and `L` of two complexes with triangle blocks are identified
compatibly with the differentials. Then `x + β x + y ↦ x + β' x + y` is an isomorphism of the
essential summands.
-/

namespace Canon.LinkHomology

open LinearMap

variable {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M'] {d : M →ₗ[R] M} {d' : M' →ₗ[R] M'}

/-- Identifications of the blocks `C` and `L` of two triangles that respect the differentials of
the essential summands. -/
structure TriangleTransfer (T : TriangleBlocks d) (T' : TriangleBlocks d') where
  /-- The identification of the blocks `C`. -/
  mapC : M →ₗ[R] M'
  /-- The identification of the blocks `L`. -/
  mapL : M →ₗ[R] M'
  mapC_proj : ∀ x, mapC (T.proj 2 x) = mapC x
  mapL_proj : ∀ x, mapL (T.proj 4 x) = mapL x
  proj_mapC : ∀ x, T'.proj 2 (mapC x) = mapC x
  proj_mapL : ∀ x, T'.proj 4 (mapL x) = mapL x
  mapC_injective : ∀ x, mapC x = 0 → T.proj 2 x = 0
  mapL_injective : ∀ x, mapL x = 0 → T.proj 4 x = 0
  mapC_surjective : ∀ y, ∃ x, mapC x = T'.proj 2 y
  mapL_surjective : ∀ y, ∃ x, mapL x = T'.proj 4 y
  mapC_d : ∀ x, mapC (d (T.proj 2 x)) = T'.proj 2 (d' (mapC x))
  mapL_d : ∀ x, mapL (d (T.proj 4 x)) = d' (mapL x)
  mapL_d_essential : ∀ x, mapL (d (T.proj 2 x + T.correction x)) =
    T'.proj 4 (d' (mapC x + T'.correction (mapC x)))

namespace TriangleTransfer

variable {T : TriangleBlocks d} {T' : TriangleBlocks d'} (F : TriangleTransfer T T')

/-- The map `x + β x + y ↦ x + β' x + y`, on the whole complex. -/
def map : M →ₗ[R] M' := (LinearMap.id + T'.correction) ∘ₗ F.mapC + F.mapL

theorem map_apply (x : M) : F.map x = F.mapC x + T'.correction (F.mapC x) + F.mapL x := rfl

theorem mapC_of_ne {i : Fin 5} (h : i ≠ 2) (x : M) : F.mapC (T.proj i x) = 0 := by
  rw [← F.mapC_proj, T.proj_ne h.symm, map_zero]

theorem mapL_of_ne {i : Fin 5} (h : i ≠ 4) (x : M) : F.mapL (T.proj i x) = 0 := by
  rw [← F.mapL_proj, T.proj_ne h.symm, map_zero]

theorem mapC_unit (x : M) : F.mapC (T.unit x) = 0 := by
  rw [← T.proj_unit, F.mapC_of_ne (by decide)]

theorem mapL_unit (x : M) : F.mapL (T.unit x) = 0 := by
  rw [← T.proj_unit, F.mapL_of_ne (by decide)]

theorem map_mem (x : M) : F.map x ∈ T'.essential := by
  have h := T'.mem_essential (F.mapC x) (F.mapL x)
  rwa [F.proj_mapC, F.proj_mapL] at h

theorem map_sum (x y : M) : F.map (T.proj 2 x + T.correction x + T.proj 4 y) =
    F.mapC x + T'.correction (F.mapC x) + F.mapL y := by
  simp [map_apply, F.mapC_proj, F.mapL_proj, F.mapC_of_ne (show (4 : Fin 5) ≠ 2 by decide),
    F.mapL_of_ne (show (2 : Fin 5) ≠ 4 by decide), TriangleBlocks.correction, F.mapC_unit,
    F.mapL_unit]

theorem injOn : Set.InjOn F.map T.essential := by
  intro v hv w hw h
  rw [← sub_eq_zero]
  have hu := T.essential.sub_mem hv hw
  have h0 : F.map (v - w) = 0 := by rw [map_sub, h, sub_self]
  revert hu h0
  generalize v - w = u
  intro hu h0
  obtain ⟨he, -⟩ := T.eq_of_mem_essential hu
  rw [map_apply] at h0
  have hC : T'.proj 2 (F.mapC u + T'.correction (F.mapC u) + F.mapL u) = F.mapC u := by
    rw [← F.proj_mapL]
    simp [F.proj_mapC, T'.proj_ne, TriangleBlocks.correction, T'.proj_unit_of_ne]
  rw [h0, map_zero] at hC
  rw [← hC, map_zero, add_zero, zero_add] at h0
  rw [he, ← T.correction_proj, F.mapC_injective u hC.symm, F.mapL_injective u h0]
  simp

theorem map_essential : T.essential.map F.map = T'.essential := by
  refine le_antisymm ?_ fun w hw => ?_
  · rintro _ ⟨v, -, rfl⟩
    exact F.map_mem v
  · obtain ⟨he, -⟩ := T'.eq_of_mem_essential hw
    obtain ⟨x, hx⟩ := F.mapC_surjective w
    obtain ⟨y, hy⟩ := F.mapL_surjective w
    refine ⟨_, T.mem_essential x y, ?_⟩
    rw [F.map_sum, hx, hy, T'.correction_proj, ← he]

/-- The map commutes with the differentials on the essential summand. -/
theorem map_d {v : M} (hv : v ∈ T.essential) : F.map (d v) = d' (F.map v) := by
  have hd' := T'.map_essential_le (Submodule.mem_map_of_mem (f := d') (F.map_mem v))
  obtain ⟨he, -⟩ := T.eq_of_mem_essential hv
  obtain ⟨he', -⟩ := T'.eq_of_mem_essential hd'
  have hC : F.mapC (d v) = F.mapC (d (T.proj 2 v)) := by
    conv_lhs => rw [he, map_add, map_add]
    rw [map_add, map_add, ← F.mapC_proj (d (T.proj 4 v)), T.d_L _ _ (by decide), map_zero,
      add_zero, ← F.mapC_proj (d (T.correction v)), TriangleBlocks.correction, comp_apply,
      comp_apply, (T.proj_d_unit_of_bottom _).2, map_zero, add_zero]
  have hC' : T'.proj 2 (d' (F.map v)) = T'.proj 2 (d' (F.mapC v)) := by
    rw [map_apply, map_add, map_add, map_add, map_add, ← F.proj_mapL, T'.d_L _ _ (by decide),
      add_zero, TriangleBlocks.correction, comp_apply, comp_apply,
      (T'.proj_d_unit_of_bottom _).2, add_zero]
  have hL : F.mapL (d v) = T'.proj 4 (d' (F.map v)) := by
    conv_lhs => rw [he, map_add, map_add, F.mapL_d_essential, F.mapL_d]
    rw [map_apply, map_add d' _ (F.mapL v), map_add (T'.proj 4) _ (d' (F.mapL v))]
    congr 1
    rw [← T'.sum_proj (d' (F.mapL v)), ← F.proj_mapL]
    simp [T'.d_L, T'.proj_proj]
  rw [map_apply, hC, F.mapC_d, ← hC', T'.correction_proj, hL]
  exact he'.symm

end TriangleTransfer

end Canon.LinkHomology
