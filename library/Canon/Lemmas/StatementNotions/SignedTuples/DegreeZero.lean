/-
Chains of signed tuples of degree zero.
-/
import Canon.StatementNotions.SignedTuples

/-!
# Signed tuples without entries

## Main results

* `PLBlob.SignedTuples.toEmpty_bijective`: the chains of degree `0` are the labels of the empty set.
* `PLBlob.SignedTuples.map_range_boundary`: the boundaries of degree `0` come from the labels of the
  sets with one element.
-/

open CategoryTheory Opposite Function

universe u v w

namespace PLBlob.SignedTuples

variable {k : Type w} [CommRing k] {β : Type v} (V : (Finset β)ᵒᵖ ⥤ ModuleCat.{u} k)

/-- The label of the class of the tuple without entries. -/
theorem toEmpty_gen (B : Fin 0 ↪ β) {S : Finset β} (h : entries B ⊆ S) (x : V.obj (op S)) :
    toEmpty V (gen V B h x) = res V (Finset.empty_subset S) x := by
  rw [toEmpty, lift_gen, res_res]

/-- The chains of degree `0` are the labels of the empty set. -/
theorem toEmpty_bijective : Bijective (toEmpty V) := by
  let B : Fin 0 ↪ β := .ofIsEmpty
  refine bijective_iff_has_inverse.2 ⟨gen V B (by simp), fun z => ?_, fun x => ?_⟩
  · refine LinearMap.congr_fun (f := gen V B (by simp) ∘ₗ toEmpty V) (g := LinearMap.id)
      (hom_ext fun B' x => ?_) z
    obtain rfl := Subsingleton.elim B B'
    rw [LinearMap.comp_apply, toEmpty_gen, gen_res, LinearMap.id_apply]
  · rw [toEmpty_gen, res_refl]

/-- The boundaries of degree `0` come from the labels of the sets with one element. -/
theorem map_range_boundary : (LinearMap.range (boundary V 0)).map (toEmpty V) =
    ⨆ b, LinearMap.range (res V (Finset.empty_subset {b})) := by
  rw [← LinearMap.range_comp]
  have h (B : Fin 1 ↪ β) (S : Finset β) (hB : entries B ⊆ S) (x : V.obj (op S)) :
      toEmpty V (boundary V 0 (gen V B hB x)) = res V (Finset.empty_subset S) x := by
    rw [boundary_gen, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul, toEmpty_gen]
  refine le_antisymm ?_ (iSup_le fun b => ?_)
  · rw [LinearMap.range_le_iff_comap, ← Submodule.ker_mkQ (⨆ b, _), ← LinearMap.ker_comp,
      LinearMap.ker_eq_top]
    refine hom_ext fun B x => (Submodule.Quotient.mk_eq_zero _).2 ?_
    rw [LinearMap.comp_apply, h]
    have hB : {B 0} ⊆ entries B := by simp
    exact Submodule.mem_iSup_of_mem (B 0) ⟨res V hB x, res_res ..⟩
  · rintro _ ⟨x, rfl⟩
    let B : Fin 1 ↪ β := ⟨fun _ => b, injective_of_subsingleton _⟩
    have hB : entries B ⊆ {b} := fun _ hx => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hx
      exact Finset.mem_singleton_self b
    exact ⟨gen V B hB x, h ..⟩

end PLBlob.SignedTuples
