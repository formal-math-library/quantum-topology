import Canon.Lemmas.Links3.Proofs.Surface.SymplecticAction
import Canon.Lemmas.Links3.Surface.SubsurfaceExtension
import Canon.Lemmas.StableMappingClass.Torelli.SegmentMaps

/-!
# The twist about the circle round a block of handles

In the proofs about the Torelli group the Dehn twist about the circle round the handles `p, …, q -
1` conjugates the generators of these handles by their boundary word and fixes the others. After the
generators are renamed it is the official twist about the boundary of the subsurface of these
handles.

## Main results

* `Published3.Links.SeparatingTwist.congr_sepTwist`: the twists agree.
-/

open FreeGroup (of)
open StableMappingClass.Torelli
open scoped commutatorElement

noncomputable section

namespace Published3.Links.SeparatingTwist

open SymplecticAction BoundaryAut

variable {g : ℕ} (p q : ℕ) (hq : q ≤ g)

/-- The handles `p, …, q - 1`. -/
def block : Fin (q - p) ↪o Fin g :=
  .ofStrictMono (fun j => ⟨p + j, by omega⟩) fun _ _ h => Nat.add_lt_add_left h p

/-- A handle of the block. -/
theorem exists_block_eq {i : Fin g} (h₁ : p ≤ i) (h₂ : i < q) : ∃ j, block p q hq j = i :=
  ⟨⟨i - p, by omega⟩, Fin.ext (Nat.add_sub_cancel' h₁)⟩

/-- The boundary word of the block. -/
theorem relabel_seg : relabel g (seg g p q) =
    FreeGroup.map (Prod.map (block p q hq) id) (.mk (FlatConnection.surfaceWord (q - p))) := by
  rw [mk_surfaceWord, seg, map_list_prod, map_list_prod, List.map_map, List.map_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
  have hj : j < q - p := by simpa using h₁
  have hp : p + j < g := by omega
  simp only [List.getElem_map, List.getElem_range', List.getElem_ofFn, Function.comp_apply,
    map_commutatorElement, handleA, handleB, one_mul, dif_pos hp]
  rfl

/-- The official twist on the generators of the block. -/
theorem subsurfaceTwist_of {i : Fin g} (h₁ : p ≤ i) (h₂ : i < q) (t : Fin 2) :
    subsurfaceTwist (block p q hq) (of (i, t)) =
      relabel g (seg g p q) * of (i, t) * (relabel g (seg g p q))⁻¹ := by
  obtain ⟨j, rfl⟩ := exists_block_eq p q hq h₁ h₂
  have h := stabilise_map (block p q hq) (MulAut.conj (.mk (FlatConnection.surfaceWord (q - p))))
    (of (j, t))
  rwa [MulAut.conj_apply, map_mul, map_mul, map_inv, FreeGroup.map.of, ← relabel_seg] at h

/-- The official twist on the other generators. -/
theorem subsurfaceTwist_of_notMem {i : Fin g} (h : i < p ∨ q ≤ i) (t : Fin 2) :
    subsurfaceTwist (block p q hq) (of (i, t)) = of (i, t) := by
  have hi : i ∉ Set.range (block p q hq) := by
    rintro ⟨j, rfl⟩
    have : ((block p q hq j : Fin g) : ℕ) = p + j := rfl
    omega
  have key (j : Fin (q - p + 1)) (hj : ∀ l, (block p q hq l).1 < i.castSucc.1 ↔ l.1 < j.1)
      (h : MulAut.conj (.mk (FlatConnection.surfaceWord (q - p)))
        (Fin.partialProd (fun j => ⁅of (j, (0 : Fin 2)), of (j, 1)⁆) j) =
          Fin.partialProd (fun j => ⁅of (j, (0 : Fin 2)), of (j, 1)⁆) j) :
      subsurfaceTwist (block p q hq) (of (i, t)) = of (i, t) := by
    rw [subsurfaceTwist, stabilise_of_notMem _ _ hi t (partialProd_extend _ _ _ j hj).symm, h,
      inv_mul_cancel, map_one, one_mul, inv_one, mul_one]
  have hval (l : Fin (q - p)) : ((block p q hq l : Fin g) : ℕ) = p + l := rfl
  rcases h with h | h
  · refine key 0 (fun l => ?_) ?_
    · rw [hval, Fin.val_castSucc, Fin.val_zero]
      omega
    · rw [Fin.partialProd_zero, map_one]
  · refine key (Fin.last _) (fun l => ?_) ?_
    · rw [hval, Fin.val_castSucc, Fin.val_last]
      omega
    · rw [mk_surfaceWord, Fin.partialProd, List.take_of_length_le (by simp), MulAut.conj_apply,
        mul_inv_cancel_right]

/-- **The twists agree.** -/
theorem congr_sepTwist :
    MulAut.congr (relabel g) (sepTwist p q hq).1 = subsurfaceTwist (block p q hq) := by
  have key (i : Fin g) (t : Fin 2) (w : HandleFree g) (hw : relabel g w = of (i, t))
      (h₁ : p ≤ i → i < q → (sepTwist p q hq).1 w = seg g p q * w * (seg g p q)⁻¹)
      (h₂ : i < p ∨ q ≤ i → (sepTwist p q hq).1 w = w) :
      relabel g ((sepTwist p q hq).1 w) = subsurfaceTwist (block p q hq) (relabel g w) := by
    rw [hw]
    by_cases h : p ≤ i ∧ i < q
    · rw [h₁ h.1 h.2, subsurfaceTwist_of p q hq h.1 h.2, map_mul, map_mul, map_inv, hw]
    · rw [h₂ (by omega), subsurfaceTwist_of_notMem p q hq (by omega), hw]
  refine MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun x => ?_)
  obtain ⟨y, rfl⟩ := (letterEquiv g).surjective x
  refine (congrArg (fun w => relabel g ((sepTwist p q hq).1 w))
    ((relabel g).symm_apply_apply (of y))).trans ?_
  rcases y with i | i
  · have h := key i 0 _ (congrArg _ (handleA_coe i)) (fun h₁ h₂ => (sepTwist_mem h₁ h₂).1.1)
      fun h => (sepTwist_out i.2 h).1.1
    rwa [handleA_coe] at h
  · have h := key i 1 _ (congrArg _ (handleB_coe i)) (fun h₁ h₂ => (sepTwist_mem h₁ h₂).1.2)
      fun h => (sepTwist_out i.2 h).1.2
    rwa [handleB_coe] at h

end Published3.Links.SeparatingTwist
