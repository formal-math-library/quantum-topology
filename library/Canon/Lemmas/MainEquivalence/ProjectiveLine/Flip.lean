import Canon.Lemmas.MainEquivalence.ProjectiveLine.Basic

/-!
# Exchange of the two charts of the projective line

## Main definitions

* `LineSheaf.flip`: the same sheaf with the charts exchanged.
* `LineSheaf.FormMap.flip`: the same map to the twist by the differential forms.
-/

noncomputable section

namespace LineSheaf

variable {S N₀ N₁ N : Type*} [Ring S] [AddCommGroup N₀] [Module S N₀]
  [AddCommGroup N₁] [Module S N₁] [AddCommGroup N] [Module S N] (L : LineSheaf S N₀ N₁ N)

/-- The same sheaf with the charts exchanged. -/
def flip : LineSheaf S N₁ N₀ N where
  coord₀ := L.coord₁
  coord₁ := L.coord₀
  coord := L.coord⁻¹
  res₀ := L.res₁
  res₁ := L.res₀
  res₀_coord₀ x := L.coord.injective ((L.coord_res₁ x).trans (L.coord.apply_symm_apply _).symm)
  coord_res₁ x := L.coord.injective ((L.coord.apply_symm_apply _).trans (L.res₀_coord₀ x))
  exists_res₀ y := by
    obtain ⟨i, x, hx⟩ := L.exists_res₁ y
    exact ⟨i, x, by rw [← hx, inv_pow]; exact ((L.coord ^ i).symm_apply_apply _).symm⟩
  exists_res₁ y := by
    obtain ⟨i, x, hx⟩ := L.exists_res₀ y
    exact ⟨i, x, by rw [hx, inv_pow]; exact (L.coord ^ i).symm_apply_apply _⟩
  exists_coord₀ := L.exists_coord₁
  exists_coord₁ := L.exists_coord₀

theorem res₀_pow_coord₀ (i : ℕ) (x : N₀) :
    L.res₀ ((L.coord₀ ^ i) x) = (L.coord ^ i) (L.res₀ x) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, L.res₀_coord₀, ih]
    rfl

theorem pow_coord_res₁ (i : ℕ) (x : N₁) : (L.coord ^ i) (L.res₁ ((L.coord₁ ^ i) x)) = L.res₁ x := by
  rw [show L.res₁ ((L.coord₁ ^ i) x) = _ from L.flip.res₀_pow_coord₀ i x]
  show (L.coord ^ i) ((L.coord⁻¹ ^ i) (L.res₁ x)) = _
  rw [inv_pow]
  exact (L.coord ^ i).apply_symm_apply _

variable {L} in
/-- The same map to the twist by the differential forms with the charts exchanged. -/
def FormMap.flip (f : L.FormMap) : L.flip.FormMap where
  op₀ := f.op₁
  op₁ := f.op₀
  op := -(L.coord.toLinearMap ∘ₗ L.coord.toLinearMap ∘ₗ f.op)
  res₀_op₀ := f.res₁_op₁
  res₁_op₁ x := by
    show L.res₀ (f.op₀ x) = -L.coord.symm (L.coord.symm (-L.coord (L.coord (f.op (L.res₀ x)))))
    rw [map_neg, map_neg, neg_neg, L.coord.symm_apply_apply, L.coord.symm_apply_apply, f.res₀_op₀]

end LineSheaf
