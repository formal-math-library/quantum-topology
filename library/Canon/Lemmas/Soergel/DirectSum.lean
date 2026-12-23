import Canon.Lemmas.Soergel.RightBasis

/-!
# Finite direct sums of complexes of graded bimodules

The direct sum of the complexes `M i` over a list `L` of indices is built from twisted direct sums
with zero twisting maps.

## Main definitions

* `Soergel.BimoduleComplex.sumOf L M`: the direct sum.
* `Soergel.BimoduleComplex.sumDesc`: the map out of it given by maps out of the summands.

## Main results

* `Soergel.BimoduleComplex.range_le_range_sumDesc`: its image contains theirs.
* `Soergel.BimoduleComplex.hasRightBasis_sumOf`: the ranks on the right add up.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {α : Type*}

/-- The zero twisting map. -/
def TwistMap.zero (M N : BimoduleComplex k n) : TwistMap M N where
  toFun := 0
  isBimodHom := IsBimodHom.zero M N 0 1
  anti m := by simp

variable (k n) in
/-- The complex that is zero. -/
def zeroComplex : BimoduleComplex k n where
  carrier := PUnit
  xl _ := 0
  xr _ := 0
  xl_comm _ _ := rfl
  xr_comm _ _ := rfl
  xl_xr_comm _ _ := rfl
  piece _ _ := ⊥
  isInternal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (fun _ => disjoint_bot_left) (Subsingleton.elim _ _)
  xl_mem _ _ _ _ _ := Submodule.mem_bot k |>.2 rfl
  xr_mem _ _ _ _ _ := Submodule.mem_bot k |>.2 rfl
  d := 0
  d_xl _ := rfl
  d_xr _ := rfl
  d_mem _ _ _ _ := Submodule.mem_bot k |>.2 rfl
  d_comp_d := rfl

/-- The direct sum of the complexes of a list of indices. -/
def sumOf : List α → (α → BimoduleComplex k n) → BimoduleComplex k n
  | [], _ => zeroComplex k n
  | i :: L, M => twist (M i) (sumOf L M) (TwistMap.zero _ _)

variable {M : α → BimoduleComplex k n} {D : BimoduleComplex k n}

/-- The map out of a direct sum given by maps out of the summands. -/
def sumDesc (f : ∀ i, (M i).carrier →ₗ[k] D.carrier) :
    ∀ L : List α, (sumOf L M).carrier →ₗ[k] D.carrier
  | [] => 0
  | i :: L => f i ∘ₗ twist.fst + sumDesc f L ∘ₗ twist.snd

/-- The map given by bimodule maps of degree zero is one. -/
theorem isBimodHom_sumDesc {f : ∀ i, (M i).carrier →ₗ[k] D.carrier}
    (hf : ∀ i, IsBimodHom (M i) D 0 0 (f i)) :
    ∀ L : List α, IsBimodHom (sumOf L M) D 0 0 (sumDesc f L)
  | [] => IsBimodHom.zero _ _ 0 0
  | i :: L =>
    { xl := fun p u => by
        change f i ((M i).xl p (twist.fst u)) + sumDesc f L ((sumOf L M).xl p (twist.snd u)) =
          D.xl p (f i (twist.fst u) + sumDesc f L (twist.snd u))
        rw [(hf i).xl, (isBimodHom_sumDesc hf L).xl, map_add]
      xr := fun p u => by
        change f i ((M i).xr p (twist.fst u)) + sumDesc f L ((sumOf L M).xr p (twist.snd u)) =
          D.xr p (f i (twist.fst u) + sumDesc f L (twist.snd u))
        rw [(hf i).xr, (isBimodHom_sumDesc hf L).xr, map_add]
      mem := fun a b u hu =>
        add_mem ((hf i).mem a b _ hu.1) ((isBimodHom_sumDesc hf L).mem a b _ hu.2) }

/-- The image of the map out of a direct sum contains the images of the summands. -/
theorem range_le_range_sumDesc (f : ∀ i, (M i).carrier →ₗ[k] D.carrier) {L : List α} {i : α}
    (hi : i ∈ L) : LinearMap.range (f i) ≤ LinearMap.range (sumDesc f L) := by
  induction L with
  | nil => exact absurd hi List.not_mem_nil
  | cons j L ih =>
    rintro _ ⟨x, rfl⟩
    rcases List.mem_cons.1 hi with rfl | hi
    · exact ⟨twist.inl x, by
        change f i x + sumDesc f L 0 = f i x
        rw [map_zero, add_zero]⟩
    · obtain ⟨y, hy⟩ := ih hi ⟨x, rfl⟩
      exact ⟨twist.inr y, by
        change f j 0 + sumDesc f L y = f i x
        rw [map_zero, zero_add, hy]⟩

/-- A direct sum of complexes with zero differential has zero differential. -/
theorem sumOf_d_eq_zero (hd : ∀ i, (M i).d = 0) : ∀ L : List α, (sumOf L M).d = 0
  | [] => rfl
  | i :: L => by
    refine LinearMap.ext fun u => twist.ext ?_ ?_
    · change (M i).d (twist.fst u) = 0
      rw [hd, LinearMap.zero_apply]
    · change 0 + (sumOf L M).d (twist.snd u) = 0
      rw [sumOf_d_eq_zero hd L, LinearMap.zero_apply, add_zero]

/-- The ranks on the right of the summands add up. -/
theorem hasRightBasis_sumOf (r : α → ℕ) (h : ∀ i, HasRightBasis (M i) (Fin (r i))) :
    ∀ L : List α, HasRightBasis (sumOf L M) (Fin (L.map r).sum)
  | [] => ⟨{ toFun := fun _ _ => 0
             map_add' := fun _ _ => funext fun _ => (add_zero 0).symm
             map_smul' := fun _ _ => funext fun j => j.elim0
             invFun := fun _ => PUnit.unit
             left_inv := fun _ => rfl
             right_inv := fun _ => funext fun j => j.elim0 }, fun _ _ j => j.elim0⟩
  | i :: L => ((h i).twist (hasRightBasis_sumOf r h L) _).congr finSumFinEquiv

end BimoduleComplex

end Soergel
