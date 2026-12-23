/-
Alternating maps on a product of vector spaces with some of the arguments fixed in one factor.
-/
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Normed.Module.Alternating.Basic

/-!
# Fixing arguments of an alternating map

* `ContinuousAlternatingMap.insertSlots T e w`: an alternating map of degree `m` as one of degree
  `k` in the vectors put, through `T`, in the places `e (inl i)`, with `w j` in `e (inr j)`.
* `ContinuousAlternatingMap.extDerivWithin_prod_append`: on a product, the exterior derivative
  evaluated on vectors of the first factor followed by vectors of the second is the sum of the
  exterior derivatives of the two kinds of slices.
-/

open Set Function

noncomputable section

namespace ContinuousAlternatingMap

variable {E E' F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {a k l m q : ℕ}

/-- An alternating map of degree `m` evaluated on `T u i` in the place `e (inl i)` and on `w j`
in the place `e (inr j)`, as an alternating map in `u`. -/
def insertSlotsAlternating (T : E' →L[ℝ] E) (e : Fin k ⊕ Fin l ≃ Fin m) (w : Fin l → E)
    (f : E [⋀^Fin m]→L[ℝ] V) : E' [⋀^Fin k]→ₗ[ℝ] V where
  toFun u := f (Sum.elim (T ∘ u) w ∘ e.symm)
  map_update_add' := by
    intro _ u i x y
    have h (z : E') : Sum.elim (T ∘ update u i z) w ∘ e.symm =
        update (Sum.elim (T ∘ u) w ∘ e.symm) (e (Sum.inl i)) (T z) := by
      rw [comp_update, Sum.elim_update_left, update_comp_equiv, Equiv.symm_symm]
    rw [h, h, h, map_add, f.map_update_add]
  map_update_smul' := by
    intro _ u i r x
    have h (z : E') : Sum.elim (T ∘ update u i z) w ∘ e.symm =
        update (Sum.elim (T ∘ u) w ∘ e.symm) (e (Sum.inl i)) (T z) := by
      rw [comp_update, Sum.elim_update_left, update_comp_equiv, Equiv.symm_symm]
    rw [h, h, map_smul, f.map_update_smul]
  map_eq_zero_of_eq' u i j h hij :=
    f.map_eq_zero_of_eq (i := e (Sum.inl i)) (j := e (Sum.inl j)) _ (by simp [h])
      (by simpa using hij)

/-- Fixing arguments is bounded by the norms of the map and of what is fixed. -/
theorem norm_insertSlotsAlternating_le (T : E' →L[ℝ] E) (e : Fin k ⊕ Fin l ≃ Fin m)
    (w : Fin l → E) (f : E [⋀^Fin m]→L[ℝ] V) (u : Fin k → E') :
    ‖insertSlotsAlternating T e w f u‖ ≤ ((∏ j, ‖w j‖) * ‖T‖ ^ k) * ‖f‖ * ∏ i, ‖u i‖ := by
  refine (f.le_opNorm _).trans ?_
  rw [← Equiv.prod_comp e fun i => ‖(Sum.elim (T ∘ u) w ∘ e.symm) i‖, Fintype.prod_sum_type]
  simp only [comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  have hT : ∏ i, ‖T (u i)‖ ≤ ‖T‖ ^ k * ∏ i, ‖u i‖ := by
    rw [← Fin.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => T.le_opNorm _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT
    (Finset.prod_nonneg fun j _ => norm_nonneg _)) (norm_nonneg f)).trans_eq ?_
  ring

/-- An alternating map of degree `m` evaluated on `T u i` in the place `e (inl i)` and on `w j`
in the place `e (inr j)`, as a continuous linear function of the map. -/
def insertSlots (T : E' →L[ℝ] E) (e : Fin k ⊕ Fin l ≃ Fin m) (w : Fin l → E) :
    (E [⋀^Fin m]→L[ℝ] V) →L[ℝ] E' [⋀^Fin k]→L[ℝ] V :=
  AlternatingMap.mkContinuousLinear
    { toFun := insertSlotsAlternating T e w
      map_add' := fun _ _ => AlternatingMap.ext fun _ => rfl
      map_smul' := fun _ _ => AlternatingMap.ext fun _ => rfl }
    ((∏ j, ‖w j‖) * ‖T‖ ^ k) (norm_insertSlotsAlternating_le T e w)

/-- The value of an alternating map with arguments fixed. -/
@[simp]
theorem insertSlots_apply (T : E' →L[ℝ] E) (e : Fin k ⊕ Fin l ≃ Fin m) (w : Fin l → E)
    (f : E [⋀^Fin m]→L[ℝ] V) (u : Fin k → E') :
    insertSlots T e w f u = f (Sum.elim (T ∘ u) w ∘ e.symm) :=
  rfl

/-- The places of `a` arguments followed by `q`, as places in degree `m`. -/
def appendSlots (h : a + q = m) : Fin a ⊕ Fin q ≃ Fin m :=
  finSumFinEquiv.trans (finCongr h)

/-- The places of `q` arguments preceded by `a`, as places in degree `m`. -/
def prependSlots (h : a + q = m) : Fin q ⊕ Fin a ≃ Fin m :=
  (Equiv.sumComm _ _).trans (appendSlots h)

/-- In the places of the second kind first, the arguments are the same. -/
theorem elim_comp_prependSlots (h : a + q = m) {X : Type*} (v : Fin a → X) (w : Fin q → X) :
    Sum.elim w v ∘ (prependSlots h).symm = Sum.elim v w ∘ (appendSlots h).symm := by
  funext j
  simp only [prependSlots, Equiv.symm_trans_apply, comp_apply, Equiv.sumComm_symm,
    Equiv.sumComm_apply]
  cases (appendSlots h).symm j <;> rfl

/-- Removing one of the arguments of the first kind. -/
theorem removeNth_appendSlots_inl {X : Type*} (hm : a + 1 + q = m + 1) (hk : a + q = m)
    (v : Fin (a + 1) → X) (w : Fin q → X) (i : Fin (a + 1)) :
    Fin.removeNth (appendSlots hm (Sum.inl i)) (Sum.elim v w ∘ (appendSlots hm).symm) =
      Sum.elim (Fin.removeNth i v) w ∘ (appendSlots hk).symm := by
  funext j
  obtain ⟨s, rfl⟩ := (appendSlots hk).surjective j
  have key : (appendSlots hm (Sum.inl i)).succAbove (appendSlots hk s) =
      appendSlots hm (s.map i.succAbove id) := by
    rcases s with b | b <;> ext <;>
      simp only [appendSlots, Equiv.trans_apply, finCongr_apply, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, Sum.map_inl, Sum.map_inr, Fin.succAbove, Fin.lt_def,
        Fin.val_castSucc, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, id_eq] <;>
      split_ifs <;> simp <;> omega
  simp only [Fin.removeNth_apply, comp_apply, Equiv.symm_apply_apply, key]
  cases s <;> rfl

/-- Removing one of the arguments of the second kind. -/
theorem removeNth_appendSlots_inr {X : Type*} (hm : a + (q + 1) = m + 1) (hk : a + q = m)
    (v : Fin a → X) (w : Fin (q + 1) → X) (i : Fin (q + 1)) :
    Fin.removeNth (appendSlots hm (Sum.inr i)) (Sum.elim v w ∘ (appendSlots hm).symm) =
      Sum.elim v (Fin.removeNth i w) ∘ (appendSlots hk).symm := by
  funext j
  obtain ⟨s, rfl⟩ := (appendSlots hk).surjective j
  have key : (appendSlots hm (Sum.inr i)).succAbove (appendSlots hk s) =
      appendSlots hm (s.map id i.succAbove) := by
    rcases s with b | b <;> ext <;>
      simp only [appendSlots, Equiv.trans_apply, finCongr_apply, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, Sum.map_inl, Sum.map_inr, Fin.succAbove, Fin.lt_def,
        Fin.val_castSucc, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, id_eq] <;>
      split_ifs <;> simp <;> omega
  simp only [Fin.removeNth_apply, comp_apply, Equiv.symm_apply_apply, key]
  cases s <;> rfl

variable {f : E × F → (E × F) [⋀^Fin m]→L[ℝ] V} {s : Set E} {t : Set F} {x : E} {y : F}
  {f' : E × F →L[ℝ] (E × F) [⋀^Fin m]→L[ℝ] V}

/-- The exterior derivative of a slice with vectors of the second factor fixed. -/
theorem extDerivWithin_insertSlots_left (hf : HasFDerivWithinAt f f' (s ×ˢ t) (x, y))
    (hs : UniqueDiffWithinAt ℝ s x) (hy : y ∈ t) (e : Fin k ⊕ Fin l ≃ Fin m)
    (w : Fin l → E × F) :
    extDerivWithin (fun z => insertSlots (ContinuousLinearMap.inl ℝ E F) e w (f (z, y))) s x =
      alternatizeUncurryFin
        ((insertSlots (ContinuousLinearMap.inl ℝ E F) e w).comp
          (f'.comp (ContinuousLinearMap.inl ℝ E F))) := by
  have h1 : HasFDerivWithinAt (fun z : E => (z, y)) (ContinuousLinearMap.inl ℝ E F) s x :=
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y).hasFDerivWithinAt
  refine congrArg alternatizeUncurryFin (HasFDerivWithinAt.fderivWithin ?_ hs)
  exact (insertSlots (ContinuousLinearMap.inl ℝ E F) e w).hasFDerivAt.comp_hasFDerivWithinAt x
    (hf.comp x h1 fun z hz => mk_mem_prod hz hy)

/-- The exterior derivative of a slice with vectors of the first factor fixed. -/
theorem extDerivWithin_insertSlots_right (hf : HasFDerivWithinAt f f' (s ×ˢ t) (x, y))
    (ht : UniqueDiffWithinAt ℝ t y) (hx : x ∈ s) (e : Fin k ⊕ Fin l ≃ Fin m)
    (v : Fin l → E × F) :
    extDerivWithin (fun z => insertSlots (ContinuousLinearMap.inr ℝ E F) e v (f (x, z))) t y =
      alternatizeUncurryFin
        ((insertSlots (ContinuousLinearMap.inr ℝ E F) e v).comp
          (f'.comp (ContinuousLinearMap.inr ℝ E F))) := by
  have h1 : HasFDerivWithinAt (fun z : F => (x, z)) (ContinuousLinearMap.inr ℝ E F) t y :=
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y).hasFDerivWithinAt
  refine congrArg alternatizeUncurryFin (HasFDerivWithinAt.fderivWithin ?_ ht)
  exact (insertSlots (ContinuousLinearMap.inr ℝ E F) e v).hasFDerivAt.comp_hasFDerivWithinAt y
    (hf.comp y h1 fun z hz => mk_mem_prod hx hz)

/-- **The exterior derivative on a product.**  On vectors of the first factor followed by vectors
of the second it is the derivative of the slices in the first direction plus, with the sign of the
number of the first vectors, that of the slices in the second. -/
theorem extDerivWithin_prod_append (hf : DifferentiableWithinAt ℝ f (s ×ˢ t) (x, y))
    (hs : UniqueDiffWithinAt ℝ s x) (ht : UniqueDiffWithinAt ℝ t y) (hx : x ∈ s) (hy : y ∈ t)
    (hm : k + 1 + (l + 1) = m + 1) (hk : k + (l + 1) = m) (hl : k + 1 + l = m)
    (v : Fin (k + 1) → E) (w : Fin (l + 1) → F) :
    extDerivWithin f (s ×ˢ t) (x, y)
        (Sum.elim (ContinuousLinearMap.inl ℝ E F ∘ v) (ContinuousLinearMap.inr ℝ E F ∘ w) ∘
          (appendSlots hm).symm) =
      extDerivWithin (fun z => insertSlots (ContinuousLinearMap.inl ℝ E F) (appendSlots hk)
          (ContinuousLinearMap.inr ℝ E F ∘ w) (f (z, y))) s x v +
      (-1 : ℝ) ^ (k + 1) •
        extDerivWithin (fun z => insertSlots (ContinuousLinearMap.inr ℝ E F) (prependSlots hl)
          (ContinuousLinearMap.inl ℝ E F ∘ v) (f (x, z))) t y w := by
  have hd := hf.hasFDerivWithinAt
  rw [extDerivWithin, extDerivWithin_insertSlots_left hd hs hy,
    extDerivWithin_insertSlots_right hd ht hx]
  simp only [alternatizeUncurryFin_apply]
  rw [← Equiv.sum_comp (appendSlots hm), Fintype.sum_sum_type, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [removeNth_appendSlots_inl hm hk]
    simp [appendSlots]
    congr 2
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [removeNth_appendSlots_inr hm hl]
    simp only [comp_apply, Equiv.symm_apply_apply, Sum.elim_inr, ContinuousLinearMap.comp_apply,
      insertSlots_apply, elim_comp_prependSlots]
    rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, smul_smul]
    push_cast
    rw [← pow_add]
    congr 2

/-- The exterior derivative on a product, on vectors of the second factor alone. -/
theorem extDerivWithin_prod_append_zero (hf : DifferentiableWithinAt ℝ f (s ×ˢ t) (x, y))
    (ht : UniqueDiffWithinAt ℝ t y) (hx : x ∈ s) (hm : 0 + (l + 1) = m + 1) (hl : 0 + l = m)
    (v : Fin 0 → E) (w : Fin (l + 1) → F) :
    extDerivWithin f (s ×ˢ t) (x, y)
        (Sum.elim (ContinuousLinearMap.inl ℝ E F ∘ v) (ContinuousLinearMap.inr ℝ E F ∘ w) ∘
          (appendSlots hm).symm) =
      extDerivWithin (fun z => insertSlots (ContinuousLinearMap.inr ℝ E F) (prependSlots hl)
          (ContinuousLinearMap.inl ℝ E F ∘ v) (f (x, z))) t y w := by
  rw [extDerivWithin, extDerivWithin_insertSlots_right hf.hasFDerivWithinAt ht hx]
  simp only [alternatizeUncurryFin_apply]
  rw [← Equiv.sum_comp (appendSlots hm), Fintype.sum_sum_type, Fin.sum_univ_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [removeNth_appendSlots_inr hm hl]
  simp only [comp_apply, Equiv.symm_apply_apply, Sum.elim_inr, ContinuousLinearMap.comp_apply,
    insertSlots_apply, elim_comp_prependSlots]
  simp [appendSlots]
  rfl

end ContinuousAlternatingMap
