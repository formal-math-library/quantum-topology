import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Tactic.Abel

/-!
# Operators with integral roots on a vector

An endomorphism `T` of an additive group has roots in a set `S` of integers on a vector, modulo a
subgroup, when finitely many operators `T - a` with `a` in `S` carry the vector to the subgroup.
This is the condition on generalised eigenvalues without a base field.  Roots add under sums of
commuting operators, and an operator without the root zero is bijective on a rational vector space.

## Main definitions

* `SatakeTheory.CoarseFunctor.Point.applyRoots T l v`: the operators `T - a` for `a` in `l`, applied
  to `v`
* `SatakeTheory.CoarseFunctor.Point.HasRoots W S T v`

## Main results

* `SatakeTheory.CoarseFunctor.Point.HasRoots.add_of_commute`
* `SatakeTheory.CoarseFunctor.Point.injective_of_hasRoots`
* `SatakeTheory.CoarseFunctor.Point.exists_map_eq_of_hasRoots`
-/

open scoped Pointwise

namespace SatakeTheory.CoarseFunctor.Point

variable {M : Type*} [AddCommGroup M]

/-- The operators `T - a`, for `a` in a list of integers, applied to a vector one after the
other. -/
def applyRoots (T : M →+ M) : List ℤ → M → M
  | [], v => v
  | a :: l, v => applyRoots T l (T v - a • v)

/-- `T` has roots in `S` on `v` modulo `W`: finitely many operators `T - a` with `a` in `S` carry
`v` to `W`. -/
inductive HasRoots (W : AddSubgroup M) (S : Set ℤ) (T : M →+ M) : M → Prop
  | mem {v : M} (h : v ∈ W) : HasRoots W S T v
  | step {v : M} {a : ℤ} (ha : a ∈ S) (h : HasRoots W S T (T v - a • v)) : HasRoots W S T v

variable {W : AddSubgroup M} {S S' : Set ℤ} {T U : M →+ M} {v w : M}

theorem hasRoots_of_applyRoots_mem {l : List ℤ} (hl : ∀ a ∈ l, a ∈ S)
    (h : applyRoots T l v ∈ W) : HasRoots W S T v := by
  induction l generalizing v with
  | nil => exact .mem h
  | cons a l ih => exact .step (hl a (by simp)) (ih (fun b hb => hl b (by simp [hb])) h)

namespace HasRoots

theorem exists_applyRoots_mem (h : HasRoots W S T v) :
    ∃ l : List ℤ, (∀ a ∈ l, a ∈ S) ∧ applyRoots T l v ∈ W := by
  induction h with
  | mem h => exact ⟨[], by simp, h⟩
  | @step v a ha _ ih =>
    obtain ⟨l, hl, h⟩ := ih
    exact ⟨a :: l, by simpa [ha] using hl, h⟩

theorem mono (h : HasRoots W S T v) (hS : S ⊆ S') : HasRoots W S' T v := by
  induction h with
  | mem h => exact .mem h
  | step ha _ ih => exact .step (hS ha) ih

/-- Roots modulo a subgroup whose vectors have roots are roots. -/
theorem trans {W' : AddSubgroup M} (h : HasRoots W S T v) (hW : ∀ w ∈ W, HasRoots W' S T w) :
    HasRoots W' S T v := by
  induction h with
  | mem h => exact hW _ h
  | step ha _ ih => exact .step ha ih

/-- An additive map that intertwines the operators carries roots to roots. -/
theorem map {M' : Type*} [AddCommGroup M'] {W' : AddSubgroup M'} {T' : M' →+ M'}
    (h : HasRoots W S T v) (f : M →+ M') (hf : ∀ x, f (T x) = T' (f x))
    (hW : ∀ x ∈ W, f x ∈ W') : HasRoots W' S T' (f v) := by
  induction h with
  | mem h => exact .mem (hW _ h)
  | step ha _ ih => exact .step ha (by simpa [hf] using ih)

theorem sub_zsmul (h : HasRoots W S T v) (hUT : ∀ x, U (T x) = T (U x))
    (hU : ∀ x ∈ W, U x ∈ W) (a : ℤ) : HasRoots W S T (U v - a • v) := by
  refine h.map (U - a • AddMonoidHom.id M) (fun x => ?_) fun x hx => ?_
  · simp [hUT]
  · exact W.sub_mem (hU x hx) (W.zsmul_mem hx a)

theorem add_mem (hT : ∀ x ∈ W, T x ∈ W) (hw : HasRoots W S T w) (hv : v ∈ W) :
    HasRoots W S T (v + w) := by
  induction hw generalizing v with
  | mem hw => exact .mem (W.add_mem hv hw)
  | @step w b hb _ ih =>
    refine .step hb ?_
    have : T (v + w) - b • (v + w) = (T v - b • v) + (T w - b • w) := by
      rw [map_add, smul_add]
      abel
    exact this ▸ ih (W.sub_mem (hT v hv) (W.zsmul_mem hv b))

protected theorem add (hT : ∀ x ∈ W, T x ∈ W) (hv : HasRoots W S T v) (hw : HasRoots W S T w) :
    HasRoots W S T (v + w) := by
  induction hv generalizing w with
  | mem hv => exact hw.add_mem hT hv
  | @step v a ha _ ih =>
    refine .step ha ?_
    have : T (v + w) - a • (v + w) = (T v - a • v) + (T w - a • w) := by
      rw [map_add, smul_add]
      abel
    exact this ▸ ih (hw.sub_zsmul (fun _ => rfl) hT a)

/-- **Roots add** under the sum of commuting operators. -/
theorem add_of_commute (hT : ∀ x ∈ W, T x ∈ W) (hU : ∀ x ∈ W, U x ∈ W)
    (hTU : ∀ x, T (U x) = U (T x)) (h : HasRoots W S T v) (h' : HasRoots W S' U v) :
    HasRoots W (S + S') (T + U) v := by
  have hW : ∀ x ∈ W, (T + U) x ∈ W := fun x hx => W.add_mem (hT x hx) (hU x hx)
  suffices H : ∀ C : M →+ M, (∀ x, C (T x) = T (C x)) → (∀ x, C (U x) = U (C x)) →
      (∀ x ∈ W, C x ∈ W) → HasRoots W S' U (C v) → HasRoots W (S + S') (T + U) (C v) from
    H (AddMonoidHom.id M) (fun _ => rfl) (fun _ => rfl) (fun _ => id) h'
  clear h'
  induction h with
  | mem h => exact fun C _ _ hC _ => .mem (hC _ h)
  | @step v a ha h ih =>
    intro C hCT hCU hCW h'
    generalize hx : C v = x at h'
    induction h' generalizing C with
    | mem h' => exact .mem h'
    | @step x b hb h' ih' =>
      subst hx
      refine .step (Set.add_mem_add ha hb) ?_
      have : (T + U) (C v) - (a + b) • C v = C (T v - a • v) + (U (C v) - b • C v) := by
        rw [AddMonoidHom.add_apply, add_smul, map_sub, map_zsmul, hCT]
        abel
      rw [this]
      refine HasRoots.add hW (ih C hCT hCU hCW ?_) ?_
      · have := (HasRoots.step hb h').sub_zsmul hTU hT a
        rwa [← hCT, ← map_zsmul, ← map_sub] at this
      · refine ih' ((U - b • AddMonoidHom.id M).comp C) (fun x => ?_) (fun x => ?_)
          (fun x hx => ?_) (by simp)
        · simp [hCT, hTU]
        · simp [hCU]
        · exact W.sub_mem (hU _ (hCW x hx)) (W.zsmul_mem (hCW x hx) b)

/-- The negative of an operator has the negatives of the roots. -/
protected theorem neg (h : HasRoots W S T v) : HasRoots W (-S) (-T) v := by
  induction h with
  | mem h => exact .mem h
  | @step v a ha _ ih =>
    refine .step (a := -a) (by simpa using ha) ?_
    have := ih.map (T' := -T) (W' := W) (-AddMonoidHom.id M) (by simp) (by simp)
    simpa [add_comm, sub_eq_add_neg] using this

end HasRoots

/-- Additive maps that intertwine two operators intertwine the operators with roots subtracted. -/
theorem map_applyRoots {M' : Type*} [AddCommGroup M'] {T' : M' →+ M'} {f : M →+ M'}
    (hf : ∀ x, f (T x) = T' (f x)) (l : List ℤ) (v : M) :
    f (applyRoots T l v) = applyRoots T' l (f v) := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih => simp only [applyRoots, ih, map_sub, map_zsmul, hf]

/-- **An operator without the root zero is injective** on a rational vector space. -/
theorem injective_of_hasRoots [Module ℚ M] (hS : 0 ∉ S) (h : ∀ v, HasRoots ⊥ S T v) :
    Function.Injective T := by
  refine (injective_iff_map_eq_zero T).2 fun v hv => ?_
  have key : ∀ w, HasRoots ⊥ S T w → T w = 0 → w = 0 := fun w hw => by
    induction hw with
    | mem h => exact fun _ => h
    | @step w a ha _ ih =>
      intro hw
      have h0 : (a : ℚ) • w = 0 := by
        rw [Int.cast_smul_eq_zsmul]
        simpa [hw] using ih (by simp [hw])
      have ha' : (a : ℚ) ≠ 0 := fun h => hS (by rwa [Int.cast_eq_zero.1 h] at ha)
      rw [← one_smul ℚ w, ← inv_mul_cancel₀ ha', mul_smul, h0, smul_zero]
  exact key v (h v) hv

/-- **An operator without the root zero is surjective** on a rational vector space, also between
the vectors of a subspace that it keeps. -/
theorem exists_map_eq_of_hasRoots [Module ℚ M] (hS : 0 ∉ S) (V : Submodule ℚ M)
    (hV : ∀ v ∈ V, T v ∈ V) (h : HasRoots ⊥ S T v) (hv : v ∈ V) : ∃ y ∈ V, T y = v := by
  induction h with
  | mem h => exact ⟨0, V.zero_mem, by rw [map_zero]; exact (AddSubgroup.mem_bot.1 h).symm⟩
  | @step w a ha _ ih =>
    obtain ⟨y, hyV, hy⟩ := ih (V.sub_mem (hV w hv) (V.toAddSubgroup.zsmul_mem hv a))
    have ha' : (a : ℚ) ≠ 0 := fun h => hS (by rwa [Int.cast_eq_zero.1 h] at ha)
    refine ⟨(a : ℚ)⁻¹ • (w - y), V.smul_mem _ (V.sub_mem hv hyV), ?_⟩
    rw [map_rat_smul, map_sub, hy, sub_sub_cancel, ← Int.cast_smul_eq_zsmul ℚ, smul_smul,
      inv_mul_cancel₀ ha', one_smul]

end SatakeTheory.CoarseFunctor.Point
