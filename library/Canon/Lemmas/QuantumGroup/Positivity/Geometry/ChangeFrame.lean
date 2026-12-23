/-
The change between echelon frames of one space.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Geometry.Echelon
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Changes of echelon frames

The space of an echelon frame on `K'` has an echelon frame on a set `K` of the same size exactly
when the matrix of the coordinates in `K` of the frame is invertible; the new frame is the old
one times the inverse matrix.

* `HodgeRiemann.IsEchelon.finrank_echelonSpace`: the dimension.
* `HodgeRiemann.changeMatrix`, `HodgeRiemann.changedFrame`
* `HodgeRiemann.IsEchelon.changedFrame_spec`: the new frame.
* `HodgeRiemann.IsEchelon.det_changeMatrix_ne_zero`: its existence forces invertibility.
-/

open Finset

noncomputable section

namespace HodgeRiemann

variable {X : Type*} [DecidableEq X] {K K' : Finset X} (e : K ≃ K') (g : X → X → ℂ)

/-- The coordinates in `K` of the frame vectors. -/
def changeMatrix : Matrix K K ℂ :=
  Matrix.of fun x y => g (e x) y

/-- The frame times the inverse of the matrix of its coordinates in `K`. -/
def changedFrame (a : X) : X → ℂ :=
  if ha : a ∈ K then ∑ x, (changeMatrix e g)⁻¹ ⟨a, ha⟩ x • g (e x) else 0

variable {e g} {h : X → X → ℂ}

namespace IsEchelon

/-- The coordinates in `K` identify the space of a frame with the functions on `K`. -/
theorem finrank_echelonSpace (hg : IsEchelon K g) :
    Module.finrank ℂ (echelonSpace K g) = K.card := by
  have hinj : Function.Injective
      ((LinearMap.funLeft ℂ ℂ (Subtype.val : K → X)).comp (echelonSpace K g).subtype) := by
    rintro ⟨y, hy⟩ ⟨y', hy'⟩ hyy
    exact Subtype.ext (eq_of_mem hy hy' fun a ha => congrFun hyy ⟨a, ha⟩)
  have hsurj : Function.Surjective
      ((LinearMap.funLeft ℂ ℂ (Subtype.val : K → X)).comp (echelonSpace K g).subtype) := by
    intro c
    refine ⟨⟨_, hg.sum_mem fun a => if ha : a ∈ K then c ⟨a, ha⟩ else 0⟩, ?_⟩
    funext x
    change (∑ a ∈ K, _ • g a) (x : X) = c x
    rw [hg.sum_apply _ x.2, dif_pos x.2]
  rw [(LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_pi, Fintype.card_coe]

/-- If the matrix of the coordinates in `K` is invertible, the changed frame is an echelon frame
on `K` of the same space. -/
theorem changedFrame_spec (hg : IsEchelon K' g) (hdet : (changeMatrix e g).det ≠ 0) :
    IsEchelon K (changedFrame e g) ∧ echelonSpace K (changedFrame e g) = echelonSpace K' g := by
  have hinv := Matrix.nonsing_inv_mul (changeMatrix e g) (isUnit_iff_ne_zero.2 hdet)
  have hinv' := Matrix.mul_nonsing_inv (changeMatrix e g) (isUnit_iff_ne_zero.2 hdet)
  have hech : IsEchelon K (changedFrame e g) := fun a ha y hy => by
    have h := congrFun (congrFun hinv ⟨a, ha⟩) ⟨y, hy⟩
    rw [changedFrame, dif_pos ha, Finset.sum_apply]
    simp only [Matrix.mul_apply, changeMatrix, Matrix.of_apply] at h
    simp only [Pi.smul_apply, smul_eq_mul, changeMatrix]
    refine h.trans ?_
    rw [Matrix.one_apply]
    by_cases hay : a = y
    · subst hay; simp
    · simp [hay, Subtype.ext_iff]
  refine ⟨hech, le_antisymm (echelonSpace_le fun a ha => ?_) (echelonSpace_le fun a ha => ?_)⟩
  · rw [changedFrame, dif_pos ha]
    exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (hg.mem (e x).2)
  · obtain ⟨x₀, hx₀⟩ := e.surjective ⟨a, ha⟩
    have heq : g a = ∑ y : K, changeMatrix e g x₀ y • changedFrame e g y := by
      have h1 : ∀ y : K, changedFrame e g y =
          ∑ x, (changeMatrix e g)⁻¹ y x • g (e x) := fun y => by
        rw [changedFrame, dif_pos y.2]
      simp only [h1, smul_sum, smul_smul]
      rw [sum_comm]
      simp only [← sum_smul, ← Matrix.mul_apply, hinv']
      rw [Finset.sum_eq_single x₀]
      · rw [Matrix.one_apply_eq, one_smul, hx₀]
      · intro x _ hx
        rw [Matrix.one_apply_ne (Ne.symm hx), zero_smul]
      · exact fun h => absurd (mem_univ _) h
    rw [heq]
    exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (hech.mem y.2)

/-- An echelon frame on `K` of the same space forces an invertible matrix. -/
theorem det_changeMatrix_ne_zero (hh : IsEchelon K h)
    (heq : echelonSpace K h = echelonSpace K' g) : (changeMatrix e g).det ≠ 0 := by
  have hmul : Matrix.of (fun a x : K => h a (e x)) * changeMatrix e g = 1 := by
    ext a y
    have hexp := congrFun (mem_echelonSpace.1 (heq ▸ hh.mem a.2 : h a ∈ echelonSpace K' g))
      (y : X)
    rw [hh a a.2 y y.2, Finset.sum_apply, ← Finset.sum_coe_sort, ← e.sum_comp] at hexp
    simp only [Matrix.mul_apply, Matrix.of_apply, changeMatrix]
    refine hexp.symm.trans ?_
    rw [Matrix.one_apply]
    by_cases hay : a = y
    · subst hay; simp
    · simp [hay]
  intro h0
  simpa [h0] using congrArg Matrix.det hmul

end IsEchelon

end HodgeRiemann
