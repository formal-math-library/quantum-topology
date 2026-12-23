/-
Subspaces given by frames in echelon form.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Pi

/-!
# Echelon frames

A frame in echelon form on a set `K` of coordinates is a family of vectors `g a`, `a ∈ K`, whose
coordinates in `K` are those of the unit vectors.  Its space is the set of vectors equal to the
combination of the frame with their coordinates in `K`, the kernel of the residual map.

* `HodgeRiemann.IsEchelon`, `HodgeRiemann.residual`, `HodgeRiemann.echelonSpace`
* `HodgeRiemann.IsEchelon.eq_zero_of_mem`: the coordinates in `K` are injective on the space.
* `HodgeRiemann.IsEchelon.hyperplane`: the echelon frame of a hyperplane.
-/

open Finset

noncomputable section

namespace HodgeRiemann

variable {X : Type*} [DecidableEq X]

/-- The coordinates in `K` of the vectors `g a`, `a ∈ K`, are those of the unit vectors. -/
def IsEchelon (K : Finset X) (g : X → X → ℂ) : Prop :=
  ∀ a ∈ K, ∀ x ∈ K, g a x = (Pi.single a 1 : X → ℂ) x

/-- A vector less the combination of the frame with its coordinates in `K`. -/
def residual (K : Finset X) (g : X → X → ℂ) : (X → ℂ) →ₗ[ℂ] (X → ℂ) :=
  LinearMap.id - ∑ a ∈ K, (LinearMap.proj (R := ℂ) (φ := fun _ : X => ℂ) a).smulRight (g a)

/-- The space of an echelon frame. -/
def echelonSpace (K : Finset X) (g : X → X → ℂ) : Submodule ℂ (X → ℂ) :=
  LinearMap.ker (residual K g)

variable {K : Finset X} {g : X → X → ℂ}

omit [DecidableEq X] in
theorem residual_apply (y : X → ℂ) : residual K g y = y - ∑ a ∈ K, y a • g a := by
  simp [residual]

omit [DecidableEq X] in
theorem mem_echelonSpace {y : X → ℂ} : y ∈ echelonSpace K g ↔ y = ∑ a ∈ K, y a • g a := by
  rw [echelonSpace, LinearMap.mem_ker, residual_apply, sub_eq_zero]

omit [DecidableEq X] in
theorem echelonSpace_le {S : Submodule ℂ (X → ℂ)} (h : ∀ a ∈ K, g a ∈ S) :
    echelonSpace K g ≤ S := fun y hy => by
  rw [mem_echelonSpace.1 hy]
  exact S.sum_mem fun a ha => S.smul_mem _ (h a ha)

namespace IsEchelon

variable (hg : IsEchelon K g)
include hg

theorem sum_apply (c : X → ℂ) {x : X} (hx : x ∈ K) : (∑ a ∈ K, c a • g a) x = c x := by
  rw [Finset.sum_apply, Finset.sum_eq_single x]
  · simp [hg x hx x hx]
  · intro a ha hax
    simp [hg a ha x hx, Pi.single_eq_of_ne (Ne.symm hax)]
  · exact fun h => absurd hx h

theorem sum_mem (c : X → ℂ) : ∑ a ∈ K, c a • g a ∈ echelonSpace K g :=
  mem_echelonSpace.2 (Finset.sum_congr rfl fun a ha => by rw [hg.sum_apply c ha])

theorem mem {a : X} (ha : a ∈ K) : g a ∈ echelonSpace K g := by
  refine mem_echelonSpace.2 ?_
  rw [Finset.sum_eq_single a]
  · rw [hg a ha a ha, Pi.single_eq_same, one_smul]
  · intro b hb hba
    rw [hg a ha b hb, Pi.single_eq_of_ne hba, zero_smul]
  · exact fun h => absurd ha h

theorem residual_apply_mem (y : X → ℂ) {x : X} (hx : x ∈ K) : residual K g y x = 0 := by
  rw [residual_apply, Pi.sub_apply, hg.sum_apply y hx, sub_self]

omit [DecidableEq X] hg in
/-- The coordinates in `K` are injective on the space. -/
theorem eq_zero_of_mem {y : X → ℂ} (hy : y ∈ echelonSpace K g) (h : ∀ a ∈ K, y a = 0) : y = 0 := by
  rw [mem_echelonSpace.1 hy]
  exact Finset.sum_eq_zero fun a ha => by rw [h a ha, zero_smul]

omit [DecidableEq X] hg in
theorem eq_of_mem {y y' : X → ℂ} (hy : y ∈ echelonSpace K g) (hy' : y' ∈ echelonSpace K g)
    (h : ∀ a ∈ K, y a = y' a) : y = y' :=
  sub_eq_zero.1 (eq_zero_of_mem (sub_mem hy hy') fun a ha => by simp [h a ha])

variable {b : X} (hb : b ∈ K) (γ : X → ℂ)
include hb

/-- The hyperplane with the equation `y b = ∑ γ a * y a` has an echelon frame off `b`. -/
theorem hyperplane : IsEchelon (K.erase b) fun a => g a + γ a • g b := by
  intro a ha x hx
  rw [mem_erase] at ha hx
  simp [hg a ha.2 x hx.2, hg b hb x hx.2, Pi.single_eq_of_ne hx.1]

theorem mem_hyperplane_iff {y : X → ℂ} :
    y ∈ echelonSpace (K.erase b) (fun a => g a + γ a • g b) ↔
      y ∈ echelonSpace K g ∧ y b = ∑ a ∈ K.erase b, γ a * y a := by
  have hsum : ∑ a ∈ K.erase b, y a • (g a + γ a • g b) =
      (∑ a ∈ K.erase b, y a • g a) + (∑ a ∈ K.erase b, γ a * y a) • g b := by
    simp only [smul_add, sum_add_distrib, sum_smul, smul_smul, mul_comm]
  constructor
  · intro hy
    have hy' := mem_echelonSpace.1 hy
    have hmem : y ∈ echelonSpace K g := by
      rw [hy']
      refine Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (add_mem ?_ ?_)
      · exact hg.mem (mem_of_mem_erase ha)
      · exact Submodule.smul_mem _ _ (hg.mem hb)
    refine ⟨hmem, ?_⟩
    conv_lhs => rw [hy', hsum]
    rw [Pi.add_apply, Pi.smul_apply, hg b hb b hb, Pi.single_eq_same, smul_eq_mul, mul_one,
      Finset.sum_apply, Finset.sum_eq_zero, zero_add]
    intro a ha
    simp [hg a (mem_of_mem_erase ha) b hb, Pi.single_eq_of_ne (ne_of_mem_erase ha).symm]
  · rintro ⟨hy, hyb⟩
    rw [mem_echelonSpace, hsum, ← hyb, add_comm, add_sum_erase K (fun a => y a • g a) hb]
    exact mem_echelonSpace.1 hy

end IsEchelon

end HodgeRiemann
