/-
The places of a chain of annuli.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.ChainTorus

/-!
# The places of a chain of annuli

Annuli at different places of a chain share points of their rims only, and both rims of an
annulus lie in the neighbouring annuli.

## Main results

* `LowDimensionalTopology.Chambers.AnnulusChain.isRim_of_eq`: annuli at different places meet along rims.
* `LowDimensionalTopology.Chambers.AnnulusChain.exists_neighbour_of_isRim`: rims lie in neighbours.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace LowDimensionalTopology.Chambers.AnnulusChain

variable {T : Type} [TopologicalSpace T] {κ : Type*} {kind : κ → Bool}
  {j : κ → C(Circle × I, T)} (C : AnnulusChain kind j)

variable [T2Space T] (hj : ∀ k, Injective (j k))
include C hj

/-- A point of an annulus has the angle of a number at the place, a whole one only on a rim. -/
theorem exists_level (i : ℤ) (q : Circle × I) :
    ∃ s : ℝ, (i : ℝ) ≤ s ∧ s ≤ i + 1 ∧
      C.angle (j (C.index i) q) = Circle.exp (Real.pi / C.len * s) ∧
      ((s = i ∨ s = i + 1) → q.2 = 0 ∨ q.2 = 1) := by
  obtain ⟨h, hh, h0, h1⟩ := C.exists_height hj i
  obtain ⟨z, t⟩ := q
  have hle : (i : ℝ) ≤ i + 1 := by linarith
  obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Icc (i : ℝ) (i + 1), h s = t := by
    have hc := h.continuous.continuousOn (s := Icc (i : ℝ) (i + 1))
    have hends : sideHeight (C.side i) ∈ h '' Icc (i : ℝ) (i + 1) ∧
        sideHeight (!C.side i) ∈ h '' Icc (i : ℝ) (i + 1) :=
      ⟨⟨i, left_mem_Icc.2 hle, h0⟩, ⟨(i + 1 : ℤ), by push_cast; exact right_mem_Icc.2 hle, h1⟩⟩
    have hconn : IsPreconnected (h '' Icc (i : ℝ) (i + 1)) := isPreconnected_Icc.image _ hc
    have h01 : (0 : I) ∈ h '' Icc (i : ℝ) (i + 1) ∧ (1 : I) ∈ h '' Icc (i : ℝ) (i + 1) := by
      cases hb : C.side i <;> simp [sideHeight, hb] at hends <;> simp [hends]
    exact hconn.Icc_subset h01.1 h01.2 ⟨t.2.1, t.2.2⟩
  refine ⟨s, hs.1, hs.2, ?_, fun hends => ?_⟩
  · obtain ⟨w, hw⟩ := hh s hs
    rw [C.angle_core _ _ z w, hw, C.angle_curve]
  · rcases hends with rfl | rfl
    · rw [h0]
      cases C.side i <;> simp [sideHeight]
    · rw [show (i : ℝ) + 1 = ((i + 1 : ℤ) : ℝ) by push_cast; rfl, h1]
      cases C.side i <;> simp [sideHeight]

/-- **Annuli at different places meet along rims only.** -/
theorem isRim_of_eq {k k' : κ} (hk : k ≠ k') {q q' : Circle × I} (h : j k q = j k' q') :
    q.2 = 0 ∨ q.2 = 1 := by
  obtain ⟨i, rfl⟩ := C.surjective k
  obtain ⟨i', rfl⟩ := C.surjective k'
  obtain ⟨s, hs0, hs1, hs, hrim⟩ := C.exists_level hj i q
  obtain ⟨s', hs0', hs1', hs', -⟩ := C.exists_level hj i' q'
  rw [h, hs'] at hs
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hs
  have hlen : (C.len : ℝ) ≠ 0 := Nat.cast_ne_zero.2 C.len_pos.ne'
  have hss : s' = s + m * (2 * C.len : ℕ) := by
    field_simp at hm
    push_cast
    nlinarith [Real.pi_pos]
  have hne : i' - m * (2 * C.len : ℕ) ≠ i := fun e =>
    hk ((C.index_eq_iff i i').2 ⟨-m, by rw [← e]; ring⟩)
  refine hrim ?_
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left
    have : ((i' - m * (2 * C.len : ℕ) + 1 : ℤ) : ℝ) ≤ i := Int.cast_le.2 (by omega)
    push_cast at this hss
    linarith
  · right
    have : ((i + 1 : ℤ) : ℝ) ≤ (i' - m * (2 * C.len : ℕ) : ℤ) := Int.cast_le.2 (by omega)
    push_cast at this hss
    linarith

omit hj [T2Space T] in
/-- **The rims of an annulus lie in the neighbouring annuli.** -/
theorem exists_neighbour_of_isRim (i : ℤ) {q : Circle × I} (hq : q.2 = 0 ∨ q.2 = 1) :
    j (C.index i) q ∈ range (j (C.index (i - 1))) ∨
      j (C.index i) q ∈ range (j (C.index (i + 1))) := by
  obtain ⟨z, t⟩ := q
  have ht : t = sideHeight (C.side i) ∨ t = sideHeight (!C.side i) := by
    cases C.side i <;> rcases hq with rfl | rfl <;> simp [sideHeight]
  rcases ht with rfl | rfl
  · obtain ⟨z', hz'⟩ := (C.rim_eq (i - 1)).superset
      (by rw [sub_add_cancel]; exact ⟨z, rfl⟩)
    exact .inl ⟨_, hz'⟩
  · obtain ⟨z', hz'⟩ := (C.rim_eq i).subset ⟨z, rfl⟩
    exact .inr ⟨_, hz'⟩

end LowDimensionalTopology.Chambers.AnnulusChain

end
