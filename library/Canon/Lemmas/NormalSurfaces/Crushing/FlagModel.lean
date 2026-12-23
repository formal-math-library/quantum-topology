/-
Polytopes given by their corners, and their chains of faces.
-/
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Pi
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Chains of faces of a polytope

A polytope is cut out of an affine subspace by finitely many affine forms, and its corners are
known with the forms that vanish at each.  The centre of a face is the mean of its corners, and
every point is a combination of the centres of a chain of faces in one way only.  So its points
correspond to those of a space which depends on the incidences of forms and corners alone.

## Main definitions

* `NormalSurfaces.IsCornerModel`: a polytope with its corners.
* `NormalSurfaces.faceCentre`, `NormalSurfaces.flags`, `NormalSurfaces.flagPoint`.

## Main results

* `NormalSurfaces.IsCornerModel.bijOn_flagPoint`: chains of faces give each point once.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function

namespace NormalSurfaces

variable {I J V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A function respects affine combinations of two points. -/
def IsAffineForm (f : V → ℝ) : Prop :=
  ∀ (y z : V) (r : ℝ), f ((1 - r) • y + r • z) = (1 - r) * f y + r * f z

/-- The linear part of an affine form. -/
def IsAffineForm.linearPart {f : V → ℝ} (hf : IsAffineForm f) : V →ₗ[ℝ] ℝ where
  toFun y := f y - f 0
  map_add' y z := by
    have h1 := hf y z (1 / 2)
    have h2 := hf 0 ((1 - 1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z) 2
    have e : (1 - 2 : ℝ) • (0 : V) + (2 : ℝ) • ((1 - 1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z) = y + z := by
      module
    rw [e, h1] at h2
    rw [h2]
    ring
  map_smul' r y := by
    have h := hf 0 y r
    rw [smul_zero, zero_add] at h
    rw [h]
    simp
    ring

/-- An affine form on an affine combination. -/
theorem IsAffineForm.map_sum {f : V → ℝ} (hf : IsAffineForm f) {α : Type*} (s : Finset α)
    {w : α → ℝ} (hw : ∑ a ∈ s, w a = 1) (p : α → V) :
    f (∑ a ∈ s, w a • p a) = ∑ a ∈ s, w a * f (p a) := by
  have h := _root_.map_sum hf.linearPart (fun a => w a • p a) s
  simp only [map_smul, smul_eq_mul] at h
  simp only [IsAffineForm.linearPart, LinearMap.coe_mk, AddHom.coe_mk] at h
  rw [eq_add_of_sub_eq h]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul, sub_add_cancel]

/-- Forms and corners: the points of `W` at which all forms are nonnegative are a compact set,
the corner `j` is one at which exactly the forms in `T j` vanish, and at every point the
vanishing forms vanish together at some corner. -/
structure IsCornerModel (T : J → Finset I) (H : I → V → ℝ) (W : Set V) (v : J → V)
    [TopologicalSpace V] : Prop where
  /-- The forms are affine. -/
  affine : ∀ i, IsAffineForm (H i)
  /-- The subspace holds with two points their line. -/
  line_mem : ∀ y ∈ W, ∀ z ∈ W, ∀ r : ℝ, (1 - r) • y + r • z ∈ W
  /-- The polytope is compact. -/
  compact : IsCompact {y | y ∈ W ∧ ∀ i, 0 ≤ H i y}
  /-- The corners lie in the subspace. -/
  corner_mem : ∀ j, v j ∈ W
  /-- The forms of a corner vanish there. -/
  corner_zero : ∀ j, ∀ i ∈ T j, H i (v j) = 0
  /-- The other forms are positive there. -/
  corner_pos : ∀ j i, i ∉ T j → 0 < H i (v j)
  /-- Forms that vanish together do so at a corner. -/
  exists_corner : ∀ y ∈ W, (∀ i, 0 ≤ H i y) → ∃ j, ∀ i, H i y = 0 → i ∈ T j
  /-- Every set of forms of a corner is the set of forms common to the corners which have it. -/
  pattern : ∀ j, ∀ S ⊆ T j, ∀ i ∉ S, ∃ j', S ⊆ T j' ∧ i ∉ T j'

variable (T : J → Finset I) (v : J → V)

/-- The corners of a face. -/
def faceCorners [Fintype J] [DecidableEq I] (S : Finset I) : Finset J := {j | S ⊆ T j}

/-- The centre of a face is the mean of its corners. -/
noncomputable def faceCentre [Fintype J] [DecidableEq I] (S : Finset I) : V :=
  ∑ j ∈ faceCorners T S, ((faceCorners T S).card : ℝ)⁻¹ • v j

/-- Weights on a chain of faces. -/
def flags [Fintype I] : Set (Finset I → ℝ) :=
  {l | (∀ S, 0 ≤ l S) ∧ ∑ S, l S = 1 ∧ (∀ S, l S ≠ 0 → ∃ j, S ⊆ T j) ∧
    ∀ S S', l S ≠ 0 → l S' ≠ 0 → S ⊆ S' ∨ S' ⊆ S}

/-- The combination of the centres with the given weights. -/
noncomputable def flagPoint [Fintype I] [Fintype J] [DecidableEq I] (l : Finset I → ℝ) : V :=
  ∑ S, l S • faceCentre T v S

variable {T v} {H : I → V → ℝ} {W : Set V} [Fintype I] [DecidableEq I]

/-- The weights of a single face. -/
theorem single_mem_flags {S : Finset I} (h : ∃ j, S ⊆ T j) : Pi.single S 1 ∈ flags T := by
  have key : ∀ S', (Pi.single S 1 : Finset I → ℝ) S' ≠ 0 → S' = S := fun S' h' => by
    by_contra hne
    exact h' (Pi.single_eq_of_ne hne _)
  refine ⟨fun S' => ?_, by simp, fun S' h' => key S' h' ▸ h,
    fun S₁ S₂ h₁ h₂ => Or.inl (by rw [key S₁ h₁, key S₂ h₂])⟩
  by_cases hS : S' = S
  · subst hS; simp
  · simp [Pi.single_eq_of_ne hS]

omit [DecidableEq I] in
/-- A flag has a least face. -/
theorem exists_min_face {l : Finset I → ℝ} (hl : l ∈ flags T) :
    ∃ S₀, l S₀ ≠ 0 ∧ ∀ S, l S ≠ 0 → S₀ ⊆ S := by
  classical
  have hne : (Finset.univ.filter fun S => l S ≠ 0).Nonempty := by
    obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hl.2.1.trans_ne one_ne_zero)
    exact ⟨S, by simp [hS]⟩
  obtain ⟨S₀, hS₀, hmin⟩ := Finset.exists_min_image _ Finset.card hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₀ hmin
  refine ⟨S₀, hS₀, fun S hS => (hl.2.2.2 S₀ S hS₀ hS).elim id fun h => ?_⟩
  rw [Finset.eq_of_subset_of_card_le h (hmin S hS)]

variable [Fintype J]

/-- The point of a single face is its centre. -/
theorem flagPoint_single (S : Finset I) :
    flagPoint T v (Pi.single S 1) = faceCentre T v S := by
  rw [flagPoint, Finset.sum_eq_single S (fun S' _ h => by simp [Pi.single_eq_of_ne h])
    (by simp), Pi.single_eq_same, one_smul]

variable [TopologicalSpace V]

namespace IsCornerModel

omit [Fintype I] in
/-- A set of sides at some corner has a nonempty face. -/
theorem faceCorners_nonempty {j : J} {S : Finset I} (hj : S ⊆ T j) :
    (faceCorners T S).Nonempty := ⟨j, by simpa [faceCorners] using hj⟩

variable (h : IsCornerModel T H W v)
include h

omit [Fintype I] [DecidableEq I] [Fintype J] in
/-- The set of the model is convex. -/
theorem convex : Convex ℝ W := fun y hy z hz a b _ _ hab => by
  obtain rfl : a = 1 - b := by linarith
  exact h.line_mem y hy z hz b

omit [Fintype I] in
/-- The centre of a face lies in the set. -/
theorem faceCentre_mem {S : Finset I} (hS : ∃ j, S ⊆ T j) : faceCentre T v S ∈ W := by
  obtain ⟨j, hj⟩ := hS
  have hc := Finset.card_pos.2 (faceCorners_nonempty (T := T) hj)
  refine h.convex.sum_mem (fun _ _ => by positivity) ?_ fun k _ => h.corner_mem k
  rw [Finset.sum_const, nsmul_eq_mul]
  field_simp

omit [Fintype I] in
/-- A form at the centre of a face is the mean over its corners. -/
theorem form_faceCentre {S : Finset I} (hS : ∃ j, S ⊆ T j) (i : I) :
    H i (faceCentre T v S) =
      ∑ j ∈ faceCorners T S, ((faceCorners T S).card : ℝ)⁻¹ * H i (v j) := by
  obtain ⟨j, hj⟩ := hS
  have hc := Finset.card_pos.2 (faceCorners_nonempty (T := T) hj)
  refine (h.affine i).map_sum _ ?_ _
  rw [Finset.sum_const, nsmul_eq_mul]
  field_simp

omit [Fintype I] [DecidableEq I] [Fintype J] in
/-- The forms are not negative at the corners. -/
theorem form_corner_nonneg (j : J) (i : I) : 0 ≤ H i (v j) := by
  by_cases hi : i ∈ T j
  · exact (h.corner_zero j i hi).ge
  · exact (h.corner_pos j i hi).le

omit [Fintype I] in
/-- The forms are not negative at the centres of the faces. -/
theorem form_faceCentre_nonneg {S : Finset I} (hS : ∃ j, S ⊆ T j) (i : I) :
    0 ≤ H i (faceCentre T v S) := by
  rw [h.form_faceCentre hS]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (h.form_corner_nonneg j i)

omit [Fintype I] in
/-- At the centre of a face exactly the forms of its sides vanish. -/
theorem form_faceCentre_eq_zero {S : Finset I} (hS : ∃ j, S ⊆ T j) {i : I} :
    H i (faceCentre T v S) = 0 ↔ i ∈ S := by
  rw [h.form_faceCentre hS, Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    mul_nonneg (by positivity) (h.form_corner_nonneg j i)]
  constructor
  · intro hz
    by_contra hi
    obtain ⟨j, hj⟩ := hS
    obtain ⟨j', hj', hij'⟩ := h.pattern j S hj i hi
    have hc := Finset.card_pos.2 (faceCorners_nonempty (T := T) hj)
    have h0 := hz j' (by simpa [faceCorners] using hj')
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact absurd h1 (inv_ne_zero (Nat.cast_ne_zero.2 hc.ne'))
    · exact (h.corner_pos j' i hij').ne' h1
  · intro hi j hj
    simp only [faceCorners, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [h.corner_zero j i (hj hi), mul_zero]

/-- The point of a flag lies in the set. -/
theorem flagPoint_mem {l : Finset I → ℝ} (hl : l ∈ flags T) : flagPoint T v l ∈ W := by
  classical
  rw [flagPoint, ← Finset.sum_filter_of_ne (p := fun S => l S ≠ 0) fun S _ hS hz =>
    hS (by rw [hz, zero_smul])]
  refine h.convex.sum_mem (fun S _ => hl.1 S) ?_ fun S hS =>
    h.faceCentre_mem (hl.2.2.1 S (Finset.mem_filter.1 hS).2)
  rw [Finset.sum_filter_ne_zero, hl.2.1]

/-- A form at the point of a flag is the weighted mean over its centres. -/
theorem form_flagPoint {l : Finset I → ℝ} (hl : l ∈ flags T) (i : I) :
    H i (flagPoint T v l) = ∑ S, l S * H i (faceCentre T v S) :=
  (h.affine i).map_sum _ hl.2.1 _

/-- The forms are not negative at the point of a flag. -/
theorem form_flagPoint_nonneg {l : Finset I → ℝ} (hl : l ∈ flags T) (i : I) :
    0 ≤ H i (flagPoint T v l) := by
  rw [h.form_flagPoint hl]
  refine Finset.sum_nonneg fun S _ => ?_
  by_cases hS : l S = 0
  · simp [hS]
  · exact mul_nonneg (hl.1 S) (h.form_faceCentre_nonneg (hl.2.2.1 S hS) i)

/-- A form vanishes at the point of a flag exactly when it belongs to all its faces. -/
theorem form_flagPoint_eq_zero {l : Finset I → ℝ} (hl : l ∈ flags T) {i : I} :
    H i (flagPoint T v l) = 0 ↔ ∀ S, l S ≠ 0 → i ∈ S := by
  rw [h.form_flagPoint hl, Finset.sum_eq_zero_iff_of_nonneg]
  · refine ⟨fun hz S hS => ?_, fun hz S _ => ?_⟩
    · rcases mul_eq_zero.1 (hz S (Finset.mem_univ S)) with h1 | h1
      · exact absurd h1 hS
      · exact (h.form_faceCentre_eq_zero (hl.2.2.1 S hS)).1 h1
    · by_cases hS : l S = 0
      · simp [hS]
      · rw [(h.form_faceCentre_eq_zero (hl.2.2.1 S hS)).2 (hz S hS), mul_zero]
  · intro S _
    by_cases hS : l S = 0
    · simp [hS]
    · exact mul_nonneg (hl.1 S) (h.form_faceCentre_nonneg (hl.2.2.1 S hS) i)

/-- The least face of a flag consists of the forms that vanish at its point. -/
theorem mem_min_face_iff {l : Finset I → ℝ} (hl : l ∈ flags T) {S₀ : Finset I} (h₀ : l S₀ ≠ 0)
    (hmin : ∀ S, l S ≠ 0 → S₀ ⊆ S) {i : I} :
    i ∈ S₀ ↔ H i (flagPoint T v l) = 0 := by
  rw [h.form_flagPoint_eq_zero hl]
  exact ⟨fun hi S hS => hmin S hS hi, fun hi => hi S₀ h₀⟩

/-- A flag without its least face, and the share of the rest. -/
theorem exists_rest {l : Finset I → ℝ} (hl : l ∈ flags T) {S₀ : Finset I} (h₀ : l S₀ ≠ 0)
    (hmin : ∀ S, l S ≠ 0 → S₀ ⊆ S) :
    (1 - l S₀ = 0 ∧ l = Pi.single S₀ 1) ∨ 0 < 1 - l S₀ ∧ ∃ l' ∈ flags T,
      l' S₀ = 0 ∧ l = l S₀ • Pi.single S₀ 1 + (1 - l S₀) • l' ∧
      (∀ S, l' S ≠ 0 → l S ≠ 0 ∧ S ≠ S₀) ∧
      flagPoint T v l = l S₀ • faceCentre T v S₀ + (1 - l S₀) • flagPoint T v l' ∧
      ∃ i ∉ S₀, H i (flagPoint T v l') = 0 := by
  classical
  have hsum : l S₀ + ∑ S ∈ Finset.univ.erase S₀, l S = 1 :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ S₀)).trans hl.2.1
  have hg0 : 0 ≤ 1 - l S₀ := by
    rw [← hsum, add_sub_cancel_left]
    exact Finset.sum_nonneg fun S _ => hl.1 S
  rcases hg0.eq_or_lt' with hg | hg
  · refine Or.inl ⟨hg, funext fun S => ?_⟩
    by_cases hS : S = S₀
    · subst hS; simp; linarith
    · rw [Pi.single_eq_of_ne hS]
      refine (Finset.sum_eq_zero_iff_of_nonneg fun S _ => hl.1 S).1 ?_ S
        (Finset.mem_erase.2 ⟨hS, Finset.mem_univ S⟩)
      linarith
  refine Or.inr ⟨hg, ?_⟩
  let l' : Finset I → ℝ := fun S => if S = S₀ then 0 else l S / (1 - l S₀)
  have hsupp : ∀ S, l' S ≠ 0 → l S ≠ 0 ∧ S ≠ S₀ := fun S hS => by
    by_cases he : S = S₀
    · simp [l', he] at hS
    · refine ⟨fun hz => hS ?_, he⟩
      simp [l', he, hz]
  have heq : l = l S₀ • Pi.single S₀ 1 + (1 - l S₀) • l' := funext fun S => by
    by_cases he : S = S₀
    · simp [l', he]
    · simp [l', he, mul_div_cancel₀ _ hg.ne']
  have hl' : l' ∈ flags T := by
    refine ⟨fun S => ?_, ?_, fun S hS => hl.2.2.1 S (hsupp S hS).1,
      fun S S' hS hS' => hl.2.2.2 S S' (hsupp S hS).1 (hsupp S' hS').1⟩
    · by_cases he : S = S₀
      · simp [l', he]
      · simpa [l', he] using div_nonneg (hl.1 S) hg.le
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ S₀)]
      simp only [l', if_pos, zero_add]
      rw [Finset.sum_congr rfl fun S hS => if_neg (Finset.ne_of_mem_erase hS), ← Finset.sum_div,
        div_eq_one_iff_eq hg.ne']
      linarith
  have hpt : flagPoint T v l =
      l S₀ • faceCentre T v S₀ + (1 - l S₀) • flagPoint T v l' := by
    conv_lhs => rw [heq]
    rw [← flagPoint_single (T := T) (v := v) S₀]
    simp only [flagPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib, Finset.smul_sum]
  obtain ⟨S₁, h₁, hmin₁⟩ := exists_min_face hl'
  have hS₁ : S₀ ⊂ S₁ := (hmin S₁ (hsupp S₁ h₁).1).ssubset_of_ne (hsupp S₁ h₁).2.symm
  obtain ⟨i, hi, hi'⟩ := Finset.exists_of_ssubset hS₁
  exact ⟨l', hl', by simp [l'], heq, hsupp, hpt, i, hi',
    (h.mem_min_face_iff hl' h₁ hmin₁).1 hi⟩

/-- The weight of the least face is determined by the point. -/
theorem weight_le {l l' : Finset I → ℝ} (hl : l ∈ flags T) (hl' : l' ∈ flags T)
    (he : flagPoint T v l = flagPoint T v l') {S₀ : Finset I} (h₀ : l S₀ ≠ 0)
    (hmin : ∀ S, l S ≠ 0 → S₀ ⊆ S) :
    l' S₀ ≤ l S₀ := by
  classical
  rcases h.exists_rest hl h₀ hmin with ⟨hg, -⟩ | ⟨hg, l₁, hl₁, -, -, -, hpt, i, hi, hz⟩
  · have : l' S₀ ≤ 1 := hl'.2.1 ▸ Finset.single_le_sum (fun S _ => hl'.1 S) (Finset.mem_univ S₀)
    linarith
  · have hc : 0 < H i (faceCentre T v S₀) :=
      (h.form_faceCentre_nonneg (hl.2.2.1 S₀ h₀) i).lt_of_ne
        fun e => hi ((h.form_faceCentre_eq_zero (hl.2.2.1 S₀ h₀)).1 e.symm)
    have h1 : H i (flagPoint T v l) = l S₀ * H i (faceCentre T v S₀) := by
      have := h.affine i (faceCentre T v S₀) (flagPoint T v l₁) (1 - l S₀)
      rw [sub_sub_cancel, hz, mul_zero, add_zero] at this
      rw [hpt, this]
    have h2 : l' S₀ * H i (faceCentre T v S₀) ≤ H i (flagPoint T v l') := by
      rw [h.form_flagPoint hl']
      refine Finset.single_le_sum (f := fun S => l' S * H i (faceCentre T v S)) (fun S _ => ?_)
        (Finset.mem_univ S₀)
      by_cases hS : l' S = 0
      · simp [hS]
      · exact mul_nonneg (hl'.1 S) (h.form_faceCentre_nonneg (hl'.2.2.1 S hS) i)
    rw [← he, h1] at h2
    exact le_of_mul_le_mul_right h2 hc

/-- A point has at most one flag. -/
theorem injOn_flagPoint : InjOn (flagPoint T v) (flags T) := by
  classical
  suffices ∀ m : ℕ, ∀ l ∈ flags T, (Finset.univ.filter fun S => l S ≠ 0).card ≤ m →
      ∀ l' ∈ flags T, flagPoint T v l = flagPoint T v l' → l = l' from
    fun l hl l' hl' he => this _ l hl le_rfl l' hl' he
  intro m
  induction m with
  | zero =>
    intro l hl hm
    obtain ⟨S, hS, -⟩ := exists_min_face hl
    have h0 := Finset.card_eq_zero.1 (Nat.le_zero.1 hm)
    simpa [h0] using (show S ∈ Finset.univ.filter fun S => l S ≠ 0 by simp [hS])
  | succ m ih =>
    intro l hl hm l' hl' he
    obtain ⟨S₀, h₀, hmin⟩ := exists_min_face hl
    obtain ⟨S₀', h₀', hmin'⟩ := exists_min_face hl'
    obtain rfl : S₀ = S₀' := Finset.ext fun i => by
      rw [h.mem_min_face_iff hl h₀ hmin, h.mem_min_face_iff hl' h₀' hmin', he]
    have hw : l S₀ = l' S₀ := le_antisymm (h.weight_le hl' hl he.symm h₀' hmin')
      (h.weight_le hl hl' he h₀ hmin)
    rcases h.exists_rest hl h₀ hmin with ⟨hg, h1⟩ | ⟨hg, l₁, hl₁, -, h1, hs₁, hpt, -⟩ <;>
      rcases h.exists_rest hl' h₀' hmin' with ⟨hg', h2⟩ | ⟨hg', l₂, hl₂, -, h2, -, hpt', -⟩
    · rw [h1, h2]
    · linarith
    · linarith
    · have h12 : flagPoint T v l₁ = flagPoint T v l₂ := by
        refine smul_right_injective V hg.ne' ?_
        have := hpt.symm.trans (he.trans hpt')
        rwa [← hw, add_right_inj] at this
      have hlt : (Finset.univ.filter fun S => l₁ S ≠ 0).card <
          (Finset.univ.filter fun S => l S ≠ 0).card := by
        refine Finset.card_lt_card ⟨fun S hS => ?_, fun hsub => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
          exact (hs₁ S hS).1
        · have := hsub (show S₀ ∈ Finset.univ.filter fun S => l S ≠ 0 by simp [h₀])
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
          exact (hs₁ S₀ this).2 rfl
      rw [h1, h2, hw, ih l₁ hl₁ (by omega) l₂ hl₂ h12]

omit [Fintype J] in
/-- The ray from a point of the polytope through another leaves it, so some form that is not
zero at the first falls along it. -/
theorem exists_form_lt [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] {c y : V}
    {S : Finset I} (hcW : c ∈ W) (hy : y ∈ W) (hyc : y ≠ c) (hcS : ∀ i ∈ S, H i c = 0)
    (hmem : ∀ i ∈ S, H i y = 0) (hcpos : ∀ i ∉ S, 0 < H i c) :
    ∃ i ∉ S, H i y < H i c := by
  by_contra hcon
  push Not at hcon
  have hray : ∀ r : ℝ, 0 ≤ r → (1 - r) • c + r • y ∈ {p | p ∈ W ∧ ∀ i, 0 ≤ H i p} := by
    refine fun r hr => ⟨h.line_mem c hcW y hy r, fun i => ?_⟩
    rw [h.affine i c y r]
    by_cases hi : i ∈ S
    · rw [hcS i hi, hmem i hi]; simp
    · nlinarith [hcon i hi, hcpos i hi]
  refine hyc (eq_of_sub_eq_zero ?_)
  set K := {p | p ∈ W ∧ ∀ i, 0 ≤ H i p} with hK
  have hb : Bornology.IsVonNBounded ℝ K :=
    h.compact.isVonNBounded ℝ
  have h0 := hb.smul_tendsto_zero
    (Filter.Eventually.of_forall fun n : ℕ => hray ((n : ℝ) + 1) (by positivity))
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h1 : Filter.Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) • c + (y - c)) Filter.atTop
      (nhds (y - c)) := by
    simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const c).add_const
        (y - c)
  refine tendsto_nhds_unique (h1.congr fun n => ?_) h0
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  show _ = (1 / ((n : ℝ) + 1)) • ((1 - ((n : ℝ) + 1)) • c + ((n : ℝ) + 1) • y)
  match_scalars <;> field_simp
  ring

/-- Every point of the polytope has a flag. -/
theorem exists_flag [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] {y : V} (hy : y ∈ W)
    (hy' : ∀ i, 0 ≤ H i y) :
    ∃ l ∈ flags T, flagPoint T v l = y := by
  classical
  suffices ∀ (m : ℕ) (y : V), y ∈ W → (∀ i, 0 ≤ H i y) →
      Fintype.card I ≤ (Finset.univ.filter fun i => H i y = 0).card + m →
      ∃ l ∈ flags T, flagPoint T v l = y from
    this (Fintype.card I) y hy hy' (Nat.le_add_left _ _)
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro y hy hy' hm
  set S := Finset.univ.filter fun i => H i y = 0 with hS
  have hmem : ∀ i, i ∈ S ↔ H i y = 0 := by simp [hS]
  obtain ⟨j, hj⟩ := h.exists_corner y hy hy'
  have hSj : S ⊆ T j := fun i hi => hj i ((hmem i).1 hi)
  set c := faceCentre T v S with hc
  have hcpos : ∀ i ∉ S, 0 < H i c := fun i hi =>
    (h.form_faceCentre_nonneg ⟨j, hSj⟩ i).lt_of_ne
      fun e => hi ((h.form_faceCentre_eq_zero ⟨j, hSj⟩).1 e.symm)
  have hcS : ∀ i ∈ S, H i c = 0 := fun i hi => (h.form_faceCentre_eq_zero ⟨j, hSj⟩).2 hi
  have hcW : c ∈ W := h.faceCentre_mem ⟨j, hSj⟩
  rcases eq_or_ne y c with hyc | hyc
  · exact ⟨_, single_mem_flags ⟨j, hSj⟩, by rw [flagPoint_single, hyc]⟩
  -- the ray from the centre leaves the polytope
  obtain ⟨i₀, hi₀, hlt₀⟩ := h.exists_form_lt hcW hy hyc hcS (fun i => (hmem i).1) hcpos
  obtain ⟨i₁, hi₁, hmax⟩ := Finset.exists_max_image (Finset.univ \ S)
    (fun i => 1 - H i y / H i c) ⟨i₀, by simp [hi₀]⟩
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hi₁ hmax
  set r := 1 - H i₁ y / H i₁ c with hr
  have hr0 : 0 < r := by
    refine lt_of_lt_of_le ?_ (hmax i₀ hi₀)
    rw [sub_pos, div_lt_one (hcpos i₀ hi₀)]
    exact hlt₀
  have hr1 : r < 1 := by
    have h1 : 0 < H i₁ y := (hy' i₁).lt_of_ne fun e => hi₁ ((hmem i₁).2 e.symm)
    have := div_pos h1 (hcpos i₁ hi₁)
    rw [hr]; linarith
  set p := (1 - r⁻¹) • c + r⁻¹ • y with hp
  have hpW : p ∈ W := h.line_mem c hcW y hy r⁻¹
  have hform : ∀ i, H i p = (H i y - (1 - r) * H i c) / r := fun i => by
    rw [hp, h.affine i c y]; field_simp; ring
  have hp0 : ∀ i, 0 ≤ H i p := fun i => by
    rw [hform]
    refine div_nonneg ?_ hr0.le
    by_cases hi : i ∈ S
    · rw [hcS i hi, (hmem i).1 hi]; simp
    · have := hmax i hi
      rw [sub_le_comm, le_div_iff₀ (hcpos i hi)] at this
      linarith
  have hp1 : H i₁ p = 0 := by
    rw [hform, hr, sub_sub_cancel, div_mul_cancel₀ _ (hcpos i₁ hi₁).ne', sub_self, zero_div]
  have hpS : insert i₁ S ⊆ Finset.univ.filter fun i => H i p = 0 := fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hp1
    · rw [hform, hcS i hi, (hmem i).1 hi]; simp
  have hcard := (Finset.card_le_card hpS).trans' (Finset.card_insert_of_notMem hi₁).ge
  have hle := Finset.card_le_univ (Finset.univ.filter fun i => H i p = 0)
  obtain ⟨l', hl', hpt⟩ := ih (m - 1) (by omega) p hpW hp0 (by omega)
  obtain ⟨S₁, h₁, hmin₁⟩ := exists_min_face hl'
  have hsub : ∀ S', l' S' ≠ 0 → S ⊆ S' ∧ i₁ ∈ S' := fun S' hS' => by
    refine ⟨fun i hi => hmin₁ S' hS' ((h.mem_min_face_iff hl' h₁ hmin₁).2 ?_),
      hmin₁ S' hS' ((h.mem_min_face_iff hl' h₁ hmin₁).2 (hpt.symm ▸ hp1))⟩
    rw [hpt]
    simpa using hpS (Finset.mem_insert_of_mem hi)
  have hzero : l' S = 0 := by
    by_contra hz
    exact hi₁ (hsub S hz).2
  refine ⟨(1 - r) • Pi.single S 1 + r • l', ⟨fun S' => ?_, ?_, ?_, ?_⟩, ?_⟩
  · have := single_mem_flags (T := T) ⟨j, hSj⟩
    have := this.1 S'
    have := hl'.1 S'
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg (by linarith) ‹_›) (mul_nonneg hr0.le ‹_›)
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hl'.2.1]
  · intro S' hS'
    by_cases he : S' = S
    · exact ⟨j, he ▸ hSj⟩
    · refine hl'.2.2.1 S' fun hz => hS' ?_
      simp [Pi.single_eq_of_ne he, hz]
  · have hcases : ∀ S', ((1 - r) • Pi.single S 1 + r • l' : Finset I → ℝ) S' ≠ 0 →
        S' = S ∨ l' S' ≠ 0 := fun S' hS' => by
      refine or_iff_not_imp_left.2 fun he hz => hS' ?_
      simp [Pi.single_eq_of_ne he, hz]
    intro S₂ S₃ h₂ h₃
    rcases hcases S₂ h₂ with rfl | h₂ <;> rcases hcases S₃ h₃ with rfl | h₃
    · exact Or.inl subset_rfl
    · exact Or.inl (hsub S₃ h₃).1
    · exact Or.inr (hsub S₂ h₂).1
    · exact hl'.2.2.2 S₂ S₃ h₂ h₃
  · simp only [flagPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib, ← Finset.smul_sum]
    change (1 - r) • flagPoint T v (Pi.single S 1) + r • flagPoint T v l' = y
    rw [flagPoint_single, hpt, ← hc, hp, smul_add, smul_smul, smul_smul,
      mul_inv_cancel₀ hr0.ne', one_smul, mul_sub, mul_inv_cancel₀ hr0.ne', mul_one]
    module

/-- **Chains of faces give every point once.** -/
theorem bijOn_flagPoint [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] :
    BijOn (flagPoint T v) (flags T) {y | y ∈ W ∧ ∀ i, 0 ≤ H i y} :=
  ⟨fun _ hl => ⟨h.flagPoint_mem hl, h.form_flagPoint_nonneg hl⟩, h.injOn_flagPoint,
    fun _ hy => h.exists_flag hy.1 hy.2⟩

end IsCornerModel

end NormalSurfaces
