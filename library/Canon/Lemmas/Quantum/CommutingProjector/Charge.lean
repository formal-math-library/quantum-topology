/-
Conjugation of local elements by the exponential of a charge.
-/
import Canon.Lemmas.LatticeDynamics.Heisenberg
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-!
# Charges and their rotations

For on-site charges `q j` in a local net the charge of a finite set is their sum, and a phase
`φ` rotates an element `a` into `exp (i φ Q_X) a exp (-i φ Q_X)`.  With integer spectra the
rotation has period `2 π`; on a local element only the charges on its sites matter; and terms
that keep the charge of their own sites are only changed where they cross the border of `X`.
The last section is the geometry of twisting the terms above a height by the charge of a half
plane, with a hole at the end of the twisted half line.

* `CommutingProjector.chargeSum`: the charge of a finite set.
* `CommutingProjector.exp_two_pi_chargeSum`: the period.
* `CommutingProjector.heisenberg_chargeSum_inter`: locality.
* `CommutingProjector.commute_twist`: when twisted terms commute.
* `CommutingProjector.not_crossing_of_up_ne`: away from the hole a twisted and an untwisted term
  that overlap do not cross the vertical line.
-/

open Finset LatticeDynamics

namespace CommutingProjector

variable {A : Type*} [CStarAlgebra A]

section Rotation

/-- The rotation respects products. -/
theorem heisenberg_mul {H : A} (t : ℝ) (a b : A) :
    heisenberg H t (a * b) = heisenberg H t a * heisenberg H t b := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have h : NormedSpace.exp (-((Complex.I * (t : ℂ)) • H)) *
      NormedSpace.exp ((Complex.I * (t : ℂ)) • H) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl _).neg_left]; simp
  simp only [heisenberg, mul_assoc]
  rw [← mul_assoc (NormedSpace.exp (-((Complex.I * (t : ℂ)) • H)))
    (NormedSpace.exp ((Complex.I * (t : ℂ)) • H)), h, one_mul]

/-- The rotation by a sum of commuting charges is the composite of the two rotations. -/
theorem heisenberg_add_charge {H K : A} (h : Commute H K) (t : ℝ) (a : A) :
    heisenberg (H + K) t a = heisenberg H t (heisenberg K t a) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  set z := Complex.I * (t : ℂ)
  have hc : Commute (z • H) (z • K) := (h.smul_left z).smul_right z
  simp only [heisenberg]
  rw [smul_add, neg_add_rev, NormedSpace.exp_add_of_commute hc,
    NormedSpace.exp_add_of_commute hc.symm.neg_left.neg_right]
  simp only [z, mul_assoc]

/-- A charge that commutes with an element does not rotate it. -/
theorem heisenberg_eq_self {H a : A} (h : Commute H a) (t : ℝ) : heisenberg H t a = a := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  rw [heisenberg, ((h.smul_left (Complex.I * (t : ℂ))).exp_left).eq, mul_assoc,
    ← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right]
  simp

/-- The rotation preserves commutation. -/
theorem commute_heisenberg {H a b : A} (h : Commute a b) (t : ℝ) :
    Commute (heisenberg H t a) (heisenberg H t b) := by
  show _ = _
  rw [← heisenberg_mul, h.eq, heisenberg_mul]

/-- The rotation of a star projection is a star projection. -/
theorem isStarProjection_heisenberg {H p : A} (hH : IsSelfAdjoint H) (hp : IsStarProjection p)
    (t : ℝ) : IsStarProjection (heisenberg H t p) where
  isIdempotentElem := by
    rw [IsIdempotentElem, ← heisenberg_mul, hp.isIdempotentElem.eq]
  isSelfAdjoint := isSelfAdjoint_heisenberg hH t hp.isSelfAdjoint

/-- A self-adjoint element with integer spectrum has exponential one at the imaginary period. -/
theorem exp_two_pi_eq_one {a : A} (ha : IsSelfAdjoint a)
    (hz : ∀ z ∈ spectrum ℂ a, ∃ n : ℤ, z = n) :
    NormedSpace.exp ((Complex.I * (2 * Real.pi : ℝ)) • a) = 1 := by
  set c : ℂ := Complex.I * (2 * Real.pi : ℝ)
  have hn : IsStarNormal a := ha.isStarNormal
  have hca : IsStarNormal (c • a) := hn.smul c
  rw [← CFC.complex_exp_eq_normedSpace_exp (ha := hca), ← cfc_comp_smul c Complex.exp a,
    ← cfc_one ℂ a]
  refine cfc_congr fun z hzs => ?_
  obtain ⟨n, rfl⟩ := hz z hzs
  show Complex.exp (c • (n : ℂ)) = (1 : ℂ)
  rw [smul_eq_mul, ← Complex.exp_int_mul_two_pi_mul_I n]
  congr 1
  simp only [c]
  push_cast
  ring

end Rotation

section Charge

variable {V : Type*}

/-- The charge of a finite set of sites. -/
noncomputable def chargeSum (q : V → A) (X : Finset V) : A := ∑ j ∈ X, q j

variable {q : V → A}

/-- The charge is self-adjoint. -/
theorem isSelfAdjoint_chargeSum (hq : ∀ j, IsSelfAdjoint (q j)) (X : Finset V) :
    IsSelfAdjoint (chargeSum q X) :=
  Finset.sum_induction q IsSelfAdjoint (fun _ _ => IsSelfAdjoint.add) (IsSelfAdjoint.zero A)
    fun j _ => hq j

variable [DecidableEq V]

/-- The charge is additive. -/
theorem chargeSum_union {X Y : Finset V} (h : Disjoint X Y) :
    chargeSum q (X ∪ Y) = chargeSum q X + chargeSum q Y :=
  sum_union h

variable {P : Finset V → StarSubalgebra ℂ A} (hP : IsLocalNet P) (hmem : ∀ j, q j ∈ P {j})
include hP hmem

/-- The charge of a set belongs to the set. -/
theorem chargeSum_mem (X : Finset V) : chargeSum q X ∈ P X :=
  sum_mem fun j hj => hP.mono (singleton_subset_iff.2 hj) (hmem j)

/-- Charges of sites commute. -/
theorem commute_charge (i j : V) : Commute (q i) (q j) := by
  rcases eq_or_ne i j with rfl | h
  · exact Commute.refl _
  · exact hP.commute (disjoint_singleton.2 h) _ (hmem i) _ (hmem j)

/-- Charges of sets commute. -/
theorem commute_chargeSum (X Y : Finset V) : Commute (chargeSum q X) (chargeSum q Y) :=
  Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => commute_charge hP hmem i j

/-- The exponential of the charge is periodic. -/
theorem exp_two_pi_chargeSum (hq : ∀ j, IsSelfAdjoint (q j))
    (hz : ∀ j, ∀ z ∈ spectrum ℂ (q j), ∃ n : ℤ, z = n) (X : Finset V) :
    NormedSpace.exp ((Complex.I * (2 * Real.pi : ℝ)) • chargeSum q X) = 1 := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  induction X using Finset.induction_on with
  | empty => simp [chargeSum]
  | @insert i s hi ih =>
    rw [chargeSum, sum_insert hi, smul_add, NormedSpace.exp_add_of_commute,
      exp_two_pi_eq_one (hq i) (hz i), one_mul]
    · exact ih
    · exact ((Commute.sum_right _ _ _ fun j _ => commute_charge hP hmem i j).smul_left _).smul_right _

/-- **Locality.** On an element of `Y` the rotation by the charge of `X` is that by the charge of
`X ∩ Y`. -/
theorem heisenberg_chargeSum_inter {X Y : Finset V} {a : A} (ha : a ∈ P Y) (t : ℝ) :
    heisenberg (chargeSum q X) t a = heisenberg (chargeSum q (X ∩ Y)) t a := by
  have h : chargeSum q X = chargeSum q (X ∩ Y) + chargeSum q (X \ Y) := by
    rw [← chargeSum_union (disjoint_sdiff_inter X Y).symm, union_comm, sdiff_union_inter]
  rw [h, heisenberg_add_charge (commute_chargeSum hP hmem _ _), heisenberg_eq_self
    (hP.commute sdiff_disjoint _ (chargeSum_mem hP hmem _) _ ha)]

/-- The commutator of the charge of `X` with an element of `Y` is that of `X ∩ Y`. -/
theorem commutator_chargeSum_inter {X Y : Finset V} {a : A} (ha : a ∈ P Y) :
    chargeSum q X * a - a * chargeSum q X =
      chargeSum q (X ∩ Y) * a - a * chargeSum q (X ∩ Y) := by
  have h : chargeSum q X = chargeSum q (X ∩ Y) + chargeSum q (X \ Y) := by
    rw [← chargeSum_union (disjoint_sdiff_inter X Y).symm, union_comm, sdiff_union_inter]
  rw [h, add_mul, mul_add,
    (hP.commute sdiff_disjoint _ (chargeSum_mem hP hmem _) _ ha).eq, add_sub_add_right_eq_sub]

/-- An element of `Y` that keeps the charge of `Y` keeps that of every set containing `Y` or
disjoint from it. -/
theorem commute_chargeSum_of_not_crossing {X Y : Finset V} {a : A} (ha : a ∈ P Y)
    (hc : Commute (chargeSum q Y) a) (h : Y ⊆ X ∨ Disjoint Y X) :
    Commute (chargeSum q X) a := by
  rcases h with h | h
  · rw [← union_sdiff_of_subset h, chargeSum_union disjoint_sdiff]
    exact hc.add_left (hP.commute sdiff_disjoint _ (chargeSum_mem hP hmem _) _ ha)
  · exact hP.commute h.symm _ (chargeSum_mem hP hmem _) _ ha

/-- An element of `Y` that keeps the charge of `Y` is not rotated by the charge of a set that
contains `Y` or is disjoint from it. -/
theorem heisenberg_chargeSum_eq_self {X Y : Finset V} {a : A} (ha : a ∈ P Y)
    (hc : Commute (chargeSum q Y) a) (h : Y ⊆ X ∨ Disjoint Y X) (t : ℝ) :
    heisenberg (chargeSum q X) t a = a :=
  heisenberg_eq_self (commute_chargeSum_of_not_crossing hP hmem ha hc h) t

/-- The rotation by any charge keeps an element in its volume. -/
theorem heisenberg_chargeSum_mem {X Y : Finset V} {a : A} (ha : a ∈ P Y) (t : ℝ) :
    heisenberg (chargeSum q X) t a ∈ P Y := by
  rw [heisenberg_chargeSum_inter hP hmem ha]
  exact heisenberg_mem (hP.isClosed Y)
    (hP.mono inter_subset_right (chargeSum_mem hP hmem _)) ha t

open Classical in
/-- **Twisted terms commute.** Commuting terms, each keeping the charge of its own sites, some
of them rotated by the charge of `X`: they still commute when two that overlap are both rotated
or both left, or else neither crosses the border of `X`. -/
theorem commute_twist {κ : Type*} (S : κ → Finset V) (p : κ → A) (up : κ → Prop)
    (hp : ∀ i, p i ∈ P (S i)) (hc : ∀ i j, Commute (p i) (p j))
    (hQ : ∀ i, Commute (chargeSum q (S i)) (p i)) (X : Finset V) (t : ℝ) {i j : κ}
    (h : Disjoint (S i) (S j) ∨ (up i ↔ up j) ∨
      ((S i ⊆ X ∨ Disjoint (S i) X) ∧ (S j ⊆ X ∨ Disjoint (S j) X))) :
    Commute (if up i then heisenberg (chargeSum q X) t (p i) else p i)
      (if up j then heisenberg (chargeSum q X) t (p j) else p j) := by
  rcases h with h | h | ⟨hi, hj⟩
  · have hm : ∀ k, (if up k then heisenberg (chargeSum q X) t (p k) else p k) ∈ P (S k) := by
      intro k
      split_ifs
      · exact heisenberg_chargeSum_mem hP hmem (hp k) t
      · exact hp k
    exact hP.commute h _ (hm i) _ (hm j)
  · by_cases hu : up i
    · rw [if_pos hu, if_pos (h.1 hu)]
      exact commute_heisenberg (hc i j) t
    · rw [if_neg hu, if_neg (fun h' => hu (h.2 h'))]
      exact hc i j
  · rw [heisenberg_chargeSum_eq_self hP hmem (hp i) (hQ i) hi,
      heisenberg_chargeSum_eq_self hP hmem (hp j) (hQ j) hj, ite_self, ite_self]
    exact hc i j

end Charge

section Geometry

variable {V : Type*} (c₁ c₂ : V → ℤ) {r L : ℤ}

/-- A set of diameter at most `r` all of whose sites have first coordinate beyond `±r` lies on
one side of the vertical line. -/
theorem one_side_of_far (hr : 0 ≤ r) {Z : Finset V}
    (hdiam : ∀ x ∈ Z, ∀ y ∈ Z, |c₁ x - c₁ y| ≤ r) (hfar : ∀ x ∈ Z, r < |c₁ x|) :
    (∀ x ∈ Z, 0 ≤ c₁ x) ∨ ∀ x ∈ Z, c₁ x < 0 := by
  by_contra h
  push Not at h
  obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := h
  have h1 := abs_le.1 (hdiam x hx y hy)
  rcases lt_abs.1 (hfar x hx) with hh | hh <;> rcases lt_abs.1 (hfar y hy) with hk | hk <;> omega

/-- **The hole.** Sets of diameter at most `r` without a site in the box `|x₁| ≤ 3 r`,
`|x₂ + L| ≤ 3 r`, one with a site above the height `-L` and one without, that have a common
site, lie each on one side of the vertical line. -/
theorem not_crossing_of_up_ne (hr : 0 ≤ r) {Z W : Finset V}
    (hZ₁ : ∀ x ∈ Z, ∀ y ∈ Z, |c₁ x - c₁ y| ≤ r) (hZ₂ : ∀ x ∈ Z, ∀ y ∈ Z, |c₂ x - c₂ y| ≤ r)
    (hW₁ : ∀ x ∈ W, ∀ y ∈ W, |c₁ x - c₁ y| ≤ r) (hW₂ : ∀ x ∈ W, ∀ y ∈ W, |c₂ x - c₂ y| ≤ r)
    (hZ : ∀ x ∈ Z, 3 * r < |c₁ x| ∨ 3 * r < |c₂ x + L|)
    (hW : ∀ x ∈ W, 3 * r < |c₁ x| ∨ 3 * r < |c₂ x + L|)
    (hZW : ¬ Disjoint Z W) (hup : ∃ x ∈ Z, -L < c₂ x) (hdown : ∀ x ∈ W, c₂ x ≤ -L) :
    ((∀ x ∈ Z, 0 ≤ c₁ x) ∨ ∀ x ∈ Z, c₁ x < 0) ∧ ((∀ x ∈ W, 0 ≤ c₁ x) ∨ ∀ x ∈ W, c₁ x < 0) := by
  obtain ⟨u, hu, hu'⟩ := hup
  obtain ⟨w, hwZ, hwW⟩ := Finset.not_disjoint_iff.1 hZW
  have hw : -L - r < c₂ w := by linarith [(abs_le.1 (hZ₂ u hu w hwZ)).2]
  have hw' := hdown w hwW
  refine ⟨one_side_of_far c₁ hr hZ₁ fun x hx => ?_, one_side_of_far c₁ hr hW₁ fun x hx => ?_⟩
  · rcases hZ x hx with h | h
    · linarith
    · have h1 := abs_le.1 (hZ₂ x hx w hwZ)
      rcases lt_abs.1 h with h' | h' <;> omega
  · rcases hW x hx with h | h
    · linarith
    · have h1 := abs_le.1 (hW₂ x hx w hwW)
      rcases lt_abs.1 h with h' | h' <;> omega

/-- A set on one side of the vertical line lies inside or outside the part of the half plane in
any finite set that contains it. -/
theorem subset_or_disjoint_filter [DecidableEq V] {Z Λ : Finset V} (hZΛ : Z ⊆ Λ)
    (h : (∀ x ∈ Z, 0 ≤ c₁ x) ∨ ∀ x ∈ Z, c₁ x < 0) :
    Z ⊆ Λ.filter (fun x => 0 ≤ c₁ x) ∨ Disjoint Z (Λ.filter fun x => 0 ≤ c₁ x) := by
  rcases h with h | h
  · exact .inl fun x hx => mem_filter.2 ⟨hZΛ hx, h x hx⟩
  · exact .inr <| disjoint_left.2 fun x hx hx' => by
      have := (mem_filter.1 hx').2
      have := h x hx
      omega

end Geometry

end CommutingProjector
