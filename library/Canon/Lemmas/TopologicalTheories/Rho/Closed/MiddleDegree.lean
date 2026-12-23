/-
A pairing of complementary degrees on the cocycles reduces to the middle degree.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Closed.DoubledSignature

/-!
# Reduction to the middle degree

Let `d` raise a degree by one and let a hermitian matrix `F` pair only degrees with sum `2 m`.
The cocycles of degree above `m` are isotropic for `F`, and on their orthogonal `F` sees only the
component of degree `m`.  So the signature of `F` on the cocycles is the one on the cocycles of
degree `m`.

## Main definitions

* `FarTopology.Rho.degreePart`: the component of a column in a set of degrees.
* `FarTopology.Rho.MiddleCocycles`: the cocycles of one degree.

## Main results

* `FarTopology.Rho.hasPairingSignature_middleCocycles`: the signature is that of the middle degree.
-/

open Matrix GroupRing TopologicalFour TopologicalFour.LTwo TopologicalFour.InfiniteRank

noncomputable section

namespace FarTopology.Rho

attribute [local instance] groupStarRing

variable {Γ : Type} [Group Γ] {J : Type} [Fintype J] {deg : J → ℕ}
  {F d : Matrix J J (MonoidAlgebra ℂ Γ)}

/-- The component of a column in the degrees with the property `P`. -/
def degreePart (deg : J → ℕ) (P : ℕ → Prop) [DecidablePred P] (x : J → MonoidAlgebra ℂ Γ) :
    J → MonoidAlgebra ℂ Γ :=
  fun i => if P (deg i) then x i else 0

/-- The cocycles of degree `m`. -/
abbrev MiddleCocycles (deg : J → ℕ) (m : ℕ) (d : Matrix J J (MonoidAlgebra ℂ Γ)) : Type :=
  {x : J → MonoidAlgebra ℂ Γ // d.mulVec x = 0 ∧ ∀ i, deg i ≠ m → x i = 0}

/-- The components of a cocycle of a homogeneous differential are cocycles. -/
theorem mulVec_degreePart (hd : ∀ i j, d i j ≠ 0 → deg i = deg j + 1) (P : ℕ → Prop)
    [DecidablePred P] {x : J → MonoidAlgebra ℂ Γ} (hx : d.mulVec x = 0) :
    d.mulVec (degreePart deg P x) = 0 := by
  funext i
  have hsum : d.mulVec (degreePart deg P x) i =
      if P (deg i - 1) then d.mulVec x i else 0 := by
    simp only [mulVec, dotProduct]
    split_ifs with hP
    · refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : d i j = 0
      · simp [h]
      · rw [degreePart, if_pos (by rwa [hd i j h, Nat.add_sub_cancel] at hP)]
    · refine Finset.sum_eq_zero fun j _ => ?_
      by_cases h : d i j = 0
      · simp [h]
      · rw [degreePart, if_neg (by rwa [hd i j h, Nat.add_sub_cancel] at hP), mul_zero]
  rw [hsum, hx]
  simp

/-- Columns in degrees that the matrix does not join pair to zero. -/
theorem formPairing_eq_zero_of_degree (x y : J → MonoidAlgebra ℂ Γ)
    (h : ∀ i j, x i ≠ 0 → y j ≠ 0 → F i j = 0) : formPairing F x y = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hx : x i = 0
  · simp [hx]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => ?_)
  by_cases hy : y j = 0
  · simp [hy]
  · simp [h i j hx hy]

/-- The pairing is additive in the second column. -/
theorem formPairing_add_right (x y y' : J → MonoidAlgebra ℂ Γ) :
    formPairing F x (y + y') = formPairing F x y + formPairing F x y' := by
  rw [formPairing, mulVec_add, dotProduct_add]
  rfl

/-- **The middle degree** carries the signature of a pairing of complementary degrees. -/
theorem hasPairingSignature_middleCocycles [NoZeroDivisors (MonoidAlgebra ℂ Γ)]
    (hΓ : HasFolnerSets Γ) {m : ℕ} (hF : F.IsHermitian)
    (hFdeg : ∀ i j, F i j ≠ 0 → deg i + deg j = 2 * m)
    (hd : ∀ i j, d i j ≠ 0 → deg i = deg j + 1) {t : ℝ}
    (ht : HasPairingSignature (kerPairing F d) t) :
    HasPairingSignature (fun x y : MiddleCocycles deg m d => formPairing F x.1 y.1) t := by
  have hA := hermitianPairing_formPairing hF
  set B := kerPairing F d with hBdef
  have hB : HermitianPairing B := ⟨fun x y => hA.symm x.1 y.1,
    fun x x' y => hA.add_left x.1 x'.1 y.1, fun r x y => hA.smul_left r x.1 y.1⟩
  let L : Submodule (MonoidAlgebra ℂ Γ)ᵐᵒᵖ (columnKer d) :=
    { carrier := {x | ∀ i, deg i ≤ m → x.1 i = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun hx hy i hi => by simp [hx i hi, hy i hi]
      smul_mem' := fun r x hx i hi => by simp [hx i hi] }
  have hzero : ∀ x y : J → MonoidAlgebra ℂ Γ,
      (∀ i j, x i ≠ 0 → y j ≠ 0 → deg i + deg j ≠ 2 * m) → formPairing F x y = 0 := fun x y h =>
    formPairing_eq_zero_of_degree x y fun i j hx hy => by
      by_contra hne
      exact h i j hx hy (hFdeg i j hne)
  have hL : ∀ x ∈ L, ∀ y ∈ L, B x y = 0 := fun x hx y hy => hzero _ _ fun i j hi hj => by
    have h1 : ¬deg i ≤ m := fun h => hi (hx i h)
    have h2 : ¬deg j ≤ m := fun h => hj (hy j h)
    omega
  have hs := hB.hasPairingSignature_orth hΓ ht L hL
  have hmid : ∀ (x : J → MonoidAlgebra ℂ Γ) i, deg i ≠ m → degreePart deg (· = m) x i = 0 :=
    fun x i h => if_neg h
  let f : {x : columnKer d // ∀ l ∈ L, B x l = 0} → MiddleCocycles deg m d := fun x =>
    ⟨degreePart deg (· = m) x.1.1, mulVec_degreePart hd _ x.1.2, hmid _⟩
  let g : MiddleCocycles deg m d → {x : columnKer d // ∀ l ∈ L, B x l = 0} := fun z =>
    ⟨⟨z.1, z.2.1⟩, fun l hl => hzero _ _ fun i j hi hj => by
      have h1 : deg i = m := by_contra fun h => hi (z.2.2 i h)
      have h2 : ¬deg j ≤ m := fun h => hj (hl j h)
      omega⟩
  have hsym : ∀ x y : MiddleCocycles deg m d,
      formPairing F x.1 y.1 = adjointElement (formPairing F y.1 x.1) := fun x y => hA.symm x.1 y.1
  have hsurj : ∀ z : MiddleCocycles deg m d, ∃ x, ∀ w : MiddleCocycles deg m d,
      formPairing F z.1 w.1 = formPairing F (f x).1 w.1 := fun z => ⟨g z, fun w => by
    refine congrArg (formPairing F · w.1) (funext fun i => ?_)
    show z.1 i = degreePart deg (· = m) z.1 i
    rw [degreePart]
    split_ifs with h
    · rfl
    · exact z.2.2 i h⟩
  have hval : ∀ x y : {x : columnKer d // ∀ l ∈ L, B x l = 0},
      formPairing F (f x).1 (f y).1 = B x.1 y.1 := fun x y => by
    set xm := degreePart deg (· = m) x.1.1 with hxm
    set ym := degreePart deg (· = m) y.1.1
    set xh := degreePart deg (m < ·) x.1.1
    set yh := degreePart deg (m < ·) y.1.1
    set yl := degreePart deg (· < m) y.1.1
    have hmem : ∀ z : J → MonoidAlgebra ℂ Γ, ∀ hz : d.mulVec z = 0,
        (⟨degreePart deg (m < ·) z, mulVec_degreePart hd _ hz⟩ : columnKer d) ∈ L :=
      fun z hz i hi => if_neg hi.not_gt
    have hsplit : y.1.1 = yl + (ym + yh) := funext fun i => by
      rcases lt_trichotomy (deg i) m with h | h | h
      · simp [yl, ym, yh, degreePart, h, h.ne, h.not_gt]
      · simp [yl, ym, yh, degreePart, h]
      · simp [yl, ym, yh, degreePart, h, h.ne', h.not_gt]
    have e1 : formPairing F x.1.1 yh = 0 := by
      have h0 : B x.1 ⟨yh, mulVec_degreePart hd _ y.1.2⟩ = 0 := x.2 _ (hmem y.1.1 y.1.2)
      exact h0
    have e2 : formPairing F xh y.1.1 = 0 := by
      have h0 : B y.1 ⟨xh, mulVec_degreePart hd _ x.1.2⟩ = 0 := y.2 _ (hmem _ x.1.2)
      rw [hA.symm xh y.1.1, show formPairing F y.1.1 xh = 0 from h0]
      simp
    have e3 : formPairing F xh y.1.1 = formPairing F xh yl := by
      rw [hsplit, formPairing_add_right, add_eq_left]
      refine hzero _ _ fun i j hi hj => ?_
      have h1 : m < deg i := by_contra fun h => hi (if_neg h)
      have h2 : ¬deg j < m := fun h => hj (by simp [ym, yh, degreePart, h.ne, h.not_gt])
      omega
    have e4 : formPairing F x.1.1 yl = formPairing F xh yl := by
      refine eq_of_sub_eq_zero ?_
      rw [formPairing, formPairing, ← sub_dotProduct, ← star_sub]
      refine hzero _ _ fun i j hi hj => ?_
      have h1 : ¬m < deg i := fun h => hi (by simp [xh, degreePart, h])
      have h2 : deg j < m := by_contra fun h => hj (if_neg h)
      omega
    have e5 : formPairing F x.1.1 ym = formPairing F xm ym := by
      refine eq_of_sub_eq_zero ?_
      rw [formPairing, formPairing, ← sub_dotProduct, ← star_sub]
      refine hzero _ _ fun i j hi hj => ?_
      have h1 : deg i ≠ m := fun h => hi (by simp [xm, degreePart, h])
      have h2 : deg j = m := by_contra fun h => hj (if_neg h)
      omega
    show formPairing F xm ym = formPairing F x.1.1 y.1.1
    rw [hsplit, formPairing_add_right, formPairing_add_right, e4, ← e3, e2, e1, e5, zero_add,
      add_zero]
  exact HasPairingSignature.of_map (B := fun x y : {x : columnKer d // ∀ l ∈ L, B x l = 0} =>
      B x.1 y.1) (B' := fun x y : MiddleCocycles deg m d => formPairing F x.1 y.1)
    f hval hsym hsurj hs

end FarTopology.Rho

end
