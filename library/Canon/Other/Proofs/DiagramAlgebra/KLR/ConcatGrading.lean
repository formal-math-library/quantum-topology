import Canon.Other.Proofs.DiagramAlgebra.KLR.Concat

/-!
# Juxtaposition respects the grading

A multiplicative linear map out of a KLR algebra that sends `1` and each homogeneous generator to
an element of the right degree preserves degrees; hence so does juxtaposition.
-/

noncomputable section

namespace Canon.KLR

universe u v

open scoped TensorProduct

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] (P : KLRParameters D k)
  {ν : I →₀ ℕ}

lemma map_mem_of_generators {B : Type*} [NonUnitalRing B] [Module k B] (W : ℤ → Submodule k B)
    (hmul : ∀ ⦃i j⦄ ⦃y z : B⦄, y ∈ W i → z ∈ W j → y * z ∈ W (i + j))
    (f : KLRAlgebra P ν →ₙₐ[k] B) (h1 : f 1 ∈ W 0) (he : ∀ s, f (e P s) ∈ W 0)
    (hx : ∀ a s, f (x P ν a * e P s) ∈ W (dotDegree D s.1 a))
    (ht : ∀ a s, f (tau P ν a * e P s) ∈ W (crossingDegree D s.1 a)) {n : ℤ}
    {r : KLRAlgebra P ν} (hr : r ∈ degreePiece P ν n) : f r ∈ W n := by
  let S : ℤ → Submodule k (KLRAlgebra P ν) := fun j =>
    degreePiece P ν j ⊓ (W j).comap (f : KLRAlgebra P ν →ₗ[k] B)
  have key : r ∈ ⨆ j, S j := by
    clear hr
    induction r using KLR.induction with
    | algebraMap c =>
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _
        (Submodule.mem_iSup_of_mem 0 ⟨SetLike.GradedOne.one_mem (A := degreePiece P ν), h1⟩)
    | e s => exact Submodule.mem_iSup_of_mem 0 ⟨e_mem_degreePiece P s, he s⟩
    | x a =>
      rw [← mul_one (x P ν a), ← sum_e P, Finset.mul_sum]
      exact sum_mem fun s _ =>
        Submodule.mem_iSup_of_mem _ ⟨x_mul_e_mem_degreePiece P a s, hx a s⟩
    | tau a =>
      rw [← mul_one (tau P ν a), ← sum_e P, Finset.mul_sum]
      exact sum_mem fun s _ =>
        Submodule.mem_iSup_of_mem _ ⟨tau_mul_e_mem_degreePiece P a s, ht a s⟩
    | add a b ha hb => exact add_mem ha hb
    | mul a b ha hb =>
      refine Submodule.iSup_induction _ (motive := (· * b ∈ ⨆ j, S j)) ha
        (fun i a' ha' => ?_) (by simp) (fun y z hy hz => by simpa [add_mul] using add_mem hy hz)
      refine Submodule.iSup_induction _ (motive := (a' * · ∈ ⨆ j, S j)) hb
        (fun j b' hb' => Submodule.mem_iSup_of_mem (i + j)
          ⟨SetLike.GradedMul.mul_mem ha'.1 hb'.1, ?_⟩)
        (by simp) fun y z hy hz => by simpa [mul_add] using add_mem hy hz
      show f (a' * b') ∈ W (i + j)
      rw [map_mul]
      exact hmul ha'.2 hb'.2
  have hcoeff : f ((degreeMap P ν r).coeff n) ∈ W n := by
    refine Submodule.iSup_induction _
      (motive := fun y => f ((degreeMap P ν y).coeff n) ∈ W n) key
      (fun j y hy => ?_) (by simp) (fun y z hy hz => by simpa using add_mem hy hz)
    rw [(mem_degreePiece P ν).1 hy.1]
    rcases eq_or_ne j n with rfl | hj
    · simpa using hy.2
    · simp [hj]
  rwa [(mem_degreePiece P ν).1 hr, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    at hcoeff

variable (ν) (ν' : I →₀ ℕ)

lemma concatUnit_mem_degreePiece : concatUnit P ν ν' ∈ degreePiece P (ν + ν') 0 :=
  sum_mem fun _ _ => sum_mem fun _ _ => e_mem_degreePiece P _

/-- The non-unital homomorphism underlying left placement. -/
def leftPlacementVal : KLRAlgebra P ν →ₙₐ[k] KLRAlgebra P (ν + ν') where
  toFun a := (leftPlacement P ν ν' a).val
  map_smul' c a := by simp
  map_zero' := by simp
  map_add' a b := by simp
  map_mul' a b := by simp

/-- The non-unital homomorphism underlying right placement. -/
def rightPlacementVal : KLRAlgebra P ν' →ₙₐ[k] KLRAlgebra P (ν + ν') where
  toFun a := (rightPlacement P ν ν' a).val
  map_smul' c a := by simp
  map_zero' := by simp
  map_add' a b := by simp
  map_mul' a b := by simp

lemma leftPlacementVal_mem_degreePiece {n : ℤ} {a : KLRAlgebra P ν} (ha : a ∈ degreePiece P ν n) :
    leftPlacementVal P ν ν' a ∈ degreePiece P (ν + ν') n := by
  refine map_mem_of_generators P (degreePiece P (ν + ν'))
    (fun _ _ _ _ hy hz => SetLike.GradedMul.mul_mem hy hz) _ ?_ (fun s => ?_) (fun a s => ?_) (fun a s => ?_) ha
  · show (leftPlacement P ν ν' 1).val ∈ _
    simpa using concatUnit_mem_degreePiece P ν ν'
  · show (leftPlacement P ν ν' (e P s)).val ∈ _
    rw [leftPlacement, e, lift_mk, val_leftGen_e]
    exact sum_mem fun t _ => e_mem_degreePiece P _
  · show (leftPlacement P ν ν' (x P ν a * e P s)).val ∈ _
    rcases lt_or_ge a (size ν) with h | h
    · rw [map_mul, leftPlacement, x, e, lift_mk, lift_mk, val_mul_leftGen_e (val_leftGen_x h)]
      refine sum_mem fun t _ => ?_
      have hd : dotDegree D (s.append t).1 a = dotDegree D s.1 a := by
        simp [dotDegree, List.getElem?_append_left, h]
      exact hd ▸ x_mul_e_mem_degreePiece P a _
    · simp [x_out P h]
  · show (leftPlacement P ν ν' (tau P ν a * e P s)).val ∈ _
    rcases lt_or_ge (a + 1) (size ν) with h | h
    · rw [map_mul, leftPlacement, tau, e, lift_mk, lift_mk,
        val_mul_leftGen_e (val_leftGen_tau h)]
      refine sum_mem fun t _ => ?_
      have hd : crossingDegree D (s.append t).1 a = crossingDegree D s.1 a := by
        simp [crossingDegree, List.getElem?_append_left, h, (Nat.lt_succ_self a).trans h]
      exact hd ▸ tau_mul_e_mem_degreePiece P a _
    · simp [tau_out P h]

lemma rightPlacementVal_mem_degreePiece {n : ℤ} {b : KLRAlgebra P ν'}
    (hb : b ∈ degreePiece P ν' n) :
    rightPlacementVal P ν ν' b ∈ degreePiece P (ν + ν') n := by
  refine map_mem_of_generators P (degreePiece P (ν + ν'))
    (fun _ _ _ _ hy hz => SetLike.GradedMul.mul_mem hy hz) _ ?_ (fun t => ?_) (fun a t => ?_) (fun a t => ?_) hb
  · show (rightPlacement P ν ν' 1).val ∈ _
    simpa using concatUnit_mem_degreePiece P ν ν'
  · show (rightPlacement P ν ν' (e P t)).val ∈ _
    rw [rightPlacement, e, lift_mk, val_rightGen_e]
    exact sum_mem fun s _ => e_mem_degreePiece P _
  · show (rightPlacement P ν ν' (x P ν' a * e P t)).val ∈ _
    rw [map_mul, rightPlacement, x, e, lift_mk, lift_mk, val_mul_rightGen_e (val_rightGen_x a)]
    refine sum_mem fun s _ => ?_
    have hd : dotDegree D (s.append t).1 (size ν + a) = dotDegree D t.1 a := by
      simp [dotDegree, List.getElem?_append_right, -CartanDatum.dot_self]
    exact hd ▸ x_mul_e_mem_degreePiece P _ _
  · show (rightPlacement P ν ν' (tau P ν' a * e P t)).val ∈ _
    rw [map_mul, rightPlacement, tau, e, lift_mk, lift_mk,
      val_mul_rightGen_e (val_rightGen_tau a)]
    refine sum_mem fun s _ => ?_
    have hd : crossingDegree D (s.append t).1 (size ν + a) = crossingDegree D t.1 a := by
      simp [crossingDegree, Nat.add_assoc, List.getElem?_append_right]
    exact hd ▸ tau_mul_e_mem_degreePiece P _ _

/-- Juxtaposition adds degrees. -/
lemma juxtapose_mem_degreePiece ⦃m n : ℤ⦄ ⦃a : KLRAlgebra P ν⦄ ⦃b : KLRAlgebra P ν'⦄
    (ha : a ∈ degreePiece P ν m) (hb : b ∈ degreePiece P ν' n) :
    juxtapose P ν ν' (a ⊗ₜ b) ∈ degreePiece P (ν + ν') (m + n) := by
  rw [juxtapose_tmul]
  exact SetLike.GradedMul.mul_mem (leftPlacementVal_mem_degreePiece P ν ν' ha)
    (rightPlacementVal_mem_degreePiece P ν ν' hb)

end Canon.KLR
