/-
Representations on tensor products of loop modules with coprime recurrences.
-/
import Canon.Lemmas.QuantumAffine.CategoryO.Relations
import Canon.Lemmas.StatementNotions.MeromorphicTensor.LoopTensor.Currents
import Canon.Lemmas.StatementNotions.MeromorphicTensor.LoopTensor.Residue

/-!
# The tensor product of two representations with coprime recurrences

Two representations of the quantum loop algebra in one algebra, with commuting images and coprime
recurrences of the currents, have a third one as their deformed Drinfeld tensor product.  It is
described by the recurrences of its currents.

## Main results

* `StatementNotions.MeromorphicTensor.loopRelations_algHom`
* `StatementNotions.MeromorphicTensor.exists_drinfeldHom`
-/

noncomputable section

open Polynomial Finset LinearRecurrence
open QuantumGroup QuantumGroup.GTL QuantumGroup.QuantumAffine

namespace StatementNotions.MeromorphicTensor

section Kernel

variable {A : Type*} [Ring A] [Algebra ℂ A] {p r : ℂ[X]}

/-- A polynomial that generates the terms of a two-sided sequence from each place on annihilates the
sequence. -/
theorem aeval_eq_zero_of_isGeneratingPoly {M : Type*} [AddCommGroup M] [Module ℂ M] {c : ℤ → M}
    {g : ℂ[X]} (h : ∀ k, IsGeneratingPoly g fun n : ℕ => c (k + n)) : aeval (seqShift M) g c = 0 :=
  funext fun k => by
    have := isGeneratingPoly_iff.1 (h k) 1
    rwa [one_mul, ← aeval_seqShift_apply] at this

/-- The recurrence of the series gives on the dressed current a finite convolution with the
current. -/
theorem ShiftKernel.aeval_dressed (K : ShiftKernel p r) {φ δ y : ℤ → A} (hφ : ∀ n < 0, φ n = 0)
    (hδ : ∀ n > 0, δ n = φ n) (hp : aeval (seqShift A) p δ = 0) (hr : aeval (seqShift A) r y = 0)
    (k : ℤ) : aeval (seqShift A) p (K.dressed φ δ y) k =
      ∑ n ∈ range (p.natDegree + 1), aeval (seqShift A) p φ (-n) * y (k + n) := by
  set F := K.sum fun m n => δ m * y n with hF
  have h0 : aeval (seqShift A) p (fun m => F m k) 1 = 0 := by
    simp only [aeval_seqShift_eq_sum, hF, ShiftKernel.sum, smul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun t _ => ?_
    have := congrFun hp (1 + K.fst t)
    simp only [aeval_seqShift_eq_sum, Pi.zero_apply, add_right_comm 1 (K.fst t : ℤ)] at this
    simp only [smul_comm (p.coeff _), ← smul_sum, ← smul_mul_assoc, ← sum_mul, this, zero_mul,
      smul_zero]
  have h1 : ∀ n ∈ range (p.natDegree + 1), K.dressed φ δ y (k + n) =
      F (1 + n) k + ∑ j ∈ range (p.natDegree + 1), φ (n - j) * y (k + j) := fun n hn => by
    rw [← sum_subset (range_mono (Nat.succ_le_of_lt (mem_range.1 hn))) fun j _ hj => by
      rw [hφ _ (by simp at hj; omega), zero_mul], sum_range_succ, sub_self, ShiftKernel.dressed,
      K.sum_add_natCast (b := fun m n => δ m * y n)
        (fun m n => isGeneratingPoly_map (isGeneratingPoly_of_aeval_eq_zero hp m)
          (LinearMap.mulRight ℂ (y n)))
        fun m n => isGeneratingPoly_map (isGeneratingPoly_of_aeval_eq_zero hr n)
          (LinearMap.mulLeft ℂ (δ m)), add_comm, add_assoc]
    refine congrArg (_ + ·) (congrArg (· + _) (sum_congr rfl fun j hj => ?_))
    rw [mem_range] at hj
    rw [hδ _ (by omega), add_sub_cancel_left]
  rw [aeval_seqShift_eq_sum] at h0 ⊢
  rw [sum_congr rfl fun n hn => by rw [h1 n hn, smul_add], sum_add_distrib, h0, zero_add]
  simp only [smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [aeval_seqShift_eq_sum, sum_mul]
  exact sum_congr rfl fun n _ => by rw [smul_mul_assoc, neg_add_eq_sub]

/-- The dressed current has the recurrences of the current. -/
theorem ShiftKernel.aeval_dressed_eq_zero (K : ShiftKernel p r) {φ δ y : ℤ → A} {g : ℂ[X]}
    (h : aeval (seqShift A) g y = 0) : aeval (seqShift A) g (K.dressed φ δ y) = 0 :=
  aeval_eq_zero_of_isGeneratingPoly fun k =>
    K.isGeneratingPoly_dressed (isGeneratingPoly_of_aeval_eq_zero h) k

end Kernel

variable {I : Type} {A : Type*} [Ring A] [Algebra ℂ A] {C : CartanDatum I} {q : ℂˣ}
  {ρ : QuantumAffine C q →ₐ[ℂ] A}

/-- The value of the zero modes. -/
theorem map_phi_zero (u : ℤˣ) (i : I) :
    ρ (phi C q u i 0) = ((kImage ρ i ^ (u : ℤ) : Aˣ) : A) := by
  rw [phi_zero]
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [Units.val_one, zpow_one, kImage_val]
  · rw [Units.val_neg, Units.val_one, zpow_neg_one, kImage_inv_val]

/-- The exchange of `φ^-_i` with the currents, in all degrees. -/
theorem map_phi_neg_exchange (hρ : ρ (cHalf C q 1) = 1) (s : ℤˣ) (i j : I) (n l : ℤ) :
    ρ (phi C q (-1) i (n + 1)) * ρ (x C q s j l) -
        ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) •
          (ρ (phi C q (-1) i n) * ρ (x C q s j (l + 1))) =
      ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) •
          (ρ (x C q s j l) * ρ (phi C q (-1) i (n + 1))) -
        ρ (x C q s j (l + 1)) * ρ (phi C q (-1) i n) := by
  have hx := exchangeRelations_x (V := RegularModule ρ) (RegularModule.cHalf_smul ρ hρ) s j
  have ht : qPow C q i ^ ((s : ℤ) * C.cartan i j) =
      q ^ ((s : ℤ) * ((C.d i : ℤ) * C.cartan i j)) := by
    rw [qPow, ← zpow_natCast, ← zpow_mul]
    congr 1
    ring
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -((m + 1 : ℕ) : ℤ) := ⟨(-n - 1).toNat, by omega⟩
    have h1 := hx.minus i m l
    simp only [Sum.elim_inr, phiMode, Units.val_neg, Units.val_one, neg_one_mul, ← map_mul,
      ← map_smul, ← map_sub] at h1 ⊢
    have h2 := RegularModule.eq_of_lsmul_eq ρ h1
    rw [show -((m + 1 : ℕ) : ℤ) + 1 = -m by push_cast; ring, ht]
    simp only [map_sub, map_smul] at h2 ⊢
    linear_combination (norm := module) h2
  · have h1 := units_zpow_mul (u := kImage ρ i) (c := qPow C q i ^ ((s : ℤ) * C.cartan i j))
      (b := ρ (x C q s j (l + 1))) (by rw [kImage_val, ← map_mul, k_mul_x, map_smul, map_mul]) (-1)
    rw [phi_eq_zero i (s := -1) (n := 0 + 1) (by simp), map_phi_zero, Units.val_neg, Units.val_one,
      h1, smul_smul, ← Units.val_mul, zpow_neg_one, mul_inv_cancel]
    simp
  · rw [phi_eq_zero i (s := -1) (by simp; omega), phi_eq_zero i (s := -1) (by simp; omega)]
    simp

/-- The images of the currents and of the series have the relations of the quantum loop algebra. -/
theorem loopRelations_algHom (hρ : ρ (cHalf C q 1) = 1) :
    LoopRelations C q (kImage ρ) (fun s i n => ρ (x C q s i n)) fun u i n => ρ (phi C q u i n) where
  k_comm := kImage_comm ρ
  k_x s i j r := by rw [kImage_val, ← map_mul, k_mul_x, map_smul, map_mul]
  φ_zero := map_phi_zero
  φ_eq_zero u i n hn := by rw [phi_eq_zero i hn, map_zero]
  k_φ u i j n := by simpa [map_phi_zero] using map_phi_comm hρ 1 u i j 0 n
  φ_comm := map_phi_comm hρ
  exchange u s i j n l := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact map_phi_exchange hρ s i j n l
    · exact map_phi_neg_exchange hρ s i j n l
  x_comm i r l := map_x_commutator hρ i r l
  x_ne i j hij r l := by
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, x_mul_x_of_ne hij]
  x_exchange s i j r l := by
    have := congrArg ρ (mk_eq_of_rel (C := C) (q := q)
      (u := freeX s i (r + 1) * freeX s j l -
        ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (freeX s j l * freeX s i (r + 1)))
      (v := _) (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
        ⟨s, i, j, r, l, rfl, rfl⟩))
    simp only [map_sub, map_mul, map_smul] at this
    exact this
  serre s i j hij := qSerre_map s hij 0 0

/-- The currents determine the series. -/
theorem loopRelations_series_unique {k : I → Aˣ} {x φ φ' : ℤˣ → I → ℤ → A}
    (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) (h : LoopRelations C q k x φ)
    (h' : LoopRelations C q k x φ') : φ = φ' := by
  funext u i n
  rcases lt_trichotomy ((u : ℤ) * n) 0 with hn | hn | hn
  · rw [h.φ_eq_zero u i n hn, h'.φ_eq_zero u i n hn]
  · obtain rfl : n = 0 := by simpa using hn
    rw [h.φ_zero, h'.φ_zero]
  · have hv : (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0 := by
      rw [Units.val_inv_eq_inv_val]
      exact _root_.QuantumAffine.sub_inv_ne_zero_of_not_isOfFinOrder (hq i)
    have e := (h.x_comm i n 0).symm.trans (h'.x_comm i n 0)
    rw [smul_right_inj (inv_ne_zero hv), add_zero] at e
    rcases Int.units_eq_one_or u with rfl | rfl
    · simpa [h.φ_eq_zero (-1) i n (by simpa using hn), h'.φ_eq_zero (-1) i n (by simpa using hn)]
        using e
    · simpa [h.φ_eq_zero 1 i n (by simpa using hn), h'.φ_eq_zero 1 i n (by simpa using hn)] using e

/-- **The action on the tensor product of two representations with coprime recurrences.** -/
theorem exists_drinfeldHom [FiniteDimensional ℂ A] (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
    {r₁ r₂ : QuantumAffine C q →ₐ[ℂ] A} (hcomm : ∀ a b, Commute (r₁ a) (r₂ b))
    (h₁ : r₁ (cHalf C q 1) = 1) (h₂ : r₂ (cHalf C q 1) = 1) {p e : ℂ[X]} (hpe : IsCoprime p e)
    (hp : ∀ s i, aeval (seqShift A) p (fun k => r₁ (x C q s i k)) = 0)
    (he : ∀ s i, aeval (seqShift A) e (fun k => r₂ (x C q s i k)) = 0) :
    ∃ D : QuantumAffine C q →ₐ[ℂ] A, D (cHalf C q 1) = 1 ∧
      (∀ (s : ℤˣ) i (m : ℕ), D (phi C q s i ((s : ℤ) * m)) = ∑ n ∈ range (m + 1),
        r₁ (phi C q s i ((s : ℤ) * n)) * r₂ (phi C q s i ((s : ℤ) * (m - n : ℕ)))) ∧
      (∀ i, aeval (seqShift A) e (fun k => D (x C q 1 i k)) =
        aeval (seqShift A) e fun k => r₁ (x C q 1 i k)) ∧
      (∀ i k, aeval (seqShift A) p (fun k => D (x C q 1 i k)) k = ∑ n ∈ range (p.natDegree + 1),
        aeval (seqShift A) p (fun k => r₁ (phi C q 1 i k)) (-n) * r₂ (x C q 1 i (k + n))) ∧
      (∀ i, aeval (seqShift A) p (fun k => D (x C q (-1) i k)) =
        aeval (seqShift A) p fun k => r₂ (x C q (-1) i k)) ∧
      ∀ i k, aeval (seqShift A) e (fun k => D (x C q (-1) i k)) k =
        ∑ n ∈ range (e.natDegree + 1), r₁ (x C q (-1) i (k + n)) *
          aeval (seqShift A) e (fun k => r₂ (phi C q 1 i k)) (-n) := by
  obtain ⟨K⟩ := exists_shiftKernel hpe
  have H₁ := loopRelations_algHom h₁
  have H₂ := loopRelations_algHom h₂
  have hp' := fun s i => isGeneratingPoly_of_aeval_eq_zero (hp s i)
  have he' := fun s i => isGeneratingPoly_of_aeval_eq_zero (he s i)
  have H := loopRelations_tensor H₁ H₂ ⟨fun _ _ _ _ _ _ => hcomm _ _, fun _ _ _ _ _ _ => hcomm _ _,
    fun _ _ _ _ _ _ => hcomm _ _, fun _ _ _ _ _ _ => hcomm _ _⟩ hq K hp' he'
  obtain ⟨D, hD, hDk, hDx⟩ := H.exists_algHom hq
  have hphi := loopRelations_series_unique hq (loopRelations_algHom hD) (by
    convert H using 1
    · exact funext fun i => Units.ext (hDk i)
    · exact funext fun s => funext fun i => funext fun n => hDx s i n)
  have hδ : ∀ {r : QuantumAffine C q →ₐ[ℂ] A} {g : ℂ[X]}, r (cHalf C q 1) = 1 →
      (∀ s i, aeval (seqShift A) g (fun k => r (x C q s i k)) = 0) → ∀ i, aeval (seqShift A) g
        (fun n => r (phi C q 1 i n) - r (phi C q (-1) i n)) = 0 := fun hr hg i =>
    aeval_eq_zero_of_isGeneratingPoly <| isGeneratingPoly_sub (loopRelations_algHom hr) hq
      (fun i => isGeneratingPoly_of_aeval_eq_zero (hg 1 i)) i
  have hφ : ∀ (r : QuantumAffine C q →ₐ[ℂ] A) (i : I), ∀ n < 0, r (phi C q 1 i n) = 0 :=
    fun r i n hn => by rw [phi_eq_zero i (by simpa using hn), map_zero]
  have hδφ : ∀ (r : QuantumAffine C q →ₐ[ℂ] A) (i : I), ∀ n > 0,
      r (phi C q 1 i n) - r (phi C q (-1) i n) = r (phi C q 1 i n) := fun r i n hn => by
    rw [phi_eq_zero (s := -1) i (by simpa using hn), map_zero, sub_zero]
  refine ⟨D, hD, fun s i m => ?_, fun i => ?_, fun i k => ?_, fun i => ?_, fun i k => ?_⟩
  · refine (congrFun (congrFun (congrFun hphi s) i) _).trans ?_
    rw [seriesMul, Int.natAbs_mul, Int.units_natAbs, one_mul, Int.natAbs_natCast]
    refine sum_congr rfl fun n hn => ?_
    rw [Nat.cast_sub (Nat.lt_succ_iff.1 (mem_range.1 hn)), mul_sub]
  · simp only [hDx, tensorCurrent_one]
    refine (map_add (aeval (seqShift A) e) _ _).trans ?_
    rw [dressedCurrent, K.aeval_dressed_eq_zero (he 1 i), add_zero]
  · simp only [hDx, tensorCurrent_one]
    refine (congrFun (map_add (aeval (seqShift A) p) (fun k => r₁ (x C q 1 i k)) _) k).trans ?_
    rw [hp, zero_add, dressedCurrent, K.aeval_dressed (hφ r₁ i) (hδφ r₁ i) (hδ h₁ hp i) (he 1 i)]
  · simp only [hDx, tensorCurrent_neg_one]
    refine (map_add (aeval (seqShift A) p) _ _).trans ?_
    rw [dressedCurrent, K.swap.aeval_dressed_eq_zero (hp (-1) i), add_zero]
  · simp only [hDx, tensorCurrent_neg_one]
    refine (congrFun (map_add (aeval (seqShift A) e) (fun k => r₂ (x C q (-1) i k)) _) k).trans ?_
    rw [he, zero_add, dressedCurrent,
      K.swap.aeval_dressed (hφ r₂ i) (hδφ r₂ i) (hδ h₂ he i) (hp (-1) i)]
    refine sum_congr rfl fun n _ => ?_
    rw [aeval_seqShift_eq_sum, sum_mul, mul_sum]
    exact sum_congr rfl fun m _ => by rw [smul_mul_assoc, mul_smul_comm, (hcomm _ _).eq]

end StatementNotions.MeromorphicTensor

end
