/-
Conjugation of representations with integral traces into integral matrices.
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Integral forms of two-dimensional representations

Let `O` be a discrete valuation ring of a field `K` and `ρ` a representation of a group in
`SL₂(K)` whose traces lie in `O` and which has two elements whose commutator has trace
different from `2`.

* `Manifold3.CyclicSurgery.exists_integral_form`: there is a representation in `SL₂(O)` with
  the same traces.
* `Manifold3.CyclicSurgery.exists_scaled_form`: an integral representation that is not upper
  triangular can be scaled so that a lower left entry becomes a unit, without changing the
  traces and the diagonal matrices.
-/

namespace Manifold3.CyclicSurgery

open Matrix

variable {K : Type*} [Field K] {G : Type*} [Group G]

/-- In a set of field elements with a common denominator for a discrete valuation ring, a
non-zero element divides all of them, if the set has a non-zero element at all. -/
theorem exists_forall_div_mem (O : ValuationSubring K) [IsDiscreteValuationRing O] {S : Set K}
    {N : K} (hN : N ≠ 0) (hS : ∀ s ∈ S, N * s ∈ O) (hne : ∃ s ∈ S, s ≠ 0) :
    ∃ s₀ ∈ S, s₀ ≠ 0 ∧ ∀ s ∈ S, s / s₀ ∈ O := by
  classical
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hP : ∃ n : ℕ, ∃ s ∈ S, ∃ u : Oˣ, N * s = ((u * ϖ ^ n : O) : K) := by
    obtain ⟨s, hs, hs0⟩ := hne
    have hx : (⟨N * s, hS s hs⟩ : O) ≠ 0 := fun h =>
      mul_ne_zero hN hs0 (congrArg Subtype.val h)
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hϖ
    exact ⟨n, s, hs, u, congrArg Subtype.val hu⟩
  obtain ⟨s₀, hs₀, u₀, hu₀⟩ := Nat.find_spec hP
  have hx₀ : ((u₀ : O) * ϖ ^ Nat.find hP) ≠ 0 :=
    mul_ne_zero u₀.ne_zero (pow_ne_zero _ hϖ.ne_zero)
  have hne₀ : s₀ ≠ 0 := by
    rintro rfl
    exact hx₀ (Subtype.ext (by rw [← hu₀, mul_zero]; rfl))
  refine ⟨s₀, hs₀, hne₀, fun s hs => ?_⟩
  by_cases hs0 : s = 0
  · rw [hs0, zero_div]
    exact O.zero_mem
  have hx : (⟨N * s, hS s hs⟩ : O) ≠ 0 := fun h =>
    mul_ne_zero hN hs0 (congrArg Subtype.val h)
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hϖ
  have hle : Nat.find hP ≤ n := Nat.find_min' hP ⟨s, hs, u, congrArg Subtype.val hu⟩
  obtain ⟨c, hc⟩ : (u₀ : O) * ϖ ^ Nat.find hP ∣ ⟨N * s, hS s hs⟩ := by
    rw [hu, Units.mul_left_dvd]
    exact (pow_dvd_pow ϖ hle).mul_left _
  have hc' : N * s = N * s₀ * (c : K) := by
    rw [hu₀]
    exact congrArg Subtype.val hc
  have : s = s₀ * (c : K) := mul_left_cancel₀ hN (by rw [hc', mul_assoc])
  rw [this, mul_div_cancel_left₀ _ hne₀]
  exact c.2

/-- A representation with entries in a subring comes from the special linear group of the
subring. -/
theorem exists_hom_of_mem (O : ValuationSubring K) (σ : G →* SpecialLinearGroup (Fin 2) K)
    (h : ∀ g i j, (σ g).1 i j ∈ O) :
    ∃ τ : G →* SpecialLinearGroup (Fin 2) O, ∀ g i j, ((τ g).1 i j : K) = (σ g).1 i j := by
  let M : G → Matrix (Fin 2) (Fin 2) O := fun g => Matrix.of fun i j => ⟨_, h g i j⟩
  have hdet : ∀ g, (M g).det = 1 := by
    intro g
    apply Subtype.ext
    have := (σ g).2
    rw [det_fin_two] at this ⊢
    exact this
  refine ⟨{ toFun := fun g => ⟨M g, hdet g⟩
            map_one' := ?_
            map_mul' := fun g g' => ?_ }, fun _ _ _ => rfl⟩
  · refine Subtype.ext (Matrix.ext fun i j => Subtype.ext ?_)
    change (σ 1).1 i j = _
    rw [map_one]
    fin_cases i <;> fin_cases j <;> rfl
  · refine Subtype.ext (Matrix.ext fun i j => Subtype.ext ?_)
    change (σ (g * g')).1 i j = ((M g * M g') i j : K)
    simp [M, map_mul, mul_apply, Fin.sum_univ_two]

/-- Conjugation by an invertible matrix gives a representation with the same traces. -/
theorem exists_conj {R : Type*} [CommRing R] (ρ : G →* SpecialLinearGroup (Fin 2) R)
    (P : Matrix (Fin 2) (Fin 2) R) (hu : IsUnit P.det) :
    ∃ σ : G →* SpecialLinearGroup (Fin 2) R,
      (∀ g, (σ g).1 = P⁻¹ * (ρ g).1 * P) ∧ ∀ g, (σ g).1.trace = (ρ g).1.trace := by
  have hinv : P * P⁻¹ = 1 := mul_nonsing_inv P hu
  have hinv' : P⁻¹ * P = 1 := nonsing_inv_mul P hu
  refine ⟨{ toFun := fun g => ⟨P⁻¹ * (ρ g).1 * P, ?_⟩
            map_one' := ?_
            map_mul' := fun g g' => ?_ }, fun _ => rfl, fun g => ?_⟩
  · rw [det_mul, det_mul, (ρ g).2, mul_one, det_nonsing_inv, Ring.inverse_mul_cancel _ hu]
  · refine Subtype.ext ?_
    change P⁻¹ * (ρ 1).1 * P = 1
    rw [map_one, SpecialLinearGroup.coe_one, mul_one, hinv']
  · refine Subtype.ext ?_
    change P⁻¹ * (ρ (g * g')).1 * P = P⁻¹ * (ρ g).1 * P * (P⁻¹ * (ρ g').1 * P)
    rw [map_mul, SpecialLinearGroup.coe_mul]
    simp only [mul_assoc]
    rw [← mul_assoc P P⁻¹, hinv, one_mul]
  · change (P⁻¹ * (ρ g).1 * P).trace = _
    rw [trace_mul_comm, ← mul_assoc, hinv, one_mul]

/-- A representation with lower left entries zero has all commutator traces equal to `2`. -/
theorem exists_apply_one_zero_ne_zero {R : Type*} [CommRing R]
    (ρ : G →* SpecialLinearGroup (Fin 2) R)
    (hirr : ∃ g h, (ρ (g * h * g⁻¹ * h⁻¹)).1.trace ≠ 2) :
    ∃ k, (ρ k).1 1 0 ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨g, h, hgh⟩ := hirr
  apply hgh
  have hg := (ρ g).2
  have hh := (ρ h).2
  rw [det_fin_two, hc g, mul_zero, sub_zero] at hg
  rw [det_fin_two, hc h, mul_zero, sub_zero] at hh
  simp only [map_mul, map_inv, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv,
    adjugate_fin_two, trace_fin_two, mul_apply, Fin.sum_univ_two, of_apply, cons_val',
    cons_val_zero, cons_val_one, cons_val_fin_one, empty_val', hc g, hc h, neg_zero, mul_zero,
    zero_mul, add_zero, zero_add]
  linear_combination (2 * (ρ h).1 0 0 * (ρ h).1 1 1) * hg + 2 * hh

/-- Finitely many field elements have a common denominator for a valuation ring. -/
theorem exists_denominator (O : ValuationSubring K) (F : Finset K) :
    ∃ N : K, N ≠ 0 ∧ ∀ x ∈ F, N * x ∈ O := by
  classical
  induction F using Finset.induction with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert x F _ ih =>
    obtain ⟨N, hN, hNF⟩ := ih
    obtain ⟨e, he, heO, hex⟩ : ∃ e : K, e ≠ 0 ∧ e ∈ O ∧ e * x ∈ O := by
      by_cases hx : x ∈ O
      · exact ⟨1, one_ne_zero, O.one_mem, by rwa [one_mul]⟩
      · have hx0 : x ≠ 0 := fun h => hx (h ▸ O.zero_mem)
        exact ⟨x⁻¹, inv_ne_zero hx0, (O.mem_or_inv_mem x).resolve_left hx,
          by rw [inv_mul_cancel₀ hx0]; exact O.one_mem⟩
    obtain ⟨d, hd, hdO, hdN⟩ : ∃ d : K, d ≠ 0 ∧ d ∈ O ∧ d * N ∈ O := by
      rcases O.mem_or_inv_mem N with h | h
      · exact ⟨1, one_ne_zero, O.one_mem, by rwa [one_mul]⟩
      · exact ⟨N⁻¹, inv_ne_zero hN, h, by rw [inv_mul_cancel₀ hN]; exact O.one_mem⟩
    refine ⟨d * N * e, by simp [hd, hN, he], fun y hy => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · rw [mul_assoc]
      exact O.mul_mem _ _ hdN hex
    · have : d * N * e * y = d * e * (N * y) := by ring
      rw [this]
      exact O.mul_mem _ _ (O.mul_mem _ _ hdO heO) (hNF y hy)

/-- In a basis in which the matrix of `h` is a companion matrix, the first columns of a
representation with traces in a valuation ring have a common denominator, as soon as some
commutator with `h` has trace different from `2`. -/
theorem exists_common_denominator (O : ValuationSubring K)
    (σ : G →* SpecialLinearGroup (Fin 2) K) (htr : ∀ k, (σ k).1.trace ∈ O) (g h : G)
    (h00 : (σ h).1 0 0 = 0) (h10 : (σ h).1 1 0 = 1)
    (hgh : (σ (g * h * g⁻¹ * h⁻¹)).1.trace ≠ 2) :
    ∃ N : K, N ≠ 0 ∧ ∀ k i, N * (σ k).1 i 0 ∈ O := by
  classical
  have h01 : (σ h).1 0 1 = -1 := by
    have := (σ h).2
    rw [det_fin_two, h00, h10] at this
    linear_combination -this
  -- the trace pairings with `1`, `σ g`, `σ h` and `σ (g * h)`, in the coordinates of a matrix
  let A : Matrix (Fin 4) (Fin 4) K :=
    !![1, 0, 0, 1;
      (σ g).1 0 0, (σ g).1 1 0, (σ g).1 0 1, (σ g).1 1 1;
      (σ h).1 0 0, (σ h).1 1 0, (σ h).1 0 1, (σ h).1 1 1;
      (σ (g * h)).1 0 0, (σ (g * h)).1 1 0, (σ (g * h)).1 0 1, (σ (g * h)).1 1 1]
  have hA : A.det ≠ 0 := by
    have hg := (σ g).2
    rw [det_fin_two] at hg
    intro hA0
    apply hgh
    simp only [A, map_mul, map_inv, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv,
      adjugate_fin_two, trace_fin_two, mul_apply, h00, h10, h01,
      det_succ_row_zero, Fin.sum_univ_succ, det_unique, Fin.default_eq_zero] at hA0 ⊢
    simp [Fin.succAbove, Fin.lt_def, h10, h01] at hA0 ⊢
    linear_combination hA0 + (2 : K) * hg
  obtain ⟨N, hN, hNF⟩ := exists_denominator O
    (Finset.univ.image fun x : Fin 4 × Fin 4 => A.adjugate x.1 x.2)
  refine ⟨N * A.det, mul_ne_zero hN hA, fun k i => ?_⟩
  let v : Fin 4 → K := ![(σ k).1 0 0, (σ k).1 0 1, (σ k).1 1 0, (σ k).1 1 1]
  have hT : ∀ j, (A *ᵥ v) j ∈ O := by
    intro j
    fin_cases j
    · have := htr k
      simp [A, v, mulVec, dotProduct, Fin.sum_univ_four, trace_fin_two] at this ⊢
      exact this
    · have := htr (g * k)
      simp [A, v, mulVec, dotProduct, Fin.sum_univ_four, trace_fin_two, mul_apply,
        Fin.sum_univ_two] at this ⊢
      convert this using 1
      ring
    · have := htr (h * k)
      simp [A, v, mulVec, dotProduct, Fin.sum_univ_four, trace_fin_two, mul_apply,
        Fin.sum_univ_two] at this ⊢
      convert this using 1
      ring
    · have := htr (g * h * k)
      simp [A, v, mulVec, dotProduct, Fin.sum_univ_four, trace_fin_two, mul_apply,
        Fin.sum_univ_two] at this ⊢
      convert this using 1
      ring
  have hv : ∀ j, N * A.det * v j ∈ O := by
    intro j
    have hj : A.det * v j = (A.adjugate *ᵥ (A *ᵥ v)) j := by
      rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, hj, mulVec, dotProduct, Finset.mul_sum]
    refine sum_mem fun l _ => ?_
    rw [← mul_assoc]
    exact O.mul_mem _ _ (hNF _ (Finset.mem_image.2 ⟨(j, l), Finset.mem_univ _, rfl⟩)) (hT l)
  fin_cases i
  · exact hv 0
  · exact hv 2

/-- A two-dimensional representation with traces in a discrete valuation ring and some
commutator trace different from `2` has an integral form with the same traces. -/
theorem exists_integral_form (O : ValuationSubring K) [IsDiscreteValuationRing O]
    (ρ : G →* SpecialLinearGroup (Fin 2) K) (htr : ∀ k, (ρ k).1.trace ∈ O)
    (hirr : ∃ g h, (ρ (g * h * g⁻¹ * h⁻¹)).1.trace ≠ 2) :
    ∃ τ : G →* SpecialLinearGroup (Fin 2) O, ∀ k, ((τ k).1.trace : K) = (ρ k).1.trace := by
  obtain ⟨g, h, hgh⟩ := hirr
  -- a vector that is not an eigenvector of `ρ h`
  obtain ⟨v, hv⟩ : ∃ v : Fin 2 → K,
      (Matrix.of ![v, (ρ h).1 *ᵥ v]).transpose.det ≠ 0 := by
    by_contra hno
    push Not at hno
    have e0 := hno ![1, 0]
    have e1 := hno ![0, 1]
    have e2 := hno ![1, 1]
    simp [det_fin_two, mulVec, dotProduct, Fin.sum_univ_two] at e0 e1 e2
    rw [e0, e1, add_zero, zero_add, sub_eq_zero] at e2
    apply hgh
    have hh := (ρ h).2
    have hg := (ρ g).2
    rw [det_fin_two] at hh hg
    rw [e0, e1, e2, mul_zero, sub_zero] at hh
    simp only [map_mul, map_inv, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv,
      adjugate_fin_two, trace_fin_two, mul_apply, Fin.sum_univ_two, of_apply, cons_val',
      cons_val_zero, cons_val_one, cons_val_fin_one, empty_val', e0, e1, e2]
    linear_combination (2 * (ρ h).1 0 0 * (ρ h).1 0 0) * hg + 2 * hh
  set P := (Matrix.of ![v, (ρ h).1 *ᵥ v]).transpose
  obtain ⟨σ, hσ, hσtr⟩ := exists_conj ρ P (isUnit_iff_ne_zero.2 hv)
  have hcol : (σ h).1 *ᵥ ![1, 0] = ![0, 1] := by
    have hP0 : P *ᵥ ![1, 0] = v := by
      ext i; fin_cases i <;> simp [P, mulVec, dotProduct, Fin.sum_univ_two]
    have hP1 : P *ᵥ ![0, 1] = (ρ h).1 *ᵥ v := by
      ext i; fin_cases i <;> simp [P, mulVec, dotProduct, Fin.sum_univ_two]
    rw [hσ, ← mulVec_mulVec, hP0, ← mulVec_mulVec, ← hP1, mulVec_mulVec,
      nonsing_inv_mul P (isUnit_iff_ne_zero.2 hv), one_mulVec]
  have h00 : (σ h).1 0 0 = 0 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun hcol 0
  have h10 : (σ h).1 1 0 = 1 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun hcol 1
  obtain ⟨N, hN, hNk⟩ := exists_common_denominator O σ (fun k => (hσtr k).symm ▸ htr k) g h h00 h10
    (by rw [hσtr]; exact hgh)
  -- the lattice spanned by the first columns has a triangular basis
  obtain ⟨δ, ⟨k₀, rfl⟩, hδ, hδdiv⟩ := exists_forall_div_mem O (S := Set.range fun k => (σ k).1 1 0)
    hN (by rintro _ ⟨k, rfl⟩; exact hNk k 1) ⟨_, ⟨h, rfl⟩, show (σ h).1 1 0 ≠ 0 by rw [h10]; exact one_ne_zero⟩
  replace hδdiv : ∀ k, (σ k).1 1 0 / (σ k₀).1 1 0 ∈ O := fun k => hδdiv _ ⟨k, rfl⟩
  set δ := (σ k₀).1 1 0
  replace hδ : δ ≠ 0 := hδ
  set u := (σ k₀).1 0 0
  obtain ⟨α, ⟨k₁, rfl⟩, hα, hαdiv⟩ := exists_forall_div_mem O
    (S := Set.range fun k => (σ k).1 0 0 - (σ k).1 1 0 / δ * u) hN
    (by
      rintro _ ⟨k, rfl⟩
      have : N * ((σ k).1 0 0 - (σ k).1 1 0 / δ * u) =
          N * (σ k).1 0 0 - (σ k).1 1 0 / δ * (N * u) := by ring
      rw [this]
      exact sub_mem (hNk k 0) (O.mul_mem _ _ (hδdiv k) (hNk k₀ 0)))
    ⟨_, ⟨1, rfl⟩, by simp⟩
  replace hαdiv : ∀ k, ((σ k).1 0 0 - (σ k).1 1 0 / δ * u) /
      ((σ k₁).1 0 0 - (σ k₁).1 1 0 / δ * u) ∈ O := fun k => hαdiv _ ⟨k, rfl⟩
  set α := (σ k₁).1 0 0 - (σ k₁).1 1 0 / δ * u with hαdef
  replace hα : α ≠ 0 := hα
  let Q : Matrix (Fin 2) (Fin 2) K := !![α, u; 0, δ]
  have hQ : Q.det ≠ 0 := by simp [Q, det_fin_two, hα, hδ]
  have hQinv : Q⁻¹ = !![α⁻¹, -(u / (α * δ)); 0, δ⁻¹] := by
    apply inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q, mul_apply, Fin.sum_univ_two, hα, hδ]
    field_simp
    ring
  obtain ⟨σ', hσ', hσ'tr⟩ := exists_conj σ Q (isUnit_iff_ne_zero.2 hQ)
  -- coordinates of the first columns in this basis
  have hcoord : ∀ k i, (Q⁻¹ * (σ k).1) i 0 ∈ O := by
    intro k i
    rw [hQinv]
    fin_cases i
    · convert hαdiv k using 1
      simp [mul_apply, Fin.sum_univ_two]
      field_simp
      ring
    · convert hδdiv k using 1
      simp [mul_apply, Fin.sum_univ_two]
      ring
  have hint : ∀ k i j, (σ' k).1 i j ∈ O := by
    intro k i j
    rw [hσ']
    fin_cases j
    · have : (Q⁻¹ * (σ k).1 * Q) i 0 =
          (Q⁻¹ * (σ (k * k₁)).1) i 0 -
            (σ k₁).1 1 0 / δ * (Q⁻¹ * (σ (k * k₀)).1) i 0 := by
        rw [map_mul, map_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul,
          ← mul_assoc, ← mul_assoc]
        have e : (σ k₁).1 1 0 / δ * δ = (σ k₁).1 1 0 := div_mul_cancel₀ _ hδ
        generalize Q⁻¹ * (σ k).1 = R
        simp [Q, mul_apply, Fin.sum_univ_two]
        linear_combination R i 1 * e + R i 0 * hαdef
      simp only [Fin.zero_eta]
      rw [this]
      exact sub_mem (hcoord _ i) (O.mul_mem _ _ (hδdiv k₁) (hcoord _ i))
    · have : (Q⁻¹ * (σ k).1 * Q) i 1 = (Q⁻¹ * (σ (k * k₀)).1) i 0 := by
        rw [map_mul, SpecialLinearGroup.coe_mul, ← mul_assoc]
        generalize Q⁻¹ * (σ k).1 = R
        simp [Q, mul_apply, Fin.sum_univ_two, u, δ]
      simp only [Fin.mk_one]
      rw [this]
      exact hcoord _ i
  obtain ⟨τ, hτ⟩ := exists_hom_of_mem O σ' hint
  refine ⟨τ, fun k => ?_⟩
  rw [← hσtr, ← hσ'tr, trace_fin_two, trace_fin_two]
  push_cast
  rw [hτ, hτ]

/-- An integral representation with a non-zero lower left entry can be scaled so that some
lower left entry becomes `1`; traces and diagonal matrices do not change. -/
theorem exists_scaled_form (O : ValuationSubring K) [IsDiscreteValuationRing O]
    (τ : G →* SpecialLinearGroup (Fin 2) O) (hne : ∃ k, (τ k).1 1 0 ≠ 0) :
    ∃ τ' : G →* SpecialLinearGroup (Fin 2) O, (∀ k, (τ' k).1.trace = (τ k).1.trace) ∧
      (∀ k, (τ k).1 1 0 = 0 → (τ k).1 0 1 = 0 → τ' k = τ k) ∧ ∃ k, (τ' k).1 1 0 = 1 := by
  obtain ⟨k, hk⟩ := hne
  obtain ⟨c, ⟨k₀, rfl⟩, hc, hdiv⟩ := exists_forall_div_mem O
    (S := Set.range fun k => ((τ k).1 1 0 : K)) one_ne_zero
    (by rintro _ ⟨k, rfl⟩; rw [one_mul]; exact ((τ k).1 1 0).2)
    ⟨_, ⟨k, rfl⟩, fun h => hk (Subtype.ext h)⟩
  replace hdiv : ∀ k, ((τ k).1 1 0 : K) / ((τ k₀).1 1 0 : K) ∈ O := fun k => hdiv _ ⟨k, rfl⟩
  set c : K := ((τ k₀).1 1 0 : K)
  replace hc : c ≠ 0 := hc
  let σ : G →* SpecialLinearGroup (Fin 2) K := (SpecialLinearGroup.map O.subtype).comp τ
  obtain ⟨σ', hσ', -⟩ := exists_conj σ !![1, 0; 0, c]
    (isUnit_iff_ne_zero.2 (by simp [det_fin_two, hc]))
  have hP : (!![1, 0; 0, c] : Matrix (Fin 2) (Fin 2) K)⁻¹ = !![1, 0; 0, c⁻¹] := by
    apply inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, hc]
  have hform : ∀ k, (σ' k).1 = !![((τ k).1 0 0 : K), ((τ k).1 0 1 : K) * c;
      ((τ k).1 1 0 : K) / c, ((τ k).1 1 1 : K)] := by
    intro k
    rw [hσ', hP]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [σ, mul_apply, vecMul, dotProduct, Fin.sum_univ_two, hc, div_eq_mul_inv, mul_comm]
  have hint : ∀ k i j, (σ' k).1 i j ∈ O := by
    intro k i j
    rw [hform]
    fin_cases i <;> fin_cases j
    · exact ((τ k).1 0 0).2
    · exact O.mul_mem _ _ ((τ k).1 0 1).2 ((τ k₀).1 1 0).2
    · exact hdiv k
    · exact ((τ k).1 1 1).2
  obtain ⟨τ', hτ'⟩ := exists_hom_of_mem O σ' hint
  refine ⟨τ', fun k => Subtype.ext ?_, fun k h10 h01 => ?_, k₀, Subtype.ext ?_⟩
  · rw [trace_fin_two, trace_fin_two]
    push_cast
    rw [hτ', hτ', hform]
    simp
  · refine Subtype.ext (Matrix.ext fun i j => Subtype.ext ?_)
    rw [hτ', hform]
    fin_cases i <;> fin_cases j <;> simp [h10, h01]
  · rw [hτ', hform]
    simp [c, hc]

end Manifold3.CyclicSurgery
