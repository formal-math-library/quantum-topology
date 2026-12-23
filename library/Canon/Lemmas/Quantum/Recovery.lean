/-
Quantum codes whose errors can be corrected.
-/
import Canon.Lemmas.Quantum.ErrorCorrection
import Canon.Lemmas.Quantum.KnillLaflamme
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The theorem of Knill and Laflamme

A quantum operation with the operators `R₁, …, Rₙ`, where `∑ Rₗ† Rₗ = 1`, corrects an error `A` of
a code if each `Rₗ A` is a multiple of the identity on the code: whichever of the outcomes is
observed, the encoded state is back.  The errors of a set can be corrected by one operation exactly
when the Knill–Laflamme conditions hold for the set.  For the errors on at most `t` qubits this
means that the distance of the code exceeds `2 t`.

## Main results

* `Quantum.exists_recovery_iff`: the theorem for a set of errors.
* `Quantum.knillLaflamme_iff_exists_recovery`: the errors on at most `t` qubits.
* `Quantum.two_mul_lt_codeDistance_iff_exists_recovery`: the same by the distance.
-/

open ContinuousLinearMap Submodule

namespace Quantum

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E] (C : Submodule ℂ E)

omit [FiniteDimensional ℂ E] in
/-- Matrix elements of a product with an adjoint. -/
theorem inner_apply_apply (A B : E →L[ℂ] E) (φ ψ : E) :
    inner ℂ (A φ) (B ψ) = inner ℂ φ ((star A * B) ψ) := by
  rw [mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_right]

/-- Under the Knill–Laflamme conditions a combination of the errors acts on a code as a multiple of
an isometry, and so do two of them together: the factor is that at one unit vector of the code. -/
theorem inner_apply_of_mem_span {𝓔 : Set (E →L[ℂ] E)} (h : ∀ A ∈ 𝓔, ∀ B ∈ 𝓔, ∃ c : ℂ,
      C.starProjection * star A * B * C.starProjection = c • C.starProjection)
    {φ₀ : E} (hφ₀ : φ₀ ∈ C) (h1 : ‖φ₀‖ = 1) {A B : E →L[ℂ] E} (hA : A ∈ span ℂ 𝓔)
    (hB : B ∈ span ℂ 𝓔) {φ ψ : E} (hφ : φ ∈ C) (hψ : ψ ∈ C) :
    inner ℂ (A φ) (B ψ) = inner ℂ (A φ₀) (B φ₀) * inner ℂ φ ψ := by
  induction hA using span_induction with
  | mem A hA =>
    induction hB using span_induction with
    | mem B hB =>
      obtain ⟨c, hc⟩ := h A hA B hB
      have key : ∀ x ∈ C, ∀ y ∈ C, inner ℂ (A x) (B y) = c * inner ℂ x y := fun x hx y hy => by
        have := congrArg (fun T : E →L[ℂ] E => inner ℂ x (T y)) hc
        simp only [mul_apply_eq_comp, smul_apply, inner_smul_right,
          starProjection_eq_self_iff.2 hy] at this
        rw [← this, ← inner_starProjection_left_eq_right, starProjection_eq_self_iff.2 hx,
          star_eq_adjoint, adjoint_inner_right]
      rw [key φ hφ ψ hψ, key φ₀ hφ₀ φ₀ hφ₀, inner_self_eq_norm_sq_to_K, h1]
      simp
    | zero => simp
    | add B B' _ _ hB hB' =>
      simp only [add_apply, inner_add_right, hB, hB', add_mul]
    | smul c B _ hB => simp only [smul_apply, inner_smul_right, hB, mul_assoc]
  | zero => simp
  | add A A' _ _ hA hA' => simp only [add_apply, inner_add_left, hA, hA', add_mul]
  | smul c A _ hA => simp only [smul_apply, inner_smul_left, hA, mul_assoc]

/-- **The theorem of Knill and Laflamme.**  One quantum operation corrects all errors of a set on
a code exactly when `P A† B P` is a multiple of the projection `P` onto the code for all errors `A`
and `B` of the set. -/
theorem exists_recovery_iff (𝓔 : Set (E →L[ℂ] E)) :
    (∀ A ∈ 𝓔, ∀ B ∈ 𝓔, ∃ c : ℂ,
        C.starProjection * star A * B * C.starProjection = c • C.starProjection) ↔
      ∃ (n : ℕ) (R : Fin n → E →L[ℂ] E), ∑ l, star (R l) * R l = 1 ∧
        ∀ A ∈ 𝓔, ∀ l, ∃ c : ℂ, ∀ ψ ∈ C, R l (A ψ) = c • ψ := by
  constructor
  · intro h
    rcases eq_or_ne C ⊥ with rfl | hC
    · exact ⟨1, fun _ => 1, by simp, fun A _ _ => ⟨0, fun ψ hψ => by
        rw [(mem_bot ℂ).1 hψ, map_zero, map_zero, smul_zero]⟩⟩
    obtain ⟨x, hx, hx0⟩ := exists_mem_ne_zero_of_ne_bot hC
    obtain ⟨φ₀, hφ₀, h1⟩ : ∃ φ₀ ∈ C, ‖φ₀‖ = 1 :=
      ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, C.smul_mem _ hx, by
        rw [norm_smul, Complex.norm_real, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0)]⟩
    have key := fun {A B} hA hB {φ ψ} hφ hψ =>
      inner_apply_of_mem_span C h hφ₀ h1 (A := A) (B := B) hA hB (φ := φ) (ψ := ψ) hφ hψ
    set P := C.starProjection
    have hP : P * P = P := C.isIdempotentElem_starProjection
    -- combinations of the errors that take `φ₀` to an orthonormal basis of its images
    let U : Submodule ℂ E := (span ℂ 𝓔).map (ContinuousLinearMap.apply ℂ E φ₀).toLinearMap
    let b := stdOrthonormalBasis ℂ U
    have hF : ∀ i, ∃ F ∈ span ℂ 𝓔, F φ₀ = b i := fun i => (b i).2
    choose F hF hFb using hF
    have hFF : ∀ i j, P * star (F i) * F j * P = (if i = j then 1 else 0 : ℂ) • P := by
      intro i j
      rw [mul_assoc P]
      refine starProjection_mul_mul_eq_smul C _ _ fun φ hφ ψ hψ => ?_
      rw [← inner_apply_apply, key (hF i) (hF j) hφ hψ, hFb, hFb]
      congr 1
      exact (orthonormal_iff_ite.1 b.orthonormal i j)
    let Q : E →L[ℂ] E := ∑ i, F i * P * star (F i)
    have hQF : ∀ j, Q * F j * P = F j * P := fun j => by
      simp only [Q, Finset.sum_mul]
      rw [Finset.sum_eq_single j (fun i _ hi => ?_) (fun hj => absurd (Finset.mem_univ _) hj)]
      · have := hFF j j
        rw [if_pos rfl, one_smul] at this
        rw [mul_assoc (F j), mul_assoc (F j), mul_assoc (F j), this]
      · have := hFF i j
        rw [if_neg hi, zero_smul] at this
        rw [mul_assoc (F i), mul_assoc (F i), mul_assoc (F i), this, mul_zero]
    have hQ : Q * Q = Q := by
      conv_lhs => rw [show Q * Q = ∑ i, Q * (F i * P * star (F i)) from Finset.mul_sum ..]
      exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, ← mul_assoc, hQF]
    have hQs : star Q = Q := by
      simp only [Q, star_sum, star_mul, star_star]
      exact Finset.sum_congr rfl fun i _ => by
        rw [show star P = P from isSelfAdjoint_starProjection C, mul_assoc]
    let R : Option (Fin (Module.finrank ℂ U)) → E →L[ℂ] E := fun o =>
      o.elim (1 - Q) fun i => P * star (F i)
    have hR : ∑ o, star (R o) * R o = 1 := by
      rw [Fintype.sum_option]
      have h2 : ∑ i, star (R (some i)) * R (some i) = Q := Finset.sum_congr rfl fun i _ => by
        show star (P * star (F i)) * (P * star (F i)) = F i * P * star (F i)
        rw [star_mul, star_star, show star P = P from
          isSelfAdjoint_starProjection C, mul_assoc, ← mul_assoc P, hP, mul_assoc]
      rw [h2]
      show star (1 - Q) * (1 - Q) + Q = 1
      rw [star_sub, star_one, hQs, sub_mul, one_mul, mul_sub, mul_one, hQ]
      abel
    have hRA : ∀ A ∈ 𝓔, ∀ o, ∃ c : ℂ, ∀ ψ ∈ C, R o (A ψ) = c • ψ := by
      intro A hA
      have hA' : A ∈ span ℂ 𝓔 := subset_span hA
      let u : U := ⟨A φ₀, mem_map_of_mem (f := (ContinuousLinearMap.apply ℂ E φ₀).toLinearMap) hA'⟩
      have hsum : ∀ ψ ∈ C, A ψ = ∑ i, b.repr u i • F i ψ := by
        intro ψ hψ
        have hB : A - ∑ i, b.repr u i • F i ∈ span ℂ 𝓔 :=
          sub_mem hA' (sum_mem fun i _ => smul_mem _ _ (hF i))
        have h0 : (A - ∑ i, b.repr u i • F i) φ₀ = 0 := by
          have := congrArg Subtype.val (b.sum_repr u)
          rw [sub_apply, sum_apply, sub_eq_zero]
          simp only [smul_apply, hFb]
          refine (Eq.symm ?_ : A φ₀ = _)
          simpa using this
        have := key hB hB hψ hψ
        rw [h0, inner_zero_left, zero_mul, inner_self_eq_zero, sub_apply, sum_apply,
          sub_eq_zero] at this
        simpa using this
      have hPψ : ∀ ψ ∈ C, P ψ = ψ := fun ψ hψ => starProjection_eq_self_iff.2 hψ
      rintro (_ | i)
      · refine ⟨0, fun ψ hψ => ?_⟩
        show (1 - Q) (A ψ) = _
        rw [hsum ψ hψ, map_sum, zero_smul]
        refine Finset.sum_eq_zero fun j _ => ?_
        have := congrArg (fun T : E →L[ℂ] E => T ψ) (hQF j)
        simp only [mul_apply_eq_comp, hPψ ψ hψ] at this
        rw [map_smul, sub_apply, one_apply_eq_self, this, sub_self, smul_zero]
      · refine ⟨b.repr u i, fun ψ hψ => ?_⟩
        show (P * star (F i)) (A ψ) = _
        rw [hsum ψ hψ, map_sum]
        rw [Finset.sum_eq_single i (fun j _ hj => ?_) (fun hj => absurd (Finset.mem_univ _) hj)]
        · have := congrArg (fun T : E →L[ℂ] E => T ψ) (hFF i i)
          simp only [mul_apply_eq_comp, hPψ ψ hψ, if_true, one_smul] at this
          rw [map_smul, mul_apply_eq_comp, this]
        · have := congrArg (fun T : E →L[ℂ] E => T ψ) (hFF i j)
          simp only [mul_apply_eq_comp, hPψ ψ hψ, if_neg hj.symm, zero_smul, zero_apply] at this
          rw [map_smul, mul_apply_eq_comp, this, smul_zero]
    let e := Fintype.equivFin (Option (Fin (Module.finrank ℂ U)))
    refine ⟨_, fun l => R (e.symm l), ?_, fun A hA l => hRA A hA _⟩
    rw [← hR]
    exact e.symm.sum_comp fun o => star (R o) * R o
  · rintro ⟨n, R, hR, hA⟩ A hA' B hB
    choose a ha using hA A hA'
    choose b hb using hA B hB
    refine ⟨∑ l, starRingEnd ℂ (a l) * b l, ?_⟩
    rw [mul_assoc C.starProjection]
    refine starProjection_mul_mul_eq_smul C _ _ fun φ hφ ψ hψ => ?_
    have h1 : B ψ = ∑ l, (star (R l) * R l) (B ψ) := by
      rw [← sum_apply, hR, one_apply_eq_self]
    rw [← inner_apply_apply, h1, inner_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_right, ha l φ hφ, hb l ψ hψ,
      inner_smul_left, inner_smul_right]
    ring

end General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2))) (t : ℕ)

/-- The Knill–Laflamme conditions for the errors on at most `t` qubits hold exactly when one quantum
operation corrects all these errors. -/
theorem knillLaflamme_iff_exists_recovery :
    KnillLaflamme C t ↔
      ∃ (n : ℕ) (R : Fin n → EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)),
        ∑ l, star (R l) * R l = 1 ∧
          ∀ A : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2),
            (∃ j ≤ t, IsLocal j A) → ∀ l, ∃ c : ℂ, ∀ ψ ∈ C, R l (A ψ) = c • ψ :=
  ⟨fun h => (exists_recovery_iff C {A | ∃ j ≤ t, IsLocal j A}).1 fun A hA B hB => h A B hA hB,
    fun h A B hA hB => (exists_recovery_iff C {A | ∃ j ≤ t, IsLocal j A}).2 h A hA B hB⟩

/-- The distance of a code exceeds `2 t` exactly when one quantum operation corrects all errors on
at most `t` qubits. -/
theorem two_mul_lt_codeDistance_iff_exists_recovery :
    ((2 * t : ℕ) : ℕ∞) < codeDistance C ↔
      ∃ (n : ℕ) (R : Fin n → EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)),
        ∑ l, star (R l) * R l = 1 ∧
          ∀ A : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2),
            (∃ j ≤ t, IsLocal j A) → ∀ l, ∃ c : ℂ, ∀ ψ ∈ C, R l (A ψ) = c • ψ :=
  (knillLaflamme_iff_two_mul_lt C t).symm.trans (knillLaflamme_iff_exists_recovery C t)

end Quantum
