/-
Bimodules whose left algebra is block diagonal.
-/
import Canon.Lemmas.Subfactor.QuasiBasisNormalMap
import Canon.Lemmas.VonNeumann.ConjugateBimodule.Adjunction
import Mathlib.Algebra.Order.Chebyshev

/-!
# Bimodules with block diagonal left algebra

If the left action of a bimodule has, inside the commutant of the right one, all operators that
commute with finitely many orthogonal projections of sum one, the pinching to their blocks is an
expectation with the complete inequality, with the number of blocks as constant. So the bimodule
is dualizable.

## Main results

* `VonNeumannAlgebra.Bimodule.isDualizable_of_pinching`: the bimodule is dualizable.
-/

universe u

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra.Bimodule

variable {H K : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}

/-- **Block diagonal bimodules are dualizable.** -/
theorem isDualizable_of_pinching (S : StandardForm M) (T : StandardForm N) (X : Bimodule M N)
    {n : ℕ} (q : Fin n → X.space →L[ℂ] X.space) (hq : ∀ i, IsStarProjection (q i))
    (hmem : ∀ i, q i ∈ X.rightCommutant) (ho : ∀ i j, i ≠ j → q i * q j = 0) (hone : ∑ i, q i = 1)
    (hleft : ∀ b, b ∈ X.leftImage ↔ b ∈ X.rightCommutant ∧ ∀ i, Commute (q i) b) :
    X.IsDualizable := by
  let E : (X.space →L[ℂ] X.space) → X.space →L[ℂ] X.space := fun a => ∑ i, q i * a * q i
  have hqi : ∀ i, q i * q i = q i := fun i => (hq i).isIdempotentElem.eq
  have hqs : ∀ i, star (q i) = q i := fun i => (hq i).isSelfAdjoint.star_eq
  have hinner : ∀ i (a : X.space →L[ℂ] X.space) (v w : X.space),
      ⟪w, (q i * a * q i) v⟫_ℂ = ⟪q i w, a (q i v)⟫_ℂ := fun i a v w => by
    conv_rhs => rw [← hqs i]
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, hqs i]
    rfl
  have hE : Subfactor.IsExpectation X.leftImage X.rightCommutant E := by
    refine ⟨X.leftImage_le_rightCommutant, fun a ha => (hleft _).2 ⟨sum_mem fun i _ =>
      mul_mem (mul_mem (hmem i) ha) (hmem i), fun j => ?_⟩, fun a _ b _ => ?_, fun c a _ => ?_,
      fun a _ ha => Finset.sum_nonneg fun i _ => ?_, fun a ha x _ b hb => ?_, fun a ha => ?_⟩
    · show q j * ∑ i, q i * a * q i = (∑ i, q i * a * q i) * q j
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single j, Finset.sum_eq_single j]
      · rw [← mul_assoc, ← mul_assoc, hqi, mul_assoc (q j * a), hqi]
      · exact fun i _ hi => by rw [mul_assoc, ho i j hi, mul_zero]
      · simp
      · exact fun i _ hi => by rw [← mul_assoc, ← mul_assoc, ho j i (Ne.symm hi), zero_mul, zero_mul]
      · simp
    · simp [E, mul_add, add_mul, Finset.sum_add_distrib]
    · simp [E, Finset.smul_sum]
    · simpa only [hqs] using star_left_conjugate_nonneg ha (q i)
    · show ∑ i, q i * (a * x * b) * q i = a * (∑ i, q i * x * q i) * b
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h₁ := (((hleft a).1 ha).2 i).eq
      have h₂ := (((hleft b).1 hb).2 i).eq
      calc q i * (a * x * b) * q i = (q i * a) * x * (b * q i) := by simp only [mul_assoc]
        _ = a * q i * x * (q i * b) := by rw [h₁, h₂]
        _ = a * (q i * x * q i) * b := by simp only [mul_assoc]
    · show ∑ i, q i * a * q i = a
      have h := ((hleft a).1 ha).2
      rw [Finset.sum_congr rfl fun i _ => by rw [(h i).eq, mul_assoc, hqi], ← Finset.mul_sum, hone,
        mul_one]
  refine isDualizable_of_expectation S T X (C := n + 1) (by positivity) hE ⟨fun a =>
    hE.norm_map_le a.2, fun x _ => ?_⟩ fun m a _ v => ?_
  · rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
    intro v w
    show Tendsto (fun y : X.rightCommutant.toStarSubalgebra => ⟪w, E y v⟫_ℂ) _ (𝓝 ⟪w, E x v⟫_ℂ)
    simp only [E, sum_apply, inner_sum, hinner]
    exact tendsto_finsetSum _ fun i _ =>
      (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1
        ((tendsto_comap (f := fun y : X.rightCommutant.toStarSubalgebra => toWOT y)).mono_left
          inf_le_left) (q i v) (q i w))
  · -- the vector is the sum over the blocks of its parts
    let u : Fin n → X.space := fun l => ∑ i, a i (q l (v i))
    have hu : ∑ i, a i (v i) = ∑ l, u l := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← map_sum, ← sum_apply, hone, one_apply_eq_self]
    have hsum : (∑ i, ∑ j, ⟪v i, E (star (a i) * a j) (v j)⟫_ℂ).re = ∑ l, ‖u l‖ ^ 2 := by
      have h : ∀ i j, ⟪v i, E (star (a i) * a j) (v j)⟫_ℂ =
          ∑ l, ⟪a i (q l (v i)), a j (q l (v j))⟫_ℂ := fun i j => by
        simp only [E, sum_apply, inner_sum, hinner]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_right]
      simp only [h]
      rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm, Complex.re_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (u l)]
      simp only [u, sum_inner, inner_sum]
      rw [Finset.sum_comm]
      rfl
    rw [hsum, hu]
    calc ‖∑ l, u l‖ ^ 2 ≤ (∑ l, ‖u l‖) ^ 2 := by
          gcongr
          exact norm_sum_le _ _
      _ ≤ (Finset.univ : Finset (Fin n)).card * ∑ l, ‖u l‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ (n + 1 : ℝ) * ∑ l, ‖u l‖ ^ 2 := by
          gcongr
          simp

end VonNeumannAlgebra.Bimodule
