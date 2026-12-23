/-
Trace expectations and the norms of almost local elements.
-/
import Canon.Lemmas.Quantum.Lattice.TracialState
import Canon.Quantum.Lattice.PlanarPath
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Trace expectations onto finite volumes

The trace expectation onto a finite volume exists and is unique. It is a contraction, so it is
within twice the distance from the volume. Hence an element with approximations of order `f N` in
the squares has a finite norm `‖·‖_f`.

## Main results

* `CStarAlgebra.IsState.norm_le_of_tracial_eq`: the contraction.
* `Quantum.Lattice.IsQuasiLocalAlgebra.existsUnique_isTraceExpectation`.
* `Quantum.Lattice.IsQuasiLocalAlgebra.IsTraceExpectation.norm_sub_le`: the distance.
* `Quantum.Lattice.IsQuasiLocalAlgebra.tailNorm_le_of_approx`: the norm of almost local elements.
-/

open scoped InnerProductSpace ENNReal

namespace CStarAlgebra.IsState

variable {A : Type*} [CStarAlgebra A] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

/-- An operator with the values of `x` against all operators in a tracial state is no bigger than
`x`. -/
theorem norm_le_of_tracial_eq {τ : A →ₗ[ℂ] ℂ} (hτ : IsState τ)
    (hc : ∀ a b, τ (a * b) = τ (b * a)) (j : (E →L[ℂ] E) →⋆ₐ[ℂ] A) {y : E →L[ℂ] E} {x : A}
    (h : ∀ c, τ (j y * j c) = τ (x * j c)) : ‖y‖ ≤ ‖x‖ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [Subsingleton.elim y 0]
  obtain ⟨L, _, _, _, π, Ω, -, hΩ⟩ := hτ.exists_gns
  let b := stdOrthonormalBasis ℂ E
  have : Nonempty (Fin (Module.finrank ℂ E)) := Fin.pos_iff_nonempty.1 Module.finrank_pos
  set e : E := b (Classical.arbitrary _) with he
  have he1 : ‖e‖ = 1 := b.norm_eq_one _
  set r : E → E → (E →L[ℂ] E) := fun p q => InnerProductSpace.rankOne ℂ p q with hr
  have hrr : ∀ p q s t, r p q * r s t = ⟪q, s⟫_ℂ • r p t :=
    InnerProductSpace.rankOne_comp_rankOne
  have hval : ∀ p q, τ (j (r p q)) = ⟪q, p⟫_ℂ * τ (j (r e e)) := fun p q => by
    have h1 : r p q = r p e * r e q := by
      rw [hrr, inner_self_eq_norm_sq_to_K, he1]
      simp
    rw [h1, map_mul, hc, ← map_mul, hrr, map_smul, map_smul, smul_eq_mul]
  have hone : (Module.finrank ℂ E : ℂ) * τ (j (r e e)) = 1 := by
    calc (Module.finrank ℂ E : ℂ) * τ (j (r e e)) = ∑ i, τ (j (r (b i) (b i))) := by
          simp [hval (b _) (b _), inner_self_eq_norm_sq_to_K, b.norm_eq_one]
      _ = 1 := by
          rw [← map_sum, ← map_sum]
          simp only [hr, b.sum_rankOne_eq_id]
          rw [← ContinuousLinearMap.one_def, _root_.map_one j, hτ.apply_one]
  set N : ℝ := (Module.finrank ℂ E : ℝ) with hN
  have hN0 : 0 < N := Nat.cast_pos.2 Module.finrank_pos
  have hee : τ (j (r e e)) = ((N⁻¹ : ℝ) : ℂ) := by
    rw [eq_inv_of_mul_eq_one_right hone]
    simp [hN]
  have hvec : ∀ p, ‖π (j (r p e)) Ω‖ = ‖p‖ * √(N⁻¹) := fun p => by
    have h1 : ⟪π (j (r p e)) Ω, π (j (r p e)) Ω⟫_ℂ = ((‖p‖ ^ 2 * N⁻¹ : ℝ) : ℂ) := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← mul_apply_eq_comp,
        ← ContinuousLinearMap.star_eq_adjoint, ← StarHomClass.map_star π, ← map_mul π, ← hΩ, ← StarHomClass.map_star j,
        ← map_mul j,
        show star (r p e) = r e p from
          (ContinuousLinearMap.star_eq_adjoint _).trans (InnerProductSpace.adjoint_rankOne ..),
        hrr, map_smul, map_smul, smul_eq_mul, inner_self_eq_norm_sq_to_K, hee]
      simp
    rw [inner_self_eq_norm_sq_to_K] at h1
    have h2 : ‖π (j (r p e)) Ω‖ ^ 2 = ‖p‖ ^ 2 * N⁻¹ :=
      Complex.ofReal_injective (by push_cast at h1 ⊢; exact h1)
    rw [← Real.sqrt_sq (norm_nonneg (π (j (r p e)) Ω)), h2, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _)]
  have hbound : ∀ u v, ‖⟪u, y v⟫_ℂ‖ ≤ ‖x‖ * (‖u‖ * ‖v‖) := fun u v => by
    have h1 : r v u = r v e * r e u := by
      rw [hrr, inner_self_eq_norm_sq_to_K, he1]
      simp
    have h2 : ⟪u, y v⟫_ℂ * τ (j (r e e)) =
        ⟪π (j (r u e)) Ω, π x (π (j (r v e)) Ω)⟫_ℂ := by
      rw [← hval, show r (y v) u = y * r v u from (InnerProductSpace.comp_rankOne v u y).symm,
        map_mul j, h, h1, map_mul j, ← mul_assoc, hc, hΩ, map_mul π, map_mul π,
        show r e u = star (r u e) from
          ((ContinuousLinearMap.star_eq_adjoint _).trans (InnerProductSpace.adjoint_rankOne ..)).symm,
        StarHomClass.map_star j, StarHomClass.map_star π, mul_apply_eq_comp, mul_apply_eq_comp,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    have h3 : ‖⟪u, y v⟫_ℂ‖ * N⁻¹ ≤ ‖x‖ * (‖u‖ * ‖v‖) * N⁻¹ := by
      calc ‖⟪u, y v⟫_ℂ‖ * N⁻¹ = ‖⟪u, y v⟫_ℂ * τ (j (r e e))‖ := by
            rw [norm_mul, hee, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hN0.le)]
        _ ≤ (‖u‖ * √(N⁻¹)) * (‖x‖ * (‖v‖ * √(N⁻¹))) := by
            rw [h2]
            refine (norm_inner_le_norm _ _).trans ?_
            rw [← hvec u, ← hvec v]
            gcongr
            exact ((π x).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le π x) (norm_nonneg _))
        _ = ‖x‖ * (‖u‖ * ‖v‖) * N⁻¹ := by
            linear_combination (‖x‖ * ‖u‖ * ‖v‖) *
              Real.mul_self_sqrt (inv_nonneg.2 hN0.le)
    exact le_of_mul_le_mul_right h3 (inv_pos.2 hN0)
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  have h1 := hbound (y v) v
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h1
  rcases (norm_nonneg (y v)).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · nlinarith

end CStarAlgebra.IsState

namespace Quantum.Lattice.IsQuasiLocalAlgebra

variable {V : Type*} [DecidableEq V] [Countable V] {n : ℕ} [NeZero n] {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}
  {hι : IsQuasiLocalAlgebra (fun _ => n) ι}

/-- **The trace expectation exists and is unique.** -/
theorem existsUnique_isTraceExpectation (hι : IsQuasiLocalAlgebra (fun _ => n) ι) (X : Finset V)
    (a : A) : ∃! b, hι.IsTraceExpectation X a b := by
  obtain ⟨b, hb⟩ := hι.exists_tracial_image X a
  refine ⟨ι X b, ⟨⟨b, rfl⟩, hb⟩, ?_⟩
  rintro _ ⟨⟨b', rfl⟩, hb'⟩
  exact congrArg (ι X) (hι.tracial_image_unique fun τ h h' c =>
    (hb' τ h h' c).trans (hb τ h h' c).symm)

/-- **The trace expectation is within twice the distance from the volume.** -/
theorem IsTraceExpectation.norm_sub_le {X : Finset V} {a b : A}
    (hb : hι.IsTraceExpectation X a b) (c : VolumeOp (fun _ => n) X) :
    ‖a - b‖ ≤ 2 * ‖a - ι X c‖ := by
  obtain ⟨⟨b, rfl⟩, hb⟩ := hb
  obtain ⟨τ, ⟨hτ, hc⟩, -⟩ := hι.existsUnique_tracial
  have h : ‖b - c‖ ≤ ‖a - ι X c‖ := hτ.norm_le_of_tracial_eq hc (ι X) fun d => by
    rw [map_sub, sub_mul, sub_mul, map_sub, map_sub, hb τ hτ hc d]
  calc ‖a - ι X b‖ = ‖(a - ι X c) - ι X (b - c)‖ := by rw [map_sub]; abel_nf
    _ ≤ ‖a - ι X c‖ + ‖ι X (b - c)‖ := _root_.norm_sub_le _ _
    _ ≤ 2 * ‖a - ι X c‖ := by rw [hι.norm_apply]; linarith

end Quantum.Lattice.IsQuasiLocalAlgebra

namespace Quantum.Lattice.IsQuasiLocalAlgebra

variable {n : ℕ} [NeZero n] {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}

/-- **Approximations in squares bound the norm of an almost local element.** -/
theorem tailNorm_le_of_approx (hι : IsQuasiLocalAlgebra (fun _ => n) ι) {f : ℝ → ℝ} {a : A}
    {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ N : ℕ, 1 ≤ N → ∃ b ∈
      Set.range (ι (Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(N : ℤ)) N)), ‖a - b‖ ≤ K * f N) :
    hι.tailNorm f a ≤ ENNReal.ofReal (‖a‖ + 2 * K) := by
  rw [tailNorm, ENNReal.ofReal_add (norm_nonneg a) (mul_nonneg zero_le_two hK)]
  gcongr
  refine iSup_le fun N => iSup_le fun b => iSup_le fun hN => iSup_le fun hb =>
    ENNReal.ofReal_le_ofReal ?_
  obtain ⟨_, ⟨c, rfl⟩, hc⟩ := h N hN
  rcases le_or_gt (f N) 0 with hf | hf
  · exact (div_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hf).trans (mul_nonneg zero_le_two hK)
  · rw [div_le_iff₀ hf]
    calc ‖a - b‖ ≤ 2 * ‖a - ι _ c‖ := hb.norm_sub_le c
      _ ≤ 2 * K * f N := by linarith

/-- Elements with approximations in the squares lie in the domain of the norm. -/
theorem tailNorm_lt_top_of_approx (hι : IsQuasiLocalAlgebra (fun _ => n) ι) {f : ℝ → ℝ} {a : A}
    {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ N : ℕ, 1 ≤ N → ∃ b ∈
      Set.range (ι (Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(N : ℤ)) N)), ‖a - b‖ ≤ K * f N) :
    hι.tailNorm f a < ⊤ ∧ (hι.tailNorm f a).toReal ≤ ‖a‖ + 2 * K := by
  have h1 := hι.tailNorm_le_of_approx hK h
  exact ⟨h1.trans_lt ENNReal.ofReal_lt_top, ENNReal.toReal_le_of_le_ofReal
    (add_nonneg (norm_nonneg a) (mul_nonneg zero_le_two hK)) h1⟩

end Quantum.Lattice.IsQuasiLocalAlgebra
