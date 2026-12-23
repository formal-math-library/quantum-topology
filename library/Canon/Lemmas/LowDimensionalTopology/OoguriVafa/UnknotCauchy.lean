/-
The Cauchy identity behind the skein-valued series of the unknot.
-/
import Canon.Lemmas.Homfly.TorusKnot.QuantumDimension
import Canon.Lemmas.SymmetricFunction.CauchyPairing
import Canon.Lemmas.SkeinStructure.AnnulusClosure.Hecke
import Canon.Lemmas.SkeinStructure.EllipticHall.RayMap
import Canon.Lemmas.SkeinStructure.Independence.EmbeddingParameters
import Canon.Lemmas.SkeinStructure.SolidTorus.PowerSumImage
import Canon.Lemmas.SkeinStructure.UnknotEvaluation.Existence
import Canon.Lemmas.SkeinStructure.UnknotEvaluation.PowerSumValue

/-!
# The sum of the coloured unknot values times the closed idempotents

With `a = v⁻¹`, the part of winding `n` of `∑ ev(Q_λ) Q_λ` in the skein of the solid torus is the
coefficient of degree `n` of `exp (∑ (a^k - a^(-k)) / (k (s^k - s^(-k))) P_k)`, and `ev(Q_λ)` is
the product over the cells of the hook and content formula.

## Main results

* `LowDimensionalTopology.OoguriVafa.unknotSeries_succ`: the recursion of the parts of each winding.
* `LowDimensionalTopology.OoguriVafa.apply_schur_eq_hookContent`: the coloured values of the unknot.
* `LowDimensionalTopology.OoguriVafa.exists_unknotSeries`: both, over `ℚ(s, v)`.
-/

noncomputable section

namespace LowDimensionalTopology.OoguriVafa

open MvPolynomial SymmetricFunction Homfly Homfly.FramedAnnulus SkeinStructure

/-- A homomorphism with prescribed values on the power sums is the specialisation by power sums,
after extending the rationals to the field. -/
theorem apply_map_eq_specializePowerSum {K A : Type*} [Field K] [Algebra ℚ K] [CommRing A]
    [Algebra K A] [Algebra ℚ A] (φ : MvPolynomial ℕ K →ₐ[K] A) (p : ℕ → A)
    (hp : ∀ k, 0 < k → φ (SymmetricFunction.powerSum K k) = p k) (x : MvPolynomial ℕ ℚ) :
    φ (MvPolynomial.map (algebraMap ℚ K) x) = specializePowerSum p x := by
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  let ψ : MvPolynomial ℕ ℚ →ₐ[ℚ] A :=
    ((φ : MvPolynomial ℕ K →+* A).comp (MvPolynomial.map (algebraMap ℚ K))).toRatAlgHom
  suffices h : ψ = specializePowerSum p from DFunLike.congr_fun h x
  refine algHom_ext_powerSum fun k hk => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [specializePowerSum_apply_powerSum]
  show φ (MvPolynomial.map (algebraMap ℚ K) (SymmetricFunction.powerSum ℚ (j + 1))) = _
  rw [map_powerSum_ringHom, hp _ hk]

/-- Extending the rationals takes a Schur function to the Schur function. -/
theorem map_schur_rat (K : Type*) [Field K] [Algebra ℚ K] (μ : YoungDiagram) :
    MvPolynomial.map (algebraMap ℚ K) (schur ℚ μ) = schur K μ := by
  rw [schur, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  unfold SymmetricFunction.complete
  split_ifs <;> simp

/-- A Schur function is the specialisation of itself at the power sums. -/
theorem specializePowerSum_powerSum_schur (K : Type*) [Field K] [Algebra ℚ K] (μ : YoungDiagram) :
    specializePowerSum (SymmetricFunction.powerSum K) (schur ℚ μ) = schur K μ := by
  rw [← map_schur_rat K μ,
    ← apply_map_eq_specializePowerSum (AlgHom.id K (MvPolynomial ℕ K))
      (SymmetricFunction.powerSum K) (fun k _ => rfl) (schur ℚ μ), AlgHom.id_apply]

variable {K : Type*} [Field K] [Algebra ℚ K] {v s : Kˣ}

/-- The value `(a^k - a^(-k)) / (s^k - s^(-k))` of `P_k` at the unknot, `a = v⁻¹`. -/
def unknotPowerSum (v s : Kˣ) (k : ℕ) : K :=
  ((v : K)⁻¹ ^ k - (v : K) ^ k) / ((s : K) ^ k - (s : K)⁻¹ ^ k)

variable {ev : AnnulusAlgebra v s →ₗ[K] K} (hev : IsUnknotEvaluation v s ev)
  (hpow : ∀ k, 0 < k → ev (FramedAnnulus.powerSum v s k) = unknotPowerSum v s k)
  (ι : MvPolynomial ℕ K →ₐ[K] AnnulusAlgebra v s)
  (hι : ∀ k, 0 < k → ι (SymmetricFunction.powerSum K k) = FramedAnnulus.powerSum v s k)

include hev hpow hι in
/-- The value of a Schur function at the unknot is its specialisation by the values of the power
sums. -/
theorem apply_schur_eq_specializePowerSum (μ : YoungDiagram) :
    ev (ι (schur K μ)) = specializePowerSum (unknotPowerSum v s) (schur ℚ μ) := by
  let evHom : AnnulusAlgebra v s →ₐ[K] K :=
    AlgHom.ofLinearMap ev (UnknotEvaluation.map_one_of_isUnknotEvaluation hev)
      (UnknotEvaluation.map_mul_of_isUnknotEvaluation hev)
  rw [← apply_map_eq_specializePowerSum (evHom.comp ι) (unknotPowerSum v s)
    (fun k hk => by rw [AlgHom.comp_apply, hι k hk]; exact hpow k hk) (schur ℚ μ), map_schur_rat]
  rfl

include hev hpow hι in
/-- The coloured value of the unknot is the product of hooks and contents. -/
theorem apply_schur_eq_hookContent (hs : ∀ m : ℤ, m ≠ 0 → s ^ m ≠ 1) (μ : YoungDiagram) :
    ev (ι (schur K μ)) = ∏ c ∈ μ.cells,
      TorusKnot.bracket (v⁻¹ * s ^ ((c.2 : ℤ) - c.1)) 1 /
        TorusKnot.bracket s (μ.hookLength c) := by
  rw [apply_schur_eq_specializePowerSum hev hpow ι hι,
    ← TorusKnot.specializePowerSum_schur_hookContent hs μ v⁻¹]
  refine congrArg (specializePowerSum · (schur ℚ μ)) (funext fun k => ?_)
  simp [unknotPowerSum, TorusKnot.bracket, Units.val_inv_eq_inv_val, inv_pow]

/-- The part of winding `n` of `∑_λ ev(ι s_λ) ι s_λ`. -/
def unknotSeries (ev : AnnulusAlgebra v s →ₗ[K] K)
    (ι : MvPolynomial ℕ K →ₐ[K] AnnulusAlgebra v s) (n : ℕ) : AnnulusAlgebra v s :=
  ∑ μ ∈ (YoungDiagram.finite_setOf_card n).toFinset, ev (ι (schur K μ)) • ι (schur K μ)

include hev hpow hι in
/-- **The Cauchy identity for the unknot**: the part of winding `n` is the image of the `n`-th
complete function of the sequence `(a^k - a^(-k)) / (s^k - s^(-k)) p_k`. -/
theorem unknotSeries_eq (n : ℕ) :
    unknotSeries ev ι n = ι (completeOfPowerSum
      (fun k => C (unknotPowerSum v s k) * SymmetricFunction.powerSum K k) n) := by
  rw [← sum_specializePowerSum_schur_mul, map_sum, unknotSeries]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← TorusKnot.ringHom_specializePowerSum, specializePowerSum_powerSum_schur, ← map_smul,
    smul_eq_C_mul, apply_schur_eq_specializePowerSum hev hpow ι hι]

include hev hpow hι in
/-- The empty winding part is the empty link. -/
theorem unknotSeries_zero : unknotSeries ev ι 0 = 1 := by
  rw [unknotSeries_eq hev hpow ι hι, completeOfPowerSum, map_one]

include hev hpow hι in
/-- **The recursion of the parts of each winding**, which with `unknotSeries_zero` says that the
series is `exp (∑ (a^k - a^(-k)) / (k (s^k - s^(-k))) P_k)`. -/
theorem unknotSeries_succ (n : ℕ) :
    ((n : K) + 1) • unknotSeries ev ι (n + 1) = ∑ i ∈ Finset.range (n + 1),
      unknotPowerSum v s (i + 1) •
        (FramedAnnulus.powerSum v s (i + 1) * unknotSeries ev ι (n - i)) := by
  have h := congrArg ι (succ_mul_completeOfPowerSum
    (fun k => C (unknotPowerSum v s k) * SymmetricFunction.powerSum K k) n)
  rw [map_mul, map_sum] at h
  simp only [unknotSeries_eq hev hpow ι hι]
  convert h using 1
  · rw [Algebra.smul_def, ← ι.commutes]
    congr 1
    simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, ← smul_eq_C_mul, map_smul, hι _ i.succ_pos, smul_mul_assoc]

/-- Over `ℚ(s, v)` the closed idempotents have at the unknot the values of hooks and contents, and
the sums `∑ ev(Q_λ) Q_λ` over `|λ| = n` satisfy the recursion of the exponential. -/
theorem exists_unknotSeries {R : Type} [Field R] [Algebra ℚ R]
    [Algebra (MvPolynomial (Fin 2) ℚ) R] [IsFractionRing (MvPolynomial (Fin 2) ℚ) R]
    (s v : Rˣ) (hs : (s : R) = algebraMap (MvPolynomial (Fin 2) ℚ) R (X 0))
    (hv : (v : R) = algebraMap (MvPolynomial (Fin 2) ℚ) R (X 1))
    {ev : AnnulusAlgebra v s →ₗ[R] R} (hev : IsUnknotEvaluation v s ev) :
    ∃ ι : MvPolynomial ℕ R →ₐ[R] AnnulusAlgebra v s, Function.Injective ι ∧
      (∀ μ, IsIdempotentClosure v s μ (ι (schur R μ))) ∧
      (∀ μ : YoungDiagram, ev (ι (schur R μ)) = ∏ c ∈ μ.cells,
        TorusKnot.bracket (v⁻¹ * s ^ ((c.2 : ℤ) - c.1)) 1 /
          TorusKnot.bracket s (μ.hookLength c)) ∧
      unknotSeries ev ι 0 = 1 ∧
      ∀ n : ℕ, ((n : R) + 1) • unknotSeries ev ι (n + 1) = ∑ i ∈ Finset.range (n + 1),
        unknotPowerSum v s (i + 1) •
          (FramedAnnulus.powerSum v s (i + 1) * unknotSeries ev ι (n - i)) := by
  have hsne : ∀ n : ℤ, n ≠ 0 → (s ^ n : Rˣ) ≠ 1 := fun n hn => zpow_parameter_ne_one hs hn
  have hz : (s : R) - ↑s⁻¹ ≠ 0 := fun h => hsne 2 two_ne_zero (Units.ext (by
    simp only [zpow_two, Units.val_mul, Units.val_one]
    nth_rw 2 [sub_eq_zero.1 h]
    exact s.mul_inv))
  have hv2 : (v : R) ^ 2 ≠ 1 := fun h => by
    have h' : s ^ (0 : ℤ) * v ^ (2 : ℤ) = 1 := Units.ext (by simpa [zpow_two, pow_two] using h)
    exact two_ne_zero ((zpow_mul_zpow_eq_one_iff hs hv).1 h').2
  have := charZero_of_algebra_mvPolynomial R
  obtain ⟨τ, hτ, htr, hblock⟩ := AnnulusClosure.exists_closureMap (v := v) (s := s)
  obtain ⟨ι, hinj, -, hschur⟩ := exists_schurEmbedding_parameters s v hs hv
  have hι := fun k hk => SkeinStructure.map_powerSum τ hτ htr hblock ι hschur
    (exists_subfield_transcendental_parameters hs hv).1 k hk
  have hpow : ∀ k, 0 < k → ev (FramedAnnulus.powerSum v s k) = unknotPowerSum v s k :=
    fun k hk => UnknotEvaluation.apply_powerSum_of_skeinTrace hsne hv2
      ((UnknotEvaluation.existsUnique_isUnknotEvaluation hz hv2).2 ev hev) hk
  exact ⟨ι, hinj, hschur, apply_schur_eq_hookContent hev hpow ι hι hsne,
    unknotSeries_zero hev hpow ι hι, unknotSeries_succ hev hpow ι hι⟩

end LowDimensionalTopology.OoguriVafa
