/-
Averages of characters over a simply connected compact group as averages over the maximal torus.
-/
import Canon.Lemmas.LowDimensionalTopology.Witten.GaussianWeylProduct
import Canon.Lemmas.LowDimensionalTopology.Witten.ZetaWeights
import Canon.Lemmas.KTheory.FHT.CharacterInjective
import Canon.Lemmas.QuantumGroup.HighestWeight.WeylFiniteType
import Canon.Lemmas.RootSystem.OrbitSums
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The average of a character over the maximal torus

The invariant integral of the trace of a continuous representation of a simply connected compact
group of unitary matrices is `|W|⁻¹` times the integral over the unit cube in the coordinates on
the simple coroots of the trace on the torus against `∏ (2 sin (π β)) ^ 2` over the positive
roots.  For an irreducible representation both sides are `1` for the trivial one and `0`
otherwise, by Schur orthogonality and by the orthogonality of the alternants of regular dominant
weights.

## Main results

* `LowDimensionalTopology.Witten.integral_unitCube_prod_eq`: orthogonality of alternants.
* `LowDimensionalTopology.Witten.integral_trace_eq_integral_torus`: the average.
-/

open Module LieAlgebra LieAlgebra.IsKilling QuantumGroup WittenVolume MeasureTheory Finset
open KTheory KTheory.ConjugationTwisting Verlinde.AlcoveComplex
open scoped Matrix Matrix.Norms.L2Operator Real

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LowDimensionalTopology.Witten

section Factor

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- The logarithm of the value at `y` of the character of a weight. -/
def weightLog (y : I → ℝ) : (I → ℤ) →+ ℂ :=
  AddMonoidHom.mk' (fun μ => ∑ i, (μ i : ℂ) * ((y i : ℂ) * (2 * π * Complex.I))) fun μ ν => by
    simp [add_mul, sum_add_distrib]

/-- A weight conjugate to `ρ` by way of a shifted dominant weight is `ρ`. -/
theorem eq_zero_and_eq_of_apply_eq_apply_rho (hC : C.IsFiniteType) {x : I → ℤ}
    (hx : ∀ i, 0 ≤ x i) {w u : C.weylGroup}
    (h : (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) (x + C.rho) = (u : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) C.rho) :
    x = 0 ∧ w = u := by
  have hρ : ∀ i, 0 < C.rho i := fun i => by simp [CartanDatum.rho]
  have hv : ((u⁻¹ * w : C.weylGroup) : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) (x + C.rho) = C.rho := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, LinearEquiv.mul_apply, h]
    exact (u : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)).symm_apply_apply _
  have hfix := hC.apply_eq_of_isDominant (u⁻¹ * w).2 (x := x + C.rho)
    (fun i => add_nonneg (hx i) (hρ i).le) (by rw [hv]; exact fun i => (hρ i).le)
  have h0 : x + C.rho = C.rho := hfix.symm.trans hv
  refine ⟨add_eq_right.1 h0, ?_⟩
  rw [h0] at hv
  have h1 := CartanDatum.eq_one_of_apply_eq hC hC.weylLowers (u⁻¹ * w).2 hρ hv
  exact (inv_mul_eq_one.1 (Subtype.ext h1)).symm

/-- The value of a multiplier of the alternant of `ρ` against the square of the product of the
roots is a double alternating sum of exponentials. -/
theorem coeff_sum_mul_prod_sin_sq (hC : C.IsFiniteType) [Fintype C.weylGroup]
    {f : AddMonoidAlgebra ℤ (I → ℤ)} {z : I → ℤ}
    (hf : C.weylAlternant C.rho * f = C.weylAlternant z) (y : I → ℝ) :
    (f.coeff.sum fun μ a => (a : ℂ) * Complex.exp (weightLog y μ)) *
        ((∏ β ∈ hC.finite_positiveRoots.toFinset,
          (2 * Real.sin (π * ∑ i, (C.toWeight β i : ℝ) * y i)) ^ 2 : ℝ) : ℂ) =
      ∑ p : C.weylGroup × C.weylGroup,
        (((LinearEquiv.det (p.1 : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) : ℂ) *
          (((LinearEquiv.det (p.2 : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) : ℂ) *
          Complex.exp (weightLog y ((p.1 : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) z -
            (p.2 : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) C.rho)) := by
  classical
  let e := weightLog y
  let F : Multiplicative (I → ℤ) →* ℂ :=
    { toFun := fun μ => Complex.exp (e (Multiplicative.toAdd μ))
      map_one' := by simp
      map_mul' := fun μ ν => by simp [Complex.exp_add] }
  let Φ := AddMonoidAlgebra.lift ℤ ℂ (I → ℤ) F
  have hΦ : Φ f = f.coeff.sum fun μ a => (a : ℂ) * Complex.exp (e μ) := by
    rw [AddMonoidAlgebra.lift_apply]
    exact Finsupp.sum_congr fun μ _ => zsmul_eq_mul _ _
  have halt : ∀ v, Φ (C.weylAlternant v) = ∑ w : C.weylGroup,
      (((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) : ℂ) *
        Complex.exp (e ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) v)) := fun v => by
    rw [CartanDatum.weylAlternant_eq_sum, map_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [AddMonoidAlgebra.lift_single, zsmul_eq_mul]
    rfl
  have hsq : ((∏ β ∈ hC.finite_positiveRoots.toFinset,
      (2 * Real.sin (π * ∑ i, (C.toWeight β i : ℝ) * y i)) ^ 2 : ℝ) : ℂ) =
        (∑ w : C.weylGroup, (((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) : ℂ) *
            Complex.exp (e ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) C.rho))) *
          ∑ w : C.weylGroup, (((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) : ℂ) *
            Complex.exp ((-e) ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) C.rho)) := by
    rw [sum_sign_mul_cexp_eq_prod hC, sum_sign_mul_cexp_eq_prod hC, Complex.ofReal_prod,
      ← prod_mul_distrib]
    refine prod_congr rfl fun β _ => ?_
    have hθ : e (C.toWeight β) / 2 =
        ((π * ∑ i, (C.toWeight β i : ℝ) * y i : ℝ) : ℂ) * Complex.I := by
      simp only [e, weightLog, AddMonoidHom.mk'_apply, Complex.ofReal_mul, Complex.ofReal_sum,
        Complex.ofReal_intCast, sum_mul, mul_sum, sum_div]
      exact sum_congr rfl fun i _ => by ring
    rw [AddMonoidHom.neg_apply, neg_div, neg_neg, hθ, Complex.ofReal_pow, Complex.ofReal_mul,
      Complex.ofReal_sin, Complex.ofReal_ofNat, Complex.sin, neg_mul]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [← hΦ, hsq, ← mul_assoc, ← halt C.rho, mul_comm (Φ f), ← map_mul, hf, halt, sum_mul_sum,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun w _ => sum_congr rfl fun u _ => ?_
  rw [map_sub, sub_eq_add_neg, Complex.exp_add, AddMonoidHom.neg_apply]
  ring

end Factor

/-- An integral exponential integrates to zero over the centred unit interval. -/
theorem integral_unitInterval_cexp (n : ℤ) :
    ∫ t in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Complex.exp ((n : ℂ) * ((t : ℂ) * (2 * π * Complex.I))) =
      if n = 0 then 1 else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  split_ifs with hn
  · subst hn
    norm_num
  · have hc : (n : ℂ) * (2 * π * Complex.I) ≠ 0 := by simp [hn, Real.pi_ne_zero]
    rw [intervalIntegral.integral_congr
        (g := fun t : ℝ => Complex.exp ((n : ℂ) * (2 * π * Complex.I) * (t : ℂ)))
        (fun t _ => congrArg Complex.exp (by ring)),
      integral_exp_mul_complex hc,
      show (n : ℂ) * (2 * π * Complex.I) * ((1 / 2 : ℝ) : ℂ) =
        (n : ℂ) * (2 * π * Complex.I) * ((-(1 / 2) : ℝ) : ℂ) + n * (2 * π * Complex.I) by
        push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div]

/-- A nontrivial character integrates to zero over the centred unit cube. -/
theorem integral_unitCube_cexp {ι : Type*} [Fintype ι] (ν : ι → ℤ) [Decidable (ν = 0)] :
    ∫ y in Set.univ.pi fun _ : ι => Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
        Complex.exp (∑ p, (ν p : ℂ) * ((y p : ℂ) * (2 * π * Complex.I))) =
      if ν = 0 then 1 else 0 := by
  classical
  simp only [Complex.exp_sum]
  rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod
    fun p (t : ℝ) => Complex.exp ((ν p : ℂ) * ((t : ℂ) * (2 * π * Complex.I)))]
  simp only [integral_unitInterval_cexp]
  split_ifs with h
  · simp [h]
  · obtain ⟨p, hp⟩ := Function.ne_iff.1 h
    exact prod_eq_zero (mem_univ p) (if_neg hp)

variable {J : Type*} [Fintype J] {I : J → Type*} [∀ j, Fintype (I j)] {C : ∀ j, CartanDatum (I j)}

/-- The product over the factors of the squares of the products over the positive roots of
`2 sin (π β)`. -/
def torusWeylDensity (hC : ∀ j, (C j).IsFiniteType) (y : (Σ j, I j) → ℝ) : ℝ :=
  ∏ j, ∏ β ∈ (hC j).finite_positiveRoots.toFinset,
    (2 * Real.sin (π * ∑ i, ((C j).toWeight β i : ℝ) * y ⟨j, i⟩)) ^ 2

/-- **Orthogonality of alternants**: multipliers of the alternants of `ρ` to those of `x + ρ`
with `x` dominant integrate to the order of the Weyl group for `x = 0` and to zero otherwise. -/
theorem integral_unitCube_prod_eq (hC : ∀ j, (C j).IsFiniteType) {x : ∀ j, I j → ℤ}
    (hx : ∀ j i, 0 ≤ x j i) [Decidable (x = 0)] {f : ∀ j, AddMonoidAlgebra ℤ (I j → ℤ)}
    (hf : ∀ j, (C j).weylAlternant (C j).rho * f j = (C j).weylAlternant (x j + (C j).rho)) :
    ∫ y in Set.univ.pi fun _ : Σ j, I j => Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
        (∏ j, (f j).coeff.sum fun μ a => (a : ℂ) * Complex.exp (weightLog (fun i => y ⟨j, i⟩) μ)) *
          (torusWeylDensity hC y : ℂ) =
      if x = 0 then ∏ j, (Nat.card (C j).weylGroup : ℂ) else 0 := by
  classical
  have := fun j => (hC j).finite_weylGroup
  let _ := fun j => Fintype.ofFinite (C j).weylGroup
  let P := fun j => (C j).weylGroup × (C j).weylGroup
  let c : ∀ j, P j → ℂ := fun j p =>
    (((LinearEquiv.det (p.1 : (I j → ℤ) ≃ₗ[ℤ] (I j → ℤ)) : ℤˣ) : ℤ) : ℂ) *
      (((LinearEquiv.det (p.2 : (I j → ℤ) ≃ₗ[ℤ] (I j → ℤ)) : ℤˣ) : ℤ) : ℂ)
  let ν : (∀ j, P j) → (Σ j, I j) → ℤ := fun g q =>
    (((g q.1).1 : (I q.1 → ℤ) ≃ₗ[ℤ] (I q.1 → ℤ)) (x q.1 + (C q.1).rho) -
      ((g q.1).2 : (I q.1 → ℤ) ≃ₗ[ℤ] (I q.1 → ℤ)) (C q.1).rho) q.2
  have hint : ∀ y : (Σ j, I j) → ℝ,
      (∏ j, (f j).coeff.sum fun μ a => (a : ℂ) * Complex.exp (weightLog (fun i => y ⟨j, i⟩) μ)) *
          (torusWeylDensity hC y : ℂ) =
        ∑ g : ∀ j, P j, (∏ j, c j (g j)) *
          Complex.exp (∑ q, (ν g q : ℂ) * ((y q : ℂ) * (2 * π * Complex.I))) := by
    intro y
    rw [torusWeylDensity, Complex.ofReal_prod, ← prod_mul_distrib,
      prod_congr rfl fun j _ => coeff_sum_mul_prod_sin_sq (hC j) (hf j) fun i => y ⟨j, i⟩,
      Fintype.prod_sum]
    refine sum_congr rfl fun g _ => ?_
    rw [prod_mul_distrib, ← Complex.exp_sum, Fintype.sum_sigma]
    rfl
  simp only [hint]
  have hcube : IsCompact (Set.univ.pi fun _ : Σ j, I j => Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  rw [integral_finsetSum _ fun g _ =>
    (by fun_prop : Continuous _).continuousOn.integrableOn_compact hcube]
  simp only [integral_const_mul, integral_unitCube_cexp]
  have hν : ∀ g, ν g = 0 ↔ ∀ j, x j = 0 ∧ (g j).1 = (g j).2 := fun g => by
    refine ⟨fun h j => eq_zero_and_eq_of_apply_eq_apply_rho (hC j) (hx j)
      (sub_eq_zero.1 (funext fun i => congrFun h ⟨j, i⟩)), fun h => funext fun q => ?_⟩
    simp [ν, h q.1]
  by_cases h : x = 0
  · subst h
    rw [if_pos rfl]
    have hsum : ∀ g : ∀ j, P j, (∏ j, c j (g j)) * (if ν g = 0 then 1 else 0 : ℂ) =
        ∏ j, c j (g j) * if (g j).1 = (g j).2 then (1 : ℂ) else 0 := fun g => by
      refine Eq.trans ?_ prod_mul_distrib.symm
      refine congrArg (_ * ·) ?_
      by_cases hg : ν g = 0
      · rw [if_pos hg, prod_eq_one]
        exact fun j _ => if_pos ((hν g).1 hg j).2
      · rw [if_neg hg]
        obtain ⟨j, hj⟩ := not_forall.1 fun h' => hg ((hν g).2 fun j => ⟨rfl, h' j⟩)
        rw [prod_eq_zero (mem_univ j)]
        exact if_neg hj
    rw [sum_congr rfl fun g _ => hsum g,
      ← Fintype.prod_sum fun j (p : P j) => c j p * if p.1 = p.2 then (1 : ℂ) else 0]
    refine prod_congr rfl fun j _ => ?_
    simp only [mul_ite, mul_one, mul_zero, c]
    rw [Fintype.sum_prod_type]
    simp only [sum_ite_eq, mem_univ, if_true]
    rw [sum_congr rfl fun w _ => show _ = (1 : ℂ) from by
      rw [← Int.cast_mul, ← Units.val_mul, ← sq, Int.units_sq, Units.val_one, Int.cast_one],
      sum_const, card_univ, ← Nat.card_eq_fintype_card, nsmul_one]
  · rw [if_neg h]
    refine sum_eq_zero fun g _ => ?_
    rw [if_neg fun h0 => h (funext fun j => ((hν g).1 h0 j).1), mul_zero]

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  [IsKilling ℂ L] [FiniteDimensional ℂ L] {K : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace K] {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {e : (Σ j, I j) ≃ ↥b.support}

omit [CompactSpace K] in
/-- A parametrisation of the maximal torus by the coordinates on the simple coroots is
continuous. -/
theorem continuous_of_toMatrix_eq_exp {a : ((Σ j, I j) → ℝ) → K}
    (ha : ∀ y, toMatrix K (a y) = NormedSpace.exp (∑ p, y p •
      ((2 * π * Complex.I : ℂ) • φ ((rootSystem H).coroot (e p : H.root) : H)))) :
    Continuous a := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  have h : Continuous fun y => ((a y : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) :=
    (NormedSpace.exp_continuous.comp (by fun_prop)).congr fun y => (ha y).symm
  exact (h.subtype_mk _).subtype_mk _

variable [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant]

/-- **The average of a character is an average over the torus.**  For a continuous representation
of a simply connected compact group the invariant integral of the trace is `|W|⁻¹` times the
integral over the unit cube of the trace on the torus against `∏ (2 sin (π β)) ^ 2`. -/
theorem integral_trace_eq_integral_torus
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid K) φ)
    (h : IsAdaptedDecomposition K φ H b C e) {a : ((Σ j, I j) → ℝ) → K}
    (ha : ∀ y, toMatrix K (a y) = NormedSpace.exp (∑ p, y p •
      ((2 * π * Complex.I : ℂ) • φ ((rootSystem H).coroot (e p : H.root) : H))))
    {m : ℕ} {θ : K →* Matrix (Fin m) (Fin m) ℂ} (hθ : Continuous θ) :
    ∫ g, (θ g).trace ∂μ = (∏ j, (Nat.card (C j).weylGroup : ℂ))⁻¹ *
      ∫ y in Set.univ.pi fun _ : Σ j, I j => Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
        (θ (a y)).trace * (torusWeylDensity h.isFiniteType y : ℂ) := by
  classical
  have hac := continuous_of_toMatrix_eq_exp ha
  have hcube : IsCompact (Set.univ.pi fun _ : Σ j, I j => Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hdens : Continuous (torusWeylDensity h.isFiniteType) := by
    unfold torusWeylDensity
    fun_prop
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Matrix.trace]
  obtain ⟨s, σ, i, p, hσ, hpi, hi, hp⟩ := exists_irreducible_summand hθ hm
  obtain ⟨t, θ', -, -, hθ', -, -, -, -, -, -, htr⟩ := exists_complement_summand hθ hpi hi hp
  have hts : t < m := by
    have h1 := htr 1
    simp only [map_one, Matrix.trace_one, Fintype.card_fin] at h1
    have h2 : m = s + t := by exact_mod_cast h1
    have := hσ.pos
    omega
  have hI : ∀ {d : ℕ} {ψ : K →* Matrix (Fin d) (Fin d) ℂ}, Continuous ψ →
      Integrable (fun g => (ψ g).trace) μ ∧
        IntegrableOn (fun y => (ψ (a y)).trace * (torusWeylDensity h.isFiniteType y : ℂ))
          (Set.univ.pi fun _ : Σ j, I j => Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) volume := fun hψ =>
    ⟨hψ.matrix_trace.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
      ((hψ.comp hac).matrix_trace.mul
        (Complex.continuous_ofReal.comp hdens)).continuousOn.integrableOn_compact hcube⟩
  simp only [htr, add_mul]
  rw [integral_add (hI hσ.continuous).1 (hI hθ').1,
    integral_add (hI hσ.continuous).2 (hI hθ').2, mul_add, ih t hts hθ']
  congr 1
  -- an irreducible representation
  obtain ⟨d, π', hsys, -, htorus⟩ := exists_isIrrepSystem_tuple hG h
  let X : ((Σ j, I j) → ℕ) → ∀ j, I j → ℤ := fun x j i => (x ⟨j, i⟩ : ℤ)
  have hX0 : ∀ x, X x = 0 ↔ x = 0 := fun x =>
    ⟨fun h0 => funext fun q => Int.natCast_eq_zero.1 (congrFun (congrFun h0 q.1) q.2),
      fun h0 => by subst h0; rfl⟩
  have hirr : ∀ x, ∫ y in Set.univ.pi fun _ : Σ j, I j => Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      (π' x (a y)).trace * (torusWeylDensity h.isFiniteType y : ℂ) =
        if x = 0 then ∏ j, (Nat.card (C j).weylGroup : ℂ) else 0 := fun x => by
    rw [← if_congr (hX0 x) rfl rfl, ← integral_unitCube_prod_eq h.isFiniteType (x := X x)
      (fun _ _ => Int.natCast_nonneg _)
      (fun j => (h.isFiniteType j).weylAlternant_rho_mul_weylCharacter (X x j))]
    simp only [htorus x _ _ (ha _), lift_torusWeight_tupleCharacter]
    rfl
  -- the trivial representation
  let τ : K →* Matrix (Fin 1) (Fin 1) ℂ := 1
  have hτ : MatrixIrrep τ := ⟨one_pos, continuous_const, fun W _ => by
    rcases eq_or_ne W ⊥ with hW | hW
    · exact Or.inl hW
    · refine Or.inr (Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le W) ?_))
      rw [Module.finrank_fin_fun]
      exact Submodule.one_le_finrank_iff.2 hW⟩
  have hτtr : ∀ g, (τ g).trace = 1 := fun g => by simp [τ]
  obtain ⟨x₀, hx₀⟩ := hsys.exists_areEquivalent 1 τ hτ
  have hW : (∏ j, (Nat.card (C j).weylGroup : ℂ)) ≠ 0 := prod_ne_zero_iff.2 fun j _ => by
    have := (h.isFiniteType j).finite_weylGroup
    exact Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hx₀0 : x₀ = 0 := by
    by_contra hne
    have h1 := hirr x₀
    have h2 := integral_unitCube_prod_eq h.isFiniteType (x := 0) (f := fun _ => 1)
      (fun _ _ => le_rfl) (fun j => by simp)
    simp only [hx₀.trace_eq, hτtr, one_mul, if_neg hne] at h1
    have h3 : ∀ y : (Σ j, I j) → ℝ, ∏ j, ((1 : AddMonoidAlgebra ℤ (I j → ℤ)).coeff.sum fun μ a =>
        (a : ℂ) * Complex.exp (weightLog (fun i => y ⟨j, i⟩) μ)) = 1 := fun y => by
      simp [AddMonoidAlgebra.one_def]
    simp only [h3, one_mul, h1, if_pos] at h2
    exact hW h2.symm
  obtain ⟨x, hx⟩ := hsys.exists_areEquivalent s σ hσ
  simp only [← hx.trace_eq, hirr]
  by_cases hx0 : x = 0
  · rw [if_pos hx0, inv_mul_cancel₀ hW]
    subst hx0
    simp [(hx₀0 ▸ hx₀).trace_eq, hτtr]
  · rw [if_neg hx0, mul_zero]
    have h1 := (hsys.irrep x).integral_trace_mul_trace_inv_eq_zero μ hτ fun M hM hMb =>
      hx0 (hx₀0 ▸ hsys.eq_of_areEquivalent x x₀
        (AreEquivalent.trans (σ := τ) ⟨M, hM, hMb⟩ hx₀.symm))
    simpa only [hτtr, mul_one] using h1

end LowDimensionalTopology.Witten

end
