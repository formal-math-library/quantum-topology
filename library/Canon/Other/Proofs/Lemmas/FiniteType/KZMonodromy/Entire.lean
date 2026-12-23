import Canon.Other.Proofs.Lemmas.Analysis.LinearExpansion
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.FormalCoefficients
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.HalfTurn

/-!
# Monodromy at a complex parameter from monodromy at a formal parameter

The coefficient operators of a formal transport are the Taylor coefficients of an entire function
of the parameter, whose values are the transports at complex parameters. Hence a formal monodromy
representation gives one at every complex parameter, entire in the parameter, and both are unique.

## Main results

* `Canon.FiniteType.KZ.exists_isMonodromy_of_formal`: existence at every complex parameter.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

open scoped TensorProduct
open Complex Set

namespace Canon.FiniteType.KZ

open LinearExpansion (IsEntire value IsWeakContinuous HasWeakDeriv)

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]
  [LieRingModule g V] [LieModule ℂ g V] {n : ℕ} [FiniteDimensional ℂ V]
  {t : g ⊗[ℂ] g} {z : ℝ → Fin n → ℂ}

variable (V) in
/-- The coefficient of the transport equation at parameter `1`. -/
def rate (t : g ⊗[ℂ] g) (z : ℝ → Fin n → ℂ) (s : ℝ) : Module.End ℂ (⨂[ℂ] _ : Fin n, V) :=
  (1 / (2 * Real.pi * I)) • connection V t z s

omit [FiniteDimensional ℂ V] in
/-- Along a half-turn the coefficient is continuous. -/
theorem isWeakContinuous_rate_halfTurn (t : g ⊗[ℂ] g) (i : Fin (n - 1)) :
    IsWeakContinuous (rate V t (halfTurn i)) := by
  intro v φ
  simp only [rate, connection, LinearMap.smul_apply, map_smul, LinearMap.sum_apply, map_sum,
    smul_eq_mul]
  exact continuousOn_const.mul (continuousOn_finsetSum _
    fun (p : {p : Fin n × Fin n // p.1 < p.2}) _ =>
      (continuousOn_logVelocity_halfTurn i p.2.ne).mul continuousOn_const)

omit [FiniteDimensional ℂ V] in
/-- The transport equation at parameter `ℏ` is the multiple by `ℏ` of that at parameter `1`. -/
theorem smul_rate_mul (ℏ : ℂ) (s : ℝ) (F : Module.End ℂ (⨂[ℂ] _ : Fin n, V)) :
    (ℏ / (2 * Real.pi * I)) • (connection V t z s * F) = ℏ • (rate V t z s * F) := by
  rw [rate, smul_mul_assoc, smul_smul, mul_one_div]

/-- Transport along a path with continuous logarithmic velocities is unique. -/
theorem IsTransport.unique {ℏ : ℂ} {P Q : Module.End ℂ (⨂[ℂ] _ : Fin n, V)}
    (hP : IsTransport t ℏ z P) (hQ : IsTransport t ℏ z Q)
    (hz : IsWeakContinuous (rate V t z)) : P = Q := by
  obtain ⟨F, a0, rfl, ad⟩ := hP
  obtain ⟨G, b0, rfl, bd⟩ := hQ
  exact LinearExpansion.solution_unique hz ℏ
    (fun s hs v φ => (ad s hs v φ).congr_deriv (by rw [smul_rate_mul]))
    (fun s hs v φ => (bd s hs v φ).congr_deriv (by rw [smul_rate_mul])) (a0.trans b0.symm)

omit [FiniteDimensional ℂ V] in
/-- A formal transport is an expansion in the parameter. -/
theorem IsFormalTransport.exists_expansion
    {P : Module.End (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V))}
    (hP : IsFormalTransport t z P) :
    ∃ F : ℕ → ℝ → Module.End ℂ (⨂[ℂ] _ : Fin n, V), (∀ s, F 0 s = 1) ∧
      (∀ m, F (m + 1) 0 = 0) ∧
      (∀ m, ∀ s ∈ Icc (0 : ℝ) 1, HasWeakDeriv (F (m + 1)) (rate V t z s * F m s) s) ∧
      endCoeff P = fun m => F m 1 := by
  obtain ⟨F, h0, h1, hd, hP⟩ := hP
  exact ⟨F, h0, h1, fun m s hs v φ => (hd m s hs v φ).congr_deriv
    (by rw [rate, smul_mul_assoc]), funext fun m => LinearMap.ext fun v => hP m v⟩

/-- Formal transport is unique. -/
theorem IsFormalTransport.unique
    {P Q : Module.End (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V))}
    (hP : IsFormalTransport t z P) (hQ : IsFormalTransport t z Q) : P = Q := by
  obtain ⟨F, a0, a1, ad, aP⟩ := hP.exists_expansion
  obtain ⟨G, b0, b1, bd, bQ⟩ := hQ.exists_expansion
  refine endCoeff_injective fun m => ?_
  rw [aP, bQ]
  exact LinearExpansion.term_unique a0 a1 ad b0 b1 bd m 1 (right_mem_Icc.2 zero_le_one)

/-- The coefficients of a formal transport are those of an entire function of the parameter, whose
value at each parameter is the transport, and is invertible. -/
theorem IsFormalTransport.isTransport_value
    {P : Module.End (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V))}
    (hP : IsFormalTransport t z P) (hz : IsWeakContinuous (rate V t z)) :
    IsEntire (endCoeff P) ∧
      ∀ ℏ, IsTransport t ℏ z (value (endCoeff P) ℏ) ∧ IsUnit (value (endCoeff P) ℏ) := by
  obtain ⟨F, h0, h1, hd, e⟩ := hP.exists_expansion
  rw [e]
  obtain ⟨hc, hG⟩ := LinearExpansion.exists_solution hz h0 h1 hd
  refine ⟨hc, fun ℏ => ?_⟩
  obtain ⟨G, g0, g1, gd⟩ := hG ℏ
  rw [← g1]
  exact ⟨⟨G, g0, rfl, fun s hs v φ => (gd s hs v φ).congr_deriv (by rw [smul_rate_mul])⟩,
    LinearExpansion.isUnit_of_solution hz ℏ gd g0⟩

/-- Monodromy at a complex parameter is unique. -/
theorem IsMonodromy.unique {ℏ : ℂ}
    {ρ ρ' : BraidGroup n →* (Module.End ℂ (⨂[ℂ] _ : Fin n, V))ˣ}
    (h : IsMonodromy t ℏ ρ) (h' : IsMonodromy t ℏ ρ') : ρ = ρ' := by
  refine BraidGroup.hom_ext fun i => Units.ext ?_
  obtain ⟨P, hP, e⟩ := h i
  obtain ⟨Q, hQ, e'⟩ := h' i
  rw [e, e', hP.unique hQ (isWeakContinuous_rate_halfTurn t i)]

/-- Monodromy at a formal parameter is unique. -/
theorem IsFormalMonodromy.unique
    {ρ ρ' : BraidGroup n →*
      (Module.End (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V)))ˣ}
    (h : IsFormalMonodromy t ρ) (h' : IsFormalMonodromy t ρ') : ρ = ρ' := by
  refine BraidGroup.hom_ext fun i => Units.ext ?_
  obtain ⟨P, hP, e⟩ := h i
  obtain ⟨Q, hQ, e'⟩ := h' i
  rw [e, e', hP.unique hQ]

variable {ρ : BraidGroup n →*
  (Module.End (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V)))ˣ}

/-- The value of a formal monodromy on a generator is entire, and its values are invertible: the
exchange after the transport at each parameter. -/
theorem IsFormalMonodromy.value_generator (hρ : IsFormalMonodromy t ρ) (i : Fin (n - 1)) :
    IsEntire (endCoeff (ρ (BraidGroup.σ i)).val) ∧ ∀ ℏ, ∃ P, IsTransport t ℏ (halfTurn i) P ∧
      value (endCoeff (ρ (BraidGroup.σ i)).val) ℏ = exchange V i * P ∧
      IsUnit (exchange V i * P) := by
  obtain ⟨P, hP, e⟩ := hρ i
  obtain ⟨hc, hval⟩ := hP.isTransport_value (isWeakContinuous_rate_halfTurn t i)
  obtain ⟨hx, hxval⟩ := LinearExpansion.isEntire_single
    (c := endCoeff ((exchange V i).baseChange (PowerSeries ℂ)))
    (endCoeff_baseChange_succ (exchange V i))
  have hconv : endCoeff (ρ (BraidGroup.σ i)).val = LinearExpansion.conv
      (endCoeff ((exchange V i).baseChange (PowerSeries ℂ))) (endCoeff P) :=
    funext fun m => by rw [e, endCoeff_mul]; rfl
  rw [hconv]
  refine ⟨hx.conv hc, fun ℏ => ⟨_, (hval ℏ).1, ?_, ?_⟩⟩
  · rw [LinearExpansion.value_conv hx hc, hxval, endCoeff_baseChange_zero]
  · exact (IsUnit.of_mul_eq_one _ (exchange_mul_exchange i)).mul (hval ℏ).2

/-- A formal monodromy representation gives the monodromy at every complex parameter; it is entire
in the parameter, with the formal one as Taylor series at the generators. -/
theorem exists_isMonodromy_of_formal (hρ : IsFormalMonodromy t ρ) :
    ∃ μ : ℂ → BraidGroup n →* (Module.End ℂ (⨂[ℂ] _ : Fin n, V))ˣ,
      (∀ ℏ, IsMonodromy t ℏ (μ ℏ)) ∧
      ∀ (i : Fin (n - 1)) (v : ⨂[ℂ] _ : Fin n, V) (φ : Module.Dual ℂ (⨂[ℂ] _ : Fin n, V)),
        Differentiable ℂ (fun ℏ => φ ((μ ℏ (BraidGroup.σ i)).val v)) ∧
        ∀ ℏ, HasSum (fun m => ℏ ^ m * φ (coeffMap V n m ((ρ (BraidGroup.σ i)).val (1 ⊗ₜ v))))
          (φ ((μ ℏ (BraidGroup.σ i)).val v)) := by
  set c := fun i => endCoeff (ρ (BraidGroup.σ i)).val
  have hc : ∀ i, IsEntire (c i) := fun i => (hρ.value_generator i).1
  have hu : ∀ i ℏ, IsUnit (value (c i) ℏ) := fun i ℏ => by
    obtain ⟨P, -, e, hP⟩ := (hρ.value_generator i).2 ℏ
    exact e.symm ▸ hP
  have hmul : ∀ (a b : BraidGroup n),
      endCoeff (ρ (a * b)).val = LinearExpansion.conv (endCoeff (ρ a).val) (endCoeff (ρ b).val) :=
    fun a b => funext fun m => by rw [map_mul, Units.val_mul, endCoeff_mul]; rfl
  have h2 : ∀ i j ℏ, value (endCoeff (ρ (BraidGroup.σ i * BraidGroup.σ j)).val) ℏ =
      value (c i) ℏ * value (c j) ℏ := fun i j ℏ => by
    rw [hmul]; exact LinearExpansion.value_conv (hc i) (hc j) ℏ
  have h3 : ∀ i j k ℏ,
      value (endCoeff (ρ (BraidGroup.σ i * BraidGroup.σ j * BraidGroup.σ k)).val) ℏ =
        value (c i) ℏ * value (c j) ℏ * value (c k) ℏ := fun i j k ℏ => by
    rw [hmul, hmul, LinearExpansion.value_conv ((hc i).conv (hc j)) (hc k),
      LinearExpansion.value_conv (hc i) (hc j)]
  refine ⟨fun ℏ => BraidGroup.lift (fun i => (hu i ℏ).unit) (fun i j h => Units.ext ?_)
    (fun i j h => Units.ext ?_), fun ℏ i => ?_, fun i v φ => ?_⟩
  · simp only [Units.val_mul, IsUnit.unit_spec, ← h2, BraidGroup.σ_comm h]
  · simp only [Units.val_mul, IsUnit.unit_spec, ← h3, BraidGroup.σ_braid h]
  · obtain ⟨P, hP, e, -⟩ := (hρ.value_generator i).2 ℏ
    exact ⟨P, hP, by rw [BraidGroup.lift_σ]; exact e⟩
  · simp only [BraidGroup.lift_σ, IsUnit.unit_spec]
    exact ⟨(hc i).differentiable_apply v φ, fun ℏ => (hc i).hasSum_apply ℏ v φ⟩

end Canon.FiniteType.KZ
