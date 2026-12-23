import Canon.Other.Proofs.Lemmas.CharacterVariety.Tangent.HandleLoop
import Canon.Other.Proofs.Lemmas.CharacterVariety.Tangent.Potential
import Canon.Other.Proofs.Lemmas.CharacterVariety.Tangent.PointDerivation

/-!
# The twist along a loop of a pattern

For standard generators of a surface group the loop `γ` of a pattern crosses each chosen band
once. The traceless parts of the values at its rotations are a potential, whose cocycle is the
twist along `γ`: it pairs with every cocycle to minus the velocity of the trace of `γ`. Its own
velocities of traces are regular functions of the representation.

## Main results

* `exists_twistCocycle`: the cocycle of a pattern;
* `exists_trace_twist`: its velocities are regular functions.
-/

noncomputable section

open Matrix
open scoped MatrixGroups commutatorElement

namespace Canon.CharacterVariety.Tangent

universe u

variable {π : Type u} [Group π] {g : ℕ} {a b : Fin g → π} {ρ : π →* SL(2, ℂ)}

/-- The traceless part of a matrix. -/
def tracelessPart (A : M₂) : M₂ :=
  A - (2⁻¹ * A.trace) • 1

theorem trace_tracelessPart (A : M₂) : (tracelessPart A).trace = 0 := by
  simp [tracelessPart, trace_sub, trace_smul]
  ring

theorem adjointAction_tracelessPart (A : SL(2, ℂ)) (X : M₂) :
    adjointAction A (tracelessPart X) = tracelessPart (adjointAction A X) := by
  rw [tracelessPart, tracelessPart, map_sub, map_smul, trace_adjointAction, adjointAction_apply A 1,
    mul_one, coe_mul_coe_inv]

theorem trace_mul_tracelessPart {X : M₂} (hX : X.trace = 0) (A : M₂) :
    (X * tracelessPart A).trace = (X * A).trace := by
  rw [tracelessPart, mul_sub, trace_sub, mul_smul_comm, mul_one, trace_smul, hX, smul_zero,
    sub_zero]

/-- The traceless part of the value at `x`. -/
def rotationVector (ρ : π →* SL(2, ℂ)) (x : π) : M₂ :=
  tracelessPart (ρ x : M₂)

theorem trace_rotationVector (x : π) : (rotationVector ρ x).trace = 0 :=
  trace_tracelessPart _

theorem adjointAction_rotationVector (c x : π) :
    adjointAction (ρ c) (rotationVector ρ x) = rotationVector ρ (c * x * c⁻¹) := by
  rw [rotationVector, adjointAction_tracelessPart, rotationVector, map_mul, map_mul, map_inv,
    adjointAction_apply, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]

variable (p : Fin g → Bool × Bool)

/-- The potential of a pattern: the traceless parts at the rotations of its loop. -/
def twistPotential (a b : Fin g → π) (p : Fin g → Bool × Bool) (ρ : π →* SL(2, ℂ)) :
    Potential a b ρ where
  edge k := -rotationVector ρ (rotation a b p k)
  afterOutA i := cond (p i).1 0 (-rotationVector ρ (rotation a b p i))
  afterInB i := cond (p i).1 0 (-rotationVector ρ (rotation a b p i)) +
    cond (p i).2 (rotationVector ρ (middleRotation a b p i)) 0
  afterInA i := -rotationVector ρ (rotation a b p (i + 1)) +
    cond (p i).2 (rotationVector ρ (rotation a b p (i + 1))) 0
  trace_edge i := by simp [trace_rotationVector]
  trace_afterOutA i := by cases (p i).1 <;> simp [trace_rotationVector]
  trace_afterInB i := by
    cases (p i).1 <;> cases (p i).2 <;> simp [trace_rotationVector]
  closed := by simp
  band_a i := by
    rcases h : p i with ⟨A, B⟩
    cases A <;> cases B <;>
      simp [h, rotation_succ, middleRotation, letterA, letterB, ← map_inv,
        adjointAction_rotationVector]
  band_b i := by
    rcases h : p i with ⟨A, B⟩
    cases A <;> cases B <;>
      simp [h, rotation_succ, middleRotation, letterA, letterB, ← map_inv,
        adjointAction_rotationVector, mul_assoc]

/-- The velocity at the loop of a pattern is the sum over the chosen letters. -/
theorem trace_cocycle_handleLoop {v : π → M₂} (hv : v ∈ cocycles ρ) :
    (v (handleLoop a b p) * (ρ (handleLoop a b p) : M₂)).trace = ∑ i : Fin g,
      (cond (p i).1 ((v (a i) * (ρ (rotation a b p i) : M₂)).trace) 0 -
        cond (p i).2 ((v (b i) * (ρ (rotation a b p (i + 1)) : M₂)).trace) 0) := by
  set γ := handleLoop a b p
  set T : Fin g → ℂ := fun i => cond (p i).1 ((v (a i) * (ρ (rotation a b p i) : M₂)).trace) 0 -
    cond (p i).2 ((v (b i) * (ρ (rotation a b p (i + 1)) : M₂)).trace) 0
  have hmove : ∀ (c y : π) (X : M₂), (adjointAction (ρ c) X * (ρ y : M₂)).trace =
      (X * (ρ (c⁻¹ * y * c) : M₂)).trace := fun c y X => by
    rw [adjointAction_apply]
    simp only [map_mul, map_inv, SpecialLinearGroup.coe_mul, mul_assoc]
    rw [trace_mul_comm]
    simp only [mul_assoc]
  have hB : ∀ i y, (v (b i)⁻¹ * (ρ y : M₂)).trace =
      -(v (b i) * (ρ (b i * y * (b i)⁻¹) : M₂)).trace := fun i y => by
    rw [map_inv_of_mem hv, neg_mul, trace_neg, ← map_inv, hmove, inv_inv]
  have key : ∀ k ≤ g, (v (prefixLoop a b p k) * (ρ γ : M₂)).trace =
      ∑ i : Fin g, if (i : ℕ) < k then T i else 0 := fun k => by
    induction k with
    | zero => simp [map_one_of_mem hv]
    | succ k ih =>
      intro hk
      have e : prefixLoop a b p (k + 1) =
          prefixLoop a b p k * (letterA a p ⟨k, hk⟩ * letterB b p ⟨k, hk⟩) :=
        prefixLoop_succ a b p ⟨k, hk⟩
      have hpiece : (v (letterA a p ⟨k, hk⟩ * letterB b p ⟨k, hk⟩) *
          (ρ (rotation a b p k) : M₂)).trace = T ⟨k, hk⟩ := by
        have hr : rotation a b p (k + 1) = (letterB b p ⟨k, hk⟩)⁻¹ *
            middleRotation a b p ⟨k, hk⟩ * letterB b p ⟨k, hk⟩ := rotation_succ a b p ⟨k, hk⟩
        rcases hp : p ⟨k, hk⟩ with ⟨A, B⟩
        rw [hv.2, add_mul, trace_add, hmove]
        cases A <;> cases B <;>
          simp [T, hp, hr, letterA, letterB, middleRotation, map_one_of_mem hv, hB, sub_eq_add_neg,
            mul_assoc, -map_mul, -map_inv]
      rw [e, hv.2, add_mul, trace_add, ih (Nat.le_of_succ_le hk), hmove,
        show (prefixLoop a b p k)⁻¹ * γ * prefixLoop a b p k = rotation a b p k from rfl, hpiece,
        ← Fintype.sum_ite_eq' (⟨k, hk⟩ : Fin g) T, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h1 : i = ⟨k, hk⟩
      · subst h1; simp
      · have h2 : (i : ℕ) ≠ k := fun e => h1 (Fin.ext e)
        simp [h1, show (i : ℕ) < k + 1 ↔ (i : ℕ) < k by omega]
  rw [show v γ = v (prefixLoop a b p g) from rfl, key g le_rfl]
  simp [T]

/-- The twist along the loop of a pattern. -/
theorem exists_twistCocycle (h : IsStandardSurfaceGenerators a b) (ρ : π →* SL(2, ℂ)) :
    ∃ u : cocycles ρ, (∀ i, u.1 (a i) = (twistPotential a b p ρ).value (i, 0)) ∧
      (∀ i, u.1 (b i) = (twistPotential a b p ρ).value (i, 1)) ∧
      ∀ v, goldmanPairing a b ρ v u =
        -(v.1 (handleLoop a b p) * (ρ (handleLoop a b p) : M₂)).trace := by
  obtain ⟨u, hua, hub, hu⟩ := (twistPotential a b p ρ).exists_cocycle h
  refine ⟨u, fun i => by simpa [Potential.value] using hua i,
    fun i => by simpa [Potential.value] using hub i, fun v => ?_⟩
  rw [hu, trace_cocycle_handleLoop p v.2]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rcases hp : p i with ⟨A, B⟩
  cases A <;> cases B <;>
    simp [twistPotential, hp, rotationVector, trace_mul_tracelessPart (v.2.1 _), sub_eq_add_neg]

/-- The twist cocycle of a pattern. -/
def twistCocycle (h : IsStandardSurfaceGenerators a b) (ρ : π →* SL(2, ℂ)) : cocycles ρ :=
  (exists_twistCocycle p h ρ).choose

theorem goldmanPairing_twistCocycle (h : IsStandardSurfaceGenerators a b) (v : cocycles ρ) :
    goldmanPairing a b ρ v (twistCocycle p h ρ) =
      -(v.1 (handleLoop a b p) * (ρ (handleLoop a b p) : M₂)).trace :=
  (exists_twistCocycle p h ρ).choose_spec.2.2 v

theorem twistCocycle_generator (h : IsStandardSurfaceGenerators a b) (j : Fin g × Fin 2) :
    (twistCocycle p h ρ).1 (generatorMap a b (FreeGroup.of j)) =
      (twistPotential a b p ρ).value j := by
  obtain ⟨i, k⟩ := j
  have hv := (exists_twistCocycle p h ρ).choose_spec
  fin_cases k
  · simpa [generatorMap, twistCocycle] using hv.1 i
  · simpa [generatorMap, twistCocycle] using hv.2.1 i

/-- A family of tangent vectors, one for each representation, whose products with the values at
any element have regular traces. -/
def HasRegularTraces (X : (π →* SL(2, ℂ)) → M₂) : Prop :=
  ∀ z, ∃ f : coordinateRing π, ∀ σ, evalPoint σ f = (X σ * (σ z : M₂)).trace

theorem HasRegularTraces.zero : HasRegularTraces (π := π) fun _ => 0 :=
  fun _ => ⟨0, fun σ => by simp⟩

theorem HasRegularTraces.add {X Y : (π →* SL(2, ℂ)) → M₂} (hX : HasRegularTraces X)
    (hY : HasRegularTraces Y) : HasRegularTraces fun σ => X σ + Y σ := fun z => by
  obtain ⟨f, hf⟩ := hX z
  obtain ⟨k, hk⟩ := hY z
  exact ⟨f + k, fun σ => by rw [map_add, hf, hk, add_mul, trace_add]⟩

theorem HasRegularTraces.neg {X : (π →* SL(2, ℂ)) → M₂} (hX : HasRegularTraces X) :
    HasRegularTraces fun σ => -X σ := fun z => by
  obtain ⟨f, hf⟩ := hX z
  exact ⟨-f, fun σ => by rw [map_neg, hf, neg_mul, trace_neg]⟩

theorem HasRegularTraces.adjointAction {X : (π →* SL(2, ℂ)) → M₂} (hX : HasRegularTraces X)
    (c : π) : HasRegularTraces fun σ => adjointAction (σ c) (X σ) := fun z => by
  obtain ⟨f, hf⟩ := hX (c⁻¹ * z * c)
  refine ⟨f, fun σ => ?_⟩
  rw [hf]
  simp only [adjointAction_apply, map_mul, map_inv, SpecialLinearGroup.coe_mul, mul_assoc]
  conv_rhs => rw [trace_mul_comm]
  simp only [mul_assoc]

theorem hasRegularTraces_rotationVector (x : π) :
    HasRegularTraces fun σ => rotationVector σ x := fun z => by
  refine ⟨regularTraceFunction π (x * z) -
    (2⁻¹ : ℂ) • (regularTraceFunction π x * regularTraceFunction π z), fun σ => ?_⟩
  simp only [rotationVector, tracelessPart]
  rw [map_sub, map_smul, map_mul, sub_mul, trace_sub,
    smul_mul_assoc, one_mul, trace_smul, smul_eq_mul, smul_eq_mul]
  show (σ (x * z) : M₂).trace - 2⁻¹ * ((σ x : M₂).trace * (σ z : M₂).trace) = _
  rw [map_mul, SpecialLinearGroup.coe_mul, mul_assoc]

theorem hasRegularTraces_value (j : Fin g × Fin 2) :
    HasRegularTraces fun σ => (twistPotential a b p σ).value j := by
  obtain ⟨i, k⟩ := j
  have hA : HasRegularTraces fun σ => (twistPotential a b p σ).afterOutA i := by
    simp only [twistPotential]
    cases (p i).1
    exacts [(hasRegularTraces_rotationVector _).neg, HasRegularTraces.zero]
  fin_cases k <;> simp only [Potential.value, sub_eq_add_neg] <;> simp
  · refine hA.add (HasRegularTraces.neg (HasRegularTraces.adjointAction ?_ _))
    refine hA.add ?_
    cases (p i).2
    exacts [HasRegularTraces.zero, hasRegularTraces_rotationVector _]
  · exact (hasRegularTraces_rotationVector _).neg.add
      (HasRegularTraces.neg (hA.adjointAction _))

/-- The velocities of traces along a twist are regular functions of the representation. -/
theorem exists_trace_twist (h : IsStandardSurfaceGenerators a b) (z : π) :
    ∃ f : coordinateRing π, ∀ σ,
      evalPoint σ f = ((twistCocycle p h σ).1 z * (σ z : M₂)).trace := by
  obtain ⟨w, rfl⟩ := h.surjective_generatorMap z
  suffices hu : ∀ w, HasRegularTraces fun σ => (twistCocycle p h σ).1 (generatorMap a b w) from
    hu w _
  intro w
  induction w using FreeGroup.induction_on with
  | C1 => simpa [map_one_of_mem (twistCocycle p h _).2] using HasRegularTraces.zero
  | of x =>
    rw [funext fun σ => twistCocycle_generator (ρ := σ) p h x]
    exact hasRegularTraces_value p x
  | inv_of x hx =>
    have := (hx.adjointAction (generatorMap a b (FreeGroup.of x))⁻¹).neg
    simpa [map_inv_of_mem (twistCocycle p h _).2] using this
  | mul x y hx hy =>
    have := hx.add (hy.adjointAction (generatorMap a b x))
    simpa [(twistCocycle p h _).2.2] using this

end Canon.CharacterVariety.Tangent
