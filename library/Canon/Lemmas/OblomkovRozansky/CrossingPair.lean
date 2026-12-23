/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CrossingFlip
import Canon.Lemmas.OblomkovRozansky.GeneratorRegularity
import Canon.Lemmas.OblomkovRozansky.LocusOperator
import Canon.Lemmas.OblomkovRozansky.RelativeAugmentation

/-!
# The factorisation `[[0, f], [p, 0]]` on the fibre of a product with a crossing

On the fibre `W₀` the potential pulled back by `π₁₃` is `p * f`, the dual factor times the equation
of the crossing, both semi-invariant. So the forms on `W₀` with values in two copies of `V`, joined
by `f` and `p`, are a factorisation of it, and a relative Koszul model both of `f` and, with the
copies exchanged, of `p`.

## Main definitions

* `OblomkovRozansky.pairAction`, `OblomkovRozansky.pairColumn`, `OblomkovRozansky.pairTotal`.

## Main results

* `OblomkovRozansky.isRelativeKoszulModel_equation`, `OblomkovRozansky.isRelativeKoszulModel_dual`.
-/

noncomputable section

open Matrix MatrixFactorization TensorProduct
open BorelSpace (Morphism)

namespace OblomkovRozansky

variable {n : ℕ} (j : Fin (n - 1))

/-- The equation of the crossing of the last two copies. -/
def fibreEquation : (configurationSpace n 3).leftInvariants :=
  ⟨fun z => crossingRow j (crossingRoot j) ((proj23 n).toFun z),
    (proj23 n).comp_mem_leftInvariants (crossingRow_mem j (crossingRoot j))⟩

/-- The dual factor of the crossing of the last two copies. -/
def fibreDual : (configurationSpace n 3).leftInvariants :=
  ⟨fun z => crossingDual j ((proj23 n).toFun z),
    (proj23 n).comp_mem_leftInvariants (crossingDual_mem j)⟩

/-- The potential pulled back by `π₁₃`. -/
def outerPotential (n : ℕ) : (configurationSpace n 3).leftInvariants :=
  ⟨fun z => potential n ((proj13 n).toMorphism.toFun z),
    (proj13 n).toMorphism.comp_mem_leftInvariants (potential_mem_leftInvariants n)⟩

/-- It is the potential of `𝒳_2` pulled back to forms. -/
theorem ofFunction_outerPotential (n : ℕ) :
    ScalarForms.ofFunction (Root n 3) _ (outerPotential n) =
      (proj13 n).toMorphism.invariantComap
        (ScalarForms.ofFunction (Root n 2) _ ⟨potential n, potential_mem_leftInvariants n⟩) :=
  ((proj13 n).toMorphism.invariantComap_ofFunction
    ⟨potential n, potential_mem_leftInvariants n⟩).symm

/-- The character of the second copy of the values. -/
def pairCharacter : ScaledTorus n 3 × ℤˣ →* ℂˣ where
  toFun s := s.1.2.2 * s.1.2.1 ^ 2 * (s.1.1 2 (leftStrand j) * (s.1.1 1 (leftStrand j))⁻¹) *
    Units.map (Int.castRingHom ℂ).toMonoidHom s.2
  map_one' := by simp
  map_mul' x y := by
    simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, map_mul, mul_pow, mul_inv]
    ac_rfl

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The action on two copies of `V`, twisted on the second. -/
def pairAction (ρ : ScaledTorus n 3 × ℤˣ →* Module.End ℂ V) :
    ScaledTorus n 3 × ℤˣ →* Module.End ℂ (Finset (Fin 1) → V) where
  toFun s := LinearMap.pi fun A =>
    ((pairCharacter j s : ℂ) ^ A.card) • (ρ s ∘ₗ LinearMap.proj A)
  map_one' := by ext v A; simp
  map_mul' x y := by
    ext v A
    simp [mul_pow, smul_smul]

theorem pairAction_apply (ρ : ScaledTorus n 3 × ℤˣ →* Module.End ℂ V) (s : ScaledTorus n 3 × ℤˣ)
    (v : Finset (Fin 1) → V) (A : Finset (Fin 1)) :
    pairAction j ρ s v A = (pairCharacter j s : ℂ) ^ A.card • ρ s (v A) :=
  rfl

/-- Exchange of the two copies. -/
def swapEquiv (V : Type*) [AddCommGroup V] [Module ℂ V] :
    (Finset (Fin 1) → V) ≃ₗ[ℂ] (Finset (Fin 1) → V) :=
  LinearEquiv.funCongrLeft ℂ V
    (Equiv.mk (fun A => Aᶜ) (fun A => Aᶜ) compl_compl compl_compl)

theorem componentAt_swapEquiv (A : Finset (Fin 1)) (v : Finset (Fin 1) → V) :
    componentAt (swapEquiv V) A v = v Aᶜ :=
  rfl

theorem monomialAt_swapEquiv (A : Finset (Fin 1)) (v : V) :
    monomialAt (swapEquiv V) A v = Pi.single Aᶜ v := by
  refine (swapEquiv V).injective ?_
  rw [monomialAt, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  funext B
  show (Pi.single A v : Finset (Fin 1) → V) B = (Pi.single Aᶜ v : Finset (Fin 1) → V) Bᶜ
  by_cases h : B = A
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun e => h (compl_inj_iff.1 e)]

variable (V) in
/-- The values on constants: `θ ↦ f`, `1 ↦ p θ`. -/
def pairColumn :
    (Finset (Fin 1) → V) →ₗ[ℂ]
      (configurationSpace n 3).InvariantForms ⊗[ℂ] (Finset (Fin 1) → V) :=
  TensorProduct.mk ℂ _ _ (ScalarForms.ofFunction _ _ (fibreEquation j)) ∘ₗ
      LinearMap.single ℂ (fun _ : Finset (Fin 1) => V) ∅ ∘ₗ LinearMap.proj {0} +
    TensorProduct.mk ℂ _ _ (ScalarForms.ofFunction _ _ (fibreDual j)) ∘ₗ
      LinearMap.single ℂ (fun _ : Finset (Fin 1) => V) {0} ∘ₗ LinearMap.proj ∅

theorem pairColumn_apply (v : Finset (Fin 1) → V) :
    pairColumn j V v =
      ScalarForms.ofFunction _ _ (fibreEquation j) ⊗ₜ Pi.single ∅ (v {0}) +
        ScalarForms.ofFunction _ _ (fibreDual j) ⊗ₜ Pi.single {0} (v ∅) :=
  rfl

theorem finset_fin_one (A : Finset (Fin 1)) : A = ∅ ∨ A = {0} := by
  rcases A.eq_empty_or_nonempty with h | ⟨a, ha⟩
  · exact Or.inl h
  · exact Or.inr (Finset.ext fun b => by
      simpa [Subsingleton.elim b 0] using (Subsingleton.elim a 0 : a = 0) ▸ ha)

omit [Module ℂ V] in
theorem single_empty_add_single_zero (v : Finset (Fin 1) → V) :
    (Pi.single ∅ (v ∅) + Pi.single {0} (v {0}) : Finset (Fin 1) → V) = v := by
  funext A
  rcases finset_fin_one A with rfl | rfl <;> simp

variable {j} {Z : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point}

/-- The operator on the forms on the fibre with values in two copies of `V`. -/
def pairTotal (Z : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point)
    (j : Fin (n - 1)) (V : Type*) [AddCommGroup V] [Module ℂ V] : Module.End ℂ
    ((configurationSpace n 3).LocusForms (fibreLocus Z j) (Finset (Fin 1) → V)) :=
  (configurationSpace n 3).locusOperator (fibreLocus Z j) (pairColumn j V)

variable
  (hX₀ : ∀ w ∈ Z, ∀ k l : Fin n, l < k → framedX w k l = 0)
  (hX₁ : ∀ w ∈ Z, ∀ k l : Fin n, l < k → (((w.g 1)⁻¹).val * w.X * (w.g 1).val) k l = 0)

include hX₀ hX₁ in
/-- On the fibre the potential pulled back by `π₁₃` is `p * f`. -/
theorem outerPotential_eq_mul {z : (configurationSpace n 3).Point} (hz : z ∈ fibreLocus Z j) :
    (outerPotential n : (configurationSpace n 3).Point → ℂ) z =
      (fibreDual j : (configurationSpace n 3).Point → ℂ) z *
        (fibreEquation j : (configurationSpace n 3).Point → ℂ) z := by
  show potential n ((proj13 n).toMorphism.toFun z) = _
  rw [← potential_proj_add n z, potential_eq_crossingDual_mul (z := (proj23 n).toFun z) hz.2.1
    fun k l h => hX₁ _ hz.1 k l h]
  refine add_eq_right.2 ?_
  have h0 : ((proj12 n).toFun z).Y 1 = 0 := hz.2.2
  rw [potential, h0, Matrix.mul_zero, Matrix.zero_mul, sub_zero, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]
  exact trace_eq_zero_of_upper (((proj12 n).toFun z).Y_strict 0) (hX₀ _ hz.1)

include hX₁ in
theorem fibreEquation_smul {z : (configurationSpace n 3).Point} (hz : z ∈ fibreLocus Z j)
    (s : EquivGroup (GL (Fin n) ℂ) n 3) :
    (fibreEquation j : (configurationSpace n 3).Point → ℂ) (s • z) =
      ((s.2.2.1⁻¹ ^ 2 : ℂˣ) : ℂ) *
        ((s.2.1 1 : GL (Fin n) ℂ).val (leftStrand j) (leftStrand j) *
          ((s.2.1 2 : GL (Fin n) ℂ)⁻¹).val (leftStrand j) (leftStrand j)) *
        (fibreEquation j : (configurationSpace n 3).Point → ℂ) z := by
  show crossingRow j (crossingRoot j) ((proj23 n).toFun (s • z)) = _
  rw [(proj23 n).map_smul, crossingEquation_smul hz.2.1 fun k l h => hX₁ _ hz.1 k l h]
  rfl

theorem fibreDual_smul {z : (configurationSpace n 3).Point} (hz : z ∈ fibreLocus Z j)
    (s : EquivGroup (GL (Fin n) ℂ) n 3) :
    (fibreDual j : (configurationSpace n 3).Point → ℂ) (s • z) =
      ((s.2.2.1 ^ 2 * s.2.2.2 ^ 2 : ℂˣ) : ℂ) *
        ((s.2.1 2 : GL (Fin n) ℂ).val (leftStrand j) (leftStrand j) *
          ((s.2.1 1 : GL (Fin n) ℂ)⁻¹).val (leftStrand j) (leftStrand j)) *
        (fibreDual j : (configurationSpace n 3).Point → ℂ) z := by
  show crossingDual j ((proj23 n).toFun (s • z)) = _
  rw [(proj23 n).map_smul, crossingDual_smul hz.2.1]
  rfl

/-- The root subgroups have trivial diagonal. -/
theorem rootSubgroup_diag {ℓ : ℕ} (r : Root n ℓ) (t : ℂ) (m : Fin ℓ) (k : Fin n) :
    (((rootSubgroup (G := GL (Fin n) ℂ) r t).2.1 m : borelSubgroup n) : GL (Fin n) ℂ).val k k = 1 ∧
      ((((rootSubgroup (G := GL (Fin n) ℂ) r t).2.1 m : borelSubgroup n) :
        GL (Fin n) ℂ)⁻¹).val k k = 1 := by
  rcases eq_or_ne m r.copy with rfl | hm
  · constructor <;>
    · simp only [rootSubgroup, Function.update_self]
      show transvection r.row r.col _ k k = 1
      simp [transvection, Matrix.single_apply]
      exact fun h₁ h₂ => absurd (h₁.trans h₂.symm) r.row_lt_col.ne
  · simp [rootSubgroup, Function.update_of_ne hm]

include hX₁ in
/-- The equation and the dual factor are closed on the fibre. -/
theorem invariantCe_fibre_smul_eq_zero
    (y : (configurationSpace n 3).LocusForms (fibreLocus Z j) V) :
    (configurationSpace n 3).invariantCe
        (ScalarForms.ofFunction _ _ (fibreEquation j)) • y = 0 ∧
      (configurationSpace n 3).invariantCe (ScalarForms.ofFunction _ _ (fibreDual j)) • y = 0 := by
  constructor <;>
  · refine BorelSpace.invariantCe_ofFunction_smul_eq_zero _ (fun r t z hz => ?_) y
    rw [rootSubgroup_inv]
    first
      | rw [fibreEquation_smul hX₁ hz]
      | rw [fibreDual_smul hz]
    rw [(rootSubgroup_diag r (-t) _ _).1, (rootSubgroup_diag r (-t) _ _).2]
    simp [rootSubgroup]

include hX₀ hX₁ in
/-- **The pair is a factorisation of the potential.** -/
theorem isSemilinearFactor_pairTotal :
    IsSemilinearFactor ScalarForms.parity (configurationSpace n 3).invariantCe
      (ScalarForms.ofFunction _ _ (outerPotential n)) (pairTotal Z j V) := by
  refine BorelSpace.isSemilinearFactor_locusOperator fun v => ?_
  have hmul : ∀ (a : (configurationSpace n 3).leftInvariants) (x : Finset (Fin 1) → V),
      (configurationSpace n 3).toLocus (fibreLocus Z j) _
          (ScalarForms.ofFunction _ _ a ⊗ₜ x) =
        ScalarForms.ofFunction _ _ a •
          (configurationSpace n 3).toLocus (fibreLocus Z j) _ (1 ⊗ₜ x) := fun a x => by
    rw [← map_smul, smul_tmul', smul_eq_mul, mul_one]
  have hvan : ∀ y : (configurationSpace n 3).LocusForms (fibreLocus Z j) (Finset (Fin 1) → V),
      ScalarForms.ofFunction (Root n 3) _ (fibreDual j * fibreEquation j) • y =
        ScalarForms.ofFunction (Root n 3) _ (outerPotential n) • y := fun y => by
    rw [← sub_eq_zero, ← sub_smul, ← map_sub]
    refine BorelSpace.smul_eq_zero_of_vanishes (fun T z hz => ?_) y
    rw [ScalarForms.coeff_ofFunction]
    by_cases hT : T = ∅
    · subst hT
      rw [Forms.single_apply_self]
      exact sub_eq_zero.2 (outerPotential_eq_mul hX₀ hX₁ hz).symm
    · simp [Forms.single_apply_ne hT]
  rw [pairColumn_apply, map_add, map_add, hmul, hmul, BorelSpace.locusOperator_smul,
    BorelSpace.locusOperator_smul, BorelSpace.locusOperator_one_tmul,
    BorelSpace.locusOperator_one_tmul, (invariantCe_fibre_smul_eq_zero hX₁ _).1,
    (invariantCe_fibre_smul_eq_zero hX₁ _).2, zero_add, zero_add, ScalarForms.parity_ofFunction,
    ScalarForms.parity_ofFunction, pairColumn_apply, pairColumn_apply, map_add, map_add, hmul,
    hmul, hmul, hmul]
  have hne : ({0} : Finset (Fin 1)) ≠ ∅ := Finset.singleton_ne_empty 0
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm,
    Pi.single_zero, tmul_zero, map_zero, smul_zero, add_zero, zero_add, smul_smul, ← map_mul]
  rw [mul_comm (fibreEquation j) (fibreDual j), hvan, hvan, ← smul_add, ← map_add, ← tmul_add,
    add_comm, single_empty_add_single_zero]

variable (ρ : ScaledTorus n 3 × ℤˣ →* Module.End ℂ V)

include hX₁ in
/-- The pair has the weight of `t`. -/
theorem intertwinesUpTo_pairTotal :
    IntertwinesUpTo ((configurationSpace n 3).locusAction (fibreLocus Z j) (pairAction j ρ))
      ((configurationSpace n 3).locusAction (fibreLocus Z j) (pairAction j ρ))
      (degreeCharacter n 3 1) (pairTotal Z j V) := by
  refine BorelSpace.intertwinesUpTo_locusOperator fun s v => BorelSpace.ext_locusEval fun T z => ?_
  obtain ⟨s, u⟩ := s
  have hz : (torusIncl (GL (Fin n) ℂ) n 3 s)⁻¹ • z.1 ∈ fibreLocus Z j :=
    (fibreLocus Z j).smul_mem _ z.2
  have hf := fibreEquation_smul hX₁ hz (torusIncl (GL (Fin n) ℂ) n 3 s)
  have hp := fibreDual_smul hz (torusIncl (GL (Fin n) ℂ) n 3 s)
  rw [smul_inv_smul] at hf hp
  have hpair : ∀ (w : V) (A : Finset (Fin 1)), pairAction j ρ (s, u) (Pi.single A w) =
      Pi.single A ((pairCharacter j (s, u) : ℂ) ^ A.card • ρ (s, u) w) := fun w A => by
    funext B
    rcases eq_or_ne B A with rfl | hB
    · simp [pairAction_apply]
    · simp [pairAction_apply, Pi.single_eq_of_ne hB]
  rw [pairColumn_apply, pairColumn_apply, BorelSpace.locusAction_toLocus, map_add,
    tensorAction_tmul, tensorAction_tmul, hpair, hpair, map_smul, BorelSpace.locusEval_toLocus,
    Pi.smul_apply, Pi.smul_apply, BorelSpace.locusEval_toLocus]
  by_cases hT : T = ∅
  swap
  · rcases Int.units_eq_one_or u with rfl | rfl <;>
      simp [BorelSpace.invariantAction_one_right, BorelSpace.invariantAction_neg_one,
        BorelSpace.coeff_invariantTorusAction, formsAction_apply, ScalarForms.coeff_ofFunction,
        ScalarForms.parity_ofFunction, Forms.single_apply_ne hT]
  subst hT
  funext B
  have ht : (s.2.2 : ℂ) ≠ 0 := s.2.2.ne_zero
  have hl : (s.2.1 : ℂ) ≠ 0 := s.2.1.ne_zero
  have h₁ : (s.1 1 (leftStrand j) : ℂ) ≠ 0 := (s.1 1 _).ne_zero
  have h₂ : (s.1 2 (leftStrand j) : ℂ) ≠ 0 := (s.1 2 _).ne_zero
  rcases finset_fin_one B with rfl | rfl <;>
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    · simp [BorelSpace.invariantAction_one_right, BorelSpace.invariantAction_neg_one,
        BorelSpace.coeff_invariantTorusAction, formsAction_apply, ScalarForms.coeff_ofFunction,
        ScalarForms.parity_ofFunction, Forms.single_apply_self, pairAction_apply, smul_smul,
        degreeCharacter, pairCharacter, hf, hp, torusIncl, strongIncl, borelDiag,
        monomialWeight]
      try congr 1
      try field_simp

/-- The weight spaces of the pair span. -/
theorem iSup_weightVectors_pairAction (hρ : ⨆ χ, weightVectors ρ χ = ⊤) :
    ⨆ χ, weightVectors (pairAction j ρ) χ = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  rw [← single_empty_add_single_zero v]
  refine add_mem ?_ ?_
  all_goals
    generalize v _ = w
    have hw : w ∈ ⨆ χ, weightVectors ρ χ := hρ ▸ Submodule.mem_top
    induction hw using Submodule.iSup_induction' with
    | zero => rw [Pi.single_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [Pi.single_add]; exact add_mem ha hb
    | mem χ x hx =>
      first
        | refine Submodule.mem_iSup_of_mem χ fun s => funext fun B => ?_
          rcases finset_fin_one B with rfl | rfl <;>
            (simp [pairAction_apply, hx s]; done)
        | refine Submodule.mem_iSup_of_mem
            ((Units.coeHom ℂ).comp (pairCharacter j) * χ) fun s => funext fun B => ?_
          rcases finset_fin_one B with rfl | rfl <;> simp [pairAction_apply, hx s, smul_smul]

theorem pair_componentAt_monomial {Φ : (Finset (Fin 1) → V) ≃ₗ[ℂ] (Finset (Fin 1) → V)}
    (hΦ : Φ = LinearEquiv.refl ℂ _ ∨ Φ = swapEquiv V) (s : ScaledTorus n 3 × ℤˣ)
    (A A' : Finset (Fin 1)) (h : A ≠ A') (v : V) :
    componentAt Φ A' (pairAction j ρ s (monomialAt Φ A v)) = 0 := by
  rcases hΦ with rfl | rfl
  · show pairAction j ρ s (Pi.single A v) A' = 0
    simp [pairAction_apply, Pi.single_eq_of_ne (Ne.symm h)]
  · rw [componentAt_swapEquiv, monomialAt_swapEquiv]
    simp [pairAction_apply, Pi.single_eq_of_ne fun e => h (compl_inj_iff.1 e).symm]

theorem locusEval_pairTotal (v : Finset (Fin 1) → V) (T : Finset (Root n 3)) (z : fibreLocus Z j) :
    (configurationSpace n 3).locusEval (fibreLocus Z j) _
        (pairTotal Z j V ((configurationSpace n 3).toLocus (fibreLocus Z j) _ (1 ⊗ₜ v))) T z =
      if T = ∅ then
        ((fibreEquation j : (configurationSpace n 3).Point → ℂ) z.1 •
            (Pi.single ∅ (v {0}) : Finset (Fin 1) → V) +
          (fibreDual j : (configurationSpace n 3).Point → ℂ) z.1 •
            (Pi.single {0} (v ∅) : Finset (Fin 1) → V))
      else 0 := by
  rw [pairTotal, BorelSpace.locusOperator_one_tmul, BorelSpace.locusEval_toLocus,
    pairColumn_apply, map_add]
  by_cases hT : T = ∅
  · subst hT
    simp [ScalarForms.coeff_ofFunction, Forms.single_apply_self]
  · simp [ScalarForms.coeff_ofFunction, Forms.single_apply_ne hT, hT]

theorem koszulCoeff_singleton (a : (configurationSpace n 3).Point → ℂ)
    (z : (configurationSpace n 3).Point) :
    koszulCoeff (fun _ : Fin 1 => a) z {0} ∅ = a z := by
  simp [koszulCoeff]

variable (hρ : ⨆ χ, weightVectors ρ χ = ⊤)

include hX₀ hX₁ hρ in
/-- **The pair augments along the equation of the crossing.** -/
theorem isRelativeKoszulModel_equation :
    IsRelativeKoszulModel (ScalarForms.ofFunction _ _ (outerPotential n)) (pairTotal Z j V)
      (pairAction j ρ) (LinearEquiv.refl ℂ _) fun _ : Fin 1 => fibreEquation j where
  semilinear := isSemilinearFactor_pairTotal hX₀ hX₁
  weight := intertwinesUpTo_pairTotal hX₁ ρ
  diagonalisable := iSup_weightVectors_pairAction ρ hρ
  graded x A A' h v := pair_componentAt_monomial ρ (Or.inl rfl) x A A' h v
  low A A' h v := by
    rcases finset_fin_one A with rfl | rfl <;> simp at h
  lead A A' h v T z := by
    rcases finset_fin_one A with rfl | rfl <;>
      rcases finset_fin_one A' with rfl | rfl <;> simp at h
    rw [locusEval_pairTotal, koszulCoeff_singleton]
    split_ifs with hT <;> simp [componentAt, monomialAt]

include hX₀ hX₁ hρ in
/-- **The pair augments along the dual factor, with the copies exchanged.** -/
theorem isRelativeKoszulModel_dual :
    IsRelativeKoszulModel (ScalarForms.ofFunction _ _ (outerPotential n)) (pairTotal Z j V)
      (pairAction j ρ) (swapEquiv V) fun _ : Fin 1 => fibreDual j where
  semilinear := isSemilinearFactor_pairTotal hX₀ hX₁
  weight := intertwinesUpTo_pairTotal hX₁ ρ
  diagonalisable := iSup_weightVectors_pairAction ρ hρ
  graded x A A' h v := pair_componentAt_monomial ρ (Or.inr rfl) x A A' h v
  low A A' h v := by
    rcases finset_fin_one A with rfl | rfl <;> simp at h
  lead A A' h v T z := by
    rcases finset_fin_one A with rfl | rfl <;>
      rcases finset_fin_one A' with rfl | rfl <;> simp at h
    rw [componentAt_swapEquiv, monomialAt_swapEquiv, locusEval_pairTotal,
      koszulCoeff_singleton, show ({0} : Finset (Fin 1))ᶜ = ∅ by decide,
      show (∅ : Finset (Fin 1))ᶜ = {0} by decide]
    split_ifs with hT <;> simp

end OblomkovRozansky
