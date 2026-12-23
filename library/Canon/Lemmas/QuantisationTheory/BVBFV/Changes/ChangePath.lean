/-
States joined by a change of data: composition, series and exact terms.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.JoinedPath
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.Linearity
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.PolynomialFlow

/-!
# Paths of data

A change of data moves a state along a path of boundary operators.  Two changes can be run one after
the other; if the states on the way have one bound of the order, they can be multiplied by Laurent
series in `ħ`.  Exact terms are changes for a constant operator.

## Main definitions

* `QuantisationTheory.BVBFV.IsChangePath`: a change of data.
* `QuantisationTheory.BVBFV.AreJoined`: states joined by a change of data.

## Main results

* `QuantisationTheory.BVBFV.IsChangePath.join`: **changes of data compose.**
* `QuantisationTheory.BVBFV.AreJoined.series_smul`: multiples of changes.
* `QuantisationTheory.BVBFV.areJoined_of_exact`: exact terms.

This file contains lemmas and auxiliary definitions only.
-/

open Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι ρ : Type} {deg : ρ → ℕ}

variable (P ι deg) in
/-- The states of bounded order on the boundary of `P`. -/
abbrev OrderedStates : Submodule (LaurentSeries ℂ)
    (List (compositeSpace n P.N ι ρ P.aPart deg).Point → LaurentSeries ℂ) :=
  boundedOrderStates ι ρ P.aPart deg P.boundaryOrientation

section Derivatives

variable {f f' g g' : ℝ → OrderedStates P ι deg} {f₁ : OrderedStates P ι deg} {t : ℝ}

/-- The value of a coefficient. -/
theorem coeff_smul_state (c : ℂ) (F : OrderedStates P ι deg)
    (l : List (compositeSpace n P.N ι ρ P.aPart deg).Point) (e : ℤ) :
    ((((HahnSeries.C c : LaurentSeries ℂ) • F).1) l).coeff e = c * (F.1 l).coeff e :=
  coeff_const_smul c F.1 l e

/-- **The derivative of a joined path.** -/
theorem hasFunctionalDerivAt_joinedPath
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasFunctionalDerivAt (fun s => (f s).1) (g t).1 t)
    (hf' : ∀ t ∈ Icc (0 : ℝ) 1, HasFunctionalDerivAt (fun s => (f' s).1) (g' t).1 t)
    (hmeet : f 1 = f' 0) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasFunctionalDerivAt (fun s => (joinedPath f f' s).1)
      ((HahnSeries.C (joinedSpeed t : ℂ) : LaurentSeries ℂ) • joinedPath g g' t).1 t := by
  intro l e
  have h := hasDerivWithinAt_joinedPath (fun t ht => hf t ht l e) (fun t ht => hf' t ht l e)
    (by simp only [hmeet]) ht
  rw [coeff_smul_state, apply_joinedPath fun F : OrderedStates P ι deg => (F.1 l).coeff e,
    ← Complex.real_smul]
  exact h.congr (fun s _ => apply_joinedPath (fun F : OrderedStates P ι deg => (F.1 l).coeff e) s)
    (apply_joinedPath (fun F : OrderedStates P ι deg => (F.1 l).coeff e) t)

/-- **Multiples by a Laurent series** of a path whose order is bounded below. -/
theorem hasFunctionalDerivAt_series_smul (h : HasFunctionalDerivAt (fun s => (f s).1) f₁.1 t)
    {c : ℤ} (hc : ∀ t ∈ Icc (0 : ℝ) 1, HasOrderAtLeast listWeight c (f t).1)
    (ht : t ∈ Icc (0 : ℝ) 1) (z : LaurentSeries ℂ) :
    HasFunctionalDerivAt (fun s => (z • f s).1) (z • f₁).1 t := fun l e => by
  have hc₁ : HasOrderAtLeast listWeight c f₁.1 := fun l e he =>
    (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ (h l e)
      ((hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (0 : ℂ)).congr (fun s hs => hc s hs l e he)
        (hc t ht l e he))
  have key : ∀ F : OrderedStates P ι deg, HasOrderAtLeast listWeight c F.1 → ((z • F).1 l).coeff e =
      ∑ a ∈ Finset.Icc z.order ((2 * e + listWeight l - c) / 2),
        z.coeff a * (F.1 l).coeff (e - a) :=
    fun F hF => coeff_mul_eq_sum_Icc z (F.1 l) e _ _
      (fun a ha => HahnSeries.coeff_eq_zero_of_lt_order ha) fun a ha => hF l _ (by omega)
  rw [key _ hc₁]
  exact (HasDerivWithinAt.fun_sum fun a _ => (h l (e - a)).const_mul (z.coeff a)).congr
    (fun s hs => key _ (hc s hs)) (key _ (hc t ht))

end Derivatives

section Operators

variable {T : StateOperator P ι deg}

/-- Multiples of operators that raise the order. -/
theorem raisesOrder_const_smul (h : RaisesOrder T) (c : ℂ) :
    RaisesOrder ((HahnSeries.C c : LaurentSeries ℂ) • T) := fun d F hF l e he => by
  rw [LinearMap.smul_apply, coeff_smul_state, h d F hF l e he, mul_zero]

/-- Multiples of generators. -/
theorem isGenerator_const_smul (h : IsGenerator T) (c : ℂ) :
    IsGenerator ((HahnSeries.C c : LaurentSeries ℂ) • T) :=
  SMulMemClass.smul_mem _ h

end Operators

section Paths

variable {D Ω₀ Ω₁ Ω₂ : StateOperator P ι deg}
  {φ ψ ψ' : OrderedStates P ι deg}

section Modules

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (c : R) (A B : Module.End R M)

theorem apply_smul_sub (x y : M) : A (c • x) - (c • B) y = c • (A x - B y) := by
  rw [map_smul, LinearMap.smul_apply, smul_sub]

theorem apply_sub_smul (x y : M) : A (c • x) - B (c • y) = c • (A x - B y) := by
  rw [map_smul, map_smul, smul_sub]

theorem commutator_smul (x : M) : (A * c • B - c • B * A) x = c • (A * B - B * A) x := by
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, LinearMap.smul_apply]

end Modules

/-- **A change of data** for the operator `D + Ω`: the operators `Ω` move by conjugation with `τ`
and the closed states `Ψ` with them, up to the exact terms of `χ`. -/
def IsChangePath (D : StateOperator P ι deg)
    (Ω τ : ℝ → StateOperator P ι deg)
    (Ψ χ : ℝ → OrderedStates P ι deg) : Prop :=
  IsConjugation Ω τ ∧ ∀ t ∈ Icc (0 : ℝ) 1, (D + Ω t) (Ψ t) = 0 ∧ HasDegree (-1) (χ t).1 ∧
    HasFunctionalDerivAt (fun s => (Ψ s).1) ((D + Ω t) (χ t) - τ t (Ψ t)).1 t

/-- **Changes of data compose.** -/
theorem IsChangePath.join
    {Ω τ Ω' τ' : ℝ → StateOperator P ι deg}
    {Ψ χ Ψ' χ' : ℝ → OrderedStates P ι deg} (h : IsChangePath D Ω τ Ψ χ)
    (h' : IsChangePath D Ω' τ' Ψ' χ') (hΩ : Ω 1 = Ω' 0) (hΨ : Ψ 1 = Ψ' 0) :
    IsChangePath D (joinedPath Ω Ω')
      (fun t => (HahnSeries.C (joinedSpeed t : ℂ) : LaurentSeries ℂ) • joinedPath τ τ' t)
      (joinedPath Ψ Ψ')
      fun t => (HahnSeries.C (joinedSpeed t : ℂ) : LaurentSeries ℂ) • joinedPath χ χ' t := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · refine and_assoc.1 (and_assoc.1 (and_assoc.1 ⟨?_, fun F => ?_⟩))
    · obtain ⟨s, hs, e | e⟩ := exists_joinedPath_eq ht
      all_goals simp only [e]
      · obtain ⟨a₁, a₂, a₃, a₄, -⟩ := h.1 s hs
        exact ⟨⟨⟨isGenerator_const_smul a₁ _, fun m F hF l hl => by simp [a₂ m F hF l hl]⟩, a₃⟩,
          raisesOrder_const_smul a₄ _⟩
      · obtain ⟨a₁, a₂, a₃, a₄, -⟩ := h'.1 s hs
        exact ⟨⟨⟨isGenerator_const_smul a₁ _, fun m F hF l hl => by simp [a₂ m F hF l hl]⟩, a₃⟩,
          raisesOrder_const_smul a₄ _⟩
    · have := hasFunctionalDerivAt_joinedPath (fun t ht => (h.1 t ht).2.2.2.2 F)
        (fun t ht => (h'.1 t ht).2.2.2.2 F) (by rw [hΩ]) ht
      simp only [apply_joinedPath fun T : StateOperator P ι deg => T F]
      convert this using 1
      obtain ⟨s, hs, e | e⟩ := exists_joinedPath_eq ht
      all_goals
        simp only [e]
        exact congrArg Subtype.val (commutator_smul _ _ _ _)
  · refine and_assoc.1 ⟨?_, ?_⟩
    · obtain ⟨s, hs, e | e⟩ := exists_joinedPath_eq ht
      all_goals simp only [e]
      · exact ⟨(h.2 s hs).1, fun l hl => by simp [(h.2 s hs).2.1 l hl]⟩
      · exact ⟨(h'.2 s hs).1, fun l hl => by simp [(h'.2 s hs).2.1 l hl]⟩
    · have := hasFunctionalDerivAt_joinedPath (fun t ht => (h.2 t ht).2.2)
        (fun t ht => (h'.2 t ht).2.2) hΨ ht
      convert this using 1
      obtain ⟨s, hs, e | e⟩ := exists_joinedPath_eq ht
      all_goals
        simp only [e]
        exact congrArg Subtype.val (apply_smul_sub _ _ _ _ _)

/-- **The states `φ` and `ψ` are joined by a change of data** from the operator `Ω₀` to `Ω₁`, whose
operators `τ` belong to `𝒯`, with one bound for the order of the states on the way. -/
def AreJoined (𝒯 : Submodule (LaurentSeries ℂ) (StateOperator P ι deg))
    (D Ω₀ Ω₁ : StateOperator P ι deg) (φ ψ : OrderedStates P ι deg) : Prop :=
  ∃ (Ω τ : ℝ → StateOperator P ι deg)
    (Ψ χ : ℝ → OrderedStates P ι deg) (c : ℤ), IsChangePath D Ω τ Ψ χ ∧
    (∀ t ∈ Icc (0 : ℝ) 1, HasOrderAtLeast listWeight c (Ψ t).1 ∧ τ t ∈ 𝒯) ∧
    Ω 0 = Ω₀ ∧ Ω 1 = Ω₁ ∧ Ψ 0 = φ ∧ Ψ 1 = ψ

variable {𝒯 𝒯' : Submodule (LaurentSeries ℂ) (StateOperator P ι deg)}

/-- More operators may be admitted. -/
theorem AreJoined.mono (h𝒯 : 𝒯 ≤ 𝒯') (h : AreJoined 𝒯 D Ω₀ Ω₁ φ ψ) :
    AreJoined 𝒯' D Ω₀ Ω₁ φ ψ := by
  obtain ⟨Ω, τ, Ψ, χ, c, hΨ, hc, he⟩ := h
  exact ⟨Ω, τ, Ψ, χ, c, hΨ, fun t ht => (hc t ht).imp_right (h𝒯 ·), he⟩

/-- Joined states are closed. -/
theorem AreJoined.closed (h : AreJoined 𝒯 D Ω₀ Ω₁ φ ψ) : (D + Ω₀) φ = 0 ∧ (D + Ω₁) ψ = 0 := by
  obtain ⟨Ω, τ, Ψ, χ, c, hΨ, -, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨(hΨ.2 0 (left_mem_Icc.2 zero_le_one)).1, (hΨ.2 1 (right_mem_Icc.2 zero_le_one)).1⟩

/-- Joined states compose. -/
theorem AreJoined.trans (h : AreJoined 𝒯 D Ω₀ Ω₁ φ ψ) (h' : AreJoined 𝒯 D Ω₁ Ω₂ ψ ψ') :
    AreJoined 𝒯 D Ω₀ Ω₂ φ ψ' := by
  obtain ⟨Ω, τ, Ψ, χ, c, hΨ, hc, h0, h1, k0, k1⟩ := h
  obtain ⟨Ω', τ', Ψ', χ', c', hΨ', hc', h0', h1', k0', k1'⟩ := h'
  refine ⟨_, _, _, _, min c c', hΨ.join hΨ' (by rw [h1, h0']) (by rw [k1, k0']), fun t ht => ?_,
    joinedPath_zero.trans h0, joinedPath_one.trans h1', joinedPath_zero.trans k0,
    joinedPath_one.trans k1'⟩
  obtain ⟨s, hs, e | e⟩ := exists_joinedPath_eq ht
  all_goals simp only [e]
  exacts [⟨(hc s hs).1.mono (min_le_left _ _), 𝒯.smul_mem _ (hc s hs).2⟩,
    ⟨(hc' s hs).1.mono (min_le_right _ _), 𝒯.smul_mem _ (hc' s hs).2⟩]

/-- **Multiples of changes of data.** -/
theorem AreJoined.series_smul (h : AreJoined 𝒯 D Ω₀ Ω₁ φ ψ) (z : LaurentSeries ℂ) :
    AreJoined 𝒯 D Ω₀ Ω₁ (z • φ) (z • ψ) := by
  obtain ⟨Ω, τ, Ψ, χ, c, hΨ, hc, h0, h1, rfl, rfl⟩ := h
  refine ⟨Ω, τ, fun t => z • Ψ t, fun t => z • χ t, 2 * z.order + c, ⟨hΨ.1, fun t ht => ?_⟩,
    fun t ht => ⟨VanishesBelow.series_smul (hc t ht).1 z, (hc t ht).2⟩, h0, h1, rfl, rfl⟩
  obtain ⟨a₁, a₂, a₃⟩ := hΨ.2 t ht
  refine ⟨?_, fun l hl => by simp [a₂ l hl], ?_⟩
  · rw [map_smul, a₁, smul_zero]
  · have := hasFunctionalDerivAt_series_smul a₃ (fun t ht => (hc t ht).1) ht z
    convert this using 1
    exact congrArg Subtype.val (apply_sub_smul _ _ _ _ _)

/-- An operator on vertex series is one endomorphism of the states at most. -/
theorem endomorphism_eq_of_isFormalImage {X : GradedSpace.{0}}
    {T : (List X.Point → StateRing) → List X.Point → StateRing}
    {H : Submodule (LaurentSeries ℂ) (List X.Point → LaurentSeries ℂ)}
    {A B : Module.End (LaurentSeries ℂ) H} (hA : ∀ F : H, IsFormalImage T F.1 (A F).1)
    (hB : ∀ F : H, IsFormalImage T F.1 (B F).1) : A = B :=
  LinearMap.ext fun F => Subtype.ext (funext fun l => HahnSeries.ext (funext fun e =>
    (hA F l e).2.trans (hB F l e).2.symm))

/-- A constant operator moves by conjugation with zero. -/
theorem isConjugation_const (h : RaisesOrder Ω₀) : IsConjugation (fun _ => Ω₀) fun _ => 0 :=
  fun t _ => ⟨ZeroMemClass.zero_mem _, fun _ _ _ _ _ => rfl, h, fun _ _ _ _ _ _ => rfl,
    fun F l e => (hasDerivWithinAt_const t _ _).congr_deriv (by simp)⟩

/-- **Exact terms are changes of data** for a constant operator, with the operators zero. -/
theorem areJoined_of_exact (hΩ : RaisesOrder Ω₀) (hφ : (D + Ω₀) φ = 0) (hψ : (D + Ω₀) ψ = 0)
    {ξ : OrderedStates P ι deg} (hξ : HasDegree (-1) ξ.1)
    (he : (D + Ω₀) ξ = ψ - φ) : AreJoined ⊥ D Ω₀ Ω₀ φ ψ := by
  obtain ⟨c, hc⟩ := φ.2.2
  obtain ⟨c', hc'⟩ := (ψ - φ).2.2
  have hval : ∀ (t : ℝ) l e, ((φ + (HahnSeries.C (t : ℂ) : LaurentSeries ℂ) • (ψ - φ)).1 l).coeff
      e = (φ.1 l).coeff e + t * ((ψ - φ).1 l).coeff e := fun t l e =>
    congrArg (_ + ·) (coeff_smul_state (t : ℂ) (ψ - φ) l e)
  refine ⟨fun _ => Ω₀, fun _ => 0,
    fun t => φ + (HahnSeries.C (t : ℂ) : LaurentSeries ℂ) • (ψ - φ), fun _ => ξ, min c c',
    ⟨isConjugation_const hΩ, fun t _ => ⟨?_, hξ, fun l e => ?_⟩⟩,
    fun t _ => ⟨fun l e he => ?_, rfl⟩, rfl, rfl, by simp, by simp⟩
  · rw [map_add, map_smul, map_sub, hφ, hψ, sub_zero, smul_zero, add_zero]
  · simp only [hval, he]
    refine (((hasDerivAt_id t).ofReal_comp.mul_const _).const_add _).hasDerivWithinAt.congr_deriv ?_
    simp
  · rw [hval, hc l e (he.trans_le (min_le_left _ _)), hc' l e (he.trans_le (min_le_right _ _)),
      mul_zero, add_zero]

end Paths

end QuantisationTheory.BVBFV
