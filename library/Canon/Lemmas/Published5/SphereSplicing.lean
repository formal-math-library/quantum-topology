/-
A sphere spliced into the trivial line bundle over the strip.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SphereRatio.Ratio
import Canon.Lemmas.Published5.StepOperator

/-!
# A sphere spliced into the trivial line bundle

A function of the strip that is one on the edges has a single zero, simple and positive, at the
point `(1/2, 0)`.  Multiplication by it carries the operator with the potential `i a(t)` to one
whose index is larger by two.

## Main definitions

* `Published5.SphereSplicing.sphereMap`: the multiplication.
* `Published5.SphereSplicing.spherePotential`: the potential of the second operator.
* `Published5.SphereSplicing.pointBorder`: the value at `(1/2, 0)` as two equations.

## Main results

* `Published5.SphereSplicing.isInsertion_sphereMap`: the multiplication inserts a zero.
* `Published5.SphereSplicing.bijOn_diagI`: the operators with constant generic potentials are
  invertible.
-/

open Set HeegaardFloer SingularInstanton FloerAnalysis.Orientation Published5.StepOperator
open scoped ContDiff Real

noncomputable section

namespace Published5.SphereSplicing

/-- Multiplication by a function that has a simple positive zero at `(1/2, 0)`. -/
def sphereMap (p : ℝ × ℝ) : (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ) := zeroFactor 1 p • .id ℂ _

/-- The potential `i a(t)` with the sphere spliced in. -/
def spherePotential (a : ℝ → ℝ) (p : ℝ × ℝ) : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
  scalar (a p.2) - firstEntry 1 (logDbar (zeroFactor 1) p)

/-- Two equations: the real and the imaginary part of the value at `(1/2, 0)`. -/
def pointBorder : StripBorder 1 :=
  ⟨0, 2, Fin.elim0, fun ξ => ![(ξ (1 / 2, 0) 0).re, (ξ (1 / 2, 0) 0).im], 0⟩

theorem scalar_eq_diagI (a : ℝ) : scalar a = diagI fun _ => a :=
  ContinuousLinearMap.ext fun v => funext fun k => by
    rw [diagI, FloerAnalysis.CR.diagTerm_apply]
    simp [scalar, mul_comm Complex.I]

theorem sphereMap_restrictScalars (p : ℝ × ℝ) :
    (sphereMap p).restrictScalars ℝ = firstScale 1 (zeroFactor 1 p) :=
  ContinuousLinearMap.ext fun v => funext fun k => by
    rw [firstScale_apply, if_pos (by simp)]
    rfl

theorem contDiff_sphereMap : ContDiff ℝ ∞ sphereMap :=
  (contDiff_zeroFactor 1).smul contDiff_const

/-- The multiplication is constant in time far out. -/
theorem sphereMap_far (s : ℝ) {t : ℝ} (ht : 2 ≤ t) :
    sphereMap (s, t) = sphereMap (s, 2) ∧ sphereMap (s, -t) = sphereMap (s, -2) := by
  have hup : ∀ t : ℝ, 2 ≤ t → zeroFactor 1 (s, t) = Complex.exp (-(2 * π * Complex.I) * s) :=
    fun t ht => by
      rw [zeroFactor_of_outside (Or.inr (Or.inr (by simp [scaled]; linarith))), turnAngle,
        phaseShare, Real.smoothTransition.one_of_one_le (by linarith), if_pos (by linarith)]
      simp
  have hdown : ∀ t : ℝ, 2 ≤ t → zeroFactor 1 (s, -t) = 1 := fun t ht => by
    rw [zeroFactor_of_outside (Or.inr (Or.inl (by simp [scaled]; linarith))), turnAngle,
      phaseShare, Real.smoothTransition.zero_of_nonpos (by linarith), if_neg (by linarith)]
    simp
  simp only [sphereMap, hup t ht, hup 2 le_rfl, hdown t ht, hdown 2 le_rfl, and_self]

/-- **The zero is simple and positive**. -/
theorem fderivWithin_sphereMap : sphereMap (1 / 2, 0) = 0 ∧ ∃ c : ℂ, c ≠ 0 ∧
    fderivWithin ℝ sphereMap strip (1 / 2, 0) (1, 0) = c • .id ℂ _ ∧
      fderivWithin ℝ sphereMap strip (1 / 2, 0) (0, 1) = (Complex.I * c) • .id ℂ _ := by
  have hq : zeroPoint 1 0 = (1 / 2, 0) := by simp [zeroPoint, zeroHeight]
  have hz := fderiv_zeroFactor 1 0
  rw [hq] at hz
  have hd := ((((contDiff_zeroFactor 1).differentiable (by simp)
    ((1 / 2, 0) : ℝ × ℝ)).hasFDerivAt).smul_const
      (ContinuousLinearMap.id ℂ (Fin 1 → ℂ))).hasFDerivWithinAt (s := strip)
  have e := hd.fderivWithin (uniqueDiffOn_strip _ ⟨by norm_num, mem_univ _⟩)
  exact ⟨ContinuousLinearMap.ext fun v =>
      (congrArg (· • v) (zeroFactor_eq_zero_iff.2 ⟨0, hq⟩)).trans (zero_smul ℂ v),
    _, hz.1, DFunLike.congr_fun e _,
    (DFunLike.congr_fun e _).trans (congrArg (· • ContinuousLinearMap.id ℂ _) hz.2)⟩

variable {a : ℝ → ℝ} {α β : ℝ}

/-- The sphere moves the upper end by `2 π i`. -/
theorem isPotential_spherePotential
    (h : IsPotential (fun _ => α) (fun _ => β) fun p => scalar (a p.2)) :
    IsPotential (fun _ => α) (shiftEnd 1 fun _ => β) (spherePotential a) := by
  have hL : ContDiffOn ℝ ∞ (fun p => firstEntry 1 (logDbar (zeroFactor 1) p)) strip :=
    ((firstEntry 1).contDiff.comp (contDiff_logDbar_zeroFactor 1)).contDiffOn
  have key : ∀ {l m : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)} {σ : ℤˣ},
      ConvergesAtEnd (fun p => scalar (a p.2)) (fun _ => l) σ →
      (l - if σ = 1 then diagI (shiftEnd (-((1 : ℕ) : ℤ)) (0 : Fin 1 → ℝ)) else 0) = m →
        ConvergesAtEnd (spherePotential a) (fun _ => m) σ := fun {l m σ} hl e => by
    have := convergesAtEnd_combination h.contDiffOn hL hl (endLimit_logDbar 1 σ).convergesAtEnd 1
      (-1)
    simp only [one_smul, neg_smul, ← sub_eq_add_neg, e] at this
    exact this
  refine ⟨h.contDiffOn.sub hL, key h.left (by simp), key h.right ?_⟩
  rw [if_pos rfl]
  refine ContinuousLinearMap.ext fun v => funext fun k => ?_
  simp [diagI, shiftEnd, FloerAnalysis.CR.diagTerm_apply, Subsingleton.elim k 0]
  ring

/-- **The multiplication inserts a zero.** -/
theorem isInsertion_sphereMap
    (h : IsPotential (fun _ => α) (fun _ => β) fun p => scalar (a p.2)) :
    IsInsertion (fun _ => α) (fun _ => β) (fun p => scalar (a p.2)) (spherePotential a)
      (fun p => (sphereMap p).restrictScalars ℝ) (fun _ : Fin 1 => (1 / 2, 0))
      fun _ => .proj 0 := by
  have hz := isInsertion_zeroFactor 1 (0 : Fin 1 → ℝ) 0
  have hp : zeroPoint 1 = fun _ => (1 / 2, 0) := funext fun k => by
    simp [zeroPoint, zeroHeight]
  simp only [hp, ← sphereMap_restrictScalars] at hz
  exact { hz with
    potential := h
    potential' := isPotential_spherePotential h
    operator_comp := fun ξ hξ => by
      funext p
      have := congrFun (hz.operator_comp ξ hξ) p
      by_cases hp : p ∈ strip
      · simp only [fieldOperator, if_pos hp] at this ⊢
        have h0 : diagI (0 : Fin 1 → ℝ) = 0 := by
          ext v
          simp [diagI, FloerAnalysis.CR.diagTerm_apply]
        have hs : scalar (a p.2) (sphereMap p (ξ p)) = sphereMap p (scalar (a p.2) (ξ p)) :=
          smul_comm (Complex.I * a p.2 : ℂ) (zeroFactor 1 p) (ξ p)
        have hS : spherePotential a p (sphereMap p (ξ p)) =
            (diagI (0 : Fin 1 → ℝ) + ((0 - 1 : ℤ) : ℝ) • firstEntry 1 (logDbar (zeroFactor 1) p))
              (sphereMap p (ξ p)) + sphereMap p (scalar (a p.2) (ξ p)) := by
          rw [← hs, h0]
          simp [spherePotential, sub_eq_neg_add]
        refine (congrArg _ hS).trans ((add_assoc _ _ _).symm.trans ?_)
        refine (congrArg (· + _) this).trans ?_
        simp [h0]
      · simp only [fieldOperator, if_neg hp, map_zero] }

/-- A constant is a potential. -/
theorem isPotential_scalar (α : ℝ) :
    IsPotential (fun _ => α) (fun _ => α) fun _ : ℝ × ℝ => scalar α := by
  rw [scalar_eq_diagI]
  exact isPotential_diagI _

/-- The step from `-π/2` to `π/2` is a potential. -/
theorem isPotential_step :
    IsPotential (fun _ => -(π / 2)) (fun _ => π / 2) fun p => scalar (step p.2) := by
  refine ⟨(contDiff_scalar.comp (contDiff_step.comp contDiff_snd)).contDiffOn, ?_, ?_⟩
  · simpa [scalar_eq_diagI] using convergesAtEnd_step (-1)
  · simpa [scalar_eq_diagI] using convergesAtEnd_step 1

/-- The ends after the sphere is spliced in. -/
theorem convergesAtEnd_spherePotential {γ : ℝ} (hγ : γ = β + 2 * π)
    (h : IsPotential (fun _ => α) (fun _ => β) fun p => scalar (a p.2)) :
    ConvergesAtEnd (spherePotential a) (fun _ => scalar α) (-1) ∧
      ConvergesAtEnd (spherePotential a) (fun _ => scalar γ) 1 := by
  have := isPotential_spherePotential h
  rw [show (shiftEnd 1 fun _ : Fin 1 => β) = fun _ => γ from funext fun i => by
    rw [shiftEnd, if_pos (by simp), hγ, Int.cast_one, mul_one]] at this
  rw [scalar_eq_diagI, scalar_eq_diagI]
  exact ⟨this.left, this.right⟩

/-- The multiplication is the identity on the edges. -/
theorem sphereMap_edges (t : ℝ) : sphereMap (0, t) = .id ℂ _ ∧ sphereMap (1, t) = .id ℂ _ := by
  have h := (isInsertion_sphereMap (a := fun _ => 0) (isPotential_scalar 0)).edges t
  exact ⟨ContinuousLinearMap.ext fun v => DFunLike.congr_fun h.1 v,
    ContinuousLinearMap.ext fun v => DFunLike.congr_fun h.2 v⟩

/-- The border of the sphere spliced into an operator framed by no unknown and no equation. -/
theorem sphereSumBorder_noBorder (Q : (ℝ × ℝ → Fin 1 → ℂ) → Fin (noBorder 1).n → ℝ) :
    StripRep.sphereSumBorder (noBorder 1) (fun p => (sphereMap p).restrictScalars ℝ) Q
      (fun _ : Fin 1 => (1 / 2, 0)) (fun _ => .proj 0) = pointBorder := by
  refine congrArg (fun x => (⟨0, 2, x⟩ : StripBorder 1)) (Prod.ext (funext fun j => j.elim0)
    (Prod.ext (funext fun ξ => funext fun i => ?_) (by ext i j; exact j.elim0)))
  fin_cases i <;> rfl

/-- Odd multiples of `π / 2` are no multiples of `π`. -/
theorem ne_of_odd (m : ℤ) (h : α = (2 * m + 1) * (π / 2)) (n : ℤ) : α ≠ n * π := fun hn => by
  rw [h] at hn
  have : ((2 * m + 1 : ℤ) : ℝ) = (2 * n : ℤ) := by
    have := Real.pi_pos.ne'
    push_cast
    field_simp at hn
    linarith
  have : 2 * m + 1 = 2 * n := by exact_mod_cast this
  omega

/-- The constant `i α` is one of the ends `i diag a` with no `a k` a multiple of `π`. -/
theorem scalar_mem_ends (h : ∀ n : ℤ, α ≠ n * π) : (fun _ => scalar α) ∈
    {b : ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) | ∃ a : Fin 1 → ℝ, (∀ k, ∀ n : ℤ, a k ≠ n * π) ∧
      ∀ s v k, b s v k = Complex.I * a k * v k} :=
  ⟨fun _ => α, fun _ => h, fun _ _ _ => by simp [scalar]⟩

/-- **The operators with constant generic potentials are invertible.** -/
theorem bijOn_diagI {d : ℕ} {a : Fin d → ℝ} (ha : IsGeneric a) :
    BijOn (modelOperator fun _ => diagI a) (stripSections d) (stripTargets d) := by
  have hM := (stripModel d).realises a a _ ha ha (isPotential_diagI a)
  obtain ⟨-, -, -, -, h⟩ := isModelFraming_noBorder ha
  have key : ∀ g ∈ stripTargets d, ∃! ξ, ξ ∈ stripSections d ∧
      modelOperator (fun _ => diagI a) ξ = g := fun g hg => by
    obtain ⟨⟨ξ, p⟩, ⟨hξ, he⟩, hu⟩ := h g hg Fin.elim0
    have hsum : ∀ η, (Border.extend (modelOperator fun _ => diagI a) (noBorder d).ψ (noBorder d).Q
        (noBorder d).M (η, p)).1 = modelOperator (fun _ => diagI a) η := fun η => by
      show _ + ∑ j : Fin 0, _ = _
      simp
    exact ⟨ξ, ⟨hξ, (hsum ξ).symm.trans (congrArg Prod.fst he)⟩, fun η hη => congrArg Prod.fst
      (hu (η, p) ⟨hη.1, Prod.ext ((hsum η).trans hη.2) (funext fun i => i.elim0)⟩)⟩
  refine ⟨fun ξ hξ => hM.mapsTo ⟨ξ, hξ⟩, fun ξ hξ η hη e => ?_, fun g hg => ?_⟩
  · exact (key _ (hM.mapsTo ⟨η, hη⟩)).unique ⟨hξ, e⟩ ⟨hη, rfl⟩
  · exact (key g hg).exists

end Published5.SphereSplicing
