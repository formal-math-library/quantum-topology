/-
Couplings of wide strips after isometries of the values.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.UnitaryCouplings
import Canon.Lemmas.SeibergWitten.VortexSurface.PartnerCopies
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedEquations
import Canon.Lemmas.SeibergWitten.VortexSurface.WideCuts
import Canon.Lemmas.SeibergWitten.VortexSurface.WideModes

/-!
# Couplings in turned coordinates

There are two ways to read fields along a line, and isometries of the values carry one to the other,
as for fields whose one-forms are turned back to a static direction. Then they carry the couplings
between these fields and functions on a wide strip, too, and the static limits of coupled operators.

## Main results

* `SeibergWitten.VortexSurface.WideCurve.IsWide.isTestField_mode_cutStrip`: functions on the strip
  that are cut off have smooth modes.
* `SeibergWitten.VortexSurface.WideCurve.IsNearCoupling.of_isTurn`: **turned couplings.**
* `SeibergWitten.VortexSurface.WideCurve.IsStaticEnd.of_isTurn`: **turned static limits.**
-/

open ContinuousLinearMap (adjoint)
open FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot Set
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace
open private fibreMul_fibreMul from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedValues

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface.WideCurve

section Modes

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ} {K κ A r ℓ α β h κ₀ ρ : ℝ} {f : ℂ → ℝ}
  {p p₁ q q' : Fin g → Bool → ℝ} {η : Fin g → ℝ → ℝ} {τ : ℂ → ℝ} {X : WideCurve Y g}

/-- Functions on the strip that are cut off have smooth modes with compact support. -/
theorem IsWide.isTestField_mode_cutStrip (hX : X.IsWide he u K κ A r ℓ α β h p q q') (hr : 0 < r)
    (hf : IsProfile κ₀ f) (hκ₀ : 0 < κ₀) (hη : IsEdgeCutoff p₁ q η) (hτ : ContDiff ℝ ∞ τ)
    (hτZ : Disjoint (tsupport τ) X.Z) (hρ : 1 ≤ ρ) {a : ℂ → EuclideanSpace ℂ (Fin g)}
    (ha : IsStripTest α β a) : IsTestField univ (X.mode he u κ₀ f ρ (cutStrip η τ a)) := by
  have h1 (j : Fin g) := isPlaneTest_cutStrip (a := a) (q' := q') hr hη.contDiff
    (fun j s hs => hη.eq_zero fun h => hs ⟨by linarith [(hX.hasBarriers.left j).2.1, h.1],
      by linarith [(hX.hasBarriers.right j).2.2.1, h.2]⟩) hτ hτZ ha.contDiff ha.hasCompactSupport j
  exact ((hX.exists_abs_integral_mode_sub_le hf hκ₀).choose_spec.2 ρ _ _ hρ h1 h1).1

end Modes

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ} {Z : StripSize g} {f : ℂ → ℝ} {η : Fin g → ℝ → ℝ}
  {τ : ℂ → ℝ} {ε ρ : ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι ι' : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H} {X : WideCurve Y g}

/-- **Turned couplings.** -/
theorem IsNearCoupling.of_isTurn {A φ : ℝ → Y → ℍ[ℝ]}
    {N N' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H}
    (h : X.IsNearCoupling he u Z f η τ ε ρ A φ ι N N') {γ c : ℝ →ᵇ H →L[ℝ] H} (hγ : IsTurn R γ c)
    (hγ1 : ∀ t x, ‖γ t x‖ = ‖x‖)
    (hι : ∀ V, IsTestField univ V → fibreMul volume 2 γ (ι' V) = ι V)
    (hP : ∀ V, IsTestField univ V → IsTestField univ (pathHessian he u (-1) A φ V))
    (hM : ∀ a, IsStripTest Z.α Z.β a →
      IsTestField univ (X.mode he u (1 / 2) f ρ (cutStrip η τ a))) :
    X.IsNearCoupling he u Z f η τ ε ρ A φ ι' (fibreMul volume 2 (adjointTerm γ) ∘L N)
      (fibreMul volume 2 (adjointTerm γ) ∘L N') := by
  have h1 : adjoint (fibreMul volume 2 γ : PathOperator H) = fibreMul volume 2 (adjointTerm γ) :=
    adjoint_fibreMul γ
  have h2 (x : SquarePaths H) : ‖fibreMul volume 2 (adjointTerm γ) x‖ = ‖x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    nth_rw 1 [← h1]
    rw [ContinuousLinearMap.adjoint_inner_left,
      fibreMul_fibreMul (DFunLike.congr_fun (hγ.mul_adjointTerm hγ1))]
  have h3 {V : ℝ → Y → SpinorPair} (hV : IsTestField univ V) :
      ι' V = fibreMul volume 2 (adjointTerm γ) (ι V) := by
    rw [← hι V hV]
    exact (fibreMul_fibreMul (fun t => (γ t).norm_map_iff_adjoint_comp_self.1 (hγ1 t)) _).symm
  exact {
    norm_sub_le := fun {a x y} ha hx hy => by
      have h4 : fibreMul volume 2 (adjointTerm γ) (N (dilatedPath Z.c_pos x)) -
          ι' (X.mode he u (1 / 2) f ρ (cutStrip η τ a)) = fibreMul volume 2 (adjointTerm γ)
            (N (dilatedPath Z.c_pos x) - ι (X.mode he u (1 / 2) f ρ (cutStrip η τ a))) := by
        rw [h3 (hM _ ha), map_sub]
      exact (congrArg norm h4).trans_le ((h2 _).trans_le (h.norm_sub_le ha hx hy))
    abs_inner_sub_le := fun {b x V χ} hx hb hbc hV hχ hχI hχ1 => by
      have h4 := (hP V hV).smul_of_tsupport hχ.contMDiff (subset_univ _)
      have h5 : ⟪ι' V, fibreMul volume 2 (adjointTerm γ) (N' (dilatedPath Z.c_pos x))⟫ =
          ⟪ι V, N' (dilatedPath Z.c_pos x)⟫ := by
        rw [← h1, ContinuousLinearMap.adjoint_inner_right, hι V hV]
      rw [ContinuousLinearMap.comp_apply, h5, h3 hV, h3 h4, h2, h2]
      exact h.abs_inner_sub_le hx hb hbc hV hχ hχI hχ1
    norm_le := fun x => (h2 _).trans_le (h.norm_le x) }

private theorem fibreMul_comp_compLpL {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : H →L[ℝ] H) (n : E →L[ℝ] H) :
    fibreMul volume 2 (adjointTerm (.const ℝ k)) ∘L n.compLpL 2 (volume : Measure ℝ) =
      (adjoint k ∘L n).compLpL 2 volume := by
  refine ContinuousLinearMap.ext fun x => Lp.ext ?_
  filter_upwards [coeFn_fibreMul (adjointTerm (.const ℝ k)) (n.compLpL 2 volume x),
    n.coeFn_compLpL x, (adjoint k ∘L n).coeFn_compLpL x] with t e1 e2 e3
  exact e1.trans ((congrArg (adjoint k) e2).trans e3.symm)

/-- Static terms after isometries of the values. -/
private theorem unitaryTerm_const (k : (H →L[ℝ] H) × (H →L[ℝ] H)) (β : H →L[ℝ] H) :
    unitaryTerm (.const ℝ k.1) (.const ℝ k.2) (.const ℝ β) = .const ℝ (unitaryLimit k β) := rfl

/-- **Turned static limits.** -/
theorem IsStaticEnd.of_isTurn {A φ : Y → ℍ[ℝ]} {s : CoupledEnd (IntervalFunctions g Z.α Z.β) H}
    (h : X.IsStaticEnd he u Z f η ρ A φ ι R s) {k : (H →L[ℝ] H) × (H →L[ℝ] H)}
    (hk : IsTurn R (.const ℝ k.1) (.const ℝ k.2)) (hk1 : ∀ x, ‖k.1 x‖ = ‖x‖)
    (hι : ∀ V, IsTestField univ V → fibreMul volume 2 (.const ℝ k.1) (ι' V) = ι V)
    (hP : ∀ s V, IsTestField univ V →
      IsTestField univ (pathHessian he u s (fun _ => A) (fun _ => φ) V))
    (hM : ∀ a, IsStripTest Z.α Z.β a →
      IsTestField univ (X.mode he u (1 / 2) f ρ (cutStrip η 1 a))) :
    X.IsStaticEnd he u Z f η ρ A φ ι' R (s.turned k) where
  isStatic := h.isStatic
  stripTerm_eq := h.stripTerm_eq
  isPairOperator := by
    have h1 := h.isPairOperator.turned hk (fun _ => hk1) hι hP
    rwa [unitaryTerm_const] at h1
  isNearCoupling := by
    have h1 := h.isNearCoupling.of_isTurn hk (fun _ => hk1) hι (hP (-1)) hM
    rwa [fibreMul_comp_compLpL, fibreMul_comp_compLpL] at h1

end SeibergWitten.VortexSurface.WideCurve
