/-
The energy of the solutions near the start of a surface.
-/
import Canon.Lemmas.Analysis.ExponentialWeight
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SolvableLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StoppedBounds
import Canon.Lemmas.SeibergWitten.VortexEnd.FormMean
import Canon.Lemmas.SeibergWitten.VortexSurface.ConstantStart
import Canon.Lemmas.SeibergWitten.VortexSurface.LineEnergy

/-!
# The energy of solutions near a surface

The perturbation along a solvable surface has a one-form of the same order, and it moves slowly at
late times. Where it moves, the connection of the approximate solution is bounded in the mean. So
the energy of the solutions near it is of the order of the perturbation.

## Main results

* `SeibergWitten.HeegaardPlug.IsMovingField.exists_frameCurl_eq_stoppedField`: the one-form.
* `SeibergWitten.HeegaardPlug.IsMovingField.exists_norm_deriv_stoppedField_le`: the velocity.
* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.exists_integral_norm_timeDeriv_le`: the
  energy.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexEnd SeibergWitten.VortexLine
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Stopped

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {F : ℝ → ExactField o} {A : Set M} {G G' : ExactField o}
  (hF : IsMovingField F A G G')

include hF

omit [T2Space M] in
/-- **Stopped fields** are the curls of one-forms with a common bound. -/
theorem IsMovingField.exists_frameCurl_eq_stoppedField {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hG : G.frame = e) :
    ∃ K : ℝ, ∀ R t, ∃ l : M → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l ∧ ∀ x, ‖l x‖ ≤ K ∧
      ∀ k, frameCurl he (fun i y => l y i) k x = stoppedField F G G' R t x k := by
  subst hG
  let α (E : ExactField o) : M → Fin 3 → ℝ := formField G.frame E.form
  have hs (E : ExactField o) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (α E) :=
    contMDiff_formField he E.isSmoothForm
  have hα {E : ExactField o} (hE : E.frame = G.frame) (k : Fin 3) (x : M) :
      frameCurl he (fun i y => α E y i) k x = E.field x k :=
    frameCurl_eq_of_extDeriv_apply E.isSmoothForm (hE ▸ E.extDeriv_apply) k x
  have h1 : HasBoundedDerivs G.frame fun t x => imQ (α (F t) x) :=
    hasBoundedDerivs_of_hasEnd he (imQCLM.contMDiff.comp hF.contMDiff_form)
      (imQCLM.contMDiff.comp (hs G)) (imQCLM.contMDiff.comp (hs G')) hF.hasEnd_neg hF.hasEnd
  obtain ⟨C, hC⟩ := h1.exists_norm_le []
  obtain ⟨C₁, hC₁⟩ := isCompact_univ.exists_bound_of_continuousOn (hs G).continuous.continuousOn
  obtain ⟨C₂, hC₂⟩ := isCompact_univ.exists_bound_of_continuousOn (hs G').continuous.continuousOn
  refine ⟨C + C₁ + C₂, fun R t => ?_⟩
  let c₁ := Real.smoothTransition (-t - R)
  let c₂ := Real.smoothTransition (t - R)
  let c : Fin 3 → ℝ := ![1 - c₁ - c₂, c₁, c₂]
  let a : Fin 3 → M → Fin 3 → ℝ := ![α (F t), α G, α G']
  have ha (k : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (a k) := by
    fin_cases k <;> exact hs _
  refine ⟨fun x => ∑ k, c k • a k x, ?_, fun x => ⟨?_, fun k => ?_⟩⟩
  · exact .sum fun k _ => (c k • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp (ha k)
  · have h2 {c : ℝ} {v : Fin 3 → ℝ} {C : ℝ} (hc : |c| ≤ 1) (hv : ‖v‖ ≤ C) : ‖c • v‖ ≤ C := by
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg v) hc).trans hv
    have h3 : 0 ≤ c₁ := Real.smoothTransition.nonneg _
    have h4 : c₁ ≤ 1 := Real.smoothTransition.le_one _
    have h5 : 0 ≤ c₂ := Real.smoothTransition.nonneg _
    have h6 : c₂ ≤ 1 := Real.smoothTransition.le_one _
    refine (congrArg norm (Fin.sum_univ_three _)).trans_le (norm_add₃_le.trans
      (add_le_add_three (h2 (abs_le.2 ⟨?_, ?_⟩) ?_)
        (h2 ((abs_of_nonneg h3).trans_le h4) (hC₁ x trivial))
        (h2 ((abs_of_nonneg h5).trans_le h6) (hC₂ x trivial))))
    · change -1 ≤ 1 - c₁ - c₂
      linarith
    · change 1 - c₁ - c₂ ≤ 1
      linarith
    · exact ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (abs_apply_le_norm_imQ _)).trans (hC t x)
  · rw [frameCurl_fun_sum_smul _ _ fun k _ => (ha k).mdifferentiableAt (by simp),
      Fin.sum_univ_three]
    change (1 - c₁ - c₂) * frameCurl he (fun i y => α (F t) y i) k x +
      c₁ * frameCurl he (fun i y => α G y i) k x + c₂ * frameCurl he (fun i y => α G' y i) k x = _
    rw [hα (hF.frame_eq t), hα rfl, hα hF.frame_end_eq, stoppedField]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring

/-- **Stopped fields** come to rest exponentially. -/
theorem IsMovingField.exists_norm_deriv_stoppedField_le : ∃ C δ : ℝ, 0 < δ ∧ ∀ R, 0 ≤ R → ∀ t x,
    ‖deriv (fun t => stoppedField F G G' R t x) t‖ ≤ C * Real.exp (-(δ * |t|)) := by
  have hs := hF.isSteady.1
  obtain ⟨C, δ, hδ, h1⟩ := hF.exists_norm_sub_le
  obtain ⟨δ', hδ', h2⟩ := hs.exists_velocity
  obtain ⟨C', hC'⟩ := h2 []
  refine ⟨3 * |C'| + 4 * |C|, min δ δ', lt_min hδ hδ', fun R hR t x => ?_⟩
  set σ := Real.smoothTransition
  set b := Real.exp (-(min δ δ' * |t|))
  have hb {η : ℝ} (hη : min δ δ' ≤ η) : Real.exp (-(η * |t|)) ≤ b := by
    rw [Real.exp_le_exp, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right hη (abs_nonneg t)
  have hσ (r : ℝ) : HasDerivAt σ (deriv σ r) r :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero r).hasDerivAt
  have hσ1 (r : ℝ) : ‖σ r‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg r)]
    exact Real.smoothTransition.le_one r
  have h3 {s : ℝ} {a : Fin 3 → ℝ} (hst : |s| = |t|)
      (ha : 0 ≤ s → ‖a‖ ≤ C * Real.exp (-(δ * s))) : ‖deriv σ (s - R) • a‖ ≤ 2 * |C| * b := by
    rcases lt_or_ge s 0 with hs | hs
    · have h4 : σ =ᶠ[𝓝 (s - R)] fun _ => 0 := by
        filter_upwards [gt_mem_nhds (show s - R < 0 by linarith)] with r hr
        exact Real.smoothTransition.zero_of_nonpos hr.le
      rw [h4.deriv_eq, deriv_const, zero_smul, norm_zero]
      positivity
    · rw [norm_smul, Real.norm_of_nonneg Real.smoothTransition.monotone.deriv_nonneg, mul_assoc]
      refine mul_le_mul (Real.deriv_smoothTransition_le_two _) ((ha hs).trans ?_) (norm_nonneg _)
        zero_le_two
      rw [← abs_of_nonneg hs, hst]
      exact mul_le_mul (le_abs_self C) (hb (min_le_left _ _)) (Real.exp_pos _).le (abs_nonneg C)
  have hd : HasDerivAt (fun t => (F t).field x) (deriv (fun t => (F t).field x) t) t :=
    (differentiableAt_and_mdifferentiableAt (hs.contMDiff.mdifferentiableAt (x := (t, x))
      (by simp))).1.hasDerivAt
  have h4 := (hd.add (((hσ (-t - R)).comp t ((hasDerivAt_neg t).sub_const R)).smul
    (hd.const_sub (G.field x)))).add (((hσ (t - R)).comp_sub_const t R).smul
      (hd.const_sub (G'.field x)))
  have h5 : ‖deriv (fun t => (F t).field x) t‖ ≤ |C'| * b := by
    refine le_trans ?_ (mul_le_mul (le_abs_self C') (hb (min_le_right _ _)) (Real.exp_pos _).le
      (abs_nonneg C'))
    simpa only [pathDerivs, pathDeriv_unit_zero] using hC' (t, x) trivial
  have h6 {c : ℝ} (hc : ‖c‖ ≤ 1) : ‖c • -deriv (fun t => (F t).field x) t‖ ≤ |C'| * b := by
    rw [norm_smul, norm_neg]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans h5
  have h7 := h3 (s := -t) (abs_neg t) fun ht => (neg_neg t ▸ (h1 (-t) ht x).1 :)
  have h8 := h3 (s := t) rfl fun ht => (h1 t ht x).2
  refine (congrArg norm h4.deriv).trans_le (norm_add₃_le.trans ?_)
  rw [mul_neg_one, neg_smul]
  have h9 := (norm_add_le _ _).trans (add_le_add (h6 (hσ1 (-t - R))) ((norm_neg _).trans_le h7))
  refine (add_le_add (add_le_add h5 h9) ((norm_add_le _ _).trans
    (add_le_add (h6 (hσ1 _)) h8))).trans_eq ?_
  ring

end Stopped

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m n : ℕ} {δ₁ η₁ : ℝ}
  (R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁)

include R

/-- The moving field rests in the set where nothing moves and in the tube. -/
private theorem stoppedField_eq_of_mem (r t t' : ℝ) (hr : 0 ≤ r) (y : M)
    (hy : y ∈ R.still.domain ∪ R.tube.image R.tube.radius) :
    stoppedField R.field G₁ G₂ r t y = stoppedField R.field G₁ G₂ r t' y := by
  have h {v : Fin 3 → ℝ} (hv : ∀ t, (R.field t).field y = v) (t : ℝ) :
      stoppedField R.field G₁ G₂ r t y = v :=
    R.isMovingField.stoppedField_mem (convex_singleton v) isClosed_singleton hv hr t
  rcases hy with hy | hy
  · have h1 (t : ℝ) := R.field_eq t y (.inr hy)
    rw [h h1, h h1]
  · have h1 (t : ℝ) : (R.field t).field y = ![1, 0, 0] := by
      rw [(R.isFilled t).field_eq y fun h2 =>
        (R.hasSurface.disjoint_domain ()).notMem_of_mem_left (.inl h2) hy]
      obtain ⟨p, hp, rfl⟩ := hy
      exact (congrArg₂ _ (R.hasSurface.length_eq_one () t p hp)
        ((R.hasSurface.isAdapted () t).field_eq p hp)).trans (one_smul ℝ _)
    rw [h h1, h h1]

/-- **The energy of the solutions near the start** of a solvable surface is at most a multiple of
the strength of the perturbation. -/
theorem AlignedField.SolvableSurface.exists_integral_norm_timeDeriv_le (hu : ContMDiff (𝓡 3)
      ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M))) (hu0 : ∀ y, u y ≠ 0) {f : ℂ → ℝ}
    (hf : IsProfile (1 / 2) f) {S l r ε₁ ε' K₁ d' : ℝ} {σ P' B' : ℝ → M → ℍ[ℝ]}
    {foot : ℝ × M → ℝ × M} {Q : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hr : 2 * r ≤ R.radius)
    (hσ : IsCurveSetting he u R.unit (simpleRegion (fun _ : Unit => R.tube) (fun _ => k)
      (fun _ => k) (fun _ => m) (S + l) r (1 / 2) \ {p | p.2 ∈ interior R.still.carrier}) σ P' B' d'
        foot Q) (hσ' : IsTransverseSection he u R.unit σ) (K₀ : ℝ) {τ τ' : ℝ} (hτ : 0 ≤ τ)
    (hτ' : 0 ≤ τ') (hττ' : τ + τ' ≤ 1) : ∃ E : ℝ, ∀ᶠ ρ in atTop,
      ∀ (v m₁ : ℝ → M → Fin 3 → ℝ) (χ : ℝ → M → ℝ) {n : ℕ} (W : Fin n → ℝ → M → SpinorPair)
        (X : ℝ → M → SpinorPair) (D φ : ℝ → M → ℍ[ℝ]) (y y' : MonopoleFloer.Field M)
        (z : ℝ → MonopoleFloer.Field M),
        let w := R.perturbation (ρ ^ 2)
        IsSurfaceStart R.still R.unit R.length (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k)
          (fun _ => m) (fun _ => F.short.rotation 0) (1 / 2) ρ S l r 1 ε₁ ε' K₁ f σ P' B'
          (fun _ _ _ => 0) (fun _ => R.sheet) D φ →
        IsMovingStart he u w v m₁ K₀ τ ρ χ W D φ →
        IsNearbyLine he u v m₁ τ' ρ χ w D φ X z → HasMonopoleEnds he u w y y' →
        IsMovingLine he u w y y' z → (∀ p ∈ ({y, y'} : Set (MonopoleFloer.Field M)),
          ∫ q, ‖starCurvature he u p.1 q‖ ∂frameVolume e ≤ K₀) → ∀ s,
            ∫ t in (-s)..s, ∫ q, ‖extendedSection ((0, timeDeriv 1 z t) : Extended M) q‖ ^ 2
              ∂frameVolume e ≤ E * ρ ^ 2 := by
  have hM := R.isMovingField
  obtain ⟨K₂, hK₂⟩ := hM.exists_frameCurl_eq_stoppedField he R.frame_first
  obtain ⟨C₁, δ₂, hδ₂, hC₁⟩ := hM.exists_norm_deriv_stoppedField_le
  obtain ⟨C₂, hC₂⟩ := R.hasSurface.exists_integral_norm_form_le (ε₀ := ε₁) (ε := ε')
    (K := K₁) (by norm_num) hf (fun _ => hr) hσ hσ'
  set O : Set M := R.still.domain ∪ ⋃ _ : Unit, R.tube.image R.tube.radius
  set K₃ := |C₁| * (2 * (C₂ / (1 - Real.exp (-δ₂))))
  set K' := max K₀ (max K₂ K₃)
  obtain ⟨E, hE⟩ := VortexSurface.exists_integral_norm_timeDeriv_le (he := he) hu hu0 K' hτ
    hτ' hττ'
  refine ⟨E, (eventually_ge_atTop 1).mono fun ρ hρ v m₁ χ n W X D φ y y' z => ?_⟩
  intro w hS hD hX hy hz hK
  choose α hα using fun t => hK₂ (Real.log (ρ ^ 2) ^ 2) t
  refine hE ρ v m₁ w (fun t y => ρ ^ 2 • α t y) χ W X D φ y y' z hρ
    (hD.mono (le_max_left _ _) (one_pos.trans_le hρ)) hX hy hz (fun t => ⟨?_, fun q => ⟨?_, ?_⟩⟩)
    (fun p hp => (hK p hp).trans (le_max_left _ _)) fun s => ?_
  · exact (ρ ^ 2 • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp (hα t).1
  · rw [norm_smul, Real.norm_of_nonneg (sq_nonneg ρ), mul_comm]
    exact mul_le_mul_of_nonneg_right ((((hα t).2 q).1.trans (le_max_left _ _)).trans
      (le_max_right _ _)) (sq_nonneg ρ)
  · intro i
    have h1 := frameCurl_fun_sum_smul (he := he) (Finset.univ : Finset Unit)
      (fun _ => ρ ^ 2) (a := fun _ => α t) (y := q)
      (fun _ _ => (hα t).1.mdifferentiableAt (by simp)) i
    simp only [Finset.univ_unique, Finset.sum_singleton, ((hα t).2 q).2 i] at h1
    exact h1
  have hDc : Continuous fun p : ℝ × M => ‖D p.1 p.2‖ := hD.contMDiff_form.continuous.norm
  set G : ℝ → ℝ := fun t => ∫ q in Oᶜ, ‖D t q‖ ∂frameVolume e
  have := isFiniteMeasure_frameVolume he
  have hG : Continuous G := by
    simpa using continuous_parametric_integral_of_continuous
      (μ := (frameVolume e).restrict Oᶜ) (f := fun t q => ‖D t q‖) hDc isCompact_univ
  have hG0 (t : ℝ) : 0 ≤ G t := integral_nonneg fun _ => norm_nonneg _
  have h1 (t : ℝ) : ∫ q, ‖deriv (fun s => w s q) t‖ * ‖D t q‖ ∂frameVolume e ≤
      ρ ^ 2 * |C₁| * (Real.exp (-(δ₂ * |t|)) * G t) := by
    have h2 (q : M) : ‖deriv (fun s => w s q) t‖ =
        ρ ^ 2 * ‖deriv (fun s => stoppedField R.field G₁ G₂ (Real.log (ρ ^ 2) ^ 2) s q) t‖ := by
      refine (congrArg norm (deriv_fun_const_smul_field (ρ ^ 2) _)).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg ρ)]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Oᶜ) fun q hq => ?_, ← mul_assoc,
      ← integral_const_mul]
    · refine integral_mono_of_nonneg (.of_forall fun q => by positivity) ?_ (.of_forall fun q => ?_)
      · exact (integrable_frameVolume he (hDc.comp (by fun_prop :
          Continuous fun q : M => (t, q)))).integrableOn.const_mul _
      · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [h2, mul_assoc]
        exact mul_le_mul_of_nonneg_left ((hC₁ _ (sq_nonneg _) t q).trans
          (mul_le_mul_of_nonneg_right (le_abs_self C₁) (Real.exp_pos _).le)) (sq_nonneg ρ)
    · have h3 : (fun s => stoppedField R.field G₁ G₂ (Real.log (ρ ^ 2) ^ 2) s q) =
          fun _ => stoppedField R.field G₁ G₂ (Real.log (ρ ^ 2) ^ 2) 0 q :=
        funext fun s => stoppedField_eq_of_mem R _ s 0 (sq_nonneg _) q
          ((not_notMem.1 hq).imp_right fun h => (mem_iUnion.1 h).choose_spec)
      rw [h2, h3, deriv_const, norm_zero, mul_zero, zero_mul]
  have h2 := intervalIntegral.integral_exp_neg_mul_le hG hG0 hδ₂ (hC₂ ρ D φ hρ hS)
  have h3 (t : ℝ) : 0 ≤ ∫ q, ‖deriv (fun s => w s q) t‖ * ‖D t q‖ ∂frameVolume e :=
    integral_nonneg fun q => by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ((le_max_right K₂ K₃).trans (le_max_right K₀ _))
    (sq_nonneg ρ))
  rcases le_total 0 s with hs | hs
  · have h4 : Continuous fun t => ρ ^ 2 * |C₁| * (Real.exp (-(δ₂ * |t|)) * G t) := by fun_prop
    calc _ ≤ ∫ t in (-s)..s, ρ ^ 2 * |C₁| * (Real.exp (-(δ₂ * |t|)) * G t) := by
          rw [intervalIntegral.integral_of_le (by linarith),
            intervalIntegral.integral_of_le (by linarith)]
          exact integral_mono_of_nonneg (.of_forall h3) (h4.integrableOn_Ioc) (.of_forall h1)
      _ = ρ ^ 2 * |C₁| * ∫ t in (-s)..s, Real.exp (-(δ₂ * |t|)) * G t :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ ρ ^ 2 * |C₁| * (2 * (C₂ / (1 - Real.exp (-δ₂)))) := by
          gcongr
          exact h2 s
      _ = K₃ * ρ ^ 2 := by ring
  · rw [intervalIntegral.integral_symm]
    refine (neg_nonpos.2 (intervalIntegral.integral_nonneg (by linarith) fun t _ => h3 t)).trans ?_
    have h4 := h2 0
    rw [neg_zero, intervalIntegral.integral_same] at h4
    positivity

end SeibergWitten.HeegaardPlug
