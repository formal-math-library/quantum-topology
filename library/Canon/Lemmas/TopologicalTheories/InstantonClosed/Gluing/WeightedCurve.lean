/-
The curve of solutions near a piece, with exponentially decaying corrections.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.SolutionCurve
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The curve of solutions in a weighted space

Let a piece `p` solve an equation with a forcing, and let corrections `exp (-φ) w` with bounded `w`
solve it with the further term `E` of a gauge condition at the piece.  Multiplied by the weight
this is an equation for `w` of the same kind, whose linearisation at zero is that of the piece with
the derivative of the exponent subtracted.  So with this linearisation bordered and uniquely
solvable the corrections form a curve in any space to which they map with a reading.

* `FarTopology.InstantonClosed.exists_weightedCurve`,
  `FarTopology.InstantonClosed.exists_weightedCurve_slice`: the curve, also on a slice.
-/

open Set Filter Topology Real
open scoped RealInnerProductSpace BoundedContinuousFunction
open FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

variable {S H X : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H} {G : ℝ → H → H}

/-- **Corrections and weighted corrections**: the sum of a piece and a weighted path solves the
forced equation exactly when the path solves the weighted equation. -/
theorem isWeakPath_weight_iff {E : ℝ → H →L[ℝ] H} {φ d : ℝ → ℝ} {g p w : ℝ → H}
    (hφ : ∀ t, HasDerivAt φ (d t) t)
    (hwp : IsWeakPath i A 0 (fun t => g t - G t (p t)) p) :
    IsWeakPath i A 0 (fun t => g t - G t (p t + exp (-φ t) • w t) - E t (exp (-φ t) • w t))
        (fun t => p t + exp (-φ t) • w t) ↔
      IsWeakPath i A 0 (fun t => -(exp (φ t) • (G t (p t + exp (-φ t) • w t) - G t (p t)) +
        E t (w t) - d t • w t)) w := by
  have hup : ∀ t, HasDerivAt (fun s => exp (φ s)) (exp (φ t) * d t) t := fun t => (hφ t).exp
  have hdown : ∀ t, HasDerivAt (fun s => exp (-φ s)) (exp (-φ t) * -d t) t := fun t =>
    (hφ t).neg.exp
  have hcancel : ∀ t, exp (φ t) * exp (-φ t) = 1 := fun t => by
    rw [← exp_add, add_neg_cancel, exp_zero]
  constructor <;> intro h
  · convert (h.sub hwp).timeSmul hup using 1
    · funext t
      have hc : exp (φ t) * d t * exp (-φ t) = d t := by rw [mul_right_comm, hcancel, one_mul]
      simp only [Pi.sub_apply, add_sub_cancel_left, map_smul, smul_sub, smul_smul, hcancel, hc,
        one_smul]
      abel
    · funext t
      simp [smul_smul, hcancel]
  · convert hwp.add (h.timeSmul hdown) using 1
    · funext t
      have hc : exp (-φ t) * exp (φ t) = 1 := by rw [mul_comm, hcancel]
      simp only [Pi.add_apply, map_smul, smul_add, smul_sub, smul_neg, smul_smul, hc, one_smul,
        mul_neg, neg_smul]
      abel
    · rfl

/-- The derivative of the weighted field. -/
theorem hasFDerivAt_weightedField {E : ℝ → H →L[ℝ] H} {φ d : ℝ → ℝ} {p : ℝ → H} {t : ℝ}
    (hG : Differentiable ℝ (G t)) (x : H) :
    HasFDerivAt (fun y => exp (φ t) • (G t (p t + exp (-φ t) • y) - G t (p t)) + E t y - d t • y)
      (fderiv ℝ (G t) (p t + exp (-φ t) • x) + E t - d t • ContinuousLinearMap.id ℝ H) x := by
  refine HasFDerivAt.sub (HasFDerivAt.add ?_ (E t).hasFDerivAt)
    ((hasFDerivAt_id x).const_smul (d t))
  refine (((hG _).hasFDerivAt.comp x (((hasFDerivAt_id x).const_smul (exp (-φ t))).const_add
    (p t))).sub_const (G t (p t))).const_smul (exp (φ t)) |>.congr_fderiv ?_
  ext y
  simp [smul_smul, ← exp_add]

/-- On the unit ball the derivative of the weighted field is Lipschitz with the constant of the
field. -/
theorem norm_fderiv_weighted_sub_le (p : ℝ →ᵇ H) {φ : ℝ → ℝ} (hφ0 : ∀ t, 0 ≤ φ t) {K r : ℝ}
    (hK : 0 ≤ K)
    (hGK : ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖fderiv ℝ (G t) x - fderiv ℝ (G t) y‖ ≤ K * ‖x - y‖)
    (hr : ‖p‖ + 1 ≤ r) (t : ℝ) {x y : H} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖fderiv ℝ (G t) (p t + exp (-φ t) • x) - fderiv ℝ (G t) (p t + exp (-φ t) • y)‖ ≤
      K * ‖x - y‖ := by
  have hle : exp (-φ t) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (hφ0 t))
  have hin : ∀ z : H, ‖z‖ ≤ 1 → ‖p t + exp (-φ t) • z‖ ≤ r := fun z hz => by
    refine ((norm_add_le _ _).trans (add_le_add (p.norm_coe_le_norm t) ?_)).trans hr
    rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_one₀ hle (norm_nonneg z) hz
  refine (hGK t _ _ (hin x hx) (hin y hy)).trans (mul_le_mul_of_nonneg_left ?_ hK)
  rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _) hle

variable [CompleteSpace H] [TopologicalSpace X]

/-- **The curve of solutions near a piece**, in a weighted space, in a space to which nearby
corrections map with a reading which is the functional to first order, within a subspace of the
weighted paths. -/
theorem exists_weightedCurve_slice (p : ℝ →ᵇ H) {g : ℝ → H} {E : ℝ → H →L[ℝ] H} (hE : Continuous E)
    {φ d : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (d t) t) (hφ0 : ∀ t, 0 ≤ φ t) (hd : Continuous d)
    (hwp : IsWeakPath i A 0 (fun t => g t - G t (p t)) p)
    {K r ρ₀ : ℝ} (hK0 : 0 ≤ K) (hρ₀ : 0 < ρ₀) (hGd : ∀ t, Differentiable ℝ (G t))
    (hGc : Continuous (Function.uncurry G))
    (hfc : Continuous (Function.uncurry fun t x => fderiv ℝ (G t) x))
    (hGK : ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖fderiv ℝ (G t) x - fderiv ℝ (G t) y‖ ≤ K * ‖x - y‖)
    (hr : ‖p‖ + 1 ≤ r) (B : ℝ →ᵇ (H →L[ℝ] H))
    (hB : ∀ t, B t = fderiv ℝ (G t) (p t) + E t - d t • ContinuousLinearMap.id ℝ H)
    (Q : (ℝ →ᵇ H) →L[ℝ] ℝ) (S₀ : Submodule ℝ (ℝ →ᵇ H))
    {R : (ℝ →ᵇ H) × ℝ →L[ℝ] (ℝ →ᵇ H)}
    (hR : ∀ w (v : ℝ →ᵇ H), (IsWeakPath i A B w.1 v ∧ v ∈ S₀ ∧ Q v = w.2) ↔ v = R w)
    {Sol : (ℝ →ᵇ H) → Prop}
    (hSol : ∀ w : ℝ →ᵇ H, Sol w ↔ IsWeakPath i A 0
      (fun t => g t - G t (p t + exp (-φ t) • w t) - E t (exp (-φ t) • w t))
      fun t => p t + exp (-φ t) • w t)
    (Θ : (ℝ →ᵇ H) → X) (hΘ : ContinuousOn Θ {w | ‖w‖ ≤ ρ₀ ∧ w ∈ S₀ ∧ Sol w}) (k : X → ℝ)
    (hk : ContinuousAt k (Θ 0))
    (hread : ∀ η > 0, ∃ ρ > 0, ∀ w w' : ℝ →ᵇ H, ‖w‖ ≤ ρ → ‖w'‖ ≤ ρ → w ∈ S₀ →
      w' ∈ S₀ → Sol w → Sol w' →
      |k (Θ w) - k (Θ w') - Q (w - w')| ≤ η * ‖w - w'‖)
    (hiso : ∀ᶠ y in 𝓝 (Θ 0), ∀ w : ℝ →ᵇ H, ‖w‖ ≤ ρ₀ → w ∈ S₀ → Sol w → k y = k (Θ w) → y = Θ w) :
    ∃ (w : ℝ → ℝ →ᵇ H) (σ C : ℝ), 0 < σ ∧ 0 ≤ C ∧
      ContinuousOn (fun t => Θ (w (σ * t))) (Icc (-1) 1) ∧
      InjOn (fun t => Θ (w (σ * t))) (Icc (-1) 1) ∧ w 0 = 0 ∧
      (∀ ε > 0, (fun t => Θ (w (σ * t))) '' Ioo (-ε) ε ∈ 𝓝 (Θ 0)) ∧
      ∀ s, |s| ≤ σ → ‖w s‖ ≤ ρ₀ ∧ w s ∈ S₀ ∧ Sol (w s) ∧ Q (w s) = s ∧
        (∃ (B' : ℝ →ᵇ (H →L[ℝ] H)) (R' : (ℝ →ᵇ H) × ℝ →L[ℝ] (ℝ →ᵇ H)),
          (∀ t, B' t = fderiv ℝ (G t) (p t + exp (-φ t) • w s t) + E t -
            d t • ContinuousLinearMap.id ℝ H) ∧
          ∀ f (u : ℝ →ᵇ H), (IsWeakPath i A B' f.1 u ∧ u ∈ S₀ ∧ Q u = f.2) ↔ u = R' f) ∧
        ∀ s', |s'| ≤ σ → ‖w s' - w s‖ ≤ C * |s' - s| ∧
          ‖w s' - w s - (s' - s) • R (0, 1)‖ ≤ C * (|s| + |s'|) * |s' - s| := by
  set G' : ℝ → H → H := fun t x =>
    exp (φ t) • (G t (p t + exp (-φ t) • x) - G t (p t)) + E t x - d t • x with hG'
  have hsol : ∀ w : ℝ →ᵇ H, IsWeakPath i A 0 (fun t => -G' t ((0 : ℝ →ᵇ H) t + w t))
      (fun t => (0 : ℝ →ᵇ H) t + w t) ↔ Sol w := fun w => by
    rw [hSol, isWeakPath_weight_iff hφ hwp]
    simp [hG']
  have hd' : ∀ t x, HasFDerivAt (G' t)
      (fderiv ℝ (G t) (p t + exp (-φ t) • x) + E t - d t • ContinuousLinearMap.id ℝ H) x :=
    fun t x => hasFDerivAt_weightedField (hGd t) x
  have hfd : ∀ t x, fderiv ℝ (G' t) x =
      fderiv ℝ (G t) (p t + exp (-φ t) • x) + E t - d t • ContinuousLinearMap.id ℝ H :=
    fun t x => (hd' t x).fderiv
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun t => (hφ t).continuousAt
  have harg : Continuous fun z : ℝ × H => (z.1, p z.1 + exp (-φ z.1) • z.2) :=
    continuous_fst.prodMk ((p.continuous.comp continuous_fst).add
      (((hφc.neg.comp continuous_fst).rexp).smul continuous_snd))
  obtain ⟨w, σ, C, hσ, hC, h1, h2, h3, h4, h5⟩ := exists_solutionCurve_slice (G := G') 0 B Q S₀ hK0
    hρ₀
    (r := 1) (fun ψ t => by simpa [hG'] using hasDerivAt_const t (0 : ℝ))
    (fun t => by simp [hB, hfd]) (fun t x => (hd' t x).differentiableAt)
    (((((hφc.comp continuous_fst).rexp).smul ((hGc.comp harg).sub
      (hGc.comp (continuous_fst.prodMk (p.continuous.comp continuous_fst))))).add
        ((hE.comp continuous_fst).clm_apply continuous_snd)).sub
          ((hd.comp continuous_fst).smul continuous_snd))
    (((hfc.comp harg).add (hE.comp continuous_fst)).sub
      ((hd.comp continuous_fst).smul continuous_const) |>.congr fun z => (hfd z.1 z.2).symm)
    (fun t x y hx hy => by
      rw [hfd, hfd, sub_sub_sub_cancel_right, add_sub_add_right_eq_sub]
      exact norm_fderiv_weighted_sub_le p hφ0 hK0 hGK hr t hx hy)
    (by simp) hR Θ (by simpa only [hsol] using hΘ) k hk (by simpa only [hsol] using hread)
    (by simpa only [hsol] using hiso)
  refine ⟨w, σ, C, hσ, hC, h1, h2, h3, h4, fun s hs => ?_⟩
  obtain ⟨hs1, hs0, hs2, hs3, ⟨B', R', hB', hR'⟩, hs5⟩ := h5 s hs
  exact ⟨hs1, hs0, (hsol _).1 hs2, hs3, ⟨B', R', fun t => by simp [hB', hfd], hR'⟩, hs5⟩

/-- **The curve of solutions near a piece**, in a weighted space, in a space to which nearby
corrections map with a reading which is the functional to first order. -/
theorem exists_weightedCurve (p : ℝ →ᵇ H) {g : ℝ → H} {E : ℝ → H →L[ℝ] H} (hE : Continuous E)
    {φ d : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (d t) t) (hφ0 : ∀ t, 0 ≤ φ t) (hd : Continuous d)
    (hwp : IsWeakPath i A 0 (fun t => g t - G t (p t)) p)
    {K r ρ₀ : ℝ} (hK0 : 0 ≤ K) (hρ₀ : 0 < ρ₀) (hGd : ∀ t, Differentiable ℝ (G t))
    (hGc : Continuous (Function.uncurry G))
    (hfc : Continuous (Function.uncurry fun t x => fderiv ℝ (G t) x))
    (hGK : ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖fderiv ℝ (G t) x - fderiv ℝ (G t) y‖ ≤ K * ‖x - y‖)
    (hr : ‖p‖ + 1 ≤ r) (B : ℝ →ᵇ (H →L[ℝ] H))
    (hB : ∀ t, B t = fderiv ℝ (G t) (p t) + E t - d t • ContinuousLinearMap.id ℝ H)
    (Q : (ℝ →ᵇ H) →L[ℝ] ℝ) {R : (ℝ →ᵇ H) × ℝ →L[ℝ] (ℝ →ᵇ H)}
    (hR : ∀ w (v : ℝ →ᵇ H), (IsWeakPath i A B w.1 v ∧ Q v = w.2) ↔ v = R w)
    {Sol : (ℝ →ᵇ H) → Prop}
    (hSol : ∀ w : ℝ →ᵇ H, Sol w ↔ IsWeakPath i A 0
      (fun t => g t - G t (p t + exp (-φ t) • w t) - E t (exp (-φ t) • w t))
      fun t => p t + exp (-φ t) • w t)
    (Θ : (ℝ →ᵇ H) → X) (hΘ : ContinuousOn Θ {w | ‖w‖ ≤ ρ₀ ∧ Sol w}) (k : X → ℝ)
    (hk : ContinuousAt k (Θ 0))
    (hread : ∀ η > 0, ∃ ρ > 0, ∀ w w' : ℝ →ᵇ H, ‖w‖ ≤ ρ → ‖w'‖ ≤ ρ → Sol w → Sol w' →
      |k (Θ w) - k (Θ w') - Q (w - w')| ≤ η * ‖w - w'‖)
    (hiso : ∀ᶠ y in 𝓝 (Θ 0), ∀ w : ℝ →ᵇ H, ‖w‖ ≤ ρ₀ → Sol w → k y = k (Θ w) → y = Θ w) :
    ∃ (w : ℝ → ℝ →ᵇ H) (σ C : ℝ), 0 < σ ∧ 0 ≤ C ∧
      ContinuousOn (fun t => Θ (w (σ * t))) (Icc (-1) 1) ∧
      InjOn (fun t => Θ (w (σ * t))) (Icc (-1) 1) ∧ w 0 = 0 ∧
      (∀ ε > 0, (fun t => Θ (w (σ * t))) '' Ioo (-ε) ε ∈ 𝓝 (Θ 0)) ∧
      ∀ s, |s| ≤ σ → ‖w s‖ ≤ ρ₀ ∧ Sol (w s) ∧ Q (w s) = s ∧
        (∃ (B' : ℝ →ᵇ (H →L[ℝ] H)) (R' : (ℝ →ᵇ H) × ℝ →L[ℝ] (ℝ →ᵇ H)),
          (∀ t, B' t = fderiv ℝ (G t) (p t + exp (-φ t) • w s t) + E t -
            d t • ContinuousLinearMap.id ℝ H) ∧
          ∀ f (u : ℝ →ᵇ H), (IsWeakPath i A B' f.1 u ∧ Q u = f.2) ↔ u = R' f) ∧
        ∀ s', |s'| ≤ σ → ‖w s' - w s‖ ≤ C * |s' - s| ∧
          ‖w s' - w s - (s' - s) • R (0, 1)‖ ≤ C * (|s| + |s'|) * |s' - s| := by
  obtain ⟨w, σ, C, hσ, hC, h1, h2, h3, h4, h5⟩ := exists_weightedCurve_slice p hE hφ hφ0 hd hwp hK0
    hρ₀ hGd hGc hfc hGK hr B hB Q ⊤ (by simpa using hR) hSol Θ (by simpa using hΘ) k hk
    (by simpa using hread) (by simpa using hiso)
  exact ⟨w, σ, C, hσ, hC, h1, h2, h3, h4, by simpa using h5⟩

end FarTopology.InstantonClosed

end
