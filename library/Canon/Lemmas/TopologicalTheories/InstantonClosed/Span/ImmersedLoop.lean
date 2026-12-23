/-
Immersed solid tori which tend to a closed curve.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.FrameShift
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Immersed solid tori near a closed curve

Finitely many closed curves in a 3-manifold are shifted a little along a frame by one periodic
vector to closed curves with velocity nowhere zero, as the shifts which fail are images of four
parameters in a space of dimension six.  A vector which is nowhere parallel to these velocities
gives normal fields and thus thin immersed solid tori, which coincide where the curves do.  Their
loops tend to the curves with their velocities.

## Main results

* `FarTopology.InstantonClosed.exists_bad_shifts`: few shifts fail to immerse a closed curve.
* `FarTopology.InstantonClosed.exists_tori_tendsto`: tori which tend to closed curves.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Filter InstantonFloer.Closed Metric

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A neighbourhood of the line at zero which is invariant under a translation holds a strip. -/
theorem exists_strip_subset {X : Type*} [NormedAddCommGroup X] {S : Set (ℝ × X)} (hS : IsOpen S)
    {T : ℝ} (hT : 0 < T) (hper : ∀ τ x, (τ + T, x) ∈ S ↔ (τ, x) ∈ S)
    (h0 : ∀ τ, ((τ, 0) : ℝ × X) ∈ S) : ∃ δ > 0, ∀ τ x, ‖x‖ ≤ δ → (τ, x) ∈ S := by
  obtain ⟨u, v, -, hv, hu, h0v, huv⟩ := generalized_tube_lemma (isCompact_Icc (a := 0) (b := T))
    (isCompact_singleton (x := (0 : X))) hS (by
      rintro ⟨τ, x⟩ ⟨-, rfl⟩
      exact h0 τ)
  obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  refine ⟨ε / 2, half_pos hε, fun τ x hx => ?_⟩
  have hp : Function.Periodic (fun τ => (τ, x) ∈ S) T := fun τ => propext (hper τ x)
  obtain ⟨σ, hσ, hτσ⟩ := hp.exists_mem_Ico₀ hT τ
  exact (iff_of_eq hτσ).2 (huv ⟨hu ⟨hσ.1, hσ.2.le⟩, hεv (by
    rw [mem_ball_zero_iff]
    linarith)⟩)

/-- Speeds repeat where a map repeats. -/
theorem frameSpeed_add_period {Φ : P → M} (hΦ : ContMDiff 𝓘(ℝ, P) (𝓡 3) ∞ Φ) {c : P}
    (h : ∀ t, Φ (t + c) = Φ t) (t v : P) :
    frameSpeed e Φ (t + c) v = frameSpeed e Φ t v := by
  have h1 := frameSpeed_comp e (Φ := Φ) (f := fun s : P => s + c) (t := t)
    ((hΦ _).mdifferentiableAt (by simp)) (differentiableAt_id.add_const c) v
  have h2 : fderiv ℝ (fun s : P => s + c) t v = v := by simp
  rw [h2, show Φ ∘ (fun s : P => s + c) = Φ from funext h] at h1
  exact h1.symm

/-- The speeds at a point as a continuous linear map of the vector. -/
def frameSpeedMap [FiniteDimensional ℝ P] (Φ : P → M) (t : P) : P →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := frameSpeed e Φ t
      map_add' := frameSpeed_add e Φ t
      map_smul' := frameSpeed_smul e Φ t }

/-- The value of the linear map is the speed. -/
theorem frameSpeedMap_apply [FiniteDimensional ℝ P] (Φ : P → M) (t v : P) :
    frameSpeedMap e Φ t v = frameSpeed e Φ t v :=
  rfl

/-- The linear map depends smoothly on the point. -/
theorem contDiff_frameSpeedMap [FiniteDimensional ℝ P] {Φ : P → M}
    (hΦ : ContMDiff 𝓘(ℝ, P) (𝓡 3) ∞ Φ) : ContDiff ℝ ∞ (frameSpeedMap e Φ) :=
  contDiff_clm_apply_iff.2 fun v => contDiff_frameSpeed e hΦ v

/-- Two fields normal to the velocity `g`, made with the vector `c`, weighted by a point of the
disc. -/
def normalField (g : ℝ → Fin 3 → ℝ) (c : Fin 3 → ℝ) (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    Fin 3 → ℝ :=
  p.2 0 • (g p.1 ⨯₃ c) + p.2 1 • (g p.1 ⨯₃ (g p.1 ⨯₃ c))

/-- A periodic velocity which is nowhere zero and nowhere parallel to `c` has two normal
fields. -/
theorem exists_normal_fields {g : ℝ → Fin 3 → ℝ} {T : ℝ} (hg : ContDiff ℝ ∞ g)
    (hgp : Function.Periodic g T) (hne : ∀ τ, g τ ≠ 0) {c : Fin 3 → ℝ}
    (hc : c ∉ range fun p : ℝ × ℝ => p.2 • g p.1) :
    ∃ N₁ N₂ : ℝ → Fin 3 → ℝ, (∀ p, normalField g c p = p.2 0 • N₁ p.1 + p.2 1 • N₂ p.1) ∧
      ContDiff ℝ ∞ N₁ ∧ ContDiff ℝ ∞ N₂ ∧ Function.Periodic N₁ T ∧
      Function.Periodic N₂ T ∧ ∀ τ (s z₀ z₁ : ℝ), s • g τ + (z₀ • N₁ τ + z₁ • N₂ τ) = 0 →
        s = 0 ∧ z₀ = 0 ∧ z₁ = 0 := by
  set N₁ : ℝ → Fin 3 → ℝ := fun τ => g τ ⨯₃ c
  set N₂ : ℝ → Fin 3 → ℝ := fun τ => g τ ⨯₃ N₁ τ
  have hcross : ∀ {u v : ℝ → Fin 3 → ℝ}, ContDiff ℝ ∞ u → ContDiff ℝ ∞ v →
      ContDiff ℝ ∞ fun τ => u τ ⨯₃ v τ := fun {u v} hu hv => by
    have hu' := contDiff_pi.1 hu
    have hv' := contDiff_pi.1 hv
    refine contDiff_pi.2 fun i => ?_
    fin_cases i <;> simp only [cross_apply] <;>
      exact ((hu' _).mul (hv' _)).sub ((hu' _).mul (hv' _))
  have hN₁ : ContDiff ℝ ∞ N₁ := hcross hg contDiff_const
  have hN₂ : ContDiff ℝ ∞ N₂ := hcross hg hN₁
  have hN : ∀ τ (s z₀ z₁ : ℝ), s • g τ + (z₀ • N₁ τ + z₁ • N₂ τ) = 0 →
      s = 0 ∧ z₀ = 0 ∧ z₁ = 0 := fun τ s z₀ z₁ h => by
    have hpos : ∀ u : Fin 3 → ℝ, u ≠ 0 → u ⬝ᵥ u ≠ 0 := fun u hu h0 =>
      hu (dotProduct_self_eq_zero.1 h0)
    have h1 : N₁ τ ≠ 0 := fun h0 => hc ⟨(τ, (g τ ⬝ᵥ c) / (g τ ⬝ᵥ g τ)), by
      have h2 := cross_cross_eq_smul_sub_smul' (g τ) (g τ) c
      rw [show g τ ⨯₃ c = 0 from h0, map_zero, eq_comm, sub_eq_zero] at h2
      change ((g τ ⬝ᵥ c) / (g τ ⬝ᵥ g τ)) • g τ = c
      rw [div_eq_inv_mul, mul_smul, h2, smul_smul, inv_mul_cancel₀ (hpos _ (hne τ)), one_smul]⟩
    have e₁ : g τ ⬝ᵥ N₁ τ = 0 := dot_self_cross _ _
    have e₂ : g τ ⬝ᵥ N₂ τ = 0 := dot_self_cross _ _
    have e₃ : N₁ τ ⬝ᵥ N₂ τ = 0 := dot_cross_self _ _
    have h2 : N₂ τ ≠ 0 := fun h0 => by
      have h3 := congrArg (fun u => u ⬝ᵥ u) h0
      simp only [N₂, cross_dot_cross, e₁, dotProduct_comm (N₁ τ) (g τ), mul_zero, sub_zero,
        dotProduct_zero] at h3
      exact (mul_eq_zero.1 h3).elim (hpos _ (hne τ)) (hpos _ h1)
    have ha := congrArg (g τ ⬝ᵥ ·) h
    have hb := congrArg (N₁ τ ⬝ᵥ ·) h
    have hc' := congrArg (N₂ τ ⬝ᵥ ·) h
    simp [dotProduct_add, dotProduct_smul, e₁, e₂, e₃, dotProduct_comm (N₁ τ) (g τ),
      dotProduct_comm (N₂ τ) (g τ), dotProduct_comm (N₂ τ) (N₁ τ), hpos _ (hne τ),
      hpos _ h1, hpos _ h2] at ha hb hc'
    exact ⟨ha, hb, hc'⟩
  exact ⟨N₁, N₂, fun _ => rfl, hN₁, hN₂, fun τ => by simp [N₁, hgp τ],
    fun τ => by simp [N₂, N₁, hgp τ], hN⟩

/-- Speeds are the same for maps which agree near the point. -/
theorem frameSpeed_congr {Φ Φ' : P → M} {t : P} (h : Φ' =ᶠ[𝓝 t] Φ) (v : P) :
    frameSpeed e Φ' t v = frameSpeed e Φ t v := by
  have hcongr : ∀ {p q : M} (_ : p = q) (w : EuclideanSpace ℝ (Fin 3)) (a : Fin 3),
      e.isFrame.coeff a p w = e.isFrame.coeff a q w := by
    intro p q h w a
    subst h
    rfl
  funext a
  show e.isFrame.coeff a (Φ' t) _ = e.isFrame.coeff a (Φ t) _
  rw [h.mfderiv_eq]
  exact hcongr h.self_of_nhds _ a

variable {E : M × (Fin 3 → ℝ) → M}
  (hE : ContMDiff ((𝓡 3).prod 𝓘(ℝ, Fin 3 → ℝ)) (𝓡 3) ∞ E) (hE0 : ∀ x, E (x, 0) = x)
  (hE1 : ∀ x v, frameSpeed e (fun u => E (x, u)) 0 v = v) {γ : ℝ → M}
  (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) (hper : Function.Periodic γ (2 * Real.pi))

include hE hE1 hγ hper

/-- The shifts by small combinations of the sine and the cosine under which the velocity of a
closed curve vanishes somewhere form the image of a space of dimension four. -/
theorem exists_bad_shifts : ∃ ρ > 0, ∃ Ψ : ℝ × (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ),
    ContDiff ℝ 1 Ψ ∧ ∀ a b : Fin 3 → ℝ, ‖a‖ < ρ → ‖b‖ < ρ → (a, b) ∉ range Ψ →
      ∀ τ, frameSpeed e (fun r => E (γ r, Real.sin r • a + Real.cos r • b)) τ 1 ≠ 0 := by
  set G : ℝ × (Fin 3 → ℝ) → M := fun p => E (γ p.1, p.2)
  have hG : ContMDiff 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) (𝓡 3) ∞ G :=
    hE.comp ((hγ.comp contDiff_fst.contMDiff).prodMk contDiff_snd.contMDiff)
  set L : ℝ × (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := fun p =>
    (frameSpeedMap e G p).comp (ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ))
  have hL : ContDiff ℝ ∞ L := (contDiff_frameSpeedMap e hG).clm_comp contDiff_const
  have hper' : ∀ p : ℝ × (Fin 3 → ℝ), G (p + (2 * Real.pi, 0)) = G p := fun p => by
    simp [G, hper p.1]
  obtain ⟨ρ, hρ, hρL⟩ := exists_strip_subset (S := {p | IsUnit (L p)})
    (Units.isOpen.preimage hL.continuous) Real.two_pi_pos (fun τ x => by
      have h : L (τ + 2 * Real.pi, x) = L (τ, x) := ContinuousLinearMap.ext fun v => by
        simpa [L, frameSpeedMap_apply] using
          frameSpeed_add_period e hG hper' (τ, x) ((0 : ℝ), v)
      simp [mem_ofPred_eq, h]) (fun τ => by
      have h : L (τ, 0) = 1 := ContinuousLinearMap.ext fun v => by
        have h1 := frameSpeed_comp e (Φ := G) (f := fun u : Fin 3 → ℝ => (τ, u)) (t := 0)
          ((hG _).mdifferentiableAt (by simp)) (by fun_prop) v
        rw [(hasFDerivAt_prodMk_right τ (0 : Fin 3 → ℝ)).fderiv] at h1
        simpa [L, frameSpeedMap_apply, G, Function.comp_def, hE1] using h1.symm
      simp [mem_ofPred_eq, h])
  let bump : ContDiffBump (0 : Fin 3 → ℝ) := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  set χ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun u => bump u • u
  have hχ : ContDiff ℝ ∞ χ := bump.contDiff.smul contDiff_id
  have hχb : ∀ u, ‖χ u‖ ≤ ρ := fun u => by
    by_cases hu : ‖u‖ ≤ ρ
    · simpa [χ, norm_smul, abs_of_nonneg bump.nonneg] using
        (mul_le_mul bump.le_one hu (norm_nonneg _) zero_le_one)
    · simp [χ, bump.zero_of_le_dist (x := u) (by simpa using (not_le.1 hu).le), hρ.le]
  -- the velocities with vanishing speed
  set W : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ := fun p =>
    -(Ring.inverse (L (p.1, χ p.2)) (frameSpeed e G (p.1, χ p.2) (1, 0)))
  have hχp : ContDiff ℝ ∞ fun p : ℝ × (Fin 3 → ℝ) => (p.1, χ p.2) :=
    contDiff_fst.prodMk (hχ.comp contDiff_snd)
  have hW : ContDiff ℝ ∞ W := contDiff_iff_contDiffAt.2 fun p => by
    obtain ⟨U, hU⟩ := hρL p.1 _ (hχb p.2)
    have h1 : ContDiffAt ℝ ∞ Ring.inverse (L (p.1, χ p.2)) :=
      hU ▸ contDiffAt_ringInverse ℝ U
    exact ((h1.comp p (hL.comp hχp).contDiffAt).clm_apply
      ((contDiff_frameSpeed e hG (1, 0)).comp hχp).contDiffAt).neg
  set Ψ : ℝ × (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) := fun p =>
    (Real.sin p.1 • p.2 + Real.cos p.1 • W p, Real.cos p.1 • p.2 - Real.sin p.1 • W p)
  have hΨ : ContDiff ℝ 1 Ψ := by
    have hW1 : ContDiff ℝ 1 W := hW.of_le (by simp)
    fun_prop
  refine ⟨ρ / 4, by linarith, Ψ, hΨ, fun a b ha hb hab τ hτ => ?_⟩
  have hd : HasDerivAt (fun r => Real.sin r • a + Real.cos r • b)
      (Real.cos τ • a + -Real.sin τ • b) τ :=
    ((Real.hasDerivAt_sin τ).smul_const a).add ((Real.hasDerivAt_cos τ).smul_const b)
  refine hab ⟨(τ, Real.sin τ • a + Real.cos τ • b), ?_⟩
  set w := Real.sin τ • a + Real.cos τ • b with hwτ
  set w' := Real.cos τ • a + -Real.sin τ • b with hw'τ
  have hwρ : ‖w‖ ≤ ρ / 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [mul_le_mul (Real.abs_sin_le_one τ) ha.le (norm_nonneg a) zero_le_one,
      mul_le_mul (Real.abs_cos_le_one τ) hb.le (norm_nonneg b) zero_le_one]
  have hχw : χ w = w := by
    simp [χ, bump.one_of_mem_closedBall (x := w) (mem_closedBall_zero_iff.2 hwρ)]
  have hs := frameSpeed_comp_curve e (Φ := G)
    (f := fun r => (r, Real.sin r • a + Real.cos r • b)) (τ := τ)
    ((hG _).mdifferentiableAt (by simp)) ((hasDerivAt_id τ).prodMk hd)
  rw [show ((1 : ℝ), w') = ((1 : ℝ), (0 : Fin 3 → ℝ)) + ((0 : ℝ), w') by simp,
    frameSpeed_add] at hs
  have hz : frameSpeed e G (τ, w) (1, 0) + L (τ, w) w' = 0 := hs.symm.trans hτ
  have hWw : W (τ, w) = w' := by
    have hu : Ring.inverse (L (τ, w)) (L (τ, w) w') = w' := by
      rw [← mul_apply_eq_comp,
        Ring.inverse_mul_cancel _ (hρL τ w (by linarith)), one_apply_eq_self]
    rw [← hu, eq_neg_of_add_eq_zero_right hz, map_neg]
    simp only [W, hχw]
  simp only [Ψ]
  rw [hWw, hw'τ, hwτ]
  have h1 := Real.sin_sq_add_cos_sq τ
  refine Prod.ext ?_ ?_ <;> funext i <;>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  · linear_combination a i * h1
  · linear_combination b i * h1

include hE0

/-- **An immersed curve has thin immersed solid tori.** -/
theorem eventually_normal_torus (hne : ∀ τ, frameSpeed e γ τ 1 ≠ 0) {c : Fin 3 → ℝ}
    (hc : c ∉ range fun p : ℝ × ℝ => p.2 • frameSpeed e γ p.1 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ v : ℝ × EuclideanSpace ℝ (Fin 2) → Fin 3 → ℝ,
      v = (fun p => normalField (fun r => frameSpeed e γ r 1) c (p.1, κ • p.2)) →
      ContDiff ℝ ∞ v ∧ (∀ y, Function.Periodic (fun τ => v (τ, y)) (2 * Real.pi)) ∧
      (∀ τ y, ‖y‖ ≤ 1 → ‖v (τ, y)‖ ≤ ε ∧ ‖deriv (fun r => v (r, y)) τ‖ ≤ ε) ∧
      ∀ τ y, ‖y‖ ≤ 1 → Function.Injective
        (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) (fun p => E (γ p.1, v p)) (τ, y)) := by
  set g : ℝ → Fin 3 → ℝ := fun τ => frameSpeed e γ τ 1
  have hg : ContDiff ℝ ∞ g := contDiff_frameSpeed e hγ 1
  have hgp : Function.Periodic g (2 * Real.pi) := fun τ => frameSpeed_add_period e hγ hper τ 1
  obtain ⟨N₁, N₂, hνN, hN₁, hN₂, hp₁, hp₂, hN⟩ := exists_normal_fields hg hgp hne hc
  -- the torus of radius one
  set ν : ℝ × EuclideanSpace ℝ (Fin 2) → Fin 3 → ℝ :=
    fun p => p.2 0 • N₁ p.1 + p.2 1 • N₂ p.1
  have hν : ContDiff ℝ ∞ ν := by fun_prop
  set Q : ℝ × EuclideanSpace ℝ (Fin 2) → M := fun p => E (γ p.1, ν p)
  have hQ : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ Q :=
    hE.comp ((hγ.comp contDiff_fst.contMDiff).prodMk hν.contMDiff)
  have hνp : ∀ p : ℝ × EuclideanSpace ℝ (Fin 2), ν (p + (2 * Real.pi, 0)) = ν p := fun p => by
    simp [ν, hp₁ p.1, hp₂ p.1]
  have hQp : ∀ p, Q (p + (2 * Real.pi, 0)) = Q p := fun p => by
    show E (γ (p.1 + 2 * Real.pi), ν (p + (2 * Real.pi, 0))) = E (γ p.1, ν p)
    rw [hper p.1, hνp p]
  obtain ⟨δ, hδ, hδQ⟩ := exists_strip_subset
    (S := {p | Function.Injective (frameSpeedMap e Q p)})
    (ContinuousLinearMap.isOpen_injective.preimage (contDiff_frameSpeedMap e hQ).continuous)
    Real.two_pi_pos (fun τ x => by
      have h : frameSpeedMap e Q (τ + 2 * Real.pi, x) = frameSpeedMap e Q (τ, x) :=
        ContinuousLinearMap.ext fun v => by
          rw [show (τ + 2 * Real.pi, x) = (τ, x) + (2 * Real.pi, 0) by simp]
          exact frameSpeed_add_period e hQ hQp (τ, x) v
      simp only [mem_ofPred_eq, h]) (fun τ => by
      refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
      obtain ⟨s, z⟩ := z
      rw [frameSpeedMap_apply, show ((s, z) : ℝ × EuclideanSpace ℝ (Fin 2)) =
        s • ((1 : ℝ), 0) + ((0 : ℝ), z) by simp, frameSpeed_add, frameSpeed_smul] at hz
      have h1 : frameSpeed e Q (τ, 0) (1, 0) = g τ := by
        have h := frameSpeed_comp_curve e (Φ := Q)
          (f := fun r => ((r, 0) : ℝ × EuclideanSpace ℝ (Fin 2))) (τ := τ)
          ((hQ _).mdifferentiableAt (by simp)) ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ 0))
        rw [← h]
        exact congrArg (fun c : ℝ → M => frameSpeed e c τ 1)
          (funext fun r => by simp [Q, ν, hE0])
      have h2 : frameSpeed e Q (τ, 0) (0, z) = z 0 • N₁ τ + z 1 • N₂ τ := by
        have h := frameSpeed_comp e (Φ := Q)
          (f := fun y : EuclideanSpace ℝ (Fin 2) => (τ, y)) (t := 0)
          ((hQ _).mdifferentiableAt (by simp)) (by fun_prop) z
        rw [(hasFDerivAt_prodMk_right τ _).fderiv, ContinuousLinearMap.inr_apply] at h
        rw [← h]
        let l : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 3 → ℝ) :=
          (EuclideanSpace.proj 0).smulRight (N₁ τ) + (EuclideanSpace.proj 1).smulRight (N₂ τ)
        rw [show Q ∘ (fun y : EuclideanSpace ℝ (Fin 2) => (τ, y)) =
          (fun u => E (γ τ, u)) ∘ l from funext fun y => by simp [Q, ν, l],
          frameSpeed_comp e (Φ := fun u => E (γ τ, u)) (f := ⇑l)
            (((hE.comp ((contMDiff_const (c := γ τ)).prodMk contMDiff_id))
              _).mdifferentiableAt (by simp)) l.differentiableAt z, l.fderiv, map_zero, hE1]
        simp [l]
      rw [h1, h2] at hz
      obtain ⟨hs, hz0, hz1⟩ := hN τ s (z 0) (z 1) hz
      refine Prod.ext hs (PiLp.ext fun i => ?_)
      fin_cases i <;> simpa)
  obtain ⟨B, hB⟩ : ∃ B, ∀ τ, ‖(N₁ τ, N₂ τ, deriv N₁ τ, deriv N₂ τ)‖ ≤ B := by
    have hd : ∀ {f : ℝ → Fin 3 → ℝ}, Function.Periodic f (2 * Real.pi) →
        Function.Periodic (deriv f) (2 * Real.pi) := fun {f} hf τ => by
      rw [← deriv_comp_add_const, show (fun r => f (r + 2 * Real.pi)) = f from funext hf]
    obtain ⟨B, hB⟩ := (isBounded_iff_forall_norm_le.1 (Function.Periodic.isBounded_of_continuous
      (f := fun τ => (N₁ τ, N₂ τ, deriv N₁ τ, deriv N₂ τ))
      (fun τ => by simp [hp₁ τ, hp₂ τ, hd hp₁ τ, hd hp₂ τ]) Real.two_pi_pos.ne'
      (hN₁.continuous.prodMk (hN₂.continuous.prodMk ((hN₁.continuous_deriv (by simp)).prodMk
        (hN₂.continuous_deriv (by simp)))))))
    exact ⟨B, fun τ => hB _ (mem_range_self τ)⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ (show (0 : ℝ) < ε / (2 * B + 1) by positivity))]
    with κ hκ' v hv
  obtain ⟨hκ, hκm⟩ := hκ'
  obtain rfl : v = fun p => ν (p.1, κ • p.2) := hv.trans (funext fun p => hνN _)
  have hκB : κ * (2 * B) ≤ ε := by
    refine (mul_le_mul_of_nonneg_right (hκm.le.trans (min_le_right _ _)) (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨by fun_prop,
    fun y τ => by simpa using hνp (τ, κ • y), fun τ y hy => ?_, fun τ y hy => ?_⟩
  · have hy' : ∀ i, ‖(κ • y) i‖ ≤ κ := fun i => by
      refine (PiLp.norm_apply_le _ i).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hκ.le]
      exact mul_le_of_le_one_right hκ.le hy
    have hbd : ∀ u₁ u₂ : Fin 3 → ℝ, ‖u₁‖ ≤ B → ‖u₂‖ ≤ B →
        ‖(κ • y) 0 • u₁ + (κ • y) 1 • u₂‖ ≤ ε := fun u₁ u₂ h₁ h₂ => by
      refine ((norm_add_le _ _).trans ?_).trans hκB
      rw [norm_smul, norm_smul, two_mul, mul_add]
      exact add_le_add (mul_le_mul (hy' 0) h₁ (norm_nonneg _) hκ.le)
        (mul_le_mul (hy' 1) h₂ (norm_nonneg _) hκ.le)
    simp only [Prod.norm_def, max_le_iff] at hB
    refine ⟨hbd _ _ (hB τ).1 (hB τ).2.1, ?_⟩
    have h : HasDerivAt (fun r => ν (r, κ • y))
        ((κ • y) 0 • deriv N₁ τ + (κ • y) 1 • deriv N₂ τ) τ :=
      (((hN₁.differentiable (by simp)) τ).hasDerivAt.fun_const_smul ((κ • y) 0)).fun_add
        (((hN₂.differentiable (by simp)) τ).hasDerivAt.fun_const_smul ((κ • y) 1))
    rw [h.deriv]
    exact hbd _ _ (hB τ).2.2.1 (hB τ).2.2.2
  · let S : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2) :=
      (ContinuousLinearMap.fst ℝ ℝ _).prod (κ • ContinuousLinearMap.snd ℝ ℝ _)
    refine injective_mfderiv_of_frameSpeed e fun z hz => ?_
    have h := frameSpeed_comp e (Φ := Q) (f := S) (t := (τ, y))
      ((hQ _).mdifferentiableAt (by simp)) S.differentiableAt z
    rw [S.fderiv] at h
    have hz' : frameSpeedMap e Q (τ, κ • y) (S z) = 0 := h.symm.trans hz
    have hSz := (injective_iff_map_eq_zero _).1 (hδQ τ (κ • y) (by
      rw [norm_smul, Real.norm_of_nonneg hκ.le]
      exact (mul_le_of_le_one_right hκ.le hy).trans (hκm.le.trans (min_le_left _ _)))) _ hz'
    simpa [S, Prod.ext_iff, hκ.ne'] using hSz

omit E hE hE0 hE1 γ hγ hper

variable [CompactSpace M] [T2Space M]

include e in
/-- **Immersed solid tori tend to every finite family of closed curves** which coincide near the
time zero, with their velocities, and coincide there themselves. -/
theorem exists_tori_tendsto {l : ℕ} {γ : Fin l → ℝ → M}
    (hγ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (γ j))
    (hper : ∀ j, Function.Periodic (γ j) (2 * Real.pi))
    (hbase : ∃ η > 0, ∀ j j' τ, |τ| ≤ η → γ j τ = γ j' τ) :
    ∃ q : ℕ → Fin l → ℝ → EuclideanSpace ℝ (Fin 2) → M,
      (∀ n j, ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞
        fun p : ℝ × EuclideanSpace ℝ (Fin 2) => q n j p.1 p.2) ∧
      (∀ n j y, Function.Periodic (fun τ => q n j τ y) (2 * Real.pi)) ∧
      (∀ n j τ y, ‖y‖ ≤ 1 → Function.Injective (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2))
        (𝓡 3) (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => q n j p.1 p.2) (τ, y))) ∧
      (∀ n, ∃ η > 0, ∀ j j' τ y, |τ| ≤ η → ‖y‖ ≤ 1 → q n j τ y = q n j' τ y) ∧
      ∀ (N : ℕ) (ι : M → EuclideanSpace ℝ (Fin N)), ContMDiff (𝓡 3) (𝓡 N) ∞ ι →
        (∀ j τ y, ‖y‖ ≤ 1 → Tendsto (fun n => ι (q n j τ y)) atTop (𝓝 (ι (γ j τ))) ∧
          Tendsto (fun n => deriv (fun r => ι (q n j r y)) τ) atTop
            (𝓝 (deriv (fun r => ι (γ j r)) τ))) ∧
        ∃ C, ∀ n j, ∀ τ ∈ Icc 0 (2 * Real.pi), ∀ y, ‖y‖ ≤ 1 →
          ‖deriv (fun r => ι (q n j r y)) τ‖ ≤ C := by
  obtain ⟨E, hE, hE0, hE1⟩ := exists_frameShift e
  set δ : ℕ → ℝ := fun n => 1 / (n + 1)
  have hδ : ∀ n, 0 < δ n := fun n => by positivity
  have hδ1 : ∀ n, δ n ≤ 1 := fun n =>
    (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hδ0 : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  -- one shift for all curves
  have hshift : ∀ n, ∃ w : ℝ → Fin 3 → ℝ, ContDiff ℝ ∞ w ∧ Function.Periodic w (2 * Real.pi) ∧
      (∀ τ, ‖w τ‖ ≤ δ n ∧ ‖deriv w τ‖ ≤ δ n) ∧
      ∀ j τ, frameSpeed e (fun r => E (γ j r, w r)) τ 1 ≠ 0 := fun n => by
    choose ρ hρ Ψ hΨ hbad using fun j => exists_bad_shifts e hE hE1 (hγ j) (hper j)
    have hdense : Dense (⋃ j, range (Ψ j))ᶜ := dense_compl_of_dimH_lt_finrank <| by
      rw [dimH_iUnion]
      refine (iSup_le fun j => (hΨ j).dimH_range_le).trans_lt (Nat.cast_lt.2 ?_)
      simp [Module.finrank_prod]
    obtain ⟨r, hr, hrρ, hrδ⟩ : ∃ r > (0 : ℝ), (∀ j, r ≤ ρ j) ∧ r ≤ δ n / 2 :=
      ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and ((eventually_all.2 fun j =>
        mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (hρ j))).and
          (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (half_pos (hδ n)))))).exists
    obtain ⟨⟨a, b⟩, hab, habd⟩ := hdense.exists_dist_lt 0 hr
    rw [dist_zero_left, Prod.norm_def, max_lt_iff] at habd
    dsimp only at habd
    have hab' : ∀ j, ‖a‖ < ρ j ∧ ‖b‖ < ρ j := fun j =>
      ⟨habd.1.trans_le (hrρ j), habd.2.trans_le (hrρ j)⟩
    have ha : ‖a‖ < δ n / 2 := habd.1.trans_le hrδ
    have hb : ‖b‖ < δ n / 2 := habd.2.trans_le hrδ
    have hw : ∀ s c : ℝ, |s| ≤ 1 → |c| ≤ 1 → ‖s • a + c • b‖ ≤ δ n := fun s c hs hc => by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      linarith [mul_le_mul hs ha.le (norm_nonneg a) zero_le_one,
        mul_le_mul hc hb.le (norm_nonneg b) zero_le_one]
    have hd : ∀ τ, HasDerivAt (fun r => Real.sin r • a + Real.cos r • b)
        (Real.cos τ • a + -Real.sin τ • b) τ := fun τ =>
      ((Real.hasDerivAt_sin τ).smul_const a).add ((Real.hasDerivAt_cos τ).smul_const b)
    refine ⟨fun τ => Real.sin τ • a + Real.cos τ • b, by fun_prop, fun τ => by simp,
      fun τ => ⟨hw _ _ (Real.abs_sin_le_one τ) (Real.abs_cos_le_one τ), ?_⟩,
      fun j => hbad j a b (hab' j).1 (hab' j).2 fun h => hab (mem_iUnion.2 ⟨j, h⟩)⟩
    rw [(hd τ).deriv]
    exact hw _ _ (Real.abs_cos_le_one τ) (by simpa using Real.abs_sin_le_one τ)
  choose w hw hwp hwb hwne using hshift
  set γ' : ℕ → Fin l → ℝ → M := fun n j r => E (γ j r, w n r)
  have hs : ∀ n j, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (γ' n j) := fun n j =>
    hE.comp ((hγ j).prodMk (hw n).contMDiff)
  have hsp : ∀ n j, Function.Periodic (γ' n j) (2 * Real.pi) := fun n j r => by
    simp [γ', hper j r, hwp n r]
  -- thin tori
  have htori : ∀ n, ∃ v : Fin l → ℝ × EuclideanSpace ℝ (Fin 2) → Fin 3 → ℝ,
      (∀ j, ContDiff ℝ ∞ (v j) ∧ (∀ y, Function.Periodic (fun τ => v j (τ, y)) (2 * Real.pi)) ∧
        (∀ τ y, ‖y‖ ≤ 1 → ‖v j (τ, y)‖ ≤ δ n ∧ ‖deriv (fun r => v j (r, y)) τ‖ ≤ δ n) ∧
        ∀ τ y, ‖y‖ ≤ 1 → Function.Injective (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3)
          (fun p => E (γ' n j p.1, v j p)) (τ, y))) ∧
      ∀ j j' τ y, frameSpeed e (γ' n j) τ 1 = frameSpeed e (γ' n j') τ 1 →
        v j (τ, y) = v j' (τ, y) := fun n => by
    have hdense : Dense (⋃ j, range fun p : ℝ × ℝ => p.2 • frameSpeed e (γ' n j) p.1 1)ᶜ :=
      dense_compl_of_dimH_lt_finrank <| by
        rw [dimH_iUnion]
        refine (iSup_le fun j => (contDiff_snd.smul (((contDiff_frameSpeed e (hs n j) 1).of_le
          (by simp)).comp contDiff_fst)).dimH_range_le).trans_lt (Nat.cast_lt.2 ?_)
        simp [Module.finrank_prod]
    obtain ⟨c, hc⟩ := hdense.nonempty
    obtain ⟨κ, hκ⟩ := (eventually_all.2 fun j => eventually_normal_torus e hE hE0 hE1 (hs n j)
      (hsp n j) (hwne n j) (fun h => hc (mem_iUnion.2 ⟨j, h⟩)) (hδ n)).exists
    exact ⟨fun j p => normalField (fun r => frameSpeed e (γ' n j) r 1) c (p.1, κ • p.2),
      fun j => hκ j _ rfl, fun j j' τ y h => by simp only [normalField, h]⟩
  choose v hv hvbase using htori
  choose hvs hvp hvb hvi using hv
  refine ⟨fun n j τ y => E (γ' n j τ, v n j (τ, y)),
    fun n j => hE.comp (((hs n j).comp contDiff_fst.contMDiff).prodMk (hvs n j).contMDiff),
    fun n j y τ => ?_, hvi, fun n => ?_, fun N ι hι => ?_⟩
  · show E (γ' n j (τ + 2 * Real.pi), v n j (τ + 2 * Real.pi, y)) = E (γ' n j τ, v n j (τ, y))
    rw [hsp n j τ, show v n j (τ + 2 * Real.pi, y) = v n j (τ, y) from hvp n j y τ]
  · obtain ⟨η, hη, hγη⟩ := hbase
    refine ⟨η / 2, half_pos hη, fun j j' τ y hτ _ => ?_⟩
    have hev : γ' n j =ᶠ[𝓝 τ] γ' n j' := by
      filter_upwards [Metric.ball_mem_nhds τ (half_pos hη)] with r hr
      rw [mem_ball, Real.dist_eq] at hr
      have h := hγη j j' r (by linarith [abs_sub_abs_le_abs_sub r τ])
      simp only [γ', h]
    simp only [hev.self_of_nhds, hvbase n j j' τ y (frameSpeed_congr e hev 1)]
  -- velocities in the embedding
  set G : Fin l → ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) → M :=
    fun j p => E (E (γ j p.1, p.2.1), p.2.2)
  have hιG : ∀ j, ContDiff ℝ ∞ fun p => ι (G j p) := fun j => contMDiff_iff_contDiff.1 (hι.comp
    (hE.comp ((hE.comp (((hγ j).comp contDiff_fst.contMDiff).prodMk
      (contDiff_fst.comp contDiff_snd).contMDiff)).prodMk
      (contDiff_snd.comp contDiff_snd).contMDiff)))
  set D : Fin l → (ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) × (ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) →
      EuclideanSpace ℝ (Fin N) := fun j z => fderiv ℝ (fun p => ι (G j p)) z.1 z.2
  have hD : ∀ j, Continuous (D j) := fun j =>
    (((hιG j).continuous_fderiv (by simp)).comp continuous_fst).clm_apply continuous_snd
  set c : ℕ → Fin l → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
    fun n j y τ => (τ, w n τ, v n j (τ, y))
  set c' : ℕ → Fin l → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
    fun n j y τ => (1, deriv (w n) τ, deriv (fun r => v n j (r, y)) τ)
  have hder : ∀ n j y τ,
      deriv (fun r => ι (G j (c n j y r))) τ = D j (c n j y τ, c' n j y τ) := fun n j y τ =>
    (((hιG j).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt τ
      ((hasDerivAt_id τ).prodMk (((hw n).differentiable (by simp) τ).hasDerivAt.prodMk
        ((((hvs n j).comp (contDiff_id.prodMk contDiff_const)).differentiable
          (by simp)) τ).hasDerivAt))).deriv
  have hcb : ∀ n j y τ, ‖y‖ ≤ 1 → ‖(c n j y τ).2‖ ≤ δ n ∧ ‖(c' n j y τ).2‖ ≤ δ n :=
    fun n j y τ hy => ⟨max_le (hwb n τ).1 (hvb n j τ y hy).1,
      max_le (hwb n τ).2 (hvb n j τ y hy).2⟩
  have hlim : ∀ j y τ, ‖y‖ ≤ 1 → Tendsto (fun n => (c n j y τ, c' n j y τ)) atTop
      (𝓝 ((τ, 0), (1, 0))) := fun j y τ hy =>
    (tendsto_const_nhds.prodMk_nhds (squeeze_zero_norm (fun n => (hcb n j y τ hy).1) hδ0)
      ).prodMk_nhds
        (tendsto_const_nhds.prodMk_nhds (squeeze_zero_norm (fun n => (hcb n j y τ hy).2) hδ0))
  have hγG : ∀ j r, γ j r = G j (r, 0) := fun j r => by simp [G, hE0]
  refine ⟨fun j τ y hy => ⟨?_, ?_⟩, ?_⟩
  · rw [hγG]
    exact ((hιG j).continuous.tendsto _).comp (hlim j y τ hy).fst_nhds
  · have h0 : HasDerivAt (fun r => ι (γ j r)) (D j ((τ, 0), (1, 0))) τ := by
      simp only [hγG]
      exact ((hιG j).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt τ
        ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ 0))
    rw [h0.deriv]
    exact (((hD j).tendsto _).comp (hlim j y τ hy)).congr fun n => (hder n j y τ).symm
  · choose C hC using fun j => ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod
      (isCompact_closedBall (0 : (Fin 3 → ℝ) × (Fin 3 → ℝ)) 1)).prod
      ((isCompact_singleton (x := (1 : ℝ))).prod
        (isCompact_closedBall (0 : (Fin 3 → ℝ) × (Fin 3 → ℝ)) 1))
      |>.exists_bound_of_continuousOn (hD j).continuousOn
    refine ⟨∑ j, |C j|, fun n j τ hτ y hy => ?_⟩
    refine (hder n j y τ).symm ▸ (hC j (c n j y τ, c' n j y τ) ⟨⟨hτ, mem_closedBall_zero_iff.2
      ((hcb n j y τ hy).1.trans (hδ1 n))⟩, rfl, mem_closedBall_zero_iff.2
      ((hcb n j y τ hy).2.trans (hδ1 n))⟩).trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ j)))

end FarTopology.InstantonClosed
