/-
Systems of linearised monopole equations at flow lines near a current.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombVelocity
import Canon.Lemmas.SeibergWitten.VortexEnd.CoreSheets
import Canon.Lemmas.SeibergWitten.VortexEnd.CurrentSection
import Canon.Lemmas.SeibergWitten.VortexEnd.CurveSystem
import Canon.Lemmas.SeibergWitten.VortexEnd.StartBordered
import Canon.Lemmas.SeibergWitten.VortexSurface.ApproximateLine
import Canon.Lemmas.SeibergWitten.VortexSurface.BorderBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.BorderedLine
import Canon.Lemmas.SeibergWitten.VortexSurface.BorderedOnto
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyLine
import Canon.Lemmas.SeibergWitten.VortexSurface.UniformRules

/-!
# Systems at flow lines near a current

Suppose that the linearised equation of a current, made complex linear at some times, can be solved
with further unknowns and equations. Then the same is true for the linearised Seiberg-Witten
equations at the flow lines near the approximate solutions for this current.

## Main result

* `SeibergWitten.VortexEnd.exists_isBorderedOnto`
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexEnd

/-- Finitely many numbers have a common bound. -/
private theorem exists_forall_le (N : ℕ) (f : ℕ → ℝ) : ∃ C, ∀ p ≤ N, f p ≤ C :=
  have ⟨C, hC⟩ := ((finite_Iic N).image f).bddAbove
  ⟨C, fun _ hp => hC (mem_image_of_mem f hp)⟩

section Turn

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {r δ K : ℝ} {A φ : ℝ → Y → ℍ[ℝ]}
  {θ : ℝ → ℝ} {b : FunctionBorder Y} {X : Matrix (Fin b.n) (Fin b.m) ℝ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)

include hu hu0 hv

/-- Systems at a pair of a connection and a spinor, in the gauge without a part along the time. -/
private theorem isBorderedOnto_gaugeField (h : IsBorderedOnto he u v r A φ φ θ δ b X K)
    {γ : ℝ → Y → ℝ}
    (hγ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => γ p.1 p.2)
    (h1 : ∀ t y, deriv (fun s => γ s y) t = (A t y).re / 2) {z : ℝ → MonopoleFloer.Field Y}
    (hz : ∀ t, z t = gaugeField he u (fun y => Complex.exp (γ t y * Complex.I))
      (fun y => imPart (A t y), φ t)) :
    IsBorderedOnto he u v r (fun t y => imQ ((z t).1 y)) (fun t => (z t).2) (fun t => (z t).2) θ δ b
      X K := by
  have h2 (t : ℝ) (y : Y) : ‖(z t).2 y‖ = ‖φ t y‖ := by
    rw [hz]
    exact norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y))
      (Complex.norm_exp_ofReal_mul_I _) _
  have h3 (h : ℝ → Y → ℍ[ℝ]) : borderField r φ h = borderField r (fun t => (z t).2) h :=
    funext fun t => funext fun y => by simp only [borderField, h2]
  have h4 : (fun t y => imQ ((z t).1 y)) = fun t y => A t y - 2 * pathGradient e γ t y := by
    funext t y
    rw [hz, gaugeField_exp_fst (IsSmoothFunctionFamily.contMDiff hγ t), pathGradient_eq,
      two_mul]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, imPart, two_mul]
    linarith [h1 t y]
  rw [h4]
  have h5 : (fun t => (z t).2) = fun t y => spinorSMul (direction he u y)
      (Complex.exp (γ t y * Complex.I)) (φ t y) := funext fun t => by rw [hz]; rfl
  have h6 := h.turn hu hu0 hv hγ
  simp only [IsBorderedOnto, h3] at h6 ⊢
  rw [h5] at h6 ⊢
  exact h6

end Turn

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ} {ι : Type*} [Finite ι]
  {T : ι → LinearTube e} {κ : ℝ} {f : ℂ → ℝ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hκ : 0 < κ) (hf : IsProfile κ f) (hT : ∀ i, (T i).IsAdapted he u v b₀)
  (hTd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))

include hu hu0 hv hv1 hκ hf hT hTd

/-- **Systems at flow lines near a current** can be solved if those of the current can be solved. -/
theorem exists_isBorderedOnto : ∃ c a₀ : ℝ, 0 < c ∧ 0 < a₀ ∧
    ∀ {k m m' : ι → ℕ} {ν : ι → ℝ} {Z : Set (ℝ × Y)} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
      {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {x x' : Y → ℍ[ℝ]} {σ₀ : ℝ → Y → ℍ[ℝ]},
      IsCurrentSection he u v T k m m' ν Z a a' x x' σ₀ →
    ∃ δ₀ > 0, ∀ (N : ℕ) (K K₁ C : ℝ), 1 ≤ C → ∃ l₀ S₁ ε τ₀ : ℝ, 0 < ε ∧ 0 < τ₀ ∧
    ∀ {S l r d : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]},
      S₁ ≤ S → l₀ ≤ l → IsNormalTube he u v T k m m' ν a a' S l r d σ P B foot R →
      ∀ M τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ᶠ ρ in atTop, ∀ {n w w' : ℝ → Y → Fin 3 → ℝ} {A φ : ℝ → Y → ℍ[ℝ]}
        {V : ℝ → Y → SpinorPair} {z : ℝ → MonopoleFloer.Field Y},
        IsStart he u v T k m m' ν κ ρ S (2 * l) r (ρ ^ (τ - 1)) ε M f σ P B a a' A φ →
        IsApproximateLine he u (fun _ => v) n τ ρ w A φ →
        IsNearbyLine he u (fun _ => v) n (C * τ) ρ (fun _ _ => 1) w' A φ V z →
        ∃ g ∈ gaugeGroup Y, ∃ K', ∀ {θ : ℝ → ℝ} {δ : ℝ} {b : FunctionBorder Y}
          {X : Matrix (Fin b.n) (Fin b.m) ℝ}, ContDiff ℝ ∞ θ → (∀ t, θ t ∈ Set.Icc 0 1) →
          (∀ t, |deriv θ t| ≤ K₁) → 0 ≤ δ → δ ≤ δ₀ →
          IsCurveSystem he u v T k m m' S l r d σ P B foot N K δ θ b X →
          let x t := gaugeField he u g (z t)
          IsBorderedOnto he u v (2 * κ * ρ ^ 2) (fun t y => imQ ((x t).1 y)) (fun t => (x t).2)
            (fun t => (x t).2) θ (c * δ) b ((a₀ ^ 2)⁻¹ • X) K' := by
  obtain ⟨c, c', hc, hc', h1⟩ :=
    exists_pathMean_le_of_isBorderedSolvable (he := he) hu hu0 hv hv1 hκ hf hT hTd
  obtain ⟨N₁, hN₁, h2⟩ := exists_isTestField_deformedHessian (he := he) hu hu0 hv hv1
  refine ⟨c, (√c')⁻¹, hc, by positivity, fun {k m m' ν Z a a' x x' σ₀} hσ₀ => ?_⟩
  obtain ⟨b, b', j, j', S₀, hb, hb', -, -, hs, hs'⟩ := hσ₀.exists_end
  obtain ⟨δ₀, hδ₀, h3⟩ := h1 (fun i hi => ⟨hi.trans_le (hb.exists_card_eq (ν := ν) (.inr rfl)
    (zero_lt_one.trans hi)).1, hi.trans_le (hb'.exists_card_eq (ν := ν) (.inl rfl)
      (zero_lt_one.trans hi)).1⟩) hσ₀.rotation_eq (S₀ := S₀) (a := a) (a' := a')
        (fun i hi => by simpa using (hs i hi).isSheets) fun i hi => by
          simpa using (hs' i hi).isSheets
  refine ⟨δ₀, hδ₀, fun N K K₁ C hC => ?_⟩
  choose K' l₀ S₁ ε hε h3 using fun p => h3 p (p + 1) K K₁
  obtain ⟨l₁, hl₁⟩ := exists_forall_le N l₀
  obtain ⟨S₂, hS₂⟩ := exists_forall_le N S₁
  obtain ⟨ε₁, hε₁, hε₁0⟩ := (((finite_Iic N).eventually_all.2
    fun p _ => Ioc_mem_nhdsGT (hε p)).and self_mem_nhdsWithin).exists
  have hC0 : 0 < C := one_pos.trans_le hC
  have hN₁0 : 0 < N₁ := one_pos.trans_le hN₁
  refine ⟨l₁, S₂, ε₁, 1 / (N₁ * C + 1), hε₁0, by positivity,
    fun {S l r d σ P B foot R} hS hl hσ M τ hτ hτ' => ?_⟩
  choose! C₁ ε' ρ₀ hε' h4 using fun (p : ℕ) (hp : p ≤ N) =>
    h3 p ((hS₂ p hp).trans hS) ((hl₁ p hp).trans hl) hσ M
  obtain ⟨C₂, hC₂⟩ := exists_forall_le N C₁
  obtain ⟨C₃, hC₃⟩ := exists_forall_le N K'
  have hNC : 1 ≤ N₁ * C := one_le_mul_of_one_le_of_one_le hN₁ hC
  rw [le_div_iff₀ (by positivity)] at hτ'
  have hτ1 : N₁ * (C * τ) ≤ 1 := by linarith
  have hτN : τ < 1 := by nlinarith
  have hτC : τ ≤ C * τ := le_mul_of_one_le_left hτ.le hC
  obtain ⟨L, hL⟩ : ∃ L, L = 1 / (2 * κ) + c * δ₀ + |C₂| + |C₃| + |K| + (N + 1) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := hL ▸ by positivity
  have hκ' : 0 < 1 / (2 * κ) := by positivity
  have hcδ₀ : 0 < c * δ₀ := by positivity
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have hL2 : C₂ ≤ L := by linarith [le_abs_self C₂, abs_nonneg C₃, abs_nonneg K]
  have hL3 : C₃ ≤ L := by linarith [le_abs_self C₃, abs_nonneg C₂, abs_nonneg K]
  obtain ⟨ρ₁, h5⟩ := h2 (C * τ) (by positivity) hτ1 L
  have hpow (p : ℕ) (hp : p ∈ Iic N) : ∀ᶠ ρ : ℝ in atTop, ρ ^ (τ - 1) ≤ ε' p := by
    have h6 := (tendsto_rpow_neg_atTop (sub_pos.2 hτN)).eventually_le_const (hε' p hp)
    simpa only [neg_sub] using h6
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ρ₁, (finite_Iic N).eventually_all.2
    fun p _ => eventually_ge_atTop (ρ₀ p), (finite_Iic N).eventually_all.2 hpow] with ρ hρ1 hρ2 hρ3
    hρ4 n w w' A φ V z hst hap hz
  obtain ⟨γ, g, hg, hγ, hγ', hz'⟩ := hz.exists_gauge
  refine ⟨_, inv_mem_gaugeGroup hg, ρ ^ (N₁ * (C * τ)),
    fun {θ δ b X} hθ hθ1 hθK hδ hδ' ⟨hbm, hbn, hb, hX, hs⟩ => ?_⟩
  obtain ⟨p, q, g', h'⟩ := b
  obtain rfl : q = p + 1 := hbn
  have hp : p ≤ N := hbm
  obtain ⟨h6, h7⟩ := h4 p hp ρ A φ (hρ3 p hp) (hst.mono (hρ4 p hp) (hε₁ p hp).2)
  obtain ⟨h7, h8⟩ := h7 θ δ g' h' X hθ hθ1 hθK hδ hδ' hX hb hs
  have hpN : (p : ℝ) ≤ N := Nat.cast_le.2 hp
  have hc2 : ((√c')⁻¹ ^ 2)⁻¹ = c' := by rw [inv_pow, inv_inv, Real.sq_sqrt hc'.le]
  refine isBorderedOnto_gaugeField hu hu0 hv (fun F y ε hF hε => ?_) hγ hγ' fun t => by
    rw [hz', gaugeField_inv_gaugeField hu0 hg]
  have hδc : |c * δ| ≤ L := by
    rw [abs_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_left hδ' hc.le
    linarith [abs_nonneg C₂, abs_nonneg C₃, abs_nonneg K]
  refine h5 ρ (2 * κ * ρ ^ 2) n (fun _ _ => 1) A φ V θ (c * δ) ⟨p, p + 1, g', h'⟩ _ hρ2 ?_
    hap.contMDiff_form hap.contMDiff_spinor hz.contMDiff ⟨_, fun t y => (hap.norm_le t y).1⟩
    (fun t y => ⟨(hap.norm_le t y).2.1.trans (Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith)),
      (h6 t y).trans ?_⟩) (hap.isUniformlyOnto.mono hτC hρ1) hz.isSlowlySmall hθ hθ1 hδc ?_ ?_
    (hb.mono (subset_univ _) ?_) (fun w hw => (h7 w hw).trans ?_) (fun U x hU => ?_) F y ε hF hε
  · have h9 := mul_le_mul_of_nonneg_right (show 1 / (2 * κ) ≤ L by
      linarith [abs_nonneg C₂, abs_nonneg C₃, abs_nonneg K])
        (show 0 ≤ 2 * κ * ρ ^ 2 by positivity)
    refine le_of_eq_of_le ?_ h9
    field_simp
  · exact (hC₂ p hp).trans hL2
  · change (p : ℝ) ≤ L
    linarith [abs_nonneg C₂, abs_nonneg C₃, abs_nonneg K]
  · change ((p + 1 : ℕ) : ℝ) ≤ L
    push_cast
    linarith [abs_nonneg C₂, abs_nonneg C₃, abs_nonneg K]
  · linarith [abs_nonneg C₂, abs_nonneg C₃, le_abs_self K]
  · exact (hC₂ p hp).trans hL2
  · refine (h8 U x hU).trans (mul_le_mul ((hC₃ p hp).trans hL3) (le_of_eq ?_)
      (add_nonneg (pathMean_nonneg _) (norm_nonneg _)) hL0)
    simp only [hc2, Matrix.vecMul_smul, Pi.smul_apply, smul_eq_mul]

end SeibergWitten.VortexEnd
