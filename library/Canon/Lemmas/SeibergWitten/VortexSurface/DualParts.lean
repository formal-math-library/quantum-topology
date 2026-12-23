/-
The adjoint of the linearised equation of a holomorphic curve on small parts of it.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.DualSolution

/-!
# The adjoint equation on small parts of a curve

The adjoint of the linearised equation of a holomorphic curve can be solved on small discs, on
strips between two edges, and along an edge, up to finitely many values and a small error.

## Main results

* `SeibergWitten.VortexSurface.exists_isNearlyDualSolvable_of_disc`
* `SeibergWitten.VortexSurface.exists_isNearlyDualSolvable_of_strip`
* `SeibergWitten.VortexSurface.exists_isNearlyDualSolvable_of_edge`
-/

open Complex MeasureTheory Metric SeibergWitten.DiscSurface Set
open scoped ComplexConjugate ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **Small discs**: near a point of a curve the adjoint equation can be solved up to finitely many
values. The set of the values depends only on the equation in the coordinates. -/
theorem exists_isNearlyDualSolvable_of_disc {W : Set ℂ} (hW : IsOpen W) {A A' Q : ℂ → ℂ →L[ℝ] ℂ}
    (hA : ContDiffOn ℝ ∞ A W) (hA' : ContDiffOn ℝ ∞ A' W) (hQ : ContDiffOn ℝ ∞ Q W)
    (hAA' : IsPlaneElliptic A A' W) {z₀ : ℂ} (hz₀ : z₀ ∈ W) {K : ℝ} (hK : 1 ≤ K) :
    ∃ ρ > 0, ∃ b : ℂ → ℂ →L[ℝ] ℂ, closedBall z₀ (2 * ρ) ⊆ W ∧ ContDiff ℝ ∞ b ∧
      tsupport b ⊆ {z | ρ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 3 / 2 * ρ} ∧ ∀ ε > 0, ∃ T : Set (ℂ → ℂ),
      T.Finite ∧ (∀ f ∈ T, IsPlaneTest (ball z₀ (2 * ρ)) f) ∧
      ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
        {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
        {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ}
        {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
        {F : ℂ → ℝ × Y} {k k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {a : ℂ → ℝ} {Ω Z₀ Z Z' : Set (ℝ × Y)},
        IsRetraction e σ d foot R →
        IsCurveChart he u v σ P B d foot K (ball z₀ (2 * ρ)) F k k' A A' Q →
        IsDualChart he u v σ d foot Ω K (ball z₀ (2 * ρ)) F k k' a → IsClosed Z₀ ∧ Z₀ ⊆ Ω →
        (∀ p ∈ Z, σ p.1 p.2 = 0 → ∃ z, ‖z - z₀‖ ≤ ρ ∧ F z = p) →
        (∀ z, ‖z - z₀‖ ≤ 3 / 2 * ρ → F z ∈ Z') →
          IsNearlyDualSolvable he u v σ P B d foot (curveRegion σ d foot Z₀)
            (curveRegion σ d foot Z) (curveRegion σ d foot Z') (2 * K) (16 * K ^ 2 * ε)
            {s | IsTestField univ s ∧
              (∀ t y, imQ (v t y) * s t y = s t y * imQ (direction he u y)) ∧
              (∀ t y, σ t y = 0 → (t, y) ∉ F '' tsupport b → s t y = 0) ∧
              ∃ f ∈ T, ∀ (φ : ℝ → Y → ℍ[ℝ]) (g : ℂ → ℂ), (Continuous fun p : ℝ × Y => φ p.1 p.2) →
                (∀ z, ‖z - z₀‖ < 2 * ρ → φ (F z).1 (F z).2 = k z (g z)) →
                  curveIntegral e σ foot (fun t y => ⟪s t y, φ t y⟫) = ∫ z, ⟪b z (f z), g z⟫} := by
  have hK0 : 0 < K := one_pos.trans_le hK
  obtain ⟨ρ, hρ, b, hρW, hb, hbρ, h⟩ :=
    exists_isPlaneSolvable_planeAdjoint_of_disc hW hA hA' hQ hAA' hz₀
  have hb' : tsupport (fun z => √K • b z) = tsupport b :=
    congrArg closure (Function.support_const_smul_of_ne_zero _ b (Real.sqrt_pos.2 hK0).ne')
  refine ⟨ρ, hρ, fun z => √K • b z, hρW, hb.const_smul _, by rwa [hb'], fun ε hε => ?_⟩
  obtain ⟨T, hT, hTρ, h⟩ := h ε hε
  refine ⟨T, hT, hTρ, ?_⟩
  intro e he u v σ P B d foot R F k k' a Ω Z₀ Z Z' hd hF hF' hZ₀ hZ hZ'
  have hbf {f g : ℂ → ℂ} (hg : ∀ z, g z = b z (f z)) : tsupport g ⊆ tsupport b :=
    closure_mono fun z hz hz' => hz ((hg z).trans (by rw [hz', zero_apply]))
  have h32 : closedBall z₀ (3 / 2 * ρ) ⊆ ball z₀ (2 * ρ) := closedBall_subset_ball (by linarith)
  have h2 : closedBall z₀ (3 / 2 * ρ) ⊆ W := (closedBall_subset_closedBall (by linarith)).trans hρW
  refine (hF'.isNearlyDualSolvable hF hd hK (by positivity) h hW hA hA' hQ
    isClosed_closedBall (closedBall_subset_closedBall (by linarith)) h32 h2 ?_ hZ₀ (Z := Z)
    (Z' := Z') (fun p hp h0 => ?_) (fun _ => ⟨‖z₀‖ + ρ, fun z hz _ => norm_le_of_mem_closedBall hz⟩)
    fun z hz => hZ' z (mem_closedBall_iff_norm.1 hz)).mono (by positivity) (mul_comm K 2).le ?_ ?_
  · rintro g ⟨f, hf, hg⟩
    exact (funext hg : g = _) ▸ (hTρ f hf).clm_apply hb
  · obtain ⟨z, hz, hzp⟩ := hZ p hp h0
    exact ⟨z, mem_closedBall_iff_norm.2 hz, hzp⟩
  · nlinarith [mul_nonneg hK0.le hε.le]
  · rintro s ⟨hs, hsv, g, ⟨f, hf, hg⟩, hs0, hsg⟩
    refine ⟨hs, hsv, fun t y h0 hn => hs0 t y h0 fun h => hn (hb' ▸ image_mono (hbf hg) h), f, hf,
      fun φ g' hφ hφg => ?_⟩
    rw [hsg φ g' hφ fun z hz => hφg z (mem_ball_iff_norm.1 hz), funext hg]
    rfl

/-- **Strips with two edges**: if the directions at the edges differ, and the walls behind them end
behind barriers, the adjoint equation can be solved up to a small error. -/
theorem exists_isNearlyDualSolvable_of_strip {K θ : ℝ} (hK : 0 < K) (hθ : 0 < θ) :
    ∃ c₀ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > 0, ∃ a : ℝ, ∀ κ ℓ : ℝ, 0 ≤ κ → 0 < ℓ → ℓ ≤ 1 → κ * ℓ ≤ c₀ →
      ∃ r₀ > 0, ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
        {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
        {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ}
        {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {K₁ r τ x₀ x₁ x₂ x₃ : ℝ} {p q : ℂ}
        {S : Set ℝ}
        {m c : ℂ → ℝ} {A A' Q : ℂ → ℂ →L[ℝ] ℂ} {J : Set ℝ} {β : ℝ → ℝ}
        {F : ℂ → ℝ × Y} {k k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {α : ℂ → ℝ} {Ω Z₀ Z Z' : Set (ℝ × Y)}, 0 < r →
        r ≤ r₀ → 1 ≤ K₁ → IsWallOperator K κ ℓ r τ p q univ S m c A A' Q → θ ≤ ‖p - q‖ →
        IsBarrier a r univ S m x₀ x₁ →
        IsBarrier a r univ {x | ℓ - x ∈ S} (fun z => m (ℓ - conj z)) x₃ x₂ →
        IsOpen J → ContDiff ℝ ∞ β → (∀ x, β x ∈ Icc 0 1 ∧ |deriv β x| ≤ ε) → tsupport β ⊆ J →
        IsRetraction e σ d foot R → IsCurveChart he u v σ P B d foot K₁
          {z | z.im ∈ J ∧ z.re ∈ Ioo (x₁ - 2 * r) (ℓ - x₂ + 2 * r)} F k k' A A' Q →
        IsDualChart he u v σ d foot Ω K₁
          {z | z.im ∈ J ∧ z.re ∈ Ioo (x₁ - 2 * r) (ℓ - x₂ + 2 * r)} F k k' α →
        IsClosed Z₀ ∧ Z₀ ⊆ Ω → (∀ z : ℂ, z.im ∈ J → |z.im| ≤ 2 * |(F z).1| + 1) →
        (∀ p ∈ Z, σ p.1 p.2 = 0 → ∃ z, β z.im = 1 ∧ z.re ∈ Icc x₀ (ℓ - x₃) ∧ F z = p) →
        (∀ z : ℂ, z.im ∈ J → z.re ∈ Icc (x₁ - r) (ℓ - x₂ + r) → F z ∈ Z') →
          IsNearlyDualSolvable he u v σ P B d foot (curveRegion σ d foot Z₀)
            (curveRegion σ d foot Z) (curveRegion σ d foot Z') (C * K₁) (C * K₁ ^ 2 * ε)
            {s | IsTestField univ s ∧ ∀ t y, σ t y = 0 → s t y = 0} := by
  obtain ⟨c₀, hc₀, C, hC, h1⟩ := exists_isPlaneSolvable_planeAdjoint_of_strip hK hθ
  refine ⟨c₀, hc₀, C, hC, fun ε hε => ?_⟩
  obtain ⟨a, h1⟩ := h1 ε hε
  refine ⟨a, fun κ ℓ hκ hℓ hℓ1 hκℓ => ?_⟩
  obtain ⟨r₀, hr₀, h1⟩ := h1 κ ℓ hκ hℓ hℓ1 hκℓ
  refine ⟨r₀, hr₀, ?_⟩
  intro e he u v σ P B d foot R K₁ r τ x₀ x₁ x₂ x₃ p q S m c A A' Q J β F k k' α Ω Z₀ Z Z' hr hrr
    hK₁ hA hpq hb hb' hJ hβ hβ' hβJ hd hF hF' hZ₀ hFt hZ hZ'
  obtain ⟨hA1, hA2, hA3, -⟩ := hA.contDiffOn
  have hβJ' {z : ℂ} (hz : β z.im = 1) : z.im ∈ tsupport β := subset_tsupport _ (by
    show β z.im ≠ 0
    rw [hz]
    exact one_ne_zero)
  have hK₀ : 0 ≤ K₁ := zero_le_one.trans hK₁
  refine (hF'.isNearlyDualSolvable hF hd hK₁ (by positivity) (h1 hr hrr hA hpq hb hb' hβ hβ')
    isOpen_univ hA1 hA2 hA3
    ((isClosed_singleton.preimage (hβ.continuous.comp continuous_im)).inter
      (isClosed_Icc.preimage continuous_re)) (fun z hz => ⟨hβJ' hz.1, ?_, ?_⟩)
    (fun z hz => ⟨hβJ hz.1, ?_, ?_⟩) (subset_univ _) (fun f hf => ?_) hZ₀
    (fun p hp h0 => ?_) (fun t => ?_)
    fun z hz => hZ' z (hβJ hz.1) hz.2).mono (by positivity) (mul_comm K₁ C).le ?_ ?_
  · linarith [hz.2.1, hb.le]
  · linarith [hz.2.2, hb'.le]
  · linarith [hz.2.1]
  · linarith [hz.2.2]
  · rw [mem_singleton_iff.1 hf]
    exact ⟨contDiff_const, .zero, by simp [tsupport]⟩
  · obtain ⟨z, h1, h2, h3⟩ := hZ p hp h0
    exact ⟨z, ⟨h1, h2⟩, h3⟩
  · refine ⟨|x₀| + |ℓ - x₃| + (2 * t + 1), fun z hz hzt => (norm_le_abs_re_add_abs_im z).trans
      (add_le_add ?_ ((hFt z (hβJ (hβJ' hz.1))).trans (by linarith)))⟩
    exact abs_le.2 ⟨by linarith [neg_abs_le x₀, abs_nonneg (ℓ - x₃), hz.2.1],
      by linarith [le_abs_self (ℓ - x₃), abs_nonneg x₀, hz.2.2]⟩
  · nlinarith [mul_nonneg (mul_nonneg hC hε.le) (mul_nonneg hK₀ (sub_nonneg.2 hK₁))]
  · rintro s ⟨hs, -, f, rfl, hs0, -⟩
    exact ⟨hs, fun t y h0 => hs0 t y h0 (by simp [tsupport])⟩

/-- **Strips along an edge**: the adjoint equation can be solved up to finitely many values in the
page, and a small error. The set of the values depends only on the equation in the page. -/
theorem exists_isNearlyDualSolvable_of_edge {K : ℝ} (hK : 0 < K) : ∃ c₀ > 0, ∃ C : ℝ, 0 ≤ C ∧
    ∀ ε > 0, ∃ a : ℝ, ∀ κ ℓ : ℝ, 0 ≤ κ → 0 < ℓ → ℓ ≤ 1 → κ * ℓ ≤ c₀ → ∀ {τ K₁ : ℝ} {J : Set ℝ}
      {S₀ : ℂ → ℂ →L[ℝ] ℂ} {β : ℝ → ℝ}, |τ| = 1 → 1 ≤ K₁ → IsOpen J →
      ContDiffOn ℝ ∞ S₀ {z | z.im ∈ J ∧ z.re ∈ Ioo (ℓ / 16) ℓ} → ContDiff ℝ ∞ β →
      HasCompactSupport β → (∀ x, β x ∈ Icc 0 1 ∧ |deriv β x| ≤ ε) → tsupport β ⊆ J →
      ∃ (b : ℂ → ℂ →L[ℝ] ℂ) (T : Set (ℂ → ℂ)), ContDiff ℝ ∞ b ∧
        tsupport b ⊆ {z | z.im ∈ tsupport β ∧ z.re ∈ Icc (ℓ / 4) (ℓ / 2)} ∧ T.Finite ∧
        (∀ f ∈ T, IsPlaneTest {z | z.im ∈ J ∧ z.re ∈ Ioo (ℓ / 16) ℓ} f) ∧ ∃ r₀ > 0,
        ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
          {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
          {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {σ P B : ℝ → Y → ℍ[ℝ]}
          {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
          {r t x₀ x₁ : ℝ} {p : ℂ} {S : Set ℝ} {m c : ℂ → ℝ} {A A' Q : ℂ → ℂ →L[ℝ] ℂ}
          {F : ℂ → ℝ × Y} {k k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {α : ℂ → ℝ} {Ω Z₀ Z Z' : Set (ℝ × Y)},
          0 < r → r ≤ r₀ →
          |t| ≤ ℓ / 16 → IsWallOperator K κ ℓ r τ p (-p) univ S m c A A' Q →
          IsBarrier a r univ S m x₀ x₁ →
          (∀ z, z.im ∈ J → z.re ∈ Ioo (ℓ / 8) (7 / 8 * ℓ) → Q z = S₀ (z + t)) →
          IsRetraction e σ d foot R → IsCurveChart he u v σ P B d foot K₁
            {z | z.im ∈ J ∧ z.re ∈ Ioo (x₁ - 2 * r) (7 / 8 * ℓ)} F k k' A A' Q →
          IsDualChart he u v σ d foot Ω K₁
            {z | z.im ∈ J ∧ z.re ∈ Ioo (x₁ - 2 * r) (7 / 8 * ℓ)} F k k' α →
          IsClosed Z₀ ∧ Z₀ ⊆ Ω → (∀ z : ℂ, z.im ∈ J → |z.im| ≤ 2 * |(F z).1| + 1) →
          (∀ p ∈ Z, σ p.1 p.2 = 0 → ∃ z, β z.im = 1 ∧ z.re ∈ Icc x₀ (ℓ / 8) ∧ F z = p) →
          (∀ z : ℂ, z.im ∈ J → z.re ∈ Icc (x₁ - r) (5 / 8 * ℓ) → F z ∈ Z') →
            IsNearlyDualSolvable he u v σ P B d foot (curveRegion σ d foot Z₀)
              (curveRegion σ d foot Z) (curveRegion σ d foot Z') (C * K₁) (C * K₁ ^ 2 * ε)
              {s | IsTestField univ s ∧
                (∀ t y, imQ (v t y) * s t y = s t y * imQ (direction he u y)) ∧
                (∀ t' y, σ t' y = 0 → (t', y) ∉ F '' {z | z + t ∈ tsupport b} → s t' y = 0) ∧
                ∃ f ∈ T, ∀ (φ : ℝ → Y → ℍ[ℝ]) (g : ℂ → ℂ),
                  (Continuous fun p : ℝ × Y => φ p.1 p.2) →
                  (∀ z : ℂ, z.im ∈ J → z.re ∈ Ioo (x₁ - 2 * r) (7 / 8 * ℓ) →
                    φ (F z).1 (F z).2 = k z (g z)) →
                    curveIntegral e σ foot (fun t y => ⟪s t y, φ t y⟫) =
                      ∫ z, ⟪b (z + t) (f (z + t)), g z⟫} := by
  obtain ⟨c₀, hc₀, C, hC, h1⟩ := exists_isPlaneSolvable_planeAdjoint_of_edge hK
  refine ⟨c₀, hc₀, C, hC, fun ε hε => ?_⟩
  obtain ⟨a, h1⟩ := h1 ε hε
  refine ⟨a, fun κ ℓ hκ hℓ hℓ1 hκℓ τ K₁ J S₀ β hτ hK₁ hJ hS₀ hβ hβc hβ1 hβJ => ?_⟩
  obtain ⟨b, T, hb, hbs, hT, hTJ, r₀, hr₀, h1⟩ := h1 κ ℓ hκ hℓ hℓ1 hκℓ hτ hJ hS₀ hβ hβc hβ1 hβJ
  have hK₀ : 0 < K₁ := zero_lt_one.trans_le hK₁
  have hb' : tsupport (fun z => √K₁ • b z) = tsupport b :=
    congrArg closure (Function.support_const_smul_of_ne_zero _ b (Real.sqrt_pos.2 hK₀).ne')
  refine ⟨fun z => √K₁ • b z, T, hb.const_smul _, by rwa [hb'], hT, fun f hf => (hTJ f hf).mono
    fun z hz => ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩, r₀, hr₀, ?_⟩
  intro e he u v σ P B d foot R r t x₀ x₁ p S m c A A' Q F k k' α Ω Z₀ Z Z' hr hrr ht hW hbar hQ hd
    hF hF' hZ₀ hFim hZ hZ'
  obtain ⟨ht1, ht2⟩ := abs_le.1 ht
  obtain ⟨hA1, hA2, hA3, -⟩ := hW.contDiffOn
  have hx₁ : x₁ ≤ 0 := hbar.le.trans hbar.nonpos
  have hβJ' {z : ℂ} (hz : β z.im = 1) : z.im ∈ tsupport β := subset_tsupport _ (by
    show β z.im ≠ 0
    rw [hz]
    exact one_ne_zero)
  have hshift {E : Type} [NormedAddCommGroup E] (f : ℂ → E) {z : ℂ}
      (hz : z ∈ tsupport fun z => f (z + t)) : z + t ∈ tsupport f :=
    tsupport_comp_subset_preimage f (continuous_add_const (t : ℂ)) hz
  have hbf (f : ℂ → ℂ) : Function.support (fun z => b (z + t) (f (z + t))) ⊆
      (Function.support fun z => f (z + t)) ∩ Function.support fun z => b (z + t) :=
    fun z hz => ⟨fun h => hz (by simp [h]), fun h => hz (by simp [h])⟩
  refine (hF'.isNearlyDualSolvable hF hd hK₁ (by positivity) (h1 hr hrr ht hW hbar hQ) isOpen_univ
    hA1 hA2 hA3 ((isClosed_singleton.preimage (hβ.continuous.comp continuous_im)).inter
      (isClosed_Icc.preimage continuous_re)) (fun z hz => ⟨hβJ' hz.1, ?_, ?_⟩)
    (fun z hz => ⟨hβJ hz.1, ?_, ?_⟩) (subset_univ _) ?_ hZ₀ (fun p hp h0 => ?_) (fun s => ?_)
    fun z hz => hZ' z (hβJ hz.1) hz.2).mono (by positivity) (mul_comm K₁ C).le ?_ ?_
  · linarith [hz.2.1, hbar.le]
  · linarith [hz.2.2]
  · linarith [hz.2.1]
  · linarith [hz.2.2]
  · rintro h ⟨f, hf, hh⟩
    have h2 : IsPlaneTest univ fun z => f (z + t) :=
      ⟨(hTJ f hf).contDiff.comp (contDiff_id.add contDiff_const),
        (hTJ f hf).hasCompactSupport.comp_homeomorph (Homeomorph.addRight (t : ℂ)), subset_univ _⟩
    have h3 := h2.clm_apply (hb.comp (contDiff_id.add (contDiff_const (c := (t : ℂ)))))
    rw [funext hh]
    refine ⟨h3.contDiff, h3.hasCompactSupport, fun z hz => ?_⟩
    obtain ⟨h4, h5, h6⟩ := (hTJ f hf).tsupport_subset
      (hshift f (closure_mono ((hbf f).trans inter_subset_left) hz))
    simp only [add_im, ofReal_im, add_zero, add_re, ofReal_re] at h4 h5 h6
    exact ⟨h4, by linarith, by linarith⟩
  · obtain ⟨z, h1, h2, h3⟩ := hZ p hp h0
    exact ⟨z, ⟨h1, h2⟩, h3⟩
  · refine ⟨|x₀| + ℓ + (2 * s + 1), fun z hz h1 => (norm_le_abs_re_add_abs_im z).trans
      (add_le_add ?_ ((hFim z (hβJ (hβJ' hz.1))).trans (by linarith)))⟩
    have h2 := hz.2.1
    have h3 := hz.2.2
    rw [abs_le]
    constructor <;> linarith [neg_abs_le x₀, abs_nonneg x₀]
  · nlinarith [mul_nonneg (mul_nonneg hC hε.le) (mul_nonneg hK₀.le (sub_nonneg.2 hK₁))]
  · rintro s ⟨hs, hsv, h, ⟨f, hf, hh⟩, hs0, hsf⟩
    refine ⟨hs, hsv, fun t' y h0 hn => hs0 t' y h0 fun ⟨z, hz, hzt⟩ => hn ⟨z, ?_, hzt⟩, f, hf,
      fun φ g hφ hφg => ?_⟩
    · rw [funext hh] at hz
      exact hb' ▸ hshift b (closure_mono ((hbf f).trans inter_subset_right) hz)
    · rw [hsf φ g hφ fun z hz => hφg z hz.1 hz.2, funext hh]
      rfl

end SeibergWitten.VortexSurface
