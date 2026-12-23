/-
Two operators that are intertwined by modes.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ComodeFunctions
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeOperators

/-!
# Operators that are intertwined by modes

Functions on a wide strip give variations of thin vortices. The variations of both types nearly
intertwine the operator of the strip and the linearised monopole equation. We say this for the
bounded operators on paths.

## Main definition

* `SeibergWitten.VortexSurface.AreIntertwining`

## Main result

* `SeibergWitten.VortexSurface.IsStripLift.eventually_areIntertwining`
-/

open FloerAnalysis Filter Manifold MeasureTheory SeibergWitten.DiscSurface SeibergWitten.LargeField
open SeibergWitten.VortexLine Set UniformSpace
open Complex (I)
open ContinuousLinearMap (adjoint)
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {D : SliceDatum} {d : ℕ} {α β : ℝ}

/-- **The operators `N` and `N'` nearly intertwine** the operator of the strip `[α, β]` with the
coefficients `S`, `m` and `c` and the linearised monopole equation at `A` and `φ`. The bounds are
`K`, `ε` and `γ`. At the time `t = 0` of the path of couplings the operator `N'` is bounded, too. -/
structure AreIntertwining (u : (y : D.Slice) → TangentSpace (𝓡 3) y)
    (S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d))
    (m c : Fin d → ℝ × ℝ →ᵇ ℝ) (A φ : ℝ → D.Slice → ℍ[ℝ])
    (N N' : SquarePaths (IntervalFunctions d α β) →L[ℝ]
      SquarePaths (Completion (SmoothSection D.pairs))) (t K ε γ : ℝ)
    (v₀ l : (ℝ → D.Slice → SpinorPair) → ℝ) : Prop where
  norm_le {a : ℂ → EuclideanSpace ℂ (Fin d)} {f δ : SquarePaths (IntervalFunctions d α β)}
    (ha : IsStripTest α β a) (hf : IsPlanePath a f) (hδ : IsPlanePath (wideOperator S m c a) δ) :
    ‖f‖ ≤ K * ‖N f‖ + ε * (‖f‖ + ‖δ‖)
  norm_adjoint_le {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V) (ht : t = 0) :
    ‖adjoint N' (D.fieldPath V)‖ ≤ K * ‖D.fieldPath V‖
  abs_inner_sub_le {V : ℝ → D.Slice → SpinorPair} {a : ℂ → EuclideanSpace ℂ (Fin d)}
    {f δ : SquarePaths (IntervalFunctions d α β)} (hV : IsTestField univ V)
    (ha : IsStripTest α β a) (hf : IsPlanePath a f) (hδ : IsPlanePath (wideOperator S m c a) δ) :
    let y := adjoint N' (D.fieldPath V)
    let L := D.fieldPath (pathHessian D.isLocalFrameOn u (-1) A φ V)
    |⟪L, N f⟫ - ⟪δ, y⟫| ≤ ‖y‖ * ‖δ‖ / 4 + t / 8 * (‖y‖ * ‖N f‖) + l V * ‖δ‖ / 8 +
      ε * ((v₀ V + ‖y‖ + l V) * (‖f‖ + ‖δ‖)) + γ * ((‖D.fieldPath V‖ + ‖L‖) * (‖f‖ + ‖δ‖))

variable {u : (y : D.Slice) → TangentSpace (𝓡 3) y} {v : ℝ → D.Slice → Fin 3 → ℝ}
  {Ω : Set (ℝ × D.Slice)} {σ P B : ℝ → D.Slice → ℍ[ℝ]} {r κ m₀ K : ℝ}
  {foot : ℝ × D.Slice → ℝ × D.Slice} {R : ℝ → D.Slice → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {f : ℂ → ℝ}
  {μ w : ℝ → D.Slice → ℝ} {W : Fin d → Set ℂ} {π : ℝ × D.Slice → ℂ}
  {L L' : ℝ × D.Slice → EuclideanSpace ℂ (Fin d) →L[ℝ] ℍ[ℝ]}
  {A C : ℂ → EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
  {S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
  {m c : Fin d → ℝ × ℝ →ᵇ ℝ} {K₁ : ℝ} {θ : ℂ → ℝ} {X : Type*} {𝓕 : Filter X} {ρ : X → ℝ}
  {A₀ φ : X → ℝ → D.Slice → ℍ[ℝ]}

/-- The norm of a function on the strip as a path. -/
private theorem norm_eq_stripMean {a : ℂ → EuclideanSpace ℂ (Fin d)}
    {f : SquarePaths (IntervalFunctions d α β)} (hf : IsPlanePath a f)
    (ha : AEStronglyMeasurable a) : ‖f‖ = stripMean (Icc α β) a := by
  rw [hf.norm_eq ha, stripMean_eq measurableSet_Icc]

/-- The norm of a part of a function. -/
private theorem stripMean_cutComponents {k : Fin d → ℂ → ℝ} (hk : ∀ i z, k i z ≠ 0 → z.re ∈ Icc α β)
    (y : ℂ → EuclideanSpace ℂ (Fin d)) :
    stripMean (Icc α β) (cutComponents k y) = planeMean (cutComponents k y) := by
  rw [stripMean, indicator_eq_self.2]
  intro z hz
  by_contra h4
  refine hz (PiLp.ext fun i => ?_)
  have h5 : k i z = 0 := by_contra fun h5 => h4 (hk i z h5)
  change k i z • y z i = 0
  rw [h5, zero_smul]

/-- A field as a function on the strip. -/
private theorem IsComodeFunction.isPlanePath_adjoint {ρ : ℝ} {k : Fin d → ℂ → ℝ}
    {N' : SquarePaths (IntervalFunctions d α β) →L[ℝ]
      SquarePaths (Completion (SmoothSection D.pairs))}
    (hαβ : α < β) {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V)
    {y : ℂ → EuclideanSpace ℂ (Fin d)}
    (hy : IsComodeFunction D.isLocalFrameOn u κ f σ r foot π L' W ρ V y)
    (hk : ∀ a, IsStripTest α β a → cutComponents k a ∈ componentTests W)
    (hky : MemLp (cutComponents k y) 2) (hkαβ : ∀ i z, k i z ≠ 0 → z.re ∈ Icc α β)
    (hN' : ∀ a f₀, IsStripTest α β a → IsPlanePath a f₀ →
      IsTestField univ (stripComode D.isLocalFrameOn u κ f σ r foot π L' ρ (cutComponents k a)) ∧
      N' f₀ = D.fieldPath
        (stripComode D.isLocalFrameOn u κ f σ r foot π L' ρ (cutComponents k a))) :
    IsPlanePath (cutComponents k y) (adjoint N' (D.fieldPath V)) := by
  refine isPlanePath_of_inner hαβ hky fun a f₀ ha hf₀ => ?_
  obtain ⟨h1, h2⟩ := hN' a f₀ ha hf₀
  rw [ContinuousLinearMap.adjoint_inner_left, h2, SliceDatum.inner_fieldPath hV h1,
    hy.integral_eq _ (hk a ha)]
  simp only [inner_cutComponents]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
  have h3 : cutComponents k a z = 0 := PiLp.ext fun i => by
    have h4 : k i z = 0 := by_contra fun h4 => hz (hkαβ i z h4)
    change k i z • a z i = 0
    rw [h4, zero_smul]
  rw [h3, inner_zero_right]

/-- The variations of both types intertwine the operators if their products are nearly equal. -/
private theorem IsStripLift.areIntertwining
    (h : IsStripLift D.isLocalFrameOn u v Ω σ P B r foot K W π L L' (fun _ => (-I) • .id ℝ _) A C)
    (hS : IsCurveSetting D.isLocalFrameOn u v Ω σ P B r foot R)
    (hΩ : ∀ p q : ℝ × D.Slice, ‖σ p.1 p.2‖ < r → ‖σ q.1 q.2‖ < r → foot p = foot q →
      p ∈ Ω → q ∈ Ω)
    (hσ : IsTransverseSection D.isLocalFrameOn u v σ) (hf : IsProfile κ f) (hκ : 0 < κ)
    (hw : HasBoundedDerivs D.frame w) (hwΩ : ∀ t y, 0 < w t y → (t, y) ∈ Ω)
    (hW : ∀ i t y, σ t y = 0 → π (t, y) ∈ W i → 5 ≤ w t y)
    {l : Fin d → ℝ → ℝ}
    (hk : IsStripWeight W α β θ l) (hαβ : α < β) {ρ : ℝ} (hρ : 1 ≤ ρ)
    {A₀ φ : ℝ → D.Slice → ℍ[ℝ]}
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × D.Slice => A₀ p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × D.Slice => φ p.1 p.2)
    {N N' : SquarePaths (IntervalFunctions d α β) →L[ℝ]
      SquarePaths (Completion (SmoothSection D.pairs))}
    (hN : ∀ a f₀, IsStripTest α β a → IsPlanePath a f₀ →
      N f₀ = D.fieldPath (stripMode D.isLocalFrameOn u v κ f σ r foot π L ρ
        (cutComponents (stripWeight θ l) a)) ∧
      N' f₀ = D.fieldPath (stripComode D.isLocalFrameOn u κ f σ r foot π L' ρ
        (cutComponents (stripWeight θ l) a))) {t K' ε' γ : ℝ}
    {v₀ l' : (ℝ → D.Slice → SpinorPair) → ℝ}
    (hlow : ∀ a, IsStripTest α β a → stripMean (Icc α β) a ≤
      K' * pathMean D.frame (stripMode D.isLocalFrameOn u v κ f σ r foot π L ρ
        (cutComponents (stripWeight θ l) a)) + ε' * graphMean S m c α β a)
    (hup : t = 0 → ∀ V y, IsTestField univ V →
      IsComodeFunction D.isLocalFrameOn u κ f σ r foot π L' W ρ V y →
        planeMean (cutComponents (stripWeight θ l) y) ≤ K' * pathMean D.frame V)
    (hP : ∀ V y a, IsTestField univ V →
      IsComodeFunction D.isLocalFrameOn u κ f σ r foot π L' W ρ V y → IsStripTest α β a →
      let N := stripMode D.isLocalFrameOn u v κ f σ r foot π L ρ (cutComponents (stripWeight θ l) a)
      let D₀ := stripMean (Icc α β) (wideOperator S m c a)
      let U := planeMean (cutComponents (stripWeight θ l) y)
      |(∫ p : ℝ × D.Slice, ⟪pathHessian D.isLocalFrameOn u (-1) A₀ φ V p.1 p.2, N p.1 p.2⟫
            ∂(volume.prod (frameVolume D.frame))) -
          ∫ z, ⟪cutComponents (stripWeight θ l) y z, wideOperator S m c a z⟫| ≤
        U * D₀ / 4 + t / 8 * (U * pathMean D.frame N) + l' V * D₀ / 8 +
          ε' * ((v₀ V + U + l' V) * graphMean S m c α β a) +
          γ * ((pathMean D.frame V +
            pathMean D.frame (pathHessian D.isLocalFrameOn u (-1) A₀ φ V)) *
              graphMean S m c α β a)) :
    AreIntertwining u S m c A₀ φ N N' t K' ε' γ v₀ l' := by
  obtain ⟨C₁, -, h1⟩ := h.exists_pathMean_le hS hΩ hσ hf hκ
  have hkαβ (i : Fin d) (z : ℂ) (hz : stripWeight θ l i z ≠ 0) : z.re ∈ Icc α β :=
    hk.mem_Icc i _ (right_ne_zero_of_mul hz)
  obtain ⟨b, hb0, hb⟩ := hk.exists_abs_le
  have hkb (i : Fin d) (z : ℂ) : |stripWeight θ l i z| ≤ b :=
    hk.abs_cutoff_mul_le (hb i z.re).1 z
  have hkc (i : Fin d) : Continuous (stripWeight θ l i) :=
    hk.contDiff_cutoff.continuous.mul ((hk.contDiff i).continuous.comp Complex.continuous_re)
  have hNa (a : ℂ → EuclideanSpace ℂ (Fin d)) (ha : IsStripTest α β a) :=
    h1 ρ _ hρ (hk.cutComponents_mem ha)
  have hδm {a : ℂ → EuclideanSpace ℂ (Fin d)} (ha : IsStripTest α β a) :
      AEStronglyMeasurable (wideOperator S m c a) :=
    ((ha.memLp_value S m c 1).ae_eq (.of_forall fun z => by simp only [one_smul, wideOperator])).1
  -- fields as functions on the strip
  have hy {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V) : ∃ y,
      IsComodeFunction D.isLocalFrameOn u κ f σ r foot π L' W ρ V y ∧
        MemLp (cutComponents (stripWeight θ l) y) 2 ∧
        IsPlanePath (cutComponents (stripWeight θ l) y) (adjoint N' (D.fieldPath V)) ∧
        ‖adjoint N' (D.fieldPath V)‖ = planeMean (cutComponents (stripWeight θ l) y) := by
    refine (h.exists_isComodeFunction hS hΩ hσ hf hκ hw hwΩ
      (fun i t y h0 hi => by linarith [hW i t y h0 hi]) hρ hV).imp fun y hy => ?_
    have h2 : MemLp (cutComponents (stripWeight θ l) y) 2 :=
      memLp_cutComponents (fun i => (hkc i).measurable) hb0 hkb hy.memLp
    have h3 := hy.isPlanePath_adjoint hαβ hV (fun a => hk.cutComponents_mem) h2 hkαβ
      fun a f₀ ha hf₀ => ⟨(hNa a ha _ (.inr rfl)).1, (hN a f₀ ha hf₀).2⟩
    exact ⟨hy, h2, h3, (norm_eq_stripMean h3 h2.1).trans (stripMean_cutComponents hkαβ y)⟩
  refine ⟨fun {a f₀ δ} ha hf₀ hδ => ?_, fun {V} hV ht0 => ?_, fun {V a f₀ δ} hV ha hf₀ hδ => ?_⟩
  · have h2 := hlow a ha
    rwa [graphMean, ← norm_eq_stripMean hf₀ ha.contDiff.continuous.aestronglyMeasurable,
      ← norm_eq_stripMean hδ (hδm ha), ← SliceDatum.norm_fieldPath (hNa a ha _ (.inl rfl)).1,
      ← (hN a f₀ ha hf₀).1] at h2
  · refine (hy hV).elim fun y hy => ?_
    rw [hy.2.2.2, SliceDatum.norm_fieldPath hV]
    exact hup ht0 V y hV hy.1
  · refine (hy hV).elim fun y hy => ?_
    have h5 := hP V y a hV hy.1 ha
    have h6 := (IsTestField.pathHessian (he := D.isLocalFrameOn) hS.contMDiff_field
      hS.field_ne_zero hA hφ hV (-1))
    have h7 := (hNa a ha _ (.inl rfl)).1
    have h8 : ⟪δ, adjoint N' (D.fieldPath V)⟫ =
        ∫ z, ⟪cutComponents (stripWeight θ l) y z, wideOperator S m c a z⟫ := by
      rw [real_inner_comm, hy.2.2.1.inner_eq hδ hy.2.1.1 (hδm ha)]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
      have h9 : cutComponents (stripWeight θ l) y z = 0 := PiLp.ext fun i => by
        have h9 : stripWeight θ l i z = 0 := by_contra fun h9 => hz (hkαβ i z h9)
        change stripWeight θ l i z • y z i = 0
        rw [h9, zero_smul]
      rw [h9, inner_zero_left]
    intro y' L₀
    rw [(hN a f₀ ha hf₀).1, h8, SliceDatum.inner_fieldPath h6 h7, SliceDatum.norm_fieldPath h6,
      SliceDatum.norm_fieldPath h7, SliceDatum.norm_fieldPath hV, hy.2.2.2,
      norm_eq_stripMean hf₀ ha.contDiff.continuous.aestronglyMeasurable,
      norm_eq_stripMean hδ (hδm ha)]
    exact h5

/-- **The variations of both types nearly intertwine the operators**, if the coupling is fine. The
first bounds are those of the product formula `eventually_abs_integral_sub_le`. The last ones are
for the variations of both types. -/
theorem IsStripLift.eventually_areIntertwining
    (h : IsStripLift D.isLocalFrameOn u v Ω σ P B r foot K W π L L' (fun _ => (-I) • .id ℝ _) A C)
    (hS : IsCurveSetting D.isLocalFrameOn u v Ω σ P B r foot R)
    (hΩ : ∀ p q : ℝ × D.Slice, ‖σ p.1 p.2‖ < r → ‖σ q.1 q.2‖ < r → foot p = foot q →
      p ∈ Ω → q ∈ Ω)
    (hσ : IsTransverseSection D.isLocalFrameOn u v σ) (hf : IsProfile κ f) (hκ : 0 < κ)
    (hμ : HasBoundedDerivs D.frame μ) (hm : 0 < m₀) (hμm : ∀ t y, m₀ ≤ μ t y)
    (hμσ : ∃ M, ∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2)
    (hw : HasBoundedDerivs D.frame w) (hwΩ : ∀ t y, 0 < w t y → (t, y) ∈ Ω)
    (hW : ∀ i t y, σ t y = 0 → π (t, y) ∈ W i → 5 ≤ w t y)
    (hn : IsNearWide S m c K₁ W A C) (hK₁ : 1 ≤ K₁) {Q : StripStrength d} {t : ℝ}
    (ht : t ∈ Icc 0 1) (hk : IsStripWeight W α β θ (Q.strength t)) (hαβ : α < β)
    (hθ : ∀ z : ℂ, z.re ∉ Icc Q.collar (1 - Q.collar) → θ z = 1) {r₁ ε : ℝ} (hε : 0 < ε)
    (hQ : IsFineCoupling S m c α β θ Q K₁ r₁ ε)
    (h𝓕 : TendstoVortices D.isLocalFrameOn u v Ω σ P B κ f μ 𝓕 ρ A₀ φ)
    (hpage : ∀ᶠ x in 𝓕, ∀ b ∈ componentTests W, StripStrength.zoneBound * planeMean b ≤
      Q.collar * Q.page / 16 *
        pathMean D.frame (stripMode D.isLocalFrameOn u v κ f σ r foot π L (ρ x) b))
    (hfall : ∀ γ > 0, ∀ᶠ x in 𝓕, ∀ b ∈ componentTests W,
      StripStrength.zoneBound *
        planeMean (cutComponents (fun i z => (Q.fallZone i).indicator 1 z.re) b) ≤
      Q.fall * Q.ray / 16 *
        pathMean D.frame (stripMode D.isLocalFrameOn u v κ f σ r foot π L (ρ x) b) +
        γ * planeMean b) {v₀ l : X → (ℝ → D.Slice → SpinorPair) → ℝ} (hl : ∀ x V, 0 ≤ l x V)
    (hv₀ : ∀ x V, 0 ≤ v₀ x V)
    (hslow : ∀ γ > 0, ∀ᶠ x in 𝓕, ∀ V y, IsTestField univ V →
      IsComodeFunction D.isLocalFrameOn u κ f σ r foot π L' W (ρ x) V y →
      StripStrength.zoneBound / Q.slow * Q.endStrength t *
        planeMean (cutComponents (fun i z => (Q.slowZone i).indicator 1 z.re) y) * r₁ ≤
      (l x V + planeMean (cutComponents (stripWeight θ (Q.strength t)) y)) / 16 +
        γ * (pathMean D.frame V +
          pathMean D.frame (pathHessian D.isLocalFrameOn u (-1) (A₀ x) (φ x) V)))
    (hcut : ∀ γ > 0, ∀ᶠ x in 𝓕, ∀ V y a, IsTestField univ V →
      IsComodeFunction D.isLocalFrameOn u κ f σ r foot π L' W (ρ x) V y → IsStripTest α β a →
      |∫ z, ⟪y z, fderiv ℝ θ z I • cutComponents (fun i z => Q.strength t i z.re) a z -
          I • fderiv ℝ θ z 1 • cutComponents (fun i z => Q.strength t i z.re) a z⟫| ≤
        (ε * v₀ x V + γ * pathMean D.frame V) * graphMean S m c α β a) {K' ε' γ : ℝ} (hγ : 0 < γ)
    (hε' : 3 * ε ≤ ε') {N₁ N₂ : ℝ} (hN₁ : Q.page⁻¹ * N₁ ≤ K') (hN₂ : N₂ ≤ K')
    (hlow : ∀ᶠ x in 𝓕, ∀ b ∈ componentTests W, planeMean b ≤
      N₁ * pathMean D.frame (stripMode D.isLocalFrameOn u v κ f σ r foot π L (ρ x) b))
    (hup : t = 0 → ∀ᶠ x in 𝓕, ∀ V y, IsTestField univ V →
      IsComodeFunction D.isLocalFrameOn u κ f σ r foot π L' W (ρ x) V y →
        planeMean (cutComponents (stripWeight θ (Q.strength t)) y) ≤ N₂ * pathMean D.frame V)
    {N N' : X → SquarePaths (IntervalFunctions d α β) →L[ℝ]
      SquarePaths (Completion (SmoothSection D.pairs))}
    (hN : ∀ᶠ x in 𝓕, ∀ a f₀, IsStripTest α β a → IsPlanePath a f₀ →
      N x f₀ = D.fieldPath (stripMode D.isLocalFrameOn u v κ f σ r foot π L (ρ x)
        (cutComponents (stripWeight θ (Q.strength t)) a)) ∧
      N' x f₀ = D.fieldPath (stripComode D.isLocalFrameOn u κ f σ r foot π L' (ρ x)
        (cutComponents (stripWeight θ (Q.strength t)) a))) :
    ∀ᶠ x in 𝓕, AreIntertwining u S m c (A₀ x) (φ x) (N x) (N' x) t K' ε' γ (v₀ x) (l x) := by
  have hpa := Q.page_pos
  filter_upwards [h.eventually_abs_integral_sub_le hS hΩ hσ hf hκ hμ hm hμm hμσ hw hwΩ hW hn
    (zero_le_one.trans hK₁) ht hk hθ hε hQ h𝓕 hpage hfall hl hv₀ hslow hcut hγ,
    h𝓕.tendsto.eventually_ge_atTop 1, h𝓕.contMDiff, hlow, hN, eventually_imp_distrib_left.2 hup]
    with x hP hρ hA hlow hN hup
  refine h.areIntertwining hS hΩ hσ hf hκ hw hwΩ hW hk hαβ hρ hA.1 hA.2 hN (fun a ha => ?_)
    (fun ht0 V y hV hy => ?_) fun V y a hV hy ha => ?_
  · have h2 := hQ.stripMean_le hK₁ ht hk ha
    have h3 := mul_le_mul_of_nonneg_left (hlow _ (hk.cutComponents_mem ha)) (inv_nonneg.2 hpa.le)
    have h4 := mul_le_mul_of_nonneg_right hN₁ (pathMean_nonneg (e := D.frame)
      (stripMode D.isLocalFrameOn u v κ f σ r foot π L (ρ x)
        (cutComponents (stripWeight θ (Q.strength t)) a)))
    have h5 := mul_le_mul_of_nonneg_right (by linarith : 2 * ε ≤ ε') (graphMean_nonneg S m c α β a)
    linarith
  · exact (hup ht0 V y hV hy).trans (mul_le_mul_of_nonneg_right hN₂ (pathMean_nonneg V))
  · refine (hP V y a hV hy ha).trans (add_le_add_left (add_le_add_right
      (mul_le_mul_of_nonneg_right hε' ?_) _) _)
    exact mul_nonneg (add_nonneg (add_nonneg (hv₀ x V) (planeMean_nonneg _)) (hl x V))
      (graphMean_nonneg S m c α β a)

end SeibergWitten.VortexSurface
