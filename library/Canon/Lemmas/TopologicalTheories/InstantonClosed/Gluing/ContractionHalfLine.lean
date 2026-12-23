/-
The half-line at a broken exceptional solution from glued points and their phase.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.BrokenHalfLine
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionEndLines

/-!
# The half-line at a broken exceptional solution from glued points

Let glued points of a moduli space of a contraction be the transforms to the temporal gauge, each
in the frames of its parameter, of paths near the spliced paths of an exceptional solution broken
against a trajectory, which approach the trajectory in `C¹` on moved windows and whose corrections
move slowly there.  Outside the window of the contraction the field is that of the trajectories,
so at the points on a moved window it defines a phase, which grows along them.  So, given for this
phase the uniqueness along sequences near the broken solution and the sign along the curves, they
are a half-line as asked for in `exists_brokenHalfLines`.

* `FarTopology.InstantonClosed.exists_contractionHalfLine_before_of_points`,
  `FarTopology.InstantonClosed.exists_contractionHalfLine_after_of_points`: the half-lines.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  [MeasurableSpace M] [BorelSpace M] {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {H : Homotopy P π P' π'} {K : Homotopy P' π' P π} {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ}
  {F : ℝ → ℝ → OrientedFrame o} {d : OrientationData P π}
  {a z : IrreducibleCriticalClass P π}
  {G : parametrisedModuli H K T c F d a z → ℝ → parametrisedModuli H K T c F d a z} {σ : ℤ}
  {R₀ δ τ₁ L₀ : ℝ} {E : ℝ → parametrisedModuli H K T c F d a z}
  {Q : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])} {B : ℝ → ℝ → Form M} {γ u : ℝ → ℝ → M → ℍ[ℝ]} {ρ : ℝ → ℝ}

/-- **The half-line before, from glued points**: a trajectory, then an exceptional solution. -/
theorem exists_contractionHalfLine_before_of_points
    (hFT : ∀ r t, R₀ ≤ |t| → F r t = e) {b : IrreducibleCriticalClass P π} (hab : a ≠ b)
    {x : ℝ × (ℝ → Form M)} {A : ℝ → Form M} {h : M → ℍ[ℝ]}
    (hA : (A, h) ∈ indexOneTrajectories d a b) (hδ : 0 < δ) (hEc : ContinuousOn E (Ici τ₁))
    (hQ : ∀ τ t i y, Q τ (t, y) i = preglue (gaugeTransform e h (d.rep b)) A
      (fun r => gaugeTransform (F x.1 r) h (x.2 r)) τ (t + τ) i y)
    (hQ' : ∀ τ Δ q, ‖Q (τ + Δ) q - Q τ q‖ ≤ L₀ * |Δ|)
    (hE : ∀ τ, τ₁ ≤ τ → ∀ t y i,
      (E τ).1.2 (t, y) i = gaugeTransform (F (E τ).1.1 t) (u τ t) (B τ t) i y)
    (hu : ∀ τ, τ₁ ≤ τ → IsSmoothFamily (γ τ) ∧ (∀ t y, (γ τ t y).re = 0) ∧
      IsSmoothFamily (u τ) ∧ (∀ t, u τ t ∈ gaugeGroup M) ∧
      (∀ t y, HasDerivAt (fun r => u τ r y) (-γ τ t y * u τ t y) t) ∧
      (∀ y, Tendsto (fun t => u τ t y) atBot (𝓝 1)) ∧
      ∀ i y, Tendsto (fun t => e.deriv i (u τ t) y) atBot (𝓝 0))
    (hγ : ∀ᶠ τ in atTop, ∀ t y, ‖γ τ t y‖ ≤ ρ τ * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (γ τ t) y‖ ≤ ρ τ * Real.exp (-δ * |t|))
    (hρ : Tendsto ρ atTop (𝓝 0))
    (hγc : ∀ τ ∈ Ici τ₁, ∀ ε > 0, ∀ᶠ τ' in 𝓝[Ici τ₁] τ, ∀ t y,
      ‖γ τ' t y - γ τ t y‖ ≤ ε * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (γ τ' t) y - e.deriv i (γ τ t) y‖ ≤ ε * Real.exp (-δ * |t|))
    (hB : ∀ τ, τ₁ ≤ τ → IsSmoothPath (B τ) ∧ ∀ t, IsConnection (B τ t))
    (hBc : ∀ τ ∈ Ici τ₁, ∀ t, ∀ ε > 0, ∀ᶠ τ' in 𝓝[Ici τ₁] τ, ∀ i y,
      ‖B τ' t i y - B τ t i y‖ ≤ ε ∧
      ∀ k, ‖e.deriv k (B τ' t i) y - e.deriv k (B τ t i) y‖ ≤ ε)
    (hBA : ∀ R, ∀ ε > 0, ∀ᶠ τ in atTop, ∀ s ∈ Icc (-R) R, ∀ i y,
      ‖B τ (-2 * τ + s) i y - A s i y‖ ≤ ε ∧
      ∀ k, ‖e.deriv k (B τ (-2 * τ + s) i) y - e.deriv k (A s i) y‖ ≤ ε)
    (hEQ : ∀ ε > 0, ∀ᶠ τ in atTop, ∀ q, ‖(E τ).1.2 q - Q τ q‖ ≤ ε)
    (hl : Tendsto (fun τ => (E τ).1.1) atTop (𝓝 x.1))
    (hw : ∀ R, ∀ ε > 0, ∀ᶠ τ in atTop, ∀ Δ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-R) R, ∀ y,
      ‖((E (τ + Δ)).1.2 (-2 * τ + s, y) - Q (τ + Δ) (-2 * τ + s, y)) -
        ((E τ).1.2 (-2 * τ + s, y) - Q τ (-2 * τ + s, y))‖ ≤ ε * Δ)
    (hphase : ∀ (χ : ℝ → ℝ) (R : ℝ) (V : ℝ → ℝ → Form M) (τ₂ : ℝ), τ₁ ≤ τ₂ → ContDiff ℝ ∞ χ →
      (∀ s, 0 ≤ χ s) → (∀ s, R < |s| → χ s = 0) →
      0 < ∫ s, χ s * l2Inner e (vectorField P π (A s)) (vectorField P π (A s)) →
      (∀ τ i, Continuous fun q : ℝ × M => V τ q.1 i q.2) →
      (∀ τ, τ₂ ≤ τ → ∀ t, R₀ ≤ |t| → V τ t = vectorField P π (pathForm (E τ).1.2 t)) →
      ((∀ᶠ τ in atTop, ∀ᶠ τ' in 𝓝[>] τ,
          neckPhase e χ (-2) V τ (E τ).1.2 < neckPhase e χ (-2) V τ (E τ').1.2) →
        ∀ᶠ τ in atTop, ∃ q, HasDerivAt (fun r => neckPhase e χ (-2) V τ (G (E τ) r).1.2) q 0 ∧
          (σ = 1 ∧ 0 < q ∨ σ = -1 ∧ q < 0)) ∧
      ∀ (v : ℕ → parametrisedModuli H K T c F d a z) (S S' : ℕ → ℝ) (r : ℝ),
        Tendsto (fun n => (v n).1.1) atTop (𝓝 x.1) → Tendsto S atTop atTop →
        (∀ ε > 0, ∀ᶠ n in atTop, ∀ q, ‖(v n).1.2 q - Q (S n) q‖ ≤ ε) →
        Tendsto S' atTop atTop →
        (∀ j k, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i y, ‖e.iteratedDeriv k
          (formVelocity^[j] (fun t i y => (v n).1.2 (t, y) i) t i) y -
            e.iteratedDeriv k (formVelocity^[j] (fun q => preglue (gaugeTransform e h (d.rep b))
              (fun q => A (q + r)) (fun q => gaugeTransform (F x.1 q) h (x.2 q))
              (S' n) (q + S' n)) t i) y‖ ≤ ε) →
        ∃ ε₀ > 0, ∀ᶠ n in atTop, ∀ τ, τ₂ ≤ τ → |τ - S n| ≤ 1 →
          (∀ q, ‖(v n).1.2 q - (E τ).1.2 q‖ ≤ ε₀) →
          neckPhase e χ (-2) V τ (v n).1.2 = neckPhase e χ (-2) V τ (E τ).1.2 → v n = E τ) :
    ∃ (E : ℝ → parametrisedModuli H K T c F d a z) (Q : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ]))
      (φ : ℝ → parametrisedModuli H K T c F d a z → ℝ) (τ₀ : ℝ) (A' : ℝ → Form M) (h : M → ℍ[ℝ]),
      (A', h) ∈ indexOneTrajectories d a b ∧ translationOrbit A' = translationOrbit A ∧
      ContinuousOn E (Ici τ₀) ∧
      (∀ τ t i y, Q τ (t, y) i = preglue (gaugeTransform e h (d.rep b)) A'
        (fun r => gaugeTransform (F x.1 r) h (x.2 r)) τ (t + τ) i y) ∧
      (∀ ε > 0, ∀ᶠ τ in atTop, ∀ q, ‖(E τ).1.2 q - Q τ q‖ ≤ ε) ∧
      Tendsto (fun τ => (E τ).1.1) atTop (𝓝 x.1) ∧
      (∃ η > 0, ∃ τ₂, ∀ τ, τ₂ ≤ τ → ∀ τ', τ < τ' → τ' ≤ τ + η → E τ ≠ E τ') ∧
      (∀ (v : ℕ → parametrisedModuli H K T c F d a z) (S S' : ℕ → ℝ) (r : ℝ),
        Tendsto (fun n => (v n).1.1) atTop (𝓝 x.1) → Tendsto S atTop atTop →
        (∀ ε > 0, ∀ᶠ n in atTop, ∀ q, ‖(v n).1.2 q - Q (S n) q‖ ≤ ε) →
        Tendsto S' atTop atTop →
        (∀ j k, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i y, ‖e.iteratedDeriv k
          (formVelocity^[j] (fun t i y => (v n).1.2 (t, y) i) t i) y -
            e.iteratedDeriv k (formVelocity^[j] (fun q => preglue (gaugeTransform e h (d.rep b))
              (fun q => A' (q + r)) (fun q => gaugeTransform (F x.1 q) h (x.2 q))
              (S' n) (q + S' n)) t i) y‖ ≤ ε) →
        ∀ τ, ∀ᶠ n in atTop, v n ∈ E '' Ioi τ) ∧
      (∀ᶠ τ in atTop, ∀ᶠ τ' in 𝓝[>] τ, φ τ (E τ) < φ τ (E τ')) ∧
      ∀ᶠ τ in atTop, ∃ q, HasDerivAt (fun r => φ τ (G (E τ) r)) q 0 ∧
        (σ = 1 ∧ 0 < q ∨ σ = -1 ∧ q < 0) := by
  have hne : d.rep a ≠ gaugeTransform e h (d.rep b) := fun heq =>
    hab (eq_of_gaugeTransform_rep_eq d hA.1 heq.symm).symm
  obtain ⟨χ, R, hχ, hχ0, hχs, hpos⟩ := exists_window_pos P π hA.2.1 hne
  obtain ⟨V, τ₂, C, hτ₂, hC, hV, hVK, hVT, hVv, hVeq⟩ := exists_phaseField (κ := -2) (R := R) P π
    hδ hu hγ hρ hγc hB hBc hA.2.1.2.1 hA.2.1.1 (hBA R)
  have hVE : ∀ τ, τ₂ ≤ τ → ∀ t, R₀ ≤ |t| → V τ t = vectorField P π (pathForm (E τ).1.2 t) :=
    fun τ hτ t ht => by
      rw [hVeq τ hτ]
      refine congrArg _ (funext fun i => funext fun y => ?_)
      show _ = (E τ).1.2 (t, y) i
      rw [hE τ (hτ₂.trans hτ), hFT _ t ht]
  obtain ⟨hshort, hdir, hsurj⟩ := exists_ne_and_mem_image_of_neckPhase (η₁ := 1)
    (r := fun y : parametrisedModuli H K T c F d a z => y.1.2)
    (hr := continuous_snd.comp continuous_subtype_val) hχ.continuous hχs
    (by norm_num : (-2 : ℝ) ≠ 0) hV hVK hC hVT hVv
    (hasDerivAt_apply_of_deriv_eq hA.2.1.2.1 hA.2.1.2.2.1)
    (continuous_vectorField_path P π hA.2.1.2.1 hA.2.1.1) hpos one_pos
    (eventually_spliced_window_left 1 R hQ) hQ' (hEc.mono (Ici_subset_Ici.2 hτ₂)) hEQ (hw R)
  obtain ⟨hsgn, huniq⟩ := hphase χ R V τ₂ hτ₂ hχ hχ0 hχs hpos hV hVE
  exact ⟨E, Q, fun τ y => neckPhase e χ (-2) V τ y.1.2, τ₁, A, h, hA, rfl, hEc, hQ, hEQ, hl,
    hshort, fun v S S' r hv hS hnear hS' hj => hsurj v S hS hnear
      (huniq v S S' r hv hS hnear hS' hj),
    hdir, hsgn hdir⟩

/-- **The half-line after, from glued points**: an exceptional solution, then a trajectory. -/
theorem exists_contractionHalfLine_after_of_points
    (hFT : ∀ r t, R₀ ≤ |t| → F r t = e) {b : IrreducibleCriticalClass P π} (hbz : b ≠ z)
    {x : ℝ × (ℝ → Form M)} {A : ℝ → Form M} {h g : M → ℍ[ℝ]}
    (hA : (A, h) ∈ indexOneTrajectories d b z) (hg : g ∈ gaugeGroup M)
    (hx : IsPathSolution e (F x.1) (contractionGradient H K T c x.1) (d.rep a)
      (gaugeTransform e g (d.rep b)) x.2)
    (hδ : 0 < δ) (hEc : ContinuousOn E (Ici τ₁))
    (hQ : ∀ τ t i y, Q τ (t, y) i = preglue (gaugeTransform e g (d.rep b)) x.2
      (fun r => gaugeTransform e g (A r)) τ (t - τ) i y)
    (hQ' : ∀ τ Δ q, ‖Q (τ + Δ) q - Q τ q‖ ≤ L₀ * |Δ|)
    (hE : ∀ τ, τ₁ ≤ τ → ∀ t y i,
      (E τ).1.2 (t, y) i = gaugeTransform (F (E τ).1.1 t) (u τ t) (B τ t) i y)
    (hu : ∀ τ, τ₁ ≤ τ → IsSmoothFamily (γ τ) ∧ (∀ t y, (γ τ t y).re = 0) ∧
      IsSmoothFamily (u τ) ∧ (∀ t, u τ t ∈ gaugeGroup M) ∧
      (∀ t y, HasDerivAt (fun r => u τ r y) (-γ τ t y * u τ t y) t) ∧
      (∀ y, Tendsto (fun t => u τ t y) atBot (𝓝 1)) ∧
      ∀ i y, Tendsto (fun t => e.deriv i (u τ t) y) atBot (𝓝 0))
    (hγ : ∀ᶠ τ in atTop, ∀ t y, ‖γ τ t y‖ ≤ ρ τ * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (γ τ t) y‖ ≤ ρ τ * Real.exp (-δ * |t|))
    (hρ : Tendsto ρ atTop (𝓝 0))
    (hγc : ∀ τ ∈ Ici τ₁, ∀ ε > 0, ∀ᶠ τ' in 𝓝[Ici τ₁] τ, ∀ t y,
      ‖γ τ' t y - γ τ t y‖ ≤ ε * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (γ τ' t) y - e.deriv i (γ τ t) y‖ ≤ ε * Real.exp (-δ * |t|))
    (hB : ∀ τ, τ₁ ≤ τ → IsSmoothPath (B τ) ∧ ∀ t, IsConnection (B τ t))
    (hBc : ∀ τ ∈ Ici τ₁, ∀ t, ∀ ε > 0, ∀ᶠ τ' in 𝓝[Ici τ₁] τ, ∀ i y,
      ‖B τ' t i y - B τ t i y‖ ≤ ε ∧
      ∀ k, ‖e.deriv k (B τ' t i) y - e.deriv k (B τ t i) y‖ ≤ ε)
    (hBA : ∀ R, ∀ ε > 0, ∀ᶠ τ in atTop, ∀ s ∈ Icc (-R) R, ∀ i y,
      ‖B τ (2 * τ + s) i y - gaugeTransform e g (A s) i y‖ ≤ ε ∧
      ∀ k, ‖e.deriv k (B τ (2 * τ + s) i) y - e.deriv k (gaugeTransform e g (A s) i) y‖ ≤ ε)
    (hEQ : ∀ ε > 0, ∀ᶠ τ in atTop, ∀ q, ‖(E τ).1.2 q - Q τ q‖ ≤ ε)
    (hl : Tendsto (fun τ => (E τ).1.1) atTop (𝓝 x.1))
    (hw : ∀ R, ∀ ε > 0, ∀ᶠ τ in atTop, ∀ Δ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-R) R, ∀ y,
      ‖((E (τ + Δ)).1.2 (2 * τ + s, y) - Q (τ + Δ) (2 * τ + s, y)) -
        ((E τ).1.2 (2 * τ + s, y) - Q τ (2 * τ + s, y))‖ ≤ ε * Δ)
    (hphase : ∀ (χ : ℝ → ℝ) (R : ℝ) (V : ℝ → ℝ → Form M) (τ₂ : ℝ), τ₁ ≤ τ₂ → ContDiff ℝ ∞ χ →
      (∀ s, 0 ≤ χ s) → (∀ s, R < |s| → χ s = 0) →
      0 < ∫ s, χ s * l2Inner e (vectorField P π (gaugeTransform e g (A s)))
        (vectorField P π (gaugeTransform e g (A s))) →
      (∀ τ i, Continuous fun q : ℝ × M => V τ q.1 i q.2) →
      (∀ τ, τ₂ ≤ τ → ∀ t, R₀ ≤ |t| → V τ t = vectorField P π (pathForm (E τ).1.2 t)) →
      ((∀ᶠ τ in atTop, ∀ᶠ τ' in 𝓝[>] τ,
          neckPhase e χ 2 V τ (E τ).1.2 < neckPhase e χ 2 V τ (E τ').1.2) →
        ∀ᶠ τ in atTop, ∃ q, HasDerivAt (fun r => neckPhase e χ 2 V τ (G (E τ) r).1.2) q 0 ∧
          (σ = 1 ∧ 0 < q ∨ σ = -1 ∧ q < 0)) ∧
      ∀ (v : ℕ → parametrisedModuli H K T c F d a z) (S S' : ℕ → ℝ) (r : ℝ),
        Tendsto (fun n => (v n).1.1) atTop (𝓝 x.1) → Tendsto S atTop atTop →
        (∀ ε > 0, ∀ᶠ n in atTop, ∀ q, ‖(v n).1.2 q - Q (S n) q‖ ≤ ε) →
        Tendsto S' atTop atTop →
        (∀ j k, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i y, ‖e.iteratedDeriv k
          (formVelocity^[j] (fun t i y => (v n).1.2 (t, y) i) t i) y -
            e.iteratedDeriv k (formVelocity^[j] (fun q => preglue (gaugeTransform e g (d.rep b))
              x.2 (fun q => gaugeTransform e g (A (q + r))) (S' n) (q - S' n)) t i) y‖ ≤ ε) →
        ∃ ε₀ > 0, ∀ᶠ n in atTop, ∀ τ, τ₂ ≤ τ → |τ - S n| ≤ 1 →
          (∀ q, ‖(v n).1.2 q - (E τ).1.2 q‖ ≤ ε₀) →
          neckPhase e χ 2 V τ (v n).1.2 = neckPhase e χ 2 V τ (E τ).1.2 → v n = E τ) :
    ∃ (E : ℝ → parametrisedModuli H K T c F d a z) (Q : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ]))
      (φ : ℝ → parametrisedModuli H K T c F d a z → ℝ) (τ₀ : ℝ) (A' : ℝ → Form M)
      (h g : M → ℍ[ℝ]),
      (A', h) ∈ indexOneTrajectories d b z ∧ translationOrbit A' = translationOrbit A ∧
      g ∈ gaugeGroup M ∧
      IsPathSolution e (F x.1) (contractionGradient H K T c x.1) (d.rep a)
        (gaugeTransform e g (d.rep b)) x.2 ∧
      ContinuousOn E (Ici τ₀) ∧
      (∀ τ t i y, Q τ (t, y) i = preglue (gaugeTransform e g (d.rep b)) x.2
        (fun r => gaugeTransform e g (A' r)) τ (t - τ) i y) ∧
      (∀ ε > 0, ∀ᶠ τ in atTop, ∀ q, ‖(E τ).1.2 q - Q τ q‖ ≤ ε) ∧
      Tendsto (fun τ => (E τ).1.1) atTop (𝓝 x.1) ∧
      (∃ η > 0, ∃ τ₂, ∀ τ, τ₂ ≤ τ → ∀ τ', τ < τ' → τ' ≤ τ + η → E τ ≠ E τ') ∧
      (∀ (v : ℕ → parametrisedModuli H K T c F d a z) (S S' : ℕ → ℝ) (r : ℝ),
        Tendsto (fun n => (v n).1.1) atTop (𝓝 x.1) → Tendsto S atTop atTop →
        (∀ ε > 0, ∀ᶠ n in atTop, ∀ q, ‖(v n).1.2 q - Q (S n) q‖ ≤ ε) →
        Tendsto S' atTop atTop →
        (∀ j k, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i y, ‖e.iteratedDeriv k
          (formVelocity^[j] (fun t i y => (v n).1.2 (t, y) i) t i) y -
            e.iteratedDeriv k (formVelocity^[j] (fun q => preglue (gaugeTransform e g (d.rep b))
              x.2 (fun q => gaugeTransform e g (A' (q + r))) (S' n) (q - S' n)) t i) y‖ ≤ ε) →
        ∀ τ, ∀ᶠ n in atTop, v n ∈ E '' Ioi τ) ∧
      (∀ᶠ τ in atTop, ∀ᶠ τ' in 𝓝[>] τ, φ τ (E τ) < φ τ (E τ')) ∧
      ∀ᶠ τ in atTop, ∃ q, HasDerivAt (fun r => φ τ (G (E τ) r)) q 0 ∧
        (σ = 1 ∧ 0 < q ∨ σ = -1 ∧ q < 0) := by
  have hb := isConnection_rep d b
  have hA₂ := isFlowLine_gaugeTransform hg hb
    (isConnection_gaugeTransform e hA.1 (isConnection_rep d z)) hA.2.1
  have hne : gaugeTransform e g (d.rep b) ≠
      gaugeTransform e g (gaugeTransform e h (d.rep z)) := fun heq => by
    rw [← gaugeTransform_mul e hA.1 hg] at heq
    exact hbz (eq_of_gauge_reps_eq d hg (mul_mem_gaugeGroup hA.1 hg) heq)
  obtain ⟨χ, R, hχ, hχ0, hχs, hpos⟩ := exists_window_pos P π hA₂ hne
  have hc₂ := continuous_vectorField_path P π hA₂.2.1 hA₂.1
  obtain ⟨V, τ₂, C, hτ₂, hC, hV, hVK, hVT, hVv, hVeq⟩ := exists_phaseField (κ := 2) (R := R) P π
    hδ hu hγ hρ hγc hB hBc hA₂.2.1 hA₂.1 (hBA R)
  have hVE : ∀ τ, τ₂ ≤ τ → ∀ t, R₀ ≤ |t| → V τ t = vectorField P π (pathForm (E τ).1.2 t) :=
    fun τ hτ t ht => by
      rw [hVeq τ hτ]
      refine congrArg _ (funext fun i => funext fun y => ?_)
      show _ = (E τ).1.2 (t, y) i
      rw [hE τ (hτ₂.trans hτ), hFT _ t ht]
  obtain ⟨hshort, hdir, hsurj⟩ := exists_ne_and_mem_image_of_neckPhase (η₁ := 1)
    (r := fun y : parametrisedModuli H K T c F d a z => y.1.2)
    (hr := continuous_snd.comp continuous_subtype_val) hχ.continuous hχs
    (two_ne_zero : (2 : ℝ) ≠ 0) hV hVK hC hVT hVv (hasDerivAt_apply_of_deriv_eq hA₂.2.1 hA₂.2.2.1)
    hc₂ hpos one_pos
    (eventually_spliced_window_right 1 R hQ) hQ' (hEc.mono (Ici_subset_Ici.2 hτ₂)) hEQ (hw R)
  obtain ⟨hsgn, huniq⟩ := hphase χ R V τ₂ hτ₂ hχ hχ0 hχs hpos hV hVE
  exact ⟨E, Q, fun τ y => neckPhase e χ 2 V τ y.1.2, τ₁, A, h, g, hA, rfl, hg, hx, hEc, hQ, hEQ,
    hl, hshort, fun v S S' r hv hS hnear hS' hj => hsurj v S hS hnear
      (huniq v S S' r hv hS hnear hS' hj),
    hdir, hsgn hdir⟩

end FarTopology.InstantonClosed

end
