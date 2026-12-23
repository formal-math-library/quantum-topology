/-
The half-line at a broken solution from glued points and their phase.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HalfLineData
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HalfLinePhase
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PhaseVelocity

/-!
# The half-line at a broken solution from glued points

Let glued points be the transforms to the temporal gauge of paths near the spliced paths of a
broken solution, which approach the trajectory in `C¹` on moved windows and whose corrections
move slowly there.  The field of the flow at the points on a moved window defines a phase, which
grows along them.  So, given for this phase the uniqueness along sequences near the broken
solution and the sign, they are a half-line as asked for in `exists_halfLines`.

* `FarTopology.InstantonClosed.exists_halfLine_before_of_points`,
  `FarTopology.InstantonClosed.exists_halfLine_after_of_points`: the half-lines.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  {e e' : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} {H : Homotopy P π P' π'}
  {d : OrientationData P π} {d' : OrientationData P' π'}

omit [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] in
/-- The velocity of a smooth path of forms with a given derivative. -/
theorem hasDerivAt_apply_of_deriv_eq {A v : ℝ → Form M} (hA : IsSmoothPath A)
    (h : ∀ t i x, deriv (fun s => A s i x) t = v t i x) (t : ℝ) (i : Fin 3) (x : M) :
    HasDerivAt (fun s => A s i x) (v t i x) t := by
  rw [← h t i x]
  exact (differentiable_path hA i x t).hasDerivAt

variable [CompactSpace M] [T2Space M] {a : IrreducibleCriticalClass P π}
  {c : IrreducibleCriticalClass P' π'}

/-- **The half-line before, from glued points.** -/
theorem exists_halfLine_before_of_points (p : brokenBefore H d d' a c) (hab : a ≠ p.1.1)
    {A : ℝ → Form M} {h : M → ℍ[ℝ]} (hA : (A, h) ∈ indexOneTrajectories d a p.1.1)
    (hO : translationOrbit A = p.1.2.1) (g : moduliSpace H d d' a c → moduliSpace H d d' a c → ℝ)
    (σ : ℤ) {δ T₁ L₀ : ℝ} (hδ : 0 < δ) {E : ℝ → moduliSpace H d d' a c}
    (hEc : ContinuousOn E (Ici T₁)) {P₀ : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])}
    (hP : ∀ T t i x, P₀ T (t, x) i = preglue (gaugeTransform e h (d.rep p.1.1)) A
      (fun s => gaugeTransform (H.frame s) h (p.1.2.2 s)) T (t + T) i x)
    (hP' : ∀ T Δ z, ‖P₀ (T + Δ) z - P₀ T z‖ ≤ L₀ * |Δ|)
    {B : ℝ → ℝ → Form M} {γ u : ℝ → ℝ → M → ℍ[ℝ]} {ρ : ℝ → ℝ}
    (hE : ∀ T, T₁ ≤ T → ∀ t x i,
      (E T).1 (t, x) i = gaugeTransform (H.frame t) (u T t) (B T t) i x)
    (hu : ∀ T, T₁ ≤ T → IsSmoothFamily (γ T) ∧ (∀ t x, (γ T t x).re = 0) ∧
      IsSmoothFamily (u T) ∧ (∀ t, u T t ∈ gaugeGroup M) ∧
      (∀ t x, HasDerivAt (fun r => u T r x) (-γ T t x * u T t x) t) ∧
      (∀ x, Tendsto (fun t => u T t x) atBot (𝓝 1)) ∧
      ∀ i x, Tendsto (fun t => e.deriv i (u T t) x) atBot (𝓝 0))
    (hγ : ∀ᶠ T in atTop, ∀ t x, ‖γ T t x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (γ T t) x‖ ≤ ρ T * Real.exp (-δ * |t|))
    (hρ : Tendsto ρ atTop (𝓝 0))
    (hγc : ∀ T ∈ Ici T₁, ∀ ε > 0, ∀ᶠ T' in 𝓝[Ici T₁] T, ∀ t x,
      ‖γ T' t x - γ T t x‖ ≤ ε * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (γ T' t) x - e.deriv i (γ T t) x‖ ≤ ε * Real.exp (-δ * |t|))
    (hB : ∀ T, T₁ ≤ T → IsSmoothPath (B T) ∧ ∀ t, IsConnection (B T t))
    (hBc : ∀ T ∈ Ici T₁, ∀ t, ∀ ε > 0, ∀ᶠ T' in 𝓝[Ici T₁] T, ∀ i x,
      ‖B T' t i x - B T t i x‖ ≤ ε ∧
      ∀ k, ‖e.deriv k (B T' t i) x - e.deriv k (B T t i) x‖ ≤ ε)
    (hBA : ∀ R, ∀ ε > 0, ∀ᶠ T in atTop, ∀ s ∈ Icc (-R) R, ∀ i x,
      ‖B T (-2 * T + s) i x - A s i x‖ ≤ ε ∧
      ∀ k, ‖e.deriv k (B T (-2 * T + s) i) x - e.deriv k (A s i) x‖ ≤ ε)
    (hBP : ∀ ε > 0, ∀ᶠ T in atTop, ∀ t i x, ‖B T t i x - P₀ T (t, x) i‖ ≤ ε)
    (hEP : ∀ ε > 0, ∀ᶠ T in atTop, ∀ z, ‖(E T).1 z - P₀ T z‖ ≤ ε)
    (hw : ∀ R, ∀ ε > 0, ∀ᶠ T in atTop, ∀ Δ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-R) R, ∀ x,
      ‖((E (T + Δ)).1 (-2 * T + s, x) - P₀ (T + Δ) (-2 * T + s, x)) -
        ((E T).1 (-2 * T + s, x) - P₀ T (-2 * T + s, x))‖ ≤ ε * Δ)
    (hphase : ∀ (χ : ℝ → ℝ) (R : ℝ) (V : ℝ → ℝ → Form M) (T₂ : ℝ), T₁ ≤ T₂ → ContDiff ℝ ∞ χ →
      (∀ s, 0 ≤ χ s) → (∀ s, R < |s| → χ s = 0) →
      0 < ∫ s, χ s * l2Inner e (vectorField P π (A s)) (vectorField P π (A s)) →
      (∀ T i, Continuous fun q : ℝ × M => V T q.1 i q.2) →
      (∀ T, T₂ ≤ T → ∀ t ≤ 0, V T t = vectorField P π (pathForm (E T).1 t)) →
      ((∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T,
          neckPhase e χ (-2) V T (E T).1 < neckPhase e χ (-2) V T (E T').1) →
        ∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T,
          σ = 1 ∧ 0 < g (E T) (E T') ∨ σ = -1 ∧ g (E T) (E T') < 0) ∧
      ∀ (F : ℕ → moduliSpace H d d' a c) (S : ℕ → ℝ) (B : ℕ → ℝ → Form M) (S' : ℕ → ℝ) (r : ℝ),
        Tendsto S atTop atTop → (∀ ε > 0, ∀ᶠ n in atTop, ∀ z, ‖(F n).1 z - P₀ (S n) z‖ ≤ ε) →
        Tendsto S' atTop atTop → (∀ n t x i, (F n).1 (t, x) i = B n t i x) →
        (∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x, ‖e.iteratedDeriv w (formVelocity^[j] (B n) t i) x -
          e.iteratedDeriv w (formVelocity^[j] (fun s => preglue (gaugeTransform e h (d.rep p.1.1))
            (fun t => A (t + r)) (fun t => gaugeTransform (H.frame t) h (p.1.2.2 t))
            (S' n) (s + S' n)) t i) x‖ ≤ ε) →
        ∃ ε₀ > 0, ∀ᶠ n in atTop, ∀ T, T₂ ≤ T → |T - S n| ≤ 1 →
          (∀ z, ‖(F n).1 z - (E T).1 z‖ ≤ ε₀) →
          neckPhase e χ (-2) V T (F n).1 = neckPhase e χ (-2) V T (E T).1 → F n = E T) :
    ∃ (E : ℝ → moduliSpace H d d' a c) (T₀ : ℝ) (A : ℝ → Form M) (h : M → ℍ[ℝ]),
      (A, h) ∈ indexOneTrajectories d a p.1.1 ∧
      translationOrbit A = p.1.2.1 ∧ ContinuousOn E (Ici T₀) ∧ InjOn E (Ici T₀) ∧
      (∀ hp : ∀ t, IsConnection (p.1.2.2 t), ∀ t ≤ 0, Tendsto (fun T => GaugeSpace.point (e := e)
          (pathForm (E T).1 t) (isConnection_pathForm_of_mem H d d' _ (E T).2 t))
        atTop (𝓝 (GaugeSpace.point (p.1.2.2 t) (hp t)))) ∧
      (∀ hA : ∀ t, IsConnection (A t), ∀ K, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ≤ K, dist
          (GaugeSpace.point (e := e) (pathForm (E T).1 (1 * (t + -(2 * T))))
            (isConnection_pathForm_of_mem H d d' _ (E T).2 _))
          (GaugeSpace.point (A t) (hA t)) ≤ ε) ∧
      (∀ (u : ℕ → moduliSpace H d d' a c) (B : ℕ → ℝ → Form M) (S : ℕ → ℝ) (L : ℝ → Form M)
        (k : M → ℍ[ℝ]), (L, k) ∈ indexOneTrajectories d a p.1.1 →
        translationOrbit L = p.1.2.1 → Tendsto S atTop atTop →
        (∀ n t x i, (u n).1 (t, x) i = B n t i x) →
        (∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x,
          ‖e.iteratedDeriv w (formVelocity^[j] (B n) t i) x -
            e.iteratedDeriv w (formVelocity^[j] (fun s => preglue (gaugeTransform e k (d.rep p.1.1))
              L (fun t => gaugeTransform (H.frame t) k (p.1.2.2 t)) (S n / 2) (s + S n / 2)) t i)
              x‖ ≤ ε) →
        ∀ T, ∀ᶠ n in atTop, u n ∈ E '' Ioi T) ∧
      ∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T,
        σ = 1 ∧ 0 < g (E T) (E T') ∨ σ = -1 ∧ g (E T) (E T') < 0 := by
  have hne : d.rep a ≠ gaugeTransform e h (d.rep p.1.1) := fun heq =>
    hab (eq_of_gaugeTransform_rep_eq d hA.1 heq.symm).symm
  obtain ⟨χ, R, hχ, hχ0, hχs, hpos⟩ := exists_window_pos P π hA.2.1 hne
  obtain ⟨V, T₂, K, hT₂, hK, hV, hVK, hVT, hVv, hVeq⟩ := exists_phaseField (κ := -2) (R := R) P π
    hδ hu hγ hρ hγc hB hBc hA.2.1.2.1 hA.2.1.1 (hBA R)
  have hVE : ∀ T, T₂ ≤ T → ∀ t ≤ 0, V T t = vectorField P π (pathForm (E T).1 t) :=
    fun T hT t ht => by
      rw [hVeq T hT]
      refine congrArg _ (funext fun i => funext fun x => ?_)
      show _ = (E T).1 (t, x) i
      rw [hE T (hT₂.trans hT), H.frame_left t ht]
  obtain ⟨hshort, hdir, hsurj⟩ := exists_ne_and_mem_image_of_neckPhase (η₁ := 1)
    (r := fun F : moduliSpace H d d' a c => F.1) (hr := continuous_subtype_val) hχ.continuous hχs
    (by norm_num : (-2 : ℝ) ≠ 0) hV hVK hK hVT hVv
    (hasDerivAt_apply_of_deriv_eq hA.2.1.2.1 hA.2.1.2.2.1)
    (continuous_vectorField_path P π hA.2.1.2.1 hA.2.1.1) hpos one_pos
    (eventually_spliced_window_left 1 R hP) hP' (hEc.mono (Ici_subset_Ici.2 hT₂)) hEP (hw R)
  obtain ⟨hsgn, huniq⟩ := hphase χ R V T₂ hT₂ hχ hχ0 hχs hpos hV hVE
  refine exists_halfLine_before p hab hA hO g σ hδ hEc hP ((eventually_ge_atTop T₁).mono hE)
    ((eventually_ge_atTop T₁).mono hu) hγ hρ hBP hshort (fun F S hS hF hjets => ?_) (hsgn hdir)
  obtain ⟨B', S', r, hS', hFB, hj⟩ := hjets
  exact hsurj F S hS hF (huniq F S B' S' r hS hF hS' hFB hj)

/-- **The half-line after, from glued points.** -/
theorem exists_halfLine_after_of_points (p : brokenAfter H d d' a c) (hbc : p.1.1 ≠ c)
    {A : ℝ → Form M} {h k₀ : M → ℍ[ℝ]} (hA : (A, h) ∈ indexOneTrajectories d' p.1.1 c)
    (hk₀ : (p.1.2.1, k₀) ∈ H.indexZeroSolutions d d' a p.1.1)
    (hO : translationOrbit A = p.1.2.2) (g : moduliSpace H d d' a c → moduliSpace H d d' a c → ℝ)
    (σ : ℤ) {δ T₁ L₀ : ℝ} (hδ : 0 < δ) {E : ℝ → moduliSpace H d d' a c}
    (hEc : ContinuousOn E (Ici T₁)) {P₀ : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])}
    (hP : ∀ T t i x, P₀ T (t, x) i = preglue (gaugeTransform e' k₀ (d'.rep p.1.1)) p.1.2.1
      (fun s => gaugeTransform e' k₀ (A s)) T (t - T) i x)
    (hP' : ∀ T Δ z, ‖P₀ (T + Δ) z - P₀ T z‖ ≤ L₀ * |Δ|)
    {B : ℝ → ℝ → Form M} {γ u : ℝ → ℝ → M → ℍ[ℝ]} {ρ : ℝ → ℝ}
    (hE : ∀ T, T₁ ≤ T → ∀ t x i,
      (E T).1 (t, x) i = gaugeTransform (H.frame t) (u T t) (B T t) i x)
    (hu : ∀ T, T₁ ≤ T → IsSmoothFamily (γ T) ∧ (∀ t x, (γ T t x).re = 0) ∧
      IsSmoothFamily (u T) ∧ (∀ t, u T t ∈ gaugeGroup M) ∧
      (∀ t x, HasDerivAt (fun r => u T r x) (-γ T t x * u T t x) t) ∧
      (∀ x, Tendsto (fun t => u T t x) atBot (𝓝 1)) ∧
      ∀ i x, Tendsto (fun t => e.deriv i (u T t) x) atBot (𝓝 0))
    (hγ : ∀ᶠ T in atTop, ∀ t x, ‖γ T t x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (γ T t) x‖ ≤ ρ T * Real.exp (-δ * |t|))
    (hρ : Tendsto ρ atTop (𝓝 0))
    (hγc : ∀ T ∈ Ici T₁, ∀ ε > 0, ∀ᶠ T' in 𝓝[Ici T₁] T, ∀ t x,
      ‖γ T' t x - γ T t x‖ ≤ ε * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (γ T' t) x - e.deriv i (γ T t) x‖ ≤ ε * Real.exp (-δ * |t|))
    (hB : ∀ T, T₁ ≤ T → IsSmoothPath (B T) ∧ ∀ t, IsConnection (B T t))
    (hBc : ∀ T ∈ Ici T₁, ∀ t, ∀ ε > 0, ∀ᶠ T' in 𝓝[Ici T₁] T, ∀ i x,
      ‖B T' t i x - B T t i x‖ ≤ ε ∧
      ∀ k, ‖e'.deriv k (B T' t i) x - e'.deriv k (B T t i) x‖ ≤ ε)
    (hBA : ∀ R, ∀ ε > 0, ∀ᶠ T in atTop, ∀ s ∈ Icc (-R) R, ∀ i x,
      ‖B T (2 * T + s) i x - gaugeTransform e' k₀ (A s) i x‖ ≤ ε ∧
      ∀ k, ‖e'.deriv k (B T (2 * T + s) i) x -
        e'.deriv k (gaugeTransform e' k₀ (A s) i) x‖ ≤ ε)
    (hBP : ∀ ε > 0, ∀ᶠ T in atTop, ∀ t i x, ‖B T t i x - P₀ T (t, x) i‖ ≤ ε)
    (hEP : ∀ ε > 0, ∀ᶠ T in atTop, ∀ z, ‖(E T).1 z - P₀ T z‖ ≤ ε)
    (hw : ∀ R, ∀ ε > 0, ∀ᶠ T in atTop, ∀ Δ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-R) R, ∀ x,
      ‖((E (T + Δ)).1 (2 * T + s, x) - P₀ (T + Δ) (2 * T + s, x)) -
        ((E T).1 (2 * T + s, x) - P₀ T (2 * T + s, x))‖ ≤ ε * Δ)
    (hphase : ∀ (χ : ℝ → ℝ) (R : ℝ) (V : ℝ → ℝ → Form M) (T₂ : ℝ), T₁ ≤ T₂ → ContDiff ℝ ∞ χ →
      (∀ s, 0 ≤ χ s) → (∀ s, R < |s| → χ s = 0) →
      0 < ∫ s, χ s * l2Inner e' (vectorField P' π' (gaugeTransform e' k₀ (A s)))
        (vectorField P' π' (gaugeTransform e' k₀ (A s))) →
      (∀ T i, Continuous fun q : ℝ × M => V T q.1 i q.2) →
      (∀ T, T₂ ≤ T → ∀ t, 1 ≤ t → V T t = vectorField P' π' (pathForm (E T).1 t)) →
      ((∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T,
          neckPhase e' χ 2 V T (E T).1 < neckPhase e' χ 2 V T (E T').1) →
        ∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T,
          σ = 1 ∧ 0 < g (E T) (E T') ∨ σ = -1 ∧ g (E T) (E T') < 0) ∧
      ∀ (F : ℕ → moduliSpace H d d' a c) (S : ℕ → ℝ) (B : ℕ → ℝ → Form M) (S' : ℕ → ℝ) (r : ℝ),
        Tendsto S atTop atTop → (∀ ε > 0, ∀ᶠ n in atTop, ∀ z, ‖(F n).1 z - P₀ (S n) z‖ ≤ ε) →
        Tendsto S' atTop atTop → (∀ n t x i, (F n).1 (t, x) i = B n t i x) →
        (∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x, ‖e.iteratedDeriv w (formVelocity^[j] (B n) t i) x -
          e.iteratedDeriv w (formVelocity^[j] (fun s =>
            preglue (gaugeTransform e' k₀ (d'.rep p.1.1)) p.1.2.1
              (fun t => gaugeTransform e' k₀ (A (t + r))) (S' n) (s - S' n)) t i) x‖ ≤ ε) →
        ∃ ε₀ > 0, ∀ᶠ n in atTop, ∀ T, T₂ ≤ T → |T - S n| ≤ 1 →
          (∀ z, ‖(F n).1 z - (E T).1 z‖ ≤ ε₀) →
          neckPhase e' χ 2 V T (F n).1 = neckPhase e' χ 2 V T (E T).1 → F n = E T) :
    ∃ (E : ℝ → moduliSpace H d d' a c) (T₀ : ℝ) (A : ℝ → Form M) (h : M → ℍ[ℝ]),
      (A, h) ∈ indexOneTrajectories d' p.1.1 c ∧
      translationOrbit A = p.1.2.2 ∧ ContinuousOn E (Ici T₀) ∧ InjOn E (Ici T₀) ∧
      (∀ hp : ∀ t, IsConnection (p.1.2.1 t), ∀ t ≤ 0, Tendsto (fun T => GaugeSpace.point (e := e)
          (pathForm (E T).1 t) (isConnection_pathForm_of_mem H d d' _ (E T).2 t))
        atTop (𝓝 (GaugeSpace.point (p.1.2.1 t) (hp t)))) ∧
      (∀ hp : ∀ t, IsConnection (p.1.2.1 t), ∀ t, 1 ≤ t → Tendsto (fun T =>
          GaugeSpace.point (e := e')
            (pathForm (E T).1 t) (isConnection_pathForm_of_mem H d d' _ (E T).2 t))
        atTop (𝓝 (GaugeSpace.point (p.1.2.1 t) (hp t)))) ∧
      (∀ hA : ∀ t, IsConnection (A t), ∀ K, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ≤ K, dist
          (GaugeSpace.point (e := e') (pathForm (E T).1 (-1 * (t + -(2 * T))))
            (isConnection_pathForm_of_mem H d d' _ (E T).2 _))
          (GaugeSpace.point (A (-t)) (hA (-t))) ≤ ε) ∧
      (∀ (u : ℕ → moduliSpace H d d' a c) (B : ℕ → ℝ → Form M) (S : ℕ → ℝ) (L : ℝ → Form M)
        (k k' : M → ℍ[ℝ]), (p.1.2.1, k) ∈ H.indexZeroSolutions d d' a p.1.1 →
        (L, k') ∈ indexOneTrajectories d' p.1.1 c → translationOrbit L = p.1.2.2 →
        Tendsto S atTop atTop → (∀ n t x i, (u n).1 (t, x) i = B n t i x) →
        (∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x,
          ‖e.iteratedDeriv w (formVelocity^[j] (B n) t i) x -
            e.iteratedDeriv w (formVelocity^[j] (fun s =>
              preglue (gaugeTransform e' k (d'.rep p.1.1))
              p.1.2.1 (fun t => gaugeTransform e' k (L t)) (S n / 2) (s - S n / 2)) t i) x‖ ≤ ε) →
        ∀ T, ∀ᶠ n in atTop, u n ∈ E '' Ioi T) ∧
      ∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T,
        σ = 1 ∧ 0 < g (E T) (E T') ∨ σ = -1 ∧ g (E T) (E T') < 0 := by
  have hb := isConnection_rep d' p.1.1
  have hA₂ := isFlowLine_gaugeTransform hk₀.1 hb
    (isConnection_gaugeTransform e' hA.1 (isConnection_rep d' c)) hA.2.1
  have hne : gaugeTransform e' k₀ (d'.rep p.1.1) ≠
      gaugeTransform e' k₀ (gaugeTransform e' h (d'.rep c)) := fun heq => by
    rw [← gaugeTransform_mul e' hA.1 hk₀.1] at heq
    exact hbc (eq_of_gauge_reps_eq d' hk₀.1 (mul_mem_gaugeGroup hA.1 hk₀.1) heq)
  obtain ⟨χ, R, hχ, hχ0, hχs, hpos⟩ := exists_window_pos P' π' hA₂ hne
  obtain ⟨V, T₂, K, hT₂, hK, hV, hVK, hVT, hVv, hVeq⟩ := exists_phaseField (κ := 2) (R := R) P' π'
    hδ hu hγ hρ hγc hB hBc hA₂.2.1 hA₂.1 (hBA R)
  have hVE : ∀ T, T₂ ≤ T → ∀ t, 1 ≤ t → V T t = vectorField P' π' (pathForm (E T).1 t) :=
    fun T hT t ht => by
      rw [hVeq T hT]
      refine congrArg _ (funext fun i => funext fun x => ?_)
      show _ = (E T).1 (t, x) i
      rw [hE T (hT₂.trans hT), H.frame_right t ht]
  have hd := hasDerivAt_apply_of_deriv_eq hA₂.2.1 hA₂.2.2.1
  have hc := continuous_vectorField_path P' π' hA₂.2.1 hA₂.1
  have hwin := eventually_spliced_window_right 1 R hP
  obtain ⟨hshort, hdir, hsurj⟩ := exists_ne_and_mem_image_of_neckPhase (η₁ := 1)
    (r := fun F : moduliSpace H d d' a c => F.1) (hr := continuous_subtype_val) hχ.continuous hχs
    (two_ne_zero : (2 : ℝ) ≠ 0) hV hVK hK hVT hVv hd hc hpos one_pos hwin hP'
    (hEc.mono (Ici_subset_Ici.2 hT₂)) hEP (hw R)
  obtain ⟨hsgn, huniq⟩ := hphase χ R V T₂ hT₂ hχ hχ0 hχs hpos hV hVE
  refine exists_halfLine_after p hbc hA hk₀ hO g σ hδ hEc hP ((eventually_ge_atTop T₁).mono hE)
    ((eventually_ge_atTop T₁).mono hu) hγ hρ hBP hshort (fun F S hS hF hjets => ?_) (hsgn hdir)
  obtain ⟨B', S', r, hS', hFB, hj⟩ := hjets
  exact hsurj F S hS hF (huniq F S B' S' r hS hF hS' hFB hj)

end FarTopology.InstantonClosed

end
