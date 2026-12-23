/-
Functions on a strip as fields along a holomorphic curve that has sheets over parts of the strip.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartSolution
import Canon.Lemmas.SeibergWitten.VortexSurface.StripCharts
import Canon.Lemmas.SeibergWitten.VortexSurface.StripCongr
import Canon.Lemmas.SeibergWitten.VortexSurface.StripUnion

/-!
# Strips with sheets near the edges

Functions on a part of a strip may be normal fields along a curve. We add other parts of the strip
over which the curve consists of sheets.

## Main results

* `SeibergWitten.VortexSurface.IsCurveChart.mono`: smaller charts.
* `SeibergWitten.VortexSurface.IsCurveSetting.exists_isStripLift`: more sheets over a strip.
-/

open MeasureTheory SeibergWitten.DiscSurface Set
open scoped ContDiff Manifold Quaternion

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  NormedAddCommGroup.toAddCommGroup NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear NormedShortcuts.real NormedShortcuts.complex NormedShortcuts.realComplex

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

omit [T2Space Y] [CompactSpace Y] in
/-- **A smaller chart** of a curve. -/
theorem IsCurveChart.mono {K : ℝ} {U V : Set ℂ} {F : ℂ → ℝ × Y} {k k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]}
    {A A' C : ℂ → ℂ →L[ℝ] ℂ} (hF : IsCurveChart he u v σ P B d foot K U F k k' A A' C)
    (hd : IsRetraction e σ d foot R) (hV : IsOpen V) (hVU : V ⊆ U) (hi : InjOn F U)
    (h0 : ∀ z ∈ U, σ (F z).1 (F z).2 = 0) :
    IsCurveChart he u v σ P B d foot K V F k k' A A' C := by
  refine ⟨fun g hg => ?_, fun η h1 h2 h3 g z hz => hF.curveOperator_eq η h1 h2 h3 g z (hVU hz),
    fun w hw hc Q hQ hQV h => ?_, fun f hf => ?_, fun φ hφ Q hQ hQV h g hg => ?_⟩
  · obtain ⟨η, w, h1, h2, h3, h4, h5, h6⟩ := hF.exists_field g (hg.mono hVU)
    exact ⟨η, w, h1, h2, h3, h4, fun z hz => h5 z (hVU hz), h6⟩
  · obtain ⟨f, h1, h2, h3, -⟩ := hF.exists_function_eq_zero hd hQ.isClosed (hQV.trans hVU) hw hc hQ
      subset_rfl h
    exact ⟨f, ⟨h1.contDiff, h1.hasCompactSupport, (closure_minimal (fun z (hz : f z ≠ 0) =>
      by_contra fun h => hz (h3 z h)) hQ.isClosed).trans hQV⟩, fun z hz => h2 z (hVU hz)⟩
  · obtain ⟨w, h1, h2, h3, h4⟩ := hF.exists_conormal f (hf.mono hVU)
    exact ⟨w, h1, h2, fun z hz => h3 z (hVU hz), h4⟩
  · have h1 (z : ℂ) (hz : z ∈ U) (hz' : z ∉ V) : φ (F z).1 (F z).2 = 0 := by
      by_contra h1
      obtain ⟨z', h2, h3⟩ := h _ _ (h0 z hz) h1
      exact hz' (hi (hVU (hQV h2)) hz h3 ▸ hQV h2)
    have h2 := hF.curveIntegral_le φ hφ Q hQ (hQV.trans hVU) h (V.indicator g) (hg.imp
      (fun hg z hz => ?_) fun hg z hz => ?_)
    · have h3 : (fun z => ‖V.indicator g z‖ ^ 2) = V.indicator fun z => ‖g z‖ ^ 2 := by
        ext z
        by_cases hz : z ∈ V <;> simp [hz]
      rwa [h3, setIntegral_indicator hV.measurableSet, inter_eq_self_of_subset_right hVU] at h2
    all_goals
      by_cases hz' : z ∈ V
      · rw [indicator_of_mem hz', hg z hz']
      · rw [indicator_of_notMem hz', map_zero, h1 z hz hz']

/-- **More sheets over a strip**: functions on the parts `W₀ s` of a strip are normal fields along
the curve, with bounds `K s`, and over the parts `W n` it has the sheets `F n i`. -/
theorem IsCurveSetting.exists_isStripLift {ι τ : Type*} [Fintype ι]
    (hS : IsCurveSetting he u v Ω σ P B d foot R) {K₁ : ℝ} {K : τ → ℝ} (hK₁ : 0 ≤ K₁)
    (hK : ∀ s, K₁ ≤ K s) {W₀ : τ → Fin g → Set ℂ} {W : ι → Fin g → Set ℂ}
    (hW₀ : ∀ s i, IsOpen (W₀ s i)) (hW : ∀ n i, IsOpen (W n i))
    (hd : ∀ n n' i i', n ≠ n' → Disjoint (W n i) (W n' i')) {π₀ : ℝ × Y → ℂ}
    {L₀ L₀' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
    {A A' C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
    (h₀ : ∀ s, IsStripLift he u v Ω σ P B d foot (K s) (W₀ s) π₀ L₀ L₀' A A' C)
    {F : ι → Fin g → ℂ → ℝ × Y} {k k' : ι → Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]}
    {α α' γ : ι → Fin g → ℂ → ℂ →L[ℝ] ℂ}
    (hF : ∀ n i, IsCurveChart he u v σ P B d foot K₁ (W n i) (F n i) (k n i) (k' n i) (α n i)
      (α' n i) (γ n i)) (hFc : ∀ n i, ContinuousOn (F n i) (W n i))
    (hF0 : ∀ n i, ∀ z ∈ W n i, F n i z ∈ interior Ω ∧ σ (F n i z).1 (F n i z).2 = 0)
    (hFi : ∀ n n' i i', ∀ z ∈ W n i, ∀ z' ∈ W n' i', F n i z = F n' i' z' →
      n = n' ∧ i = i' ∧ z = z')
    (hA : ∀ n i, ∀ z ∈ W n i, ∀ b,
      A z b i = α n i z (b i) ∧ A' z b i = α' n i z (b i) ∧ C z b i = γ n i z (b i))
    -- where both are defined
    (hL : ∀ s n i j, ∀ z ∈ W n i, z ∈ W₀ s j ∨ π₀ (F n i z) ∈ W₀ s j → π₀ (F n i z) = z ∧
      ∀ b, L₀ (F n i z) b = k n i z (b i) ∧ L₀' (F n i z) b = k' n i z (b i))
    (hσ : ∀ n i t y, σ t y = 0 → π₀ (t, y) ∈ W n i → ∃ j, ∃ z ∈ W n j, F n j z = (t, y)) :
    ∃ (π : ℝ × Y → ℂ) (L L' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]),
      (∀ s, IsStripLift he u v Ω σ P B d foot ((Fintype.card ι + 1) * K s)
        (fun i => W₀ s i ∪ ⋃ n, W n i) π L L' A A' C) ∧
      (∀ n i, ∀ z ∈ W n i, π (F n i z) = z ∧ ∀ b, L (F n i z) b = k n i z (b i) ∧
        L' (F n i z) b = k' n i z (b i)) ∧
      ∀ p, (∀ n i, ∀ z ∈ W n i, F n i z ≠ p) → π p = π₀ p ∧ L p = L₀ p ∧ L' p = L₀' p := by
  classical
  let pr (i : Fin g) : EuclideanSpace ℂ (Fin g) →L[ℝ] ℂ :=
    (EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ
  obtain ⟨π, L, L', h1, h2⟩ : ∃ (π : ℝ × Y → ℂ)
      (L L' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]),
      (∀ n i, ∀ z ∈ W n i, π (F n i z) = z ∧ L (F n i z) = (k n i z).comp (pr i) ∧
        L' (F n i z) = (k' n i z).comp (pr i)) ∧
      ∀ p, (∀ n i, ∀ z ∈ W n i, F n i z ≠ p) → π p = π₀ p ∧ L p = L₀ p ∧ L' p = L₀' p := by
    let T (p : ℝ × Y) (x : ℂ × (EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]) ×
        (EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ])) : Prop :=
      (∀ n i, ∀ z ∈ W n i, F n i z = p → x = (z, (k n i z).comp (pr i), (k' n i z).comp (pr i))) ∧
        ((∀ n i, ∀ z ∈ W n i, F n i z ≠ p) → x = (π₀ p, L₀ p, L₀' p))
    have h1 (p : ℝ × Y) : ∃ x, T p x := by
      by_cases h : ∃ n i, ∃ z ∈ W n i, F n i z = p
      · obtain ⟨n, i, z, hz, rfl⟩ := h
        refine ⟨(z, (k n i z).comp (pr i), (k' n i z).comp (pr i)), fun n' i' z' hz' h => ?_,
          fun h => (h n i z hz rfl).elim⟩
        obtain ⟨rfl, rfl, rfl⟩ := hFi _ _ _ _ _ hz' _ hz h
        rfl
      · exact ⟨(π₀ p, L₀ p, L₀' p), fun n i z hz h' => (h ⟨n, i, z, hz, h'⟩).elim, fun _ => rfl⟩
    choose x hx using h1
    refine ⟨fun p => (x p).1, fun p => (x p).2.1, fun p => (x p).2.2, fun n i z hz => ?_,
      fun p hp => ?_⟩
    · have h := (hx _).1 n i z hz rfl
      exact ⟨congrArg Prod.fst h, congrArg (·.2.1) h, congrArg (·.2.2) h⟩
    · have h := (hx _).2 hp
      exact ⟨congrArg Prod.fst h, congrArg (·.2.1) h, congrArg (·.2.2) h⟩
  refine ⟨π, L, L', fun s => ?_, fun n i z hz => ?_, h2⟩
  · have h3 (n : ι) : IsStripLift he u v Ω σ P B d foot (K s) (W n) π L L' A A' C := by
      have h3 : IsStripLift he u v Ω σ P B d foot K₁ (W n) π L L' A A' C := by
        refine (hS.isStripLift (hF n) (fun _ => subset_rfl) (hFc n) (fun i z hz =>
          ⟨(hF0 n i z hz).1, (hF0 n i z hz).2, (h1 n i z hz).1⟩)
            (fun i j z hz h => (hFi n n i j z hz.1 z hz.2 h).2.1) (fun i t y h0 h => ?_)
              (fun i z hz b => ?_) (hA n)).1
        · by_cases h4 : ∃ n i, ∃ z ∈ W n i, F n i z = (t, y)
          · obtain ⟨n', i', z, hz, h4⟩ := h4
            rw [← h4, (h1 n' i' z hz).1] at h ⊢
            obtain rfl : n = n' := by_contra fun h5 => disjoint_left.1 (hd _ _ i i' h5) h hz
            exact ⟨i', hz, rfl⟩
          · push Not at h4
            rw [(h2 _ h4).1] at h
            obtain ⟨j, z, hz, h5⟩ := hσ n i t y h0 h
            exact (h4 n j z hz h5).elim
        · rw [(h1 n i z hz).2.1, (h1 n i z hz).2.2]
          exact ⟨rfl, rfl⟩
      exact { h3 with
        curveIntegral_le := fun φ hφ a ha h => (h3.curveIntegral_le φ hφ a ha h).trans
          (mul_le_mul_of_nonneg_right (hK s) (integral_nonneg fun z => sq_nonneg _)) }
    have h4 : IsStripLift he u v Ω σ P B d foot (K s) (W₀ s) π L L' A A' C := by
      refine (h₀ s).congr hS.isRetraction (fun _ => subset_rfl) (fun j t y h0 h => ?_)
        fun _ _ _ => ⟨rfl, rfl, rfl⟩
      by_cases h4 : ∃ n i, ∃ z ∈ W n i, F n i z = (t, y)
      · obtain ⟨n, i, z, hz, h4⟩ := h4
        rw [← h4] at h ⊢
        obtain ⟨h5, h6, h7⟩ := h1 n i z hz
        rw [h5] at h
        obtain ⟨h8, h9⟩ := hL s n i j z hz h.symm
        rw [h5, h6, h7]
        exact ⟨h8.symm, ContinuousLinearMap.ext fun b => (h9 b).1.symm,
          ContinuousLinearMap.ext fun b => (h9 b).2.symm⟩
      · push Not at h4
        exact h2 _ h4
    have h5 := hS.isStripLift_iUnion (hK₁.trans (hK s)) (ι := Option ι)
      (W := fun n => n.elim (W₀ s) W) (fun n i => by cases n; exacts [hW₀ s i, hW _ i])
        (fun n => by cases n; exacts [h4, h3 _])
    rw [Fintype.card_option, Nat.cast_add, Nat.cast_one] at h5
    simpa only [iUnion_option, Option.elim] using h5
  · obtain ⟨h3, h4, h5⟩ := h1 n i z hz
    rw [h4, h5]
    exact ⟨h3, fun b => ⟨rfl, rfl⟩⟩

end SeibergWitten.VortexSurface
