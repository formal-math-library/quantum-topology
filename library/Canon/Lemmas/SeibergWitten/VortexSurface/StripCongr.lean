/-
Functions on a strip as fields along a holomorphic curve: other letters with the same values.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.StripLift

/-!
# Change of a lift

The fields along a holomorphic curve that belong to functions on a part of a strip depend only on
the data over this part.

## Main results

* `SeibergWitten.DiscSurface.isPlaneTest_of_components`,
  `SeibergWitten.DiscSurface.IsPlaneTest.component`: functions with several components.
* `SeibergWitten.VortexSurface.IsStripLift.congr`: other data with the same values.
-/

open SeibergWitten.DiscSurface Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

/-- A function with several components has the union of their supports as support. -/
theorem SeibergWitten.DiscSurface.isPlaneTest_of_components {g : ℕ} {W : Fin g → Set ℂ}
    {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : ∀ i, IsPlaneTest (W i) fun z => a z i) :
    IsPlaneTest (⋃ i, W i) a := by
  have h1 : tsupport a ⊆ ⋃ i, tsupport fun z => a z i := closure_minimal (fun z hz => by
    by_contra h1
    exact hz (PiLp.ext fun i => image_eq_zero_of_notMem_tsupport (f := fun z => a z i)
      fun h2 => h1 (mem_iUnion.2 ⟨i, h2⟩))) (isClosed_iUnion_of_finite fun i => isClosed_tsupport _)
  exact ⟨(contDiff_piLp 2).2 fun i => (ha i).contDiff,
    (isCompact_iUnion fun i => (ha i).hasCompactSupport.isCompact).of_isClosed_subset
      isClosed_closure h1, h1.trans (iUnion_mono fun i => (ha i).tsupport_subset)⟩

/-- The components of a function. -/
theorem SeibergWitten.DiscSurface.IsPlaneTest.component {g : ℕ} {U : Set ℂ}
    {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : IsPlaneTest U a) (i : Fin g) :
    IsPlaneTest U fun z => a z i := by
  have h1 : tsupport (fun z => a z i) ⊆ tsupport a := closure_mono fun z hz hz' => hz (by
    change a z i = 0
    rw [show a z = 0 from hz', PiLp.zero_apply])
  exact ⟨(contDiff_piLp 2).1 ha.contDiff i,
    ha.hasCompactSupport.isCompact.of_isClosed_subset isClosed_closure h1,
    h1.trans ha.tsupport_subset⟩

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {K : ℝ}
  {W W₁ : Fin g → Set ℂ} {π π₁ : ℝ × Y → ℂ}
  {L L' L₁ L₁' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
  {A A' C A₁ A₁' C₁ : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}

/-- **A lift depends only on the data over the strip.** -/
theorem IsStripLift.congr (h : IsStripLift he u v Ω σ P B d foot K W π L L' A A' C)
    (hd : IsRetraction e σ d foot R) (hW : ∀ i, W₁ i ⊆ W i) (hL : ∀ i t y, σ t y = 0 →
      π (t, y) ∈ W₁ i ∨ π₁ (t, y) ∈ W₁ i →
        π₁ (t, y) = π (t, y) ∧ L₁ (t, y) = L (t, y) ∧ L₁' (t, y) = L' (t, y))
    (hA : ∀ i, ∀ z ∈ W₁ i, A₁ z = A z ∧ A₁' z = A' z ∧ C₁ z = C z) :
    IsStripLift he u v Ω σ P B d foot K W₁ π₁ L₁ L₁' A₁ A₁' C₁ := by
  have hW' {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : ∀ i, IsPlaneTest (W₁ i) fun z => a z i)
      (i : Fin g) : IsPlaneTest (W i) fun z => a z i :=
    ⟨(ha i).contDiff, (ha i).hasCompactSupport, (ha i).tsupport_subset.trans (hW i)⟩
  -- values on the curve
  have h1 {b : ℂ → EuclideanSpace ℂ (Fin g)} (hb : ∀ z, (∀ i, z ∉ W₁ i) → b z = 0) {t : ℝ} {y : Y}
      (h0 : σ t y = 0) : L (t, y) (b (π (t, y))) = L₁ (t, y) (b (π₁ (t, y))) ∧
        L' (t, y) (b (π (t, y))) = L₁' (t, y) (b (π₁ (t, y))) := by
    by_cases h1 : ∃ i, π (t, y) ∈ W₁ i ∨ π₁ (t, y) ∈ W₁ i
    · obtain ⟨i, h1⟩ := h1
      obtain ⟨h2, h3, h4⟩ := hL i t y h0 h1
      rw [h2, h3, h4]
      exact ⟨rfl, rfl⟩
    · push Not at h1
      rw [hb _ fun i => (h1 i).1, hb _ fun i => (h1 i).2]
      simp
  have h2 {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : ∀ i, IsPlaneTest (W₁ i) fun z => a z i) (z : ℂ)
      (hz : ∀ i, z ∉ W₁ i) : a =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h =>
    (mem_iUnion.1 ((isPlaneTest_of_components ha).tsupport_subset h)).elim hz
  have h2' {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : ∀ i, IsPlaneTest (W₁ i) fun z => a z i) (z : ℂ)
      (hz : ∀ i, z ∉ W₁ i) : a z = 0 := (h2 ha z hz).eq_of_nhds
  -- the linearised equation
  have h3 {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : ∀ i, IsPlaneTest (W₁ i) fun z => a z i) :
      planeOperator A₁ A₁' C₁ a = planeOperator A A' C a ∧
        ∀ z, (∀ i, z ∉ W₁ i) → planeOperator A A' C a z = 0 := by
    have h4 (z : ℂ) (hz : ∀ i, z ∉ W₁ i) : fderiv ℝ a z = 0 ∧ a z = 0 :=
      ⟨by simpa using (h2 ha z hz).fderiv_eq, h2' ha z hz⟩
    refine ⟨funext fun z => ?_, fun z hz => by simp [planeOperator, h4 z hz]⟩
    by_cases hz : ∃ i, z ∈ W₁ i
    · obtain ⟨i, hz⟩ := hz
      simp only [planeOperator, hA i z hz]
    · simp [planeOperator, h4 z (not_exists.1 hz)]
  -- the supports
  have h4 {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : ∀ i, IsPlaneTest (W₁ i) fun z => a z i)
      {Ω' : Set (ℝ × Y)} (hΩ : ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → π₁ (foot p) ∈ tsupport a → p ∈ Ω')
      (p : ℝ × Y) (hp : ‖σ p.1 p.2‖ < d) (hp' : π (foot p) ∈ tsupport a) : p ∈ Ω' := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 ((isPlaneTest_of_components ha).tsupport_subset hp')
    exact hΩ p hp ((hL i _ _ (hd.eq_zero p hp) (.inl hi)).1.symm ▸ hp')
  refine ⟨fun i t y h0 hi => h.mem_interior i t y h0 (hW i ((hL i t y h0 (.inr hi)).1 ▸ hi)),
    fun a ha => ?_, fun a ha => ?_, fun φ hφ a ha hφa => h.curveIntegral_le φ hφ a (hW' ha) ?_⟩
  · obtain ⟨η, w, k1, k2, k3, k4, k5⟩ := h.exists_field a (hW' ha)
    refine ⟨η, w, k1, k2, k3, fun t y h0 => ?_, fun Ω' hΩ => k5 Ω' (h4 ha hΩ)⟩
    obtain ⟨k6, k7, k8⟩ := k4 t y h0
    exact ⟨k6.trans (h1 (h2' ha) h0).1, (h3 ha).1 ▸ k7.trans (h1 (h3 ha).2 h0).2, k8⟩
  · obtain ⟨w, k1, k2, k3, k4⟩ := h.exists_conormal a (hW' ha)
    exact ⟨w, k1, k2, fun t y h0 => (k3 t y h0).trans (h1 (h2' ha) h0).2,
      fun Ω' hΩ => k4 Ω' (h4 ha hΩ)⟩
  · exact hφa.imp (fun h5 t y h0 => (h5 t y h0).trans (h1 (h2' ha) h0).1.symm)
      fun h5 t y h0 => (h5 t y h0).trans (h1 (h2' ha) h0).2.symm

end SeibergWitten.VortexSurface
