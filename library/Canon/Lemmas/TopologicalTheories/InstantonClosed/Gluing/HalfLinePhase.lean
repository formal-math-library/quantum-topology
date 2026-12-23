/-
The phase makes a half-line injective at short distances and surjective.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedPhase
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HalfLineImage
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ModuliReading

/-!
# Half-lines of solutions with a phase

A half-line of points read continuously as paths near spliced paths has a growing phase and is injective at short distances when its
corrections move slowly, and it contains far out each sequence near the spliced paths whose
members, near a point with the same phase, are that point.  These are inputs of
`exists_halfLine_before`, `exists_halfLine_after` and of the sign there.

* `FarTopology.InstantonClosed.exists_ne_and_mem_image_of_neckPhase`: the statement.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {f : OrientedFrame o}

/-- **Short distances and surjectivity from the phase.**  The phase is taken against a field `V T`
near the velocity `v` of the moved piece `A`, on the window `ρ` about `κ T`. -/
theorem exists_ne_and_mem_image_of_neckPhase {ρ : ℝ → ℝ} {κ R K L₀ T₀ η₁ : ℝ}
    {V : ℝ → ℝ → Form M} {X : Type*} [TopologicalSpace X] {r : X → C(ℝ × M, Fin 3 → ℍ[ℝ])}
    (hr : Continuous r) {E : ℝ → X}
    {P : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])} {A v : ℝ → Form M}
    (hρ : Continuous ρ) (hρs : ∀ s, R < |s| → ρ s = 0) (hκ : κ ≠ 0)
    (hV : ∀ T a, Continuous fun p : ℝ × M => V T p.1 a p.2)
    (hVK : ∀ T s, |s| ≤ R → ∀ a x, ‖V T (κ * T + s) a x‖ ≤ K) (hK : 0 ≤ K)
    (hVT : ∀ t a x, ContinuousOn (fun T => V T t a x) (Ici T₀))
    (hVv : ∀ ε > 0, ∀ᶠ T in atTop, ∀ s ∈ Icc (-R) R, ∀ a x,
      ‖V T (κ * T + s) a x - v s a x‖ ≤ ε)
    (hAv : ∀ s a x, HasDerivAt (fun r => A r a x) (v s a x) s)
    (hv : ∀ a, Continuous fun p : ℝ × M => v p.1 a p.2)
    (hpos : 0 < ∫ s, ρ s * l2Inner f (v s) (v s)) (hη₁ : 0 < η₁)
    (hPA : ∀ᶠ T in atTop, ∀ Δ ∈ Icc (-η₁) η₁, ∀ s ∈ Icc (-R) R, ∀ a x,
      P (T + Δ) (κ * T + s, x) a = A (s - κ * Δ) a x)
    (hP : ∀ T Δ z, ‖P (T + Δ) z - P T z‖ ≤ L₀ * |Δ|) (hE : ContinuousOn E (Ici T₀))
    (hEP : ∀ ε > 0, ∀ᶠ T in atTop, ∀ z, ‖r (E T) z - P T z‖ ≤ ε)
    (hw : ∀ ε > 0, ∀ᶠ T in atTop, ∀ Δ ∈ Icc 0 η₁, ∀ s ∈ Icc (-R) R, ∀ x,
      ‖(r (E (T + Δ)) (κ * T + s, x) - P (T + Δ) (κ * T + s, x)) -
        (r (E T) (κ * T + s, x) - P T (κ * T + s, x))‖ ≤ ε * Δ) :
    (∃ η > 0, ∃ T₂, ∀ T, T₂ ≤ T → ∀ T', T < T' → T' ≤ T + η → E T ≠ E T') ∧
      (∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T,
        neckPhase f ρ κ V T (r (E T)) < neckPhase f ρ κ V T (r (E T'))) ∧
      ∀ (F : ℕ → X) (S : ℕ → ℝ), Tendsto S atTop atTop →
        (∀ ε > 0, ∀ᶠ n in atTop, ∀ z, ‖r (F n) z - P (S n) z‖ ≤ ε) →
        (∃ ε₀ > 0, ∀ᶠ n in atTop, ∀ T, T₀ ≤ T → |T - S n| ≤ η₁ →
          (∀ z, ‖r (F n) z - r (E T) z‖ ≤ ε₀) →
          neckPhase f ρ κ V T (r (F n)) = neckPhase f ρ κ V T (r (E T)) → F n = E T) →
        ∀ T, ∀ᶠ n in atTop, F n ∈ E '' Ioi T := by
  obtain ⟨η₀, k, hη₀, hk, hmove⟩ :=
    exists_neckPhase_growth hρ hρs hV hκ hAv hv hpos hVv hη₁ hPA
  obtain ⟨L, hL, hl⟩ := exists_abs_neckPhase_sub_le (f := f) hρ hρs hV hVK hK
  have hη : 0 < min η₀ η₁ := lt_min hη₀ hη₁
  have hsub : Icc (-min η₀ η₁) (min η₀ η₁) ⊆ Icc (-η₀) η₀ :=
    Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hmove' := hmove.mono fun T hT Δ hΔ => hT Δ (hsub hΔ)
  have hcorr := eventually_abs_neckPhase_correction_le (f := f) hρ hρs hV hVK hK
    (E := fun T => r (E T)) (η₀ := min η₀ η₁) hk fun ε hε => (hw ε hε).mono fun T hT Δ hΔ =>
      hT Δ ⟨hΔ.1, hΔ.2.trans (min_le_right _ _)⟩
  obtain ⟨z⟩ : Nonempty M := by
    by_contra hM
    rw [not_nonempty_iff] at hM
    simp [l2Inner, Measure.eq_zero_of_isEmpty (Manifold.frameVolume f.toFun)] at hpos
  let E' : ℝ → range r := fun T => ⟨r (E T), mem_range_self _⟩
  obtain ⟨T₂, hT₂⟩ := exists_ne_of_phase (E := E') hk hη hmove' hcorr
  refine ⟨⟨_, hη, T₂, fun T hT T' h h' he => hT₂ T hT T' h h' (Subtype.ext (congrArg r he))⟩,
    eventually_phase_lt (E := E') hk hη hmove' hcorr,
    fun F S hS hF ⟨ε₀, hε₀, hu⟩ T => ?_⟩
  exact eventually_mem_image_of_phase r (L := max L L₀) hε₀ hη hk (hL.trans (le_max_left _ _))
    (fun T F G ε h => (hl T F G ε h).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ((norm_nonneg _).trans (h (0, z)))))
    (fun F => continuousOn_neckPhase hρ hρs hV hVK hVT continuousOn_const)
    (continuousOn_neckPhase hρ hρs hV hVK hVT (hr.comp_continuousOn hE)) hEP
    (.of_forall fun T Δ _ z => (hP T Δ z).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)))
    hmove' F S hS hF
    (hu.mono fun n hn R hR hle => hn R hR (hle.trans (min_le_right _ _))) T

end FarTopology.InstantonClosed

end
