/-
Exact fields with the one-form of the field of a plug, in another frame.
-/
import Canon.Lemmas.EmbeddedContact.Flat.Trajectories
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineStripLengths
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ScaledChart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Variant

/-!
# Another frame for the field of a plug

Exact fields with the same one-form have the same lines, with different speeds. So the field of a
plug can be written in another frame, if the frame is flat near the zeros.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.IsTrajectory.exists_orderIso`: the change of time.
* `SeibergWitten.HeegaardPlug.PlugField.IsVariant.of_form_eq`: variants with the same one-form.
-/

open Manifold MeasureTheory Set
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L E μ : ℝ}

/-- Fields with one two-form have the same zeros. -/
theorem ExactField.field_eq_zero_iff {F G : ExactField o} {x : M}
    (h : extDeriv (𝓡 3) G.form x = extDeriv (𝓡 3) F.form x) : G.field x = 0 ↔ F.field x = 0 := by
  obtain ⟨k, hk, h1⟩ := exists_vector_eq_smul_vector h
  rw [← (G.coord x).symm.map_eq_zero_iff, G.coord_symm_apply, h1, smul_eq_zero_iff_right hk.ne',
    ← F.coord_symm_apply, (F.coord x).symm.map_eq_zero_iff]

/-- **Exact fields with the same one-form** have the same lines: a trajectory of the one field is a
trajectory of the other one after a change of time. The integral of the one-form stays the same. -/
theorem ExactField.IsTrajectory.exists_orderIso [CompactSpace M] {F G : ExactField o} {γ : ℝ → M}
    (hγ : G.IsTrajectory γ) (h : G.form = F.form) : ∃ σ : ℝ ≃o ℝ, σ 0 = 0 ∧
      F.IsTrajectory (γ ∘ σ) ∧ ∫ t, F.density (γ (σ t)) = ∫ t, G.density (γ t) := by
  set k : M → ℝ := fun x => (frameMatrix F.isFrame G.frame x).det
  have hk : Continuous k := (contMDiff_det_frameMatrix F.isFrame G.isFrame).continuous
  have hk0 (x : M) : 0 < k x := F.isPositiveFrame.det_frameMatrix_pos G.isPositiveFrame x
  have hv (x : M) : G.vector (G.field x) x = k x • F.vector (F.field x) x :=
    vector_eq_det_smul_vector (by rw [h])
  have hd (x : M) : G.density x = k x * F.density x := by
    rw [density, h, hv]
    refine ((F.form x).map_smul_univ (fun _ => k x) fun _ => F.vector (F.field x) x).trans ?_
    simp [density]
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn ⟨γ 0, mem_univ _⟩ hk.continuousOn
  obtain ⟨σ, h0, -, h1⟩ := EmbeddedContact.Flat.exists_timeChange (hk.comp hγ.continuous) (hk0 x)
    (fun t => hx (mem_univ _)) 0 0
  refine ⟨σ.symm, σ.symm_apply_eq.2 h0.symm, fun t => ?_, ?_⟩
  · refine ((hγ (σ.symm t)).comp t (h1 t).hasFDerivAt.hasMFDerivAt).congr_mfderiv ?_
    refine ContinuousLinearMap.ext_ring (Eq.trans ?_ (one_smul ℝ _).symm)
    refine (congrArg (fun r : ℝ => r • G.vector (G.field (γ (σ.symm t))) (γ (σ.symm t)))
      (one_smul ℝ _)).trans ?_
    rw [hv]
    exact inv_smul_smul₀ (hk0 _).ne' _
  · have h2 := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun t _ => (h1 t).hasDerivWithinAt) σ.symm.injective.injOn fun t => G.density (γ t)
    rw [image_univ, σ.symm.surjective.range_eq, Measure.restrict_univ] at h2
    rw [h2]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [hd, Function.comp_apply, abs_inv, abs_of_pos (hk0 _), smul_eq_mul]
    rw [inv_mul_cancel_left₀ (hk0 _).ne']

/-- **The same one-form in another frame** gives a variant, too, if its zeros are simple. -/
theorem PlugField.IsVariant.of_form_eq [CompactSpace M] {F : PlugField o ι a b c thin T L}
    {A B : Set M} {G₀ G : ExactField o} (h : F.IsVariant B G₀ E μ) (hA : IsClosed A)
    (hFA : F.handles ⊆ A) (hAm : Disjoint A F.middle)
    (hf : ∀ x ∉ A, ∀ k, G.frame k x = F.frame k x) (hG₀ : ∀ x ∉ A, G₀.form x = F.form x)
    (hG : G.form = G₀.form) (hm : G.HasMildZeros) (hl : ∀ i, G.IsSimpleZero (-1) (F.lower i 0))
    (hu : ∀ i, G.IsSimpleZero 1 (F.upper i 0)) : F.IsVariant A G E μ := by
  have h0 (x : M) : G.field x = 0 ↔ G₀.field x = 0 := ExactField.field_eq_zero_iff (by rw [hG])
  refine ⟨hA, hFA, hAm, h.isProductAt_page, hf, fun x hx => by rw [hG, hG₀ x hx], hm, hl, hu,
    fun x hx => h.eq_of_field_eq_zero x ((h0 x).1 hx), h.injective_zero, h.lt_integral,
    h.integral_short, fun γ hγ hγ0 ho hs => ?_⟩
  obtain ⟨σ, hσ0, hσ, hσi⟩ := hγ.exists_orderIso hG
  obtain ⟨i, j, p, hp, h1, h2, h3, h4, h5⟩ := h.exists_mem_range (γ ∘ σ) hσ
    (by rwa [Function.comp_apply, hσ0, ne_eq, ← h0]) (fun t => ho _) fun t => hs _
  rw [σ.surjective.range_comp] at h1 h2
  refine ⟨i, j, p, hp, h1, h2, ?_, ?_, hσi ▸ h5⟩
  · simpa [Function.comp_def] using h3.comp σ.symm.tendsto_atBot
  · simpa [Function.comp_def] using h4.comp σ.symm.tendsto_atTop

end SeibergWitten.HeegaardPlug
