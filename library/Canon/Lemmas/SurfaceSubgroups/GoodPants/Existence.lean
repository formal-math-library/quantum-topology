import Canon.Lemmas.SurfaceSubgroups.GoodPants.AxisGluing
import Canon.Lemmas.SurfaceSubgroups.GoodPants.NearFrame
import Canon.Lemmas.SurfaceSubgroups.NearlyFuchsian.Norm

/-!
# Glued good pants at every frame

In a discrete cocompact subgroup of `SL(2, ℂ)` with `-1` and no other torsion there are, for all
large `R`, good glued pants one of whose frames is near any given frame.

## Main results

* `SurfaceSubgroups.GluedPants.exists_frame_eq`: a frame may be changed by an element of the group.
* `Hyperbolic.GoodPants.exists_gluedPants_near`: glued pants near every frame.
-/

open Complex Matrix MatrixGroups MeasureTheory Set Filter Topology

noncomputable section

namespace SurfaceSubgroups.GluedPants

variable {Γ : Subgroup SL(2, ℂ)}

/-- One frame of glued pants may be moved by an element of the group. -/
theorem exists_frame_eq (S : GluedPants Γ) (x : S.Slot) {γ : SL(2, ℂ)} (hγ : γ ∈ Γ) :
    ∃ S' : GluedPants Γ, (∀ {R ε : ℝ}, S.IsGood R ε → S'.IsGood R ε) ∧
      ∃ y : S'.Slot, S'.frame y = γ * S.frame x := by
  classical
  let c : S.Slot → SL(2, ℂ) := fun s => if s = x then γ else 1
  have hc : ∀ s, c s ∈ Γ := fun s => by
    simp only [c]; split_ifs <;> first | exact hγ | exact Γ.one_mem
  refine ⟨{ S with
    frame := fun s => c s * S.frame s
    cuff_mem := fun s => by
      have h := Γ.mul_mem (Γ.mul_mem (hc s) (S.cuff_mem s)) (Γ.inv_mem (hc s))
      simpa [mul_assoc] using h
    rot_mem := fun s => by
      have h := Γ.mul_mem (Γ.mul_mem (hc (S.rot s)) (S.rot_mem s)) (Γ.inv_mem (hc s))
      simpa [mul_assoc] using h
    pair_mem := fun s => by
      have h := Γ.mul_mem (Γ.mul_mem (hc (S.pair s)) (S.pair_mem s)) (Γ.inv_mem (hc s))
      simpa [mul_assoc] using h }, fun h => ⟨h.1, h.2⟩, x, ?_⟩
  simp [c]

end SurfaceSubgroups.GluedPants

namespace Hyperbolic.GoodPants

open SurfaceSubgroups (GluedPants)
open SurfaceSubgroups.NearlyFuchsian (SignNear norm_sq_eq size_one_le)

variable {Γ : Subgroup SL(2, ℂ)}

open scoped Matrix.Norms.Frobenius in
/-- Short translations are near one. -/
theorem exists_signNear_axisShift {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ w : ℂ, ‖w‖ ≤ δ → SignNear (axisShift w) 1 η := by
  have hcont : Continuous fun w : ℂ =>
      ‖(axisShift w : Matrix (Fin 2) (Fin 2) ℂ) - (1 : SL(2, ℂ))‖ :=
    ((continuous_subtype_val.comp continuous_axisShift).sub continuous_const).norm
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt (x := 0)) η hη
  refine ⟨δ / 2, by positivity, fun w hw => Or.inl ?_⟩
  have := h (x := w) (by rw [dist_zero_right]; linarith)
  rw [axisShift_zero_eq_one, sub_self, norm_zero, dist_zero_right,
    norm_norm] at this
  exact this.le

open scoped Matrix.Norms.Frobenius in
/-- Entries within `η` of those of one give nearness within `2 η`. -/
theorem signNear_of_mem_nearOne {g : SL(2, ℂ)} {η : ℝ} (hg : g ∈ nearOne η) :
    SignNear g 1 (2 * η) := by
  have hη : 0 ≤ η := (norm_nonneg _).trans (hg 0 0)
  refine Or.inl ((sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_)
  rw [norm_sq_eq, SpecialLinearGroup.coe_one]
  have h := fun i j => pow_le_pow_left₀ (norm_nonneg _) (hg i j) 2
  simp only [Matrix.sub_apply] at h ⊢
  linarith [h 0 0, h 0 1, h 1 0, h 1 1]

/-- **Glued pants near every frame.** -/
theorem exists_gluedPants_near [DiscreteTopology Γ] [CompactSpace (SL(2, ℂ) ⧸ Γ)] (hneg : -1 ∈ Γ)
    (htf : ∀ γ ∈ Γ, IsOfFinOrder γ → γ = 1 ∨ γ = -1) {ε ζ : ℝ} (hε : 0 < ε) (hζ : 0 < ζ) :
    ∃ R₀, ∀ R ≥ R₀, ∀ g : SL(2, ℂ), ∃ S : GluedPants Γ, S.IsGood R ε ∧
      ∃ s : S.Slot, SignNear ((S.frame s)⁻¹ * g) 1 ζ := by
  let _ : MeasurableSpace SL(2, ℂ) := borel _
  have : BorelSpace SL(2, ℂ) := ⟨rfl⟩
  have := FrameFlow.locallyCompactSpace_G
  set ρ := min (ε / 8) (1 / 16)
  have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
  set η := min (ζ / 16) (1 / 4)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  obtain ⟨δ, hδ, hδ'⟩ := exists_signNear_axisShift (η := 2 * η) (by positivity)
  obtain ⟨R₁, hR₁⟩ := exists_goodCuff_near
    (hasCorrelationDecay (Measure.haar (G := SL(2, ℂ))) Γ) hρ hη
  obtain ⟨R₂, hR₂⟩ := exists_gluedPants_on_axis hneg htf hε
  refine ⟨max (max R₁ R₂) (max 1 (ε / δ)), fun R hR g => ?_⟩
  simp only [max_le_iff, ge_iff_le] at hR
  obtain ⟨⟨hR₁', hR₂'⟩, hR1, hRδ⟩ := hR
  obtain ⟨a, ha, hva, h, hh, hnear⟩ := hR₁ R hR₁' g
  obtain ⟨S, hS, x, w, hw, hx⟩ := hR₂ R hR₂' a h ha hva hh 0
  rw [sub_zero] at hw
  obtain ⟨S', hS', y, hy⟩ := S.exists_frame_eq x (Γ.inv_mem hx)
  refine ⟨S', hS' hS, y, ?_⟩
  rw [hy, show ((S.frame x * (h * axisShift w)⁻¹)⁻¹ * S.frame x)⁻¹ * g =
    (axisShift w)⁻¹ * (h⁻¹ * g) by group]
  have hwδ : ‖w‖ ≤ δ := hw.trans (by
    rw [div_le_iff₀ (by linarith)]; rw [div_le_iff₀ hδ] at hRδ; linarith)
  have hA := (hδ' w hwδ).inv
  rw [inv_one] at hA
  have hmul := hA.mul (signNear_of_mem_nearOne hnear)
  rw [one_mul] at hmul
  refine hmul.mono ?_
  have h1 := size_one_le (𝕜 := ℂ)
  calc 2 * η * (SurfaceSubgroups.NearlyFuchsian.size (1 : SL(2, ℂ)) + 2 * η) +
        SurfaceSubgroups.NearlyFuchsian.size (1 : SL(2, ℂ)) * (2 * η)
      ≤ 2 * η * (3 / 2 + 1 / 2) + 3 / 2 * (2 * η) := by
        gcongr; linarith [min_le_right (ζ / 16) (1 / 4 : ℝ)]
    _ ≤ ζ := by linarith [min_le_left (ζ / 16) (1 / 4 : ℝ)]

end Hyperbolic.GoodPants
