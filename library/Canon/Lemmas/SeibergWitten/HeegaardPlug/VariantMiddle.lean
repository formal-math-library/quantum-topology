/-
Fields that are equal to the field of a plug in the middle of the plug, and currents along them.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TrajectoryTime
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Variant

/-!
# The middle of a plug

A field that differs from that of a plug in the handles only is equal to it near the points in the
middle of the plug, where it has length one. The screen of the plug lies there. A current along a
field has at most one multiplicity at a point.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.HasMultiplicity.eq`: multiplicities are unique.
* `SeibergWitten.HeegaardPlug.PlugField.screen_subset_middle`: the screen.
* `SeibergWitten.HeegaardPlug.PlugField.IsVariant.field_eq`,
  `SeibergWitten.HeegaardPlug.PlugField.IsVariant.eventually_eq`: the field in the middle.
-/

open Filter Manifold Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {G : ExactField o}

namespace ExactField

variable {Λ : (M → Fin 3 → ℝ) → ℝ} {x : M} {m m' : ℕ}

/-- A functional that vanishes near a point has the multiplicity zero there. -/
theorem VanishesAt.hasMultiplicity_zero (h : G.VanishesAt Λ x) : G.HasMultiplicity Λ 0 x := by
  obtain ⟨U, hU, h⟩ := h
  exact fun γ _ _ => .of_forall fun δ => ⟨U, hU, fun η hη hs => by simp [h η hη hs]⟩

/-- **Multiplicities are unique.** -/
theorem HasMultiplicity.eq [T2Space M] [CompactSpace M] (h : G.HasMultiplicity Λ m x)
    (h' : G.HasMultiplicity Λ m' x) (hx : G.field x ≠ 0) : m = m' := by
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by norm_num)
  obtain ⟨γ, rfl, hγ⟩ := exists_isMIntegralCurve_of_compactSpace
    (G.contMDiff_vector.of_le (by norm_num)) x
  obtain ⟨δ, ⟨⟨U, hU, h1⟩, U', hU', h2⟩, hδ⟩ :=
    (((h γ hγ rfl).and (h' γ hγ rfl)).and self_mem_nhdsWithin).exists
  obtain ⟨ρ, -, hρ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 3) (γ 0)).mem_iff.1
    (inter_mem (inter_mem hU hU')
      ((isOpen_ne_fun G.contMDiff.continuous continuous_const).mem_nhds hx))
  let η (z : M) : Fin 3 → ℝ := ρ z • G.field z
  have hη : G.IsTestForm η := by
    refine ⟨ρ.contMDiff.smul G.contMDiff, fun z hz => ?_⟩
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h3 => (hρ h3).2 hz] with w hw
    simp [η, hw]
  have hs : tsupport η ⊆ tsupport ρ := tsupport_smul_subset_left _ _
  have h3 : 0 < ∫ t in (-δ)..δ, η (γ t) ⬝ᵥ G.field (γ t) := by
    have hδ : 0 < δ := hδ
    have h4 (z : M) : η z ⬝ᵥ G.field z = ρ z * (G.field z ⬝ᵥ G.field z) := by
      simp [η, smul_dotProduct]
    have h5 := G.contMDiff.continuous.comp hγ.continuous
    have h6 (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    refine intervalIntegral.integral_pos (by linarith) ?_ (fun t _ => ?_)
      ⟨0, ⟨by linarith, hδ.le⟩, ?_⟩
    · exact ((hη.contMDiff.continuous.comp hγ.continuous).dotProduct h5).continuousOn
    · rw [h4]
      exact mul_nonneg ρ.nonneg (h6 _)
    · rw [h4, ρ.eq_one, one_mul]
      exact (h6 _).lt_of_ne' (dotProduct_self_eq_zero.not.2 hx)
  have h4 := (h1 η hη fun z hz => (hρ (hs hz)).1.1).symm.trans
    (h2 η hη fun z hz => (hρ (hs hz)).1.2)
  exact_mod_cast mul_right_cancel₀ h3.ne' h4

end ExactField

namespace PlugField

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L E μ : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M}

/-- The screen lies in the middle of the plug. -/
theorem screen_subset_middle (F : PlugField o ι a b c thin T L) (hT : 6 < T) :
    F.screen ⊆ F.middle := by
  have hs (x : M) (h0 : F.winding x = 0) : x ∈ F.middle := by
    obtain ⟨t, rfl⟩ := (F.winding_eq_zero_iff x).1 h0
    exact .inr ⟨(t, 0), by simpa using (half_pos F.short.radius_pos).le, rfl⟩
  rintro x ((hx | hx) | hx)
  · by_cases h0 : F.winding x = 0
    · exact hs x h0
    obtain ⟨q, hq, hqt, rfl⟩ := F.exists_page_eq hT (by norm_num) (by norm_num) hx h0
    exact .inl (.inl ⟨q, ⟨hq, by linarith [hqt.1], by linarith [hqt.2]⟩, rfl⟩)
  · by_cases h0 : F.winding x = 0
    · exact hs x h0
    obtain ⟨q, hq, hqt, rfl⟩ := F.exists_back_eq hT (by norm_num) (by linarith) hx h0
    exact .inl (.inr ⟨q, ⟨trivial, by linarith [hqt.1], by linarith [hqt.2]⟩, rfl⟩)
  · exact .inr hx

/-- Off the set `A` a variant is equal to the field of the plug. -/
theorem IsVariant.field_eq (h : F.IsVariant A G E μ) {x : M} (hx : x ∉ A) :
    G.field x = F.field x := by
  have h1 (a b : Fin 3 → ℝ) : G.field x ⬝ᵥ (a ⨯₃ b) = F.field x ⬝ᵥ (a ⨯₃ b) := by
    rw [← G.extDeriv_apply, ← F.extDeriv_apply,
      extDeriv_congr_of_eqOn h.isClosed.isOpen_compl (fun y hy => h.form_eq y hy) hx]
    simp only [h.frame_eq x hx]
  have h2 := h1 ![0, 1, 0] ![0, 0, 1]
  have h3 := h1 ![0, 0, 1] ![1, 0, 0]
  have h4 := h1 ![1, 0, 0] ![0, 1, 0]
  simp [cross_apply] at h2 h3 h4
  funext k
  fin_cases k
  exacts [h2, h3, h4]

/-- **In the middle of the plug** a variant is equal to the field of the plug, and has length
one. -/
theorem IsVariant.eventually_eq (h : F.IsVariant A G E μ) {x : M} (hx : x ∈ F.middle) :
    ∀ᶠ z in 𝓝 x, (∀ k, G.frame k z = F.frame k z) ∧ G.form z = F.form z ∧
      G.field z = F.field z ∧ G.field z ⬝ᵥ G.field z = 1 := by
  filter_upwards [h.isClosed.isOpen_compl.mem_nhds fun h1 =>
    disjoint_left.1 h.disjoint h1 hx] with z hz
  exact ⟨h.frame_eq z hz, h.form_eq z hz, h.field_eq hz,
    h.field_eq hz ▸ F.dotProduct_self z fun h1 => hz (h.handles_subset h1)⟩

end PlugField

end SeibergWitten.HeegaardPlug
