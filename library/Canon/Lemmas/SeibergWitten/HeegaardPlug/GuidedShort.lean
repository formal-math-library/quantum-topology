/-
Fields that follow a disc do not move near the short orbit.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HolomorphicBoxes
import Canon.Lemmas.SeibergWitten.VortexLine.TubeFields

/-!
# Fields that follow a disc, near the short orbit

The winding is small near the short orbit, and it is not small in the handles and on the lines
behind the pages. So a field that follows a disc is that of the diagram near the short orbit.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.exists_field_short`
-/

open Complex Filter HeegaardFloer Manifold Metric Set SymmetricProductSpace Topology
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ} {F : PlugField o ι a b c thin T L}
  {A : Set M} {w d : ℝ} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A neighbourhood of the orbit of a tube contains a smaller tube. -/
theorem _root_.SeibergWitten.VortexLine.LinearTube.exists_image_subset
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y} (t : LinearTube e) {U : Set M} (hU : IsOpen U)
    (h : ∀ s, t (s, 0) ∈ U) :
    ∃ r ∈ Ioo 0 t.radius, t.image r ⊆ U := by
  obtain ⟨u, v, -, hv, hu, h0, huv⟩ := generalized_tube_lemma (isCompact_Icc (a := 0)
    (b := t.period)) (isCompact_singleton (x := (0 : ℂ)))
    (t.contMDiffOn.continuousOn.isOpen_inter_preimage (isOpen_lt continuous_snd.norm
      continuous_const) hU) (by
      rintro ⟨s, z⟩ ⟨-, rfl : z = 0⟩
      exact ⟨by simpa using t.radius_pos, h s⟩)
  obtain ⟨r, hr, hrv⟩ := Metric.isOpen_iff.1 hv 0 (h0 rfl)
  refine ⟨min r (t.radius / 2), ⟨lt_min hr (half_pos t.radius_pos), (min_le_right _ _).trans_lt
    (half_lt_self t.radius_pos)⟩, ?_⟩
  rintro _ ⟨p, hp : ‖p.2‖ < _, rfl⟩
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico t.period_pos p.1 0
  have h1 := huv (a := (p.1 + k • t.period, p.2)) ⟨hu ⟨hk.1, by simpa using hk.2.le⟩,
    hrv (mem_ball_zero_iff.2 (hp.trans_le (min_le_left _ _)))⟩
  rw [← (t.eq_iff (p.1 + k • t.period, p.2) p h1.1 h1.1).2 ⟨rfl, -k, by simp⟩]
  exact h1.2

/-- In the tube about the short orbit a field that follows a disc does not move where the winding is
small. -/
theorem AlignedField.IsGuided.field_short {K κ ℓ η : ℝ} {q : ℂ → SymmetricProductSpace S g}
    {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
    {X : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} (h : N.IsGuided K κ ℓ η q G ξ X) (hμ : 0 < μ)
    (hB : H.core < B) (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖)
    (hFN : ∀ y ∈ F.short.image F.short.radius, ∀ k, N.frame k y = F.frame k y) (s : ℝ) {y : M}
    (hy : y ∈ F.short.image F.short.radius) (hw : ‖F.winding y‖ < 1 / 2) :
    (G s).field y = ![1, 0, 0] := by
  have h2 : ∀ᶠ x in 𝓝 y, (G s).form x = F.form x := by
    filter_upwards [(isOpen_lt F.contMDiff_winding.continuous.norm continuous_const).mem_nhds hw]
      with x (hx : ‖F.winding x‖ < 1 / 2)
    rw [h.form_eq, N.form_eq]
    · rintro j ⟨p, hp, rfl⟩
      refine (hH j _ ((N.handle j).map_source ?_)).not_gt hx
      rw [(N.isScaled j).source_eq]
      exact closedBall_subset_ball hB hp
    · rintro j p hp - rfl
      have h3 := h.mem_lineDomain j p hp.1 hp.2.le
      obtain ⟨t, ht, h4⟩ := N.exists_page_eq_line j p h3
      have h5 : |p.1.im| < δ := by
        have h6 : 0 < δ := pos_of_mul_pos_left ((abs_nonneg _).trans_lt h3.2) (Real.exp_nonneg _)
        refine h3.2.trans_le (mul_le_of_le_one_right h6.le (Real.exp_le_one_iff.2 ?_))
        exact div_nonpos_of_nonpos_of_nonneg (by linarith [le_max_right p.2 0]) hμ.le
      have h6 : (2 * π / T * (t * I) : ℂ).re = 0 := by
        rw [← ofReal_ofNat, ← ofReal_mul, ← ofReal_div, re_ofReal_mul, re_ofReal_mul, I_re,
          mul_zero, mul_zero]
      rw [← h4, F.winding_page _ ht, N.height_eq_zero j p.1 h5, ofReal_zero, zero_add, norm_exp, h6,
        Real.exp_zero] at hx
      norm_num at hx
  obtain ⟨p, hp, rfl⟩ := hy
  rw [ExactField.field_eq_of_eventually h2 fun k => ?_, F.field_short p hp]
  rw [h.frame_eq s]
  exact hFN _ ⟨p, hp, rfl⟩ k

/-- **Near the short orbit** a field that follows a disc does not move. -/
theorem AlignedField.IsGuided.exists_field_short {K κ ℓ η : ℝ} {q : ℂ → SymmetricProductSpace S g}
    {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
    {X : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} (h : N.IsGuided K κ ℓ η q G ξ X) (hμ : 0 < μ)
    (hB : H.core < B) (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖)
    (hFN : ∀ y ∈ F.short.image F.short.radius, ∀ k, N.frame k y = F.frame k y) {κ' : ℝ}
    (hκ' : 0 < κ') {V : Set M} (hV : ∀ x ∈ V, κ' < ‖F.winding x‖) :
    ∃ ρ ∈ Ioo 0 F.short.radius, Disjoint V (F.short.image ρ) ∧
      ∀ s, ∀ y ∈ F.short.image ρ, (G s).field y = ![1, 0, 0] := by
  have hU : IsOpen {x | ‖F.winding x‖ < min κ' (1 / 2)} :=
    isOpen_lt F.contMDiff_winding.continuous.norm continuous_const
  obtain ⟨ρ, hρ, h1⟩ := F.short.exists_image_subset hU fun t => by
    rw [mem_ofPred_eq, (F.winding_eq_zero_iff _).2 ⟨t, rfl⟩, norm_zero]
    positivity
  refine ⟨ρ, hρ, disjoint_left.2 fun x hx hxρ => (hV x hx).not_ge
    ((h1 hxρ).le.trans (min_le_left _ _)), fun s y hy => ?_⟩
  obtain ⟨p, hp, rfl⟩ := hy
  exact h.field_short hμ hB hH hFN s ⟨p, lt_trans hp hρ.2, rfl⟩
    ((h1 ⟨p, hp, rfl⟩).trans_le (min_le_right _ _))

end SeibergWitten.HeegaardPlug
