/-
The fields of a resting leg of a turn are nowhere opposite to the aligned field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnBases

/-!
# The aligned field along the resting legs of a turn

On three legs of a turn about a handle nothing moves near the lines of the moving point. The fields
of these legs move smoothly, they have the zeros of the aligned field, and they are nowhere opposite
to it.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsTurnWay.exists_le_of_restingLeg`: their directions.
* `SeibergWitten.HeegaardPlug.AlignedField.IsTurnWay.eq_zero_of_restingLeg`: their zeros.
-/

open HeegaardFloer Manifold Matrix Metric Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}

/-- Variants have zeros only where the aligned field has them. -/
private theorem field_eq_zero_of_isVariant (N : AlignedField F A H P ν ε δ μ B) (hH : H.core < B)
    {G : ExactField o} {E' μ' : ℝ} (hG : F.IsVariant A G E' μ') {z : M} (hz : G.field z = 0) :
    N.field z = 0 := by
  have h0 (j) : N.field (N.handle j 0) = 0 := by
    rw [(N.isScaled j).field_apply 0 (mem_ball_self (H.core_pos.trans hH)), H.field_zero,
      smul_zero]
  obtain ⟨i, rfl | rfl⟩ := hG.eq_of_field_eq_zero z hz
  · simpa using (congrArg N.field (N.handle_zero (.inl i))).symm.trans (h0 _)
  · simpa using (congrArg N.field (N.handle_zero (.inr i))).symm.trans (h0 _)

namespace IsTurnWay

variable {y : SymmetricProductSpace S g} {x : Fin g ⊕ Fin g → ℝ} {j : Fin g ⊕ Fin g} {ζ : ℝ}
  {G G₀ G₁ : ExactField o} {Θ : Fin 3 → ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K K' : ℝ × ℝ → ExactField o}
  (h : N.IsTurnWay y x j ζ G G₀ G₁ Θ K K')
include h

/-- The fields of the last leg are nowhere opposite to the aligned field. -/
private theorem field_eq_zero_of_mem_segment_last (hT : 6 < T) (hH : H.core < B)
    (hG₀ : G₀.frame = N.frame) (hG₁ : G₁.frame = N.frame) {u : ℝ} (hu : 6 ≤ u) {z : M}
    (hz : (0 : Fin 3 → ℝ) ∈ segment ℝ (N.field z) ((K' (u, 1)).field z)) : N.field z = 0 := by
  have hV := h.isVariantFamily_straight.isVariant (u, 1)
  obtain ⟨a, b, ha, hb, hab, hz⟩ := hz
  by_cases hzA : z ∈ A
  · obtain ⟨f, -, hf⟩ := h.exists_rising
    have hs : z ∉ interior F.screen := fun h1 =>
      disjoint_left.1 hV.disjoint hzA (F.screen_subset_middle hT (interior_subset h1))
    by_contra hN
    have hne {G' : ExactField o} {E' μ' : ℝ} (hG' : F.IsVariant A G' E' μ') : G'.field z ≠ 0 :=
      fun h1 => hN (N.field_eq_zero_of_isVariant hH hG' h1)
    have hgrad {G' : ExactField o} (hG' : G'.frame = N.frame) :
        G'.gradient f z = N.gradient f z := by
      funext k
      rw [ExactField.gradient, ExactField.gradient, hG']
    have h1 := hf 0 _ (.inr (.inr (.inr rfl))) z hs hN
    have h2 : 0 < N.gradient f z ⬝ᵥ (K (6, 1)).field z := by
      have h3 : partOfWay K 4 1 = K (5, 0) := by
        rw [partOfWay, projIcc_right]
        norm_num
      have h4 := hf 1 _ (.inr (.inl rfl)) z hs
      rw [h3, hgrad ((h.isCopyWay.frame_slide' 5 (by norm_num)).trans hG₁)] at h4
      rw [(h.isCopyWay.finish 1).2]
      exact h4 (hne (h.isVariantFamily.isVariant _))
    have h3 : 0 < N.gradient f z ⬝ᵥ G₀.field z := by
      have h4 := hf 0 _ (.inr (.inr (.inl rfl))) z hs
      rw [hgrad hG₀, ← h.isStraightWay.field_finish 1] at h4
      rw [← h.isStraightWay.field_finish 1]
      exact h4 (hne (h.isVariantFamily_straight.isVariant _))
    have h4 := congrArg (N.gradient f z ⬝ᵥ ·) hz
    have h5 := Real.smoothTransition.nonneg (u - 6)
    have h6 := Real.smoothTransition.le_one (u - 6)
    simp only [h.isStraightWay.field_last u hu, Pi.add_apply, Pi.smul_apply, dotProduct_add,
      dotProduct_smul, dotProduct_zero, smul_eq_mul] at h4
    set t := Real.smoothTransition (u - 6)
    have h7 : 0 < (1 - t) * (N.gradient f z ⬝ᵥ (K (6, 1)).field z) +
        t * (N.gradient f z ⬝ᵥ G₀.field z) := by
      obtain h8 | h8 := h5.eq_or_lt
      · simpa [← h8] using h2
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h6) h2.le) (mul_pos h8 h3)
    obtain ha | ha := ha.eq_or_lt
    · rw [← ha, zero_add] at hab
      rw [← ha, hab, zero_mul, zero_add, one_mul] at h4
      exact h7.ne' h4
    · exact (add_pos_of_pos_of_nonneg (mul_pos ha h1) (mul_nonneg hb h7.le)).ne' h4
  · have h1 : (K' (u, 1)).field z = N.field z := by
      refine (hV.field_eq hzA).trans (ExactField.field_eq_of_eventually ?_ fun k =>
        (N.frame_eq z hzA k).symm)
      filter_upwards [hV.isClosed.isOpen_compl.mem_nhds hzA] with q hq
      refine (N.form_eq q fun j hj => hq ?_).symm
      obtain ⟨p, hp, rfl⟩ := hj
      exact N.handle_subset j ((N.handle j).map_source
        ((N.isScaled j).source_eq ▸ closedBall_subset_ball hH hp))
    rwa [h1, ← add_smul, hab, one_smul] at hz

/-- **The directions of the fields of a resting leg** stay away from those opposite to the aligned
field, in the frame of each field. -/
theorem exists_le_of_restingLeg [CompactSpace M] (hT : 6 < T) (hH : H.core < B)
    (hG₀ : G₀.frame = N.frame) (hG₁ : G₁.frame = N.frame) {D : ℝ → ExactField o}
    (hD : D = (fun t => K (1 - t, 0)) ∨ D = (fun t => K (2 + t, 0)) ∨
      D = fun t => K' (6 + t, 1)) :
    ∃ k > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z,
      k ≤ 1 + N.exchangeUnit (N.inFrame (D t)).field z ⬝ᵥ N.exchangeUnit (D t).field z := by
  obtain rfl | rfl | rfl := hD
  · obtain ⟨k, hk, h1⟩ := h.exists_le_one_add_exchangeUnit hT hH
    exact ⟨k, hk, fun t ht z => h1 _ (.inl ⟨by linarith [ht.2], by linarith [ht.1]⟩) z⟩
  · obtain ⟨k, hk, h1⟩ := h.exists_le_one_add_exchangeUnit hT hH
    exact ⟨k, hk, fun t ht z => h1 _ (.inl ⟨by linarith [ht.1], by linarith [ht.2]⟩) z⟩
  · have h1 : Continuous fun p : ℝ × M => (K' (p.1, 1)).field p.2 :=
      (h.isVariantFamily_straight.isMildPath (γ := fun u : ℝ => (u, (1 : ℝ)))
        (contDiff_id.prodMk contDiff_const)).isSmoothFunctionFamily_field.continuous
    obtain ⟨k, hk, h2⟩ := AlignedField.exists_le_one_add_exchangeUnit hH
      (isCompact_Icc (a := (6 : ℝ)) (b := 7)) (v := fun _ => N.field)
      (v' := fun u => (K' (u, 1)).field) (N.contMDiff.continuous.comp continuous_snd) h1
      fun u hu z hz => h.field_eq_zero_of_mem_segment_last hT hH hG₀ hG₁ hu.1 hz
    refine ⟨k, hk, fun t ht z => ?_⟩
    rw [ExactField.inFrame_eq_self (N := N.toExactField)
      ((h.isStraightWay.frame_eq _).trans hG₁)]
    exact h2 _ ⟨by linarith [ht.1], by linarith [ht.2]⟩ z

/-- A resting leg runs in a family of variants. -/
private theorem exists_isVariantFamily {D : ℝ → ExactField o}
    (hD : D = (fun t => K (1 - t, 0)) ∨ D = (fun t => K (2 + t, 0)) ∨
      D = fun t => K' (6 + t, 1)) : ∃ (K₁ : ℝ × ℝ → ExactField o) (γ : ℝ → ℝ × ℝ),
        F.IsVariantFamily A L ζ K₁ ∧ ContDiff ℝ ∞ γ ∧ D = fun t => K₁ (γ t) := by
  obtain rfl | rfl | rfl := hD
  · exact ⟨K, fun t => (1 - t, 0), h.isVariantFamily, by fun_prop, rfl⟩
  · exact ⟨K, fun t => (2 + t, 0), h.isVariantFamily, by fun_prop, rfl⟩
  · exact ⟨K', fun t => (6 + t, 1), h.isVariantFamily_straight, by fun_prop, rfl⟩

/-- **The fields of a resting leg** move smoothly. -/
theorem contMDiff_field_of_restingLeg {D : ℝ → ExactField o}
    (hD : D = (fun t => K (1 - t, 0)) ∨ D = (fun t => K (2 + t, 0)) ∨
      D = fun t => K' (6 + t, 1)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × M => (D p.1).field p.2 := by
  obtain ⟨K₁, γ, hK₁, hγ, rfl⟩ := h.exists_isVariantFamily hD
  exact (hK₁.isMildPath hγ).isSmoothFunctionFamily_field

/-- **The fields of a resting leg** have zeros only where the aligned field has them. -/
theorem eq_zero_of_restingLeg (hH : H.core < B) {D : ℝ → ExactField o}
    (hD : D = (fun t => K (1 - t, 0)) ∨ D = (fun t => K (2 + t, 0)) ∨
      D = fun t => K' (6 + t, 1)) {t : ℝ} {z : M} (hz : (D t).field z = 0) : N.field z = 0 := by
  obtain ⟨K₁, γ, hK₁, -, rfl⟩ := h.exists_isVariantFamily hD
  exact N.field_eq_zero_of_isVariant hH (hK₁.isVariant _) hz

end IsTurnWay

end SeibergWitten.HeegaardPlug.AlignedField
