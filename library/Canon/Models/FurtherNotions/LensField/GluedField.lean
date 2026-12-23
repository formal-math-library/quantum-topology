/-
Compatible fields of diagrams of genus one made of two halves of the Clifford field.
-/
import Canon.Models.FurtherNotions.LensField.PulledField

/-!
# Two halves of the Clifford field

Let a closed three-manifold be covered by two open sets, where a function `P` is less than `11/20`
and where it is more than `9/20`, which are copies of the parts of the three-sphere with these
values of `x₀² + x₁²`.  A field that is the Clifford field on both copies is compatible with the
Heegaard torus `P = 1/2`, the lower circle of the first copy and the upper circle of the second.

## Main result

* `FurtherNotions.LensField.IsGlued.isCompatibleField`: the field is compatible.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Manifold FloerAnalysis FloerAnalysis.CliffordGradient
open FloerAnalysis.SphereVectorField (field)
open HeegaardFloer.IsGeneratorSpinClass (IsCompatibleField)

noncomputable section

namespace FurtherNotions.LensField

/-- Euclidean four-space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The field `w` is the Clifford field seen through `k₁` where `P < 11/20` and through `k₂` where
`P > 9/20`, both maps being bijective onto the parts of the sphere with these values of
`x₀² + x₁²`. -/
structure IsGlued (P : M → ℝ) (k₁ k₂ : M → S3) (w : ∀ q : M, TangentSpace (𝓡 3) q) : Prop where
  /-- The first part. -/
  lower : IsPulled k₁ {q | P q < 11 / 20} w
  /-- The second part. -/
  upper : IsPulled k₂ {q | 9 / 20 < P q} w
  /-- The first map is bijective. -/
  bijOn_lower : BijOn k₁ {q | P q < 11 / 20} {x | normFst x < 11 / 20}
  /-- The second map is bijective. -/
  bijOn_upper : BijOn k₂ {q | 9 / 20 < P q} {x | 9 / 20 < normFst x}
  /-- The function read through the first map. -/
  normFst_lower : ∀ q, P q < 11 / 20 → normFst (k₁ q) = P q
  /-- The function read through the second map. -/
  normFst_upper : ∀ q, 9 / 20 < P q → normFst (k₂ q) = P q

namespace IsGlued

variable {P : M → ℝ} {k₁ k₂ : M → S3} {w : ∀ q : M, TangentSpace (𝓡 3) q}
  (h : IsGlued P k₁ k₂ w)

include h

/-- The function grows along the trajectories. -/
theorem hasDerivAt {γ : ℝ → M} (hγ : IsMIntegralCurve γ w) (t : ℝ) :
    HasDerivAt (fun t => P (γ t)) (2 * (P (γ t) * (1 - P (γ t)))) t := by
  have key : ∀ {k : M → S3} {U : Set M}, IsPulled k U w → (∀ q ∈ U, normFst (k q) = P q) →
      γ t ∈ U → HasDerivAt (fun t => P (γ t)) (2 * (P (γ t) * (1 - P (γ t)))) t := by
    intro k U hU hP ht
    have hd := fun i : Fin 4 => (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) i).hasFDerivAt
      |>.comp_hasDerivAt t (hU.hasDerivAt hγ ht)
    have hn : ∀ᶠ s in 𝓝 t, P (γ s) = normFst (k (γ s)) :=
      ((hγ t).continuousAt.eventually (hU.isOpen.mem_nhds ht)).mono fun s hs => (hP _ hs).symm
    refine ((((hd 0).pow 2).add ((hd 1).pow 2)).congr_deriv ?_).congr_of_eventuallyEq hn
    have h1 := sum_fst (k (γ t) : E4)
    have h2 := normFst_add_normSnd (k (γ t))
    rw [← hP _ ht]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    linear_combination (norm := (simp; ring)) 2 * h1 + (2 * normFst (k (γ t) : E4)) * h2
  rcases lt_or_ge (P (γ t)) (11 / 20) with ht | ht
  · exact key h.lower h.normFst_lower ht
  · exact key h.upper h.normFst_upper (lt_of_lt_of_le (by norm_num) ht)

/-- The values of the function. -/
theorem mem_Icc (q : M) : P q ∈ Icc (0 : ℝ) 1 := by
  have key : ∀ x : S3, normFst x ∈ Icc (0 : ℝ) 1 := fun x => by
    have h1 := normFst_add_normSnd x
    have h2 : 0 ≤ normFst (x : E4) := by rw [normFst]; positivity
    have h3 : 0 ≤ normSnd (x : E4) := by rw [normSnd]; positivity
    exact ⟨h2, by linarith⟩
  rcases lt_or_ge (P q) (11 / 20) with hq | hq
  · exact h.normFst_lower q hq ▸ key _
  · exact h.normFst_upper q (lt_of_lt_of_le (by norm_num) hq) ▸ key _

/-- The function does not fall along the trajectories. -/
theorem monotone {γ : ℝ → M} (hγ : IsMIntegralCurve γ w) : Monotone fun t => P (γ t) :=
  monotone_of_hasDerivAt_nonneg (h.hasDerivAt hγ) fun _ =>
    mul_nonneg zero_le_two (mul_nonneg (h.mem_Icc _).1 (sub_nonneg.2 (h.mem_Icc _).2))

/-- A trajectory from the torus stays in the first part before and in the second part after. -/
theorem exists_Ioo {γ : ℝ → M} (hγ : IsMIntegralCurve γ w) (h0 : P (γ 0) = 1 / 2) :
    (∀ᶠ t in atBot, ∃ x y, (0 : ℝ) ∈ Ioo x y ∧ t ∈ Ioo x y ∧ ∀ s ∈ Ioo x y, P (γ s) < 11 / 20) ∧
      ∀ᶠ t in atTop, ∃ x y, (0 : ℝ) ∈ Ioo x y ∧ t ∈ Ioo x y ∧
        ∀ s ∈ Ioo x y, 9 / 20 < P (γ s) := by
  have hc := (h.hasDerivAt hγ 0).continuousAt
  have hm := h.monotone hγ
  constructor
  · obtain ⟨b, hb, hlt⟩ := exists_Ico_subset_of_mem_nhds
      (hc.eventually (Iio_mem_nhds (show P (γ 0) < 11 / 20 by rw [h0]; norm_num)))
      (exists_gt (0 : ℝ))
    filter_upwards [eventually_le_atBot 0] with t ht
    refine ⟨t - 1, b, ⟨by linarith, hb⟩, ⟨by linarith, by linarith⟩, fun s hs => ?_⟩
    rcases le_or_gt s 0 with hs0 | hs0
    · exact (hm hs0).trans_lt (hlt ⟨le_rfl, hb⟩)
    · exact hlt ⟨hs0.le, hs.2⟩
  · obtain ⟨b, hb, hlt⟩ := exists_Ioc_subset_of_mem_nhds
      (hc.eventually (Ioi_mem_nhds (show 9 / 20 < P (γ 0) by rw [h0]; norm_num)))
      (exists_lt (0 : ℝ))
    filter_upwards [eventually_ge_atTop 0] with t ht
    refine ⟨b, t + 1, ⟨hb, by linarith⟩, ⟨by linarith, by linarith⟩, fun s hs => ?_⟩
    rcases le_or_gt 0 s with hs0 | hs0
    · exact (show 9 / 20 < P (γ 0) from hlt ⟨hb, le_rfl⟩).trans_le (hm hs0)
    · exact hlt ⟨hs.1, hs0.le⟩

/-- The height of the Clifford field read through the two maps. -/
theorem exists_height : ∃ f : M → ℝ, (∀ q, P q < 11 / 20 → f q = height (k₁ q)) ∧
    ∀ q, 9 / 20 < P q → f q = height (k₂ q) := by
  classical
  refine ⟨fun q => if P q < 11 / 20 then height (k₁ q) else height (k₂ q),
    fun q hq => if_pos hq, fun q hq => ?_⟩
  beta_reduce
  split_ifs with hq'
  · have h1 := normFst_add_normSnd (k₁ q)
    have h2 := normFst_add_normSnd (k₂ q)
    have e1 := h.normFst_lower q hq'
    have e2 := h.normFst_upper q hq
    rw [height, height, speed_eq_zero (by linarith), speed_eq_zero (by linarith),
      speed_eq_zero (by linarith), speed_eq_zero (by linarith), e1, e2,
      show normSnd (k₁ q : E4) = normSnd (k₂ q : E4) by linarith]
    ring
  · rfl

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]

/-- **The field is compatible** with the torus, the circle over the lower circle of the Clifford
field in the first part and the one over its upper circle in the second. -/
theorem isCompatibleField {α β : Fin 1 → Circle → M}
    (hα : range (α 0) = {q | P q = 1 / 2 ∧ k₁ q ∈ lowerPoints})
    (hβ : range (β 0) = {q | P q = 1 / 2 ∧ k₂ q ∈ upperPoints}) :
    IsCompatibleField {q | P q ≤ 1 / 2} {q | 1 / 2 ≤ P q} α β w := by
  obtain ⟨f, hf₁, hf₂⟩ := h.exists_height
  have hcases : ∀ q, P q < 11 / 20 ∨ 9 / 20 < P q := fun q => (lt_or_ge (P q) (11 / 20)).imp_right
    fun hq => lt_of_lt_of_le (by norm_num) hq
  have hw : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun q => (⟨q, w q⟩ : TangentBundle (𝓡 3) M)) :=
    fun q => (hcases q).elim (fun hq => h.lower.contMDiffAt hq) fun hq => h.upper.contMDiffAt hq
  have hl : ∀ (c : ℝ) (hc : 0 ^ 2 + 0 ^ 2 + c ^ 2 + 0 ^ 2 = (1 : ℝ)), ∃ a, P a = 0 ∧
      k₁ a = point 0 0 c 0 hc := fun c hc => by
    have h0 : normFst (point 0 0 c 0 hc : E4) = 0 := by simp [coe_point, normFst]
    obtain ⟨a, ha, hka⟩ := h.bijOn_lower.surjOn (show normFst (point 0 0 c 0 hc : E4) < 11 / 20 by
      rw [h0]; norm_num)
    exact ⟨a, by rw [← h.normFst_lower a ha, hka, h0], hka⟩
  have hu : ∀ (c : ℝ) (hc : c ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 = (1 : ℝ)), ∃ b, P b = 1 ∧
      k₂ b = point c 0 0 0 hc := fun c hc => by
    have h0 : normFst (point c 0 0 0 hc : E4) = 1 := by simpa [coe_point, normFst] using hc
    obtain ⟨b, hb, hkb⟩ := h.bijOn_upper.surjOn (show 9 / 20 < normFst (point c 0 0 0 hc : E4) by
      rw [h0]; norm_num)
    exact ⟨b, by rw [← h.normFst_upper b hb, hkb, h0], hkb⟩
  obtain ⟨a₀, ha₀, hka₀⟩ := hl 1 (by norm_num)
  obtain ⟨a, ha, hka⟩ := hl (-1) (by norm_num)
  obtain ⟨b₀, hb₀, hkb₀⟩ := hu 1 (by norm_num)
  obtain ⟨b, hb, hkb⟩ := hu (-1) (by norm_num)
  have hU : ∀ {q}, P q = 0 → P q < 11 / 20 := fun hq => by rw [hq]; norm_num
  have hV : ∀ {q}, P q = 1 → 9 / 20 < P q := fun hq => by rw [hq]; norm_num
  have hhalf : ∀ (x : S3), normFst x = 1 / 2 → normFst x = normSnd x := fun x hx => by
    linarith [normFst_add_normSnd x]
  have hzero : ∀ q, w q = 0 ↔ (q = a₀ ∨ q = a) ∨ q = b₀ ∨ q = b := fun q => by
    rcases hcases q with hq | hq
    · have h1 : ∀ {x}, P x = 0 → (k₁ q = k₁ x ↔ q = x) := fun hx =>
        h.bijOn_lower.injOn.eq_iff hq (hU hx)
      have h2 : ∀ {c : ℝ} (hc), k₁ q ≠ point c 0 0 0 hc := fun {c} hc e => by
        have h3 := h.normFst_lower q hq
        rw [e, coe_point, normFst] at h3
        simp at h3 hc
        linarith
      rw [h.lower.eq_zero_iff hq, field_eq_zero_iff, ← hka₀, ← hka, h1 ha₀, h1 ha]
      exact (or_iff_left (not_or.2 ⟨h2 _, h2 _⟩)).trans
        (or_iff_left (by rintro (rfl | rfl) <;> linarith)).symm
    · have h1 : ∀ {x}, P x = 1 → (k₂ q = k₂ x ↔ q = x) := fun hx =>
        h.bijOn_upper.injOn.eq_iff hq (hV hx)
      have h2 : ∀ {c : ℝ} (hc), k₂ q ≠ point 0 0 c 0 hc := fun {c} hc e => by
        have h3 := h.normFst_upper q hq
        rw [e, coe_point, normFst] at h3
        simp at h3
        linarith
      rw [h.upper.eq_zero_iff hq, field_eq_zero_iff, ← hkb₀, ← hkb, h1 hb₀, h1 hb]
      exact (or_iff_right (not_or.2 ⟨h2 _, h2 _⟩)).trans
        (or_iff_right (by rintro (rfl | rfl) <;> linarith)).symm
  refine ⟨hw, a₀, b₀, fun _ => a, fun _ => b, f, 0, ?_, ?_, fun i j _ => Subsingleton.elim i j,
    fun i j _ => Subsingleton.elim i j, ?_, ?_, fun q => ?_,
    ⟨?_, fun _ => ?_, fun _ => ?_, ?_⟩, fun q => ?_, fun q hq => ?_,
    ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩, fun i => ?_, fun i => ?_⟩
  · rintro q (rfl | ⟨i, rfl⟩)
    · norm_num [ha₀]
    · norm_num [ha]
  · rintro q (rfl | ⟨i, rfl⟩)
    · norm_num [hb₀]
    · norm_num [hb]
  · rintro ⟨i, rfl⟩
    have := congrArg (fun q : S3 => (q : E4) 2) (hka.symm.trans hka₀)
    simp [coe_point] at this
    norm_num at this
  · rintro ⟨i, rfl⟩
    have := congrArg (fun q : S3 => (q : E4) 0) (hkb.symm.trans hkb₀)
    simp [coe_point] at this
    norm_num at this
  · simp only [hzero, range_const, mem_union, mem_insert_iff, mem_singleton_iff]
  · exact h.lower.hasStandardZero (hU ha₀) (hka₀ ▸ hasStandardZero_snd (Or.inl rfl) (coe_point ..)
      (Or.inl ⟨rfl, rfl⟩))
  · exact h.lower.hasStandardZero (hU ha) (hka ▸ hasStandardZero_snd (Or.inr rfl) (coe_point ..)
      (Or.inr ⟨rfl, rfl⟩))
  · exact h.upper.hasStandardZero (hV hb) (hkb ▸ hasStandardZero_fst (Or.inr rfl) (coe_point ..)
      (Or.inr ⟨rfl, rfl⟩))
  · exact h.upper.hasStandardZero (hV hb₀) (hkb₀ ▸ hasStandardZero_fst (Or.inl rfl) (coe_point ..)
      (Or.inl ⟨rfl, rfl⟩))
  · exact (hcases q).elim (fun hq => (h.lower.height_increases hf₁ hq).1)
      fun hq => (h.upper.height_increases hf₂ hq).1
  · exact (hcases q).elim (fun hq' => (h.lower.height_increases hf₁ hq').2 hq)
      fun hq' => (h.upper.height_increases hf₂ hq').2 hq
  · have hq' : P q < 11 / 20 := lt_of_le_of_lt hq.1 (by norm_num)
    rw [hf₁ q hq', height_eq_zero (hhalf _ ((h.normFst_lower q hq').trans (le_antisymm hq.1 hq.2)))]
  · have hq' : P q < 11 / 20 := lt_of_le_of_lt hq.1 (by norm_num)
    have h1 : P q < 1 / 2 := not_le.1 hq.2
    rw [hf₁ q hq']
    refine height_neg ?_
    linarith [normFst_add_normSnd (k₁ q), h.normFst_lower q hq']
  · have hq' : 9 / 20 < P q := lt_of_lt_of_le (by norm_num) hq.1
    have h1 : 1 / 2 < P q := not_le.1 hq.2
    rw [hf₂ q hq']
    refine height_pos ?_
    linarith [normFst_add_normSnd (k₂ q), h.normFst_upper q hq']
  · obtain rfl := Subsingleton.elim 0 i
    rw [hα]
    ext q
    have key : P q = 1 / 2 → (k₁ q ∈ lowerPoints ↔ ∃ γ : ℝ → M, IsMIntegralCurve γ w ∧ γ 0 = q ∧
        Tendsto γ atBot (𝓝 a)) := fun hq => by
      rw [h.lower.exists_curve_iff h.bijOn_lower.injOn hw (hU ha) fun γ hγ h0 =>
        (h.exists_Ioo hγ (h0 ▸ hq)).1, hka]
      exact mem_lowerPoints_iff (hhalf _ ((h.normFst_lower q (by rw [hq]; norm_num)).trans hq))
    exact ⟨fun hq => ⟨⟨hq.1.le, hq.1.ge⟩, (key hq.1).1 hq.2⟩,
      fun hq => ⟨le_antisymm hq.1.1 hq.1.2, (key (le_antisymm hq.1.1 hq.1.2)).2 hq.2⟩⟩
  · obtain rfl := Subsingleton.elim 0 i
    rw [hβ]
    ext q
    have key : P q = 1 / 2 → (k₂ q ∈ upperPoints ↔ ∃ γ : ℝ → M, IsMIntegralCurve γ w ∧ γ 0 = q ∧
        Tendsto γ atTop (𝓝 b)) := fun hq => by
      rw [h.upper.exists_curve_iff h.bijOn_upper.injOn hw (hV hb) fun γ hγ h0 =>
        (h.exists_Ioo hγ (h0 ▸ hq)).2, hkb]
      exact mem_upperPoints_iff (hhalf _ ((h.normFst_upper q (by rw [hq]; norm_num)).trans hq))
    exact ⟨fun hq => ⟨⟨hq.1.le, hq.1.ge⟩, (key hq.1).1 hq.2⟩,
      fun hq => ⟨le_antisymm hq.1.1 hq.1.2, (key (le_antisymm hq.1.1 hq.1.2)).2 hq.2⟩⟩

end IsGlued

end FurtherNotions.LensField

end
