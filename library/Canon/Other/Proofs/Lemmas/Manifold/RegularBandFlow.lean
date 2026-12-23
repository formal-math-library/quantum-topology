import Canon.Other.Proofs.Lemmas.Manifold.FlowSpeed
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Two levels of a band with a transversal function

Let the values of `u` between `a` and `b` be regular and taken on a compact set, and let a second
function be transversal to `u` at its zeros there. A flow carries the points where `b ≤ u` to those
where `a ≤ u`; on the upper level it keeps the sign of the second function and moves its zeros
inside connected sets of zeros in the band.

## Main results

* `Canon.exists_homeomorph_bandLevels`
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {γ : ℝ → M} {u : M → ℝ} {a b : ℝ}

/-- A curve of a field that raises a function at unit speed on a band of values crosses the band
upwards in the time of its width, and no faster. -/
private theorem fence (hγ : IsMIntegralCurve γ X) (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ u)
    (hX : ∀ y, u y ∈ Icc a b → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) u y (X y) = (1 : ℝ)) (hab : a ≤ b) :
    (a ≤ u (γ 0) → b ≤ u (γ (b - a))) ∧ (u (γ 0) ≤ a → u (γ (b - a)) ≤ b) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  set s := b - a
  have hs : 0 < s := sub_pos.2 hlt
  set F := fun t => u (γ t)
  let F' : ℝ → ℝ := fun t => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) u (γ t) (X (γ t))
  have hF : ∀ t, HasDerivAt F (F' t) t := fun t =>
    hasDerivAt_map_curve hγ ((hu _).mdifferentiableAt (by simp)) rfl
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun t => (hF t).continuousAt
  have hlin : ∀ c : ℝ, ∀ t, HasDerivAt (fun t => a + c * t) c t := fun c t => by
    simpa using ((hasDerivAt_id' t).const_mul c).const_add a
  constructor <;> intro h0
  · by_contra! hb
    obtain ⟨c, hc0, hc1⟩ := exists_between
      (show max 0 ((F s - a) / s) < 1 from max_lt one_pos (by rw [div_lt_one hs]; linarith))
    have hle := image_le_of_deriv_right_lt_deriv_boundary' (f := fun t => a + c * t)
      (f' := fun _ => c) (B := F) (B' := F') (a := 0) (b := s) (by fun_prop)
      (fun t _ => (hlin c t).hasDerivWithinAt) (by simpa [F] using h0) hFc.continuousOn
      (fun t _ => (hF t).hasDerivWithinAt) (fun t ht he => ?_) (right_mem_Icc.2 hs.le)
    · have := (le_max_right _ _).trans_lt hc0
      rw [div_lt_iff₀ hs] at this
      exact (lt_irrefl (F s)) (lt_of_lt_of_le (by linarith) hle)
    · show c < F' t
      refine hc1.trans_eq (hX _ ?_).symm
      show F t ∈ _
      rw [← he]
      have hc : 0 < c := (le_max_left _ _).trans_lt hc0
      constructor <;> nlinarith [ht.1, ht.2]
  · by_contra! hb
    have hev : ∀ᶠ c in 𝓝[>] (1 : ℝ), b < F (s / c) := by
      refine Eventually.filter_mono nhdsWithin_le_nhds ?_
      refine (hFc.continuousAt.comp (f := fun c => s / c)
        (continuousAt_const.div continuousAt_id one_ne_zero)).tendsto.eventually_const_lt ?_
      simpa [F] using hb
    obtain ⟨c, hbc, hc⟩ := (hev.and self_mem_nhdsWithin).exists
    have hc0 : (0 : ℝ) < c := one_pos.trans hc
    have hle := image_le_of_deriv_right_lt_deriv_boundary' (f := F) (f' := F')
      (B := fun t => a + c * t) (B' := fun _ => c) (a := 0) (b := s / c) hFc.continuousOn
      (fun t _ => (hF t).hasDerivWithinAt) (by simpa [F] using h0)
      (by fun_prop)
      (fun t _ => (hlin c t).hasDerivWithinAt) (fun t ht he => ?_)
      (right_mem_Icc.2 (div_pos hs hc0).le)
    · rw [mul_div_cancel₀ _ hc0.ne'] at hle
      linarith
    · show F' t < c
      refine lt_of_eq_of_lt (hX _ ?_) hc
      show F t ∈ _
      rw [he]
      have hts := (le_div_iff₀ hc0).1 ht.2.le
      constructor <;> nlinarith [ht.1]

variable [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
  {σ : M → ℝ}

/-- Near the compact band there is a compactly supported field that raises `u` at unit speed and
keeps the second function where that vanishes. -/
private theorem exists_bandField (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ u)
    (hσ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ σ) (hC : IsCompact {x | u x ∈ Icc a b})
    (hreg : ∀ x, u x ∈ Icc a b → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) u x ≠ 0)
    (htr : ∀ x, u x ∈ Icc a b → σ x = 0 →
      Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ) (fun y => (u y, σ y)) x)) :
    ∃ (X : (y : M) → TangentSpace 𝓘(ℝ, E) y) (K V W : Set M),
      CMDiff ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle 𝓘(ℝ, E) M)) ∧ IsCompact K ∧
      (∀ y ∉ K, X y = 0) ∧ IsOpen V ∧ {x | u x ∈ Icc a b} ⊆ V ∧
      (∀ y ∈ V, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) u y (X y) = (1 : ℝ)) ∧ IsOpen W ∧
      {x | u x ∈ Icc a b ∧ σ x = 0} ⊆ W ∧
      ∀ y ∈ W, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) σ y (X y) = (0 : ℝ) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have hC₀ : IsCompact {x | u x ∈ Icc a b ∧ σ x = 0} :=
    hC.inter_right (isClosed_eq hσ.continuous continuous_const)
  obtain ⟨Y, KY, VY, hY, hKY, hY0, hVY, hC₀VY, -, hYG⟩ :=
    exists_field_mfderiv_eq isOpen_univ (hu.prodMk_space hσ).contMDiffOn hC₀ (subset_univ _)
      (fun x hx => htr x hx.1 hx.2) ((1, 0) : ℝ × ℝ)
  obtain ⟨Z, KZ, VZ, hZ, hKZ, hZ0, hVZ, hCVZ, -, hZu⟩ :=
    exists_field_mfderiv_eq_one isOpen_univ hu.contMDiffOn hC (subset_univ _) hreg
  have hYu : ∀ y ∈ VY, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) u y (Y y) = (1 : ℝ) ∧
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) σ y (Y y) = (0 : ℝ) := fun y hy => by
    have hd := (((hu.prodMk_space hσ) y).mdifferentiableAt (by simp :
      (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt
    have h₁ := HasMFDerivAt.comp y (g := ContinuousLinearMap.fst ℝ ℝ ℝ)
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.hasMFDerivAt hd
    have h₂ := HasMFDerivAt.comp y (g := ContinuousLinearMap.snd ℝ ℝ ℝ)
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.hasMFDerivAt hd
    exact ⟨(DFunLike.congr_fun h₁.mfderiv (Y y)).trans (congrArg Prod.fst (hYG y hy)),
      (DFunLike.congr_fun h₂.mfderiv (Y y)).trans (congrArg Prod.snd (hYG y hy))⟩
  obtain ⟨ρ, hρ1, hρ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (I := 𝓘(ℝ, E)) (n := ⊤)
    hC₀.isClosed (t := VY) (by rwa [hVY.interior_eq])
  obtain ⟨W, hW, hC₀W, hW1⟩ := mem_nhdsSet_iff_exists.1 hρ1
  refine ⟨fun y => ρ y • Y y + (1 - ρ y) • Z y, KY ∪ KZ, VZ, W ∩ VY,
    (ρ.contMDiff.smul_section hY).add_section
      ((contMDiff_const.sub ρ.contMDiff).smul_section hZ), hKY.union hKZ, fun y hy => ?_,
    hVZ, hCVZ, fun y hy => ?_, hW.inter hVY, subset_inter hC₀W hC₀VY, fun y hy => ?_⟩
  · rw [mem_union, not_or] at hy
    simp [hY0 y hy.1, hZ0 y hy.2]
  · rw [map_add, map_smul, map_smul, hZu y hy]
    by_cases h : y ∈ VY
    · rw [(hYu y h).1]
      show ρ y * 1 + (1 - ρ y) * 1 = (1 : ℝ)
      ring
    · rw [hρ0 y h]
      exact (show ∀ r : ℝ, 0 * r + (1 - 0) * 1 = (1 : ℝ) from fun r => by ring) _
  · have h1 : ρ y = 1 := hW1 hy.1
    rw [map_add, map_smul, map_smul, h1, (hYu y hy.2).2, sub_self]
    exact (show ∀ r : ℝ, 1 * 0 + 0 * r = (0 : ℝ) from fun r => by ring) _

/-- The sides over two levels of a regular band differ by a homeomorphism that keeps, on the
level, the sign of a transversal function and moves its zeros within the zeros in the band. -/
theorem exists_homeomorph_bandLevels (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ u)
    (hσ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ σ) (hC : IsCompact {x | u x ∈ Icc a b})
    (hreg : ∀ x, u x ∈ Icc a b → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) u x ≠ 0)
    (htr : ∀ x, u x ∈ Icc a b → σ x = 0 →
      Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ) (fun y => (u y, σ y)) x)) (hab : a ≤ b) :
    ∃ e : M ≃ₜ M, (∀ x, a ≤ u (e x) ↔ b ≤ u x) ∧ (∀ x, u (e x) = a ↔ u x = b) ∧
      ∀ x, u x = b → (0 < σ (e x) ↔ 0 < σ x) ∧ (σ (e x) = 0 ↔ σ x = 0) ∧
        (σ x = 0 → e x ∈ connectedComponentIn {y | u y ∈ Icc a b ∧ σ y = 0} x) := by
  obtain ⟨X, K, V, W, hX, hK, hX0, hV, hCV, hXV, hW, hCW, hXσ⟩ := exists_bandField hu hσ hC hreg htr
  obtain ⟨Φ, h0, hadd, hint, -⟩ := exists_flow_of_eq_zero hX hK hX0
  have hΦ : Continuous fun p : ℝ × M => Φ p.1 p.2 :=
    (contMDiff_flow_of_eq_zero hX h0 hint hK hX0).continuous
  set s := b - a
  have hs : 0 ≤ s := sub_nonneg.2 hab
  let e : M ≃ₜ M :=
    { toFun := Φ (-s)
      invFun := Φ s
      left_inv := fun x => by rw [← hadd, add_neg_cancel, h0]
      right_inv := fun x => by rw [← hadd, neg_add_cancel, h0]
      continuous_toFun := hΦ.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := hΦ.comp (continuous_const.prodMk continuous_id) }
  have hXu := fun y hy => hXV y (hCV hy)
  have down : ∀ x, u x = b → ∀ t ∈ Icc (-s) 0, u (Φ t x) = b + t := fun x hx t ht => by
    have h := map_curve_eq_add_smul (hint x) hu.continuous hV
      (fun y hy => ⟨(hu y).mdifferentiableAt (by simp), hXV y hy⟩) (t₀ := 0)
      (right_mem_Icc.2 (by linarith : -s ≤ (0 : ℝ))) (fun r hr he => hCV ?_) t ht
    · simpa [h0, hx] using h
    · simp only [h0, hx, sub_zero, smul_eq_mul, mul_one] at he
      exact ⟨by rw [he]; linarith [hr.1], by rw [he]; linarith [hr.2]⟩
  have he : ∀ x, Φ (b - a) (e x) = x := e.left_inv
  have hge : ∀ x, a ≤ u (e x) → b ≤ u x := fun x h => by
    simpa [he] using (fence (hint (e x)) hu hXu hab).1 (by rwa [h0])
  have hle : ∀ x, u (e x) ≤ a → u x ≤ b := fun x h => by
    simpa [he] using (fence (hint (e x)) hu hXu hab).2 (by rwa [h0])
  have heq : ∀ x, u (e x) = a ↔ u x = b := fun x => ⟨fun h => (hle x h.le).antisymm (hge x h.ge),
    fun h => by
      show u (Φ (-s) x) = a
      rw [down x h _ ⟨le_rfl, by linarith⟩]
      simp [s]⟩
  refine ⟨e, fun x => ⟨hge x, fun h => ?_⟩, heq, fun x hx => ?_⟩
  · by_contra! hlt
    exact hlt.ne ((heq x).2 ((hle x hlt.le).antisymm h))
  have hband : ∀ t ∈ Icc (-s) 0, u (Φ t x) ∈ Icc a b := fun t ht => by
    rw [down x hx t ht]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hzero : ∀ t₀ ∈ Icc (-s) 0, σ (Φ t₀ x) = 0 → ∀ t ∈ Icc (-s) 0, σ (Φ t x) = 0 := by
    intro t₀ ht₀ hz t ht
    have h := map_curve_eq_add_smul (hint x) hσ.continuous hW
      (fun y hy => ⟨(hσ y).mdifferentiableAt (by simp), hXσ y hy⟩) ht₀
      (fun r hr hr0 => hCW ⟨hband r hr, by simpa [hz] using hr0⟩) t ht
    simpa [hz] using h
  have h0I : (0 : ℝ) ∈ Icc (-s) 0 := right_mem_Icc.2 (by linarith)
  have hsI : -s ∈ Icc (-s) 0 := left_mem_Icc.2 (by linarith)
  have hz : σ (e x) = 0 ↔ σ x = 0 := ⟨fun h => by simpa [h0] using hzero _ hsI h _ h0I,
    fun h => hzero _ h0I (by rwa [h0]) _ hsI⟩
  have hc : Continuous fun t => σ (Φ t x) :=
    hσ.continuous.comp (hΦ.comp (continuous_id.prodMk continuous_const))
  have hsign : σ x ≠ 0 → (0 < σ (e x) ↔ 0 < σ x) := fun hne => by
    have hnone : ∀ t ∈ Icc (-s) 0, σ (Φ t x) ≠ 0 := fun t ht h =>
      hne (by simpa [h0] using hzero t ht h _ h0I)
    constructor <;> intro h <;> by_contra! hle
    · obtain ⟨t, ht, hzt⟩ := intermediate_value_Icc' (by linarith : -s ≤ (0 : ℝ)) hc.continuousOn
        (show (0 : ℝ) ∈ Icc (σ (Φ 0 x)) (σ (Φ (-s) x)) from ⟨by rwa [h0], h.le⟩)
      exact hnone t ht hzt
    · obtain ⟨t, ht, hzt⟩ := intermediate_value_Icc (by linarith : -s ≤ (0 : ℝ)) hc.continuousOn
        (show (0 : ℝ) ∈ Icc (σ (Φ (-s) x)) (σ (Φ 0 x)) from ⟨hle, by rw [h0]; exact h.le⟩)
      exact hnone t ht hzt
  refine ⟨?_, hz, fun hσ0 => ?_⟩
  · by_cases hσ0 : σ x = 0
    · rw [hz.2 hσ0, hσ0]
    · exact hsign hσ0
  · refine (isPreconnected_Icc.image (fun t => Φ t x)
      (hΦ.comp (continuous_id.prodMk continuous_const)).continuousOn).subset_connectedComponentIn
        ⟨0, h0I, h0 x⟩ ?_ ⟨-s, hsI, rfl⟩
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hband t ht, hzero 0 h0I (by rwa [h0]) t ht⟩

end Canon
