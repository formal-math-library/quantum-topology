/-
A triangle without the inside of a polygon as a charted annulus.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Plane.QuadDisc
import Canon.Lemmas.Jordan.ArcChain
import Canon.Lemmas.Jordan.Subdivision

/-!
# A triangle with a polygonal hole

The upward ray from a highest point of a loop inside a triangle and the downward ray from a lowest
point meet the loop only where they start.  They cut what the inside of the loop leaves of the
triangle into two discs, each bounded by four arcs, so this set has a chart by the periodic strip
with boundedly many pieces.

## Main results

* `LowDimensionalTopology.Tower.Plane.exists_loop_split`: the two arcs of a loop between two of its points.
* `LowDimensionalTopology.Tower.Plane.exists_chart_of_halves`: a chart from two discs.
* `LowDimensionalTopology.Tower.Plane.exists_ringChart`: **the chart**.
-/

open Set Jordan Topology

noncomputable section

namespace LowDimensionalTopology.Tower.Plane

/-- **The two arcs of a loop** between two of its points, both read from the first point. -/
theorem exists_loop_split {K : ℕ} {θ : ℝ → ℂ} (hθ : HasPiecesOn K θ (Icc 0 1))
    (hc : ContinuousOn θ (Icc 0 1)) (h01 : θ 0 = θ 1) (hinj : InjOn θ (Ico 0 1)) {p q : ℂ}
    (hp : p ∈ θ '' Icc 0 1) (hq : q ∈ θ '' Icc 0 1) (hpq : p ≠ q) :
    ∃ a b : ℝ → ℂ, (HasPiecesOn (K + K) a (Icc 0 1) ∧ HasPiecesOn (K + K) b (Icc 0 1)) ∧
      (ContinuousOn a (Icc 0 1) ∧ ContinuousOn b (Icc 0 1)) ∧
      (InjOn a (Icc 0 1) ∧ InjOn b (Icc 0 1)) ∧ (a 0 = p ∧ a 1 = q ∧ b 0 = p ∧ b 1 = q) ∧
      a '' Icc 0 1 ∪ b '' Icc 0 1 = θ '' Icc 0 1 ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, a x = b y →
        (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 1) := by
  have hIco : ∀ r ∈ θ '' Icc 0 1, ∃ τ ∈ Ico (0 : ℝ) 1, θ τ = r := by
    rintro _ ⟨τ, ⟨h₁, h₂⟩, rfl⟩
    rcases h₂.lt_or_eq with h | rfl
    · exact ⟨τ, ⟨h₁, h⟩, rfl⟩
    · exact ⟨0, ⟨le_rfl, one_pos⟩, h01⟩
  obtain ⟨τ, hτ, rfl⟩ := hIco p hp
  let ω : ℝ → ℂ := fun s => θ (Int.fract (s + τ))
  have hω : Continuous ω :=
    (hc.comp_fract'' h01).comp (continuous_id.add continuous_const)
  have hω01 : ω 1 = ω 0 := by simp [ω, add_comm (1 : ℝ) τ]
  have hωinj : InjOn ω (Ico 0 1) := fun x hx y hy e => by
    have := hinj ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ e
    obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 this
    have hk0 : k = 0 := by
      have h₁ : (k : ℝ) < (1 : ℤ) := by push_cast; linarith [hx.2, hy.1]
      have h₂ : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [hx.1, hy.2]
      have h₁' : k < 1 := by exact_mod_cast h₁
      have h₂' : -1 < k := by exact_mod_cast h₂
      omega
    rw [hk0] at hk
    push_cast at hk
    linarith
  have himg : ω '' Icc 0 1 = θ '' Icc 0 1 := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨s, -, rfl⟩
      exact ⟨_, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩
    · intro r hr
      obtain ⟨σ, hσ, rfl⟩ := hIco r hr
      refine ⟨Int.fract (σ - τ), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
      simp only [ω]
      congr 1
      rw [Int.fract_eq_iff]
      exact ⟨hσ.1, hσ.2, -⌊σ - τ⌋, by rw [Int.fract]; push_cast; ring⟩
  have hωp : HasPiecesOn (K + K) ω (Icc 0 1) := by
    obtain ⟨A, hA⟩ := hθ
    let sh : Fin 2 → ℝ →ᵃ[ℝ] ℝ := fun j =>
      AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ (τ - ((j : ℕ) : ℝ))
    let e : Fin 2 × Fin K ≃ Fin (K + K) := finProdFinEquiv.trans (finCongr (two_mul K))
    refine ⟨fun o => (A (e.symm o).2).comp (sh (e.symm o).1), fun s hs => ?_⟩
    obtain ⟨i, hi⟩ := hA (Int.fract (s + τ)) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (Int.floor_nonneg.2 (add_nonneg hs.1 hτ.1))
    have hj2 : j < 2 := by
      have : ⌊s + τ⌋ < 2 := Int.floor_lt.2 (by push_cast; linarith [hs.2, hτ.2])
      omega
    refine ⟨e (⟨j, hj2⟩, i), ?_⟩
    have hfr : Int.fract (s + τ) = s + (τ - j) := by rw [Int.fract, hj]; push_cast; ring
    simp [ω, sh, hi, hfr]
  have hω0 : ω 0 = θ τ := by simp [ω, Int.fract_eq_self.2 hτ]
  obtain ⟨β, hβ, rfl⟩ : q ∈ ω '' Icc 0 1 := himg.symm ▸ hq
  have hβ₀ : 0 < β := hβ.1.lt_of_ne fun h => hpq (by rw [← h, hω0])
  have hβ₁ : β < 1 := hβ.2.lt_of_ne fun h => hpq (by rw [h, hω01, hω0])
  have hm₁ : MapsTo (fun x => β * x) (Icc 0 1) (Icc 0 1) := fun x hx =>
    ⟨mul_nonneg hβ.1 hx.1, mul_le_one₀ hβ.2 hx.1 hx.2⟩
  have hm₂ : MapsTo (fun x => 1 - (1 - β) * x) (Icc 0 1) (Icc 0 1) := fun x hx => by
    constructor <;> nlinarith [hx.1, hx.2, hβ.1, hβ.2]
  let σ₁ : ℝ →ᵃ[ℝ] ℝ := β • AffineMap.id ℝ ℝ
  let σ₂ : ℝ →ᵃ[ℝ] ℝ := AffineMap.const ℝ ℝ 1 - (1 - β) • AffineMap.id ℝ ℝ
  have hσ₁ : ∀ x, σ₁ x = β * x := fun x => by simp [σ₁]
  have hσ₂ : ∀ x, σ₂ x = 1 - (1 - β) * x := fun x => by simp [σ₂]
  have hσ₁m : MapsTo σ₁ (Icc 0 1) (Icc 0 1) := fun x hx => hσ₁ x ▸ hm₁ hx
  have hσ₂m : MapsTo σ₂ (Icc 0 1) (Icc 0 1) := fun x hx => hσ₂ x ▸ hm₂ hx
  have hab : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ω (β * x) = ω (1 - (1 - β) * y) →
      (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 1) := fun x hx y hy e => by
    have h₁ : β * x ∈ Ico (0 : ℝ) 1 := ⟨(hm₁ hx).1, by nlinarith [hx.2, hβ₀, hβ₁]⟩
    rcases hy.1.eq_or_lt with rfl | hy0
    · have : β * x = 0 := hωinj h₁ ⟨le_rfl, one_pos⟩ (by simpa [hω01] using e)
      exact .inl ⟨(mul_eq_zero.1 this).resolve_left hβ₀.ne', rfl⟩
    · have h₂ : 1 - (1 - β) * y ∈ Ico (0 : ℝ) 1 := ⟨(hm₂ hy).1, by nlinarith [hβ₁]⟩
      have := hωinj h₁ h₂ e
      have hx1 : x = 1 := le_antisymm hx.2 (by nlinarith [hy.2, hx.2, hβ₀, hβ₁])
      subst hx1
      exact .inr ⟨rfl, by nlinarith [hy.2, hβ₁]⟩
  refine ⟨ω ∘ σ₁, ω ∘ σ₂, ⟨(hωp.comp (hasPiecesOn_affine σ₁ _) hσ₁m).mono (by simp),
    (hωp.comp (hasPiecesOn_affine σ₂ _) hσ₂m).mono (by simp)⟩,
    ⟨(hω.comp σ₁.continuous_of_finiteDimensional).continuousOn,
      (hω.comp σ₂.continuous_of_finiteDimensional).continuousOn⟩, ⟨fun x hx y hy e => ?_,
    fun x hx y hy e => ?_⟩, ⟨by simp [hσ₁, hω0], by simp [hσ₁], by simp [hσ₂, hω01, hω0],
      by simp [hσ₂]⟩, ?_, fun x hx y hy e => hab x hx y hy (by simpa [hσ₁, hσ₂] using e)⟩
  · simp only [Function.comp_apply, hσ₁] at e
    have h : ∀ z ∈ Icc (0 : ℝ) 1, β * z ∈ Ico (0 : ℝ) 1 := fun z hz =>
      ⟨(hm₁ hz).1, by nlinarith [hz.2, hβ₀, hβ₁]⟩
    exact mul_left_cancel₀ hβ₀.ne' (hωinj (h x hx) (h y hy) e)
  · simp only [Function.comp_apply, hσ₂] at e
    have key : ∀ z ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1,
        ω (1 - (1 - β) * z) = ω (1 - (1 - β) * w) → z = 0 → w = 0 := fun z _ w hw e hz => by
      subst hz
      by_contra hw0
      have h₂ : 1 - (1 - β) * w ∈ Ico (0 : ℝ) 1 :=
        ⟨(hm₂ hw).1, by nlinarith [hw.1.lt_of_ne' hw0, hβ₁]⟩
      have := hωinj h₂ ⟨le_rfl, one_pos⟩ (by simpa [hω01] using e.symm)
      nlinarith [hw.2, hβ₀]
    rcases hx.1.eq_or_lt with hx0 | hx0
    · rw [key x hx y hy e hx0.symm, hx0]
    rcases hy.1.eq_or_lt with hy0 | hy0
    · rw [key y hy x hx e.symm hy0.symm, hy0]
    have := hωinj ⟨(hm₂ hx).1, by nlinarith [hβ₁]⟩ ⟨(hm₂ hy).1, by nlinarith [hβ₁]⟩ e
    nlinarith [hβ₁]
  · rw [← himg]
    refine subset_antisymm ?_ ?_
    · rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      exacts [⟨_, hσ₁m hx, rfl⟩, ⟨_, hσ₂m hx, rfl⟩]
    · rintro _ ⟨s, hs, rfl⟩
      rcases le_total s β with h | h
      · refine .inl ⟨s / β, ⟨div_nonneg hs.1 hβ.1, (div_le_one hβ₀).2 h⟩, ?_⟩
        simp [hσ₁, mul_div_cancel₀ _ hβ₀.ne']
      · refine .inr ⟨(1 - s) / (1 - β), ⟨div_nonneg (by linarith [hs.2]) (by linarith),
          (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
        simp [hσ₂, mul_div_cancel₀ _ (show (1 : ℝ) - β ≠ 0 by linarith)]

/-- A ray from a point inside a compact convex set leaves it at one time. -/
theorem exists_exit {C : Set ℂ} (hC : Convex ℝ C) (hCc : IsCompact C) {p w : ℂ}
    (hp : p ∈ interior C) (hw : w ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ p + s • w ∈ frontier C ∧ ∀ t ∈ Ico 0 s, p + t • w ∈ interior C := by
  set S := {t : ℝ | 0 ≤ t ∧ p + t • w ∈ C}
  have hcont : Continuous fun t : ℝ => p + t • w := by fun_prop
  have hS : IsCompact S := by
    obtain ⟨R, hR⟩ := hCc.isBounded.exists_norm_le
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_Ici.inter (hCc.isClosed.preimage hcont))
      ((Metric.isBounded_Icc 0 ((R + ‖p‖) / ‖w‖)).subset fun t ⟨h0, ht⟩ => ⟨h0, ?_⟩)
    rw [le_div_iff₀ (norm_pos_iff.2 hw)]
    calc t * ‖w‖ = ‖t • w‖ := by rw [norm_smul, Real.norm_of_nonneg h0]
      _ = ‖(p + t • w) - p‖ := by simp
      _ ≤ ‖p + t • w‖ + ‖p‖ := norm_sub_le _ _
      _ ≤ R + ‖p‖ := by linarith [hR _ ht]
  have h0S : (0 : ℝ) ∈ S := ⟨le_rfl, by simpa using interior_subset hp⟩
  obtain ⟨hs0, hsC⟩ := hS.sSup_mem ⟨0, h0S⟩
  set s := sSup S
  have hfr : p + s • w ∈ frontier C := by
    refine ⟨subset_closure hsC, fun hi => ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      ((isOpen_interior.preimage hcont).mem_nhds hi)
    have hmem : s + ε / 2 ∈ S := ⟨by linarith, interior_subset (hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
      linarith))⟩
    linarith [le_csSup hS.bddAbove hmem]
  have hspos : 0 < s := hs0.lt_of_ne fun h => hfr.2 (by rw [← h]; simpa using hp)
  refine ⟨s, hspos, hfr, fun t ht => ?_⟩
  rcases ht.1.eq_or_lt with rfl | h
  · simpa using hp
  refine hC.openSegment_interior_self_subset_interior hp hsC
    ⟨1 - t / s, t / s, sub_pos.2 ((div_lt_one hspos).2 ht.2), div_pos h hspos,
      sub_add_cancel _ _, ?_⟩
  match_scalars <;> field_simp
  ring

/-- A loop of the plane has two points at different heights. -/
theorem exists_extremes {θ : ℝ → ℂ} (hc : ContinuousOn θ (Icc 0 1)) (h01 : θ 0 = θ 1)
    (hinj : InjOn θ (Ico 0 1)) :
    ∃ t ∈ θ '' Icc 0 1, ∃ d ∈ θ '' Icc 0 1, d.im < t.im ∧
      ∀ x ∈ θ '' Icc 0 1, d.im ≤ x.im ∧ x.im ≤ t.im := by
  have hK : IsCompact (θ '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hc
  have hne : (θ '' Icc 0 1).Nonempty := (nonempty_Icc.2 zero_le_one).image θ
  obtain ⟨t, ht, htm⟩ := hK.exists_isMaxOn hne Complex.continuous_im.continuousOn
  obtain ⟨d, hd, hdm⟩ := hK.exists_isMinOn hne Complex.continuous_im.continuousOn
  refine ⟨t, ht, d, hd, lt_of_le_of_ne (hdm ht) fun e => ?_, fun x hx => ⟨hdm hx, htm hx⟩⟩
  -- a loop in a line takes a value twice
  have hflat : ∀ s ∈ Icc (0 : ℝ) 1, (θ s).im = t.im := fun s hs =>
    le_antisymm (htm (mem_image_of_mem θ hs)) (e ▸ hdm (mem_image_of_mem θ hs))
  set f : ℝ → ℝ := fun s => (θ s).re
  have hf : ContinuousOn f (Icc 0 1) := Complex.continuous_re.comp_continuousOn hc
  have hfinj : InjOn f (Ico 0 1) := fun x hx y hy exy => hinj hx hy
    (Complex.ext exy ((hflat x (Ico_subset_Icc_self hx)).trans
      (hflat y (Ico_subset_Icc_self hy)).symm))
  have hne' : f 0 ≠ f (1 / 2) := fun h => by
    simpa using hfinj ⟨le_rfl, one_pos⟩ ⟨by norm_num, by norm_num⟩ h
  set v := (f 0 + f (1 / 2)) / 2
  have hv : v ∈ uIcc (f 0) (f (1 / 2)) := by
    rw [mem_uIcc]
    rcases le_total (f 0) (f (1 / 2)) with h | h
    · exact .inl ⟨by simp only [v]; linarith, by simp only [v]; linarith⟩
    · exact .inr ⟨by simp only [v]; linarith, by simp only [v]; linarith⟩
  obtain ⟨x, hx, hxv⟩ := intermediate_value_uIcc (hf.mono (by
    rw [uIcc_of_le (by norm_num)]; exact Icc_subset_Icc le_rfl (by norm_num))) hv
  obtain ⟨y, hy, hyv⟩ := intermediate_value_uIcc (hf.mono (by
    rw [uIcc_of_le (by norm_num)]; exact Icc_subset_Icc (by norm_num) le_rfl))
    (show v ∈ uIcc (f (1 / 2)) (f 1) by
      rw [uIcc_comm, show f 1 = f 0 from congrArg Complex.re h01.symm]; exact hv)
  rw [uIcc_of_le (by norm_num)] at hx hy
  have hy1 : y < 1 := hy.2.lt_of_ne fun h => hne' (by
    rw [h, show f 1 = f 0 from congrArg Complex.re h01.symm] at hyv
    simp only [v] at hyv
    linarith)
  obtain rfl := hfinj ⟨hx.1, by linarith [hx.2]⟩ ⟨by linarith [hy.1], hy1⟩ (hxv.trans hyv.symm)
  rw [le_antisymm hx.2 hy.1] at hxv
  exact hne' (by simp only [v] at hxv; linarith)

/-- **A chart from two discs** whose upright sides agree and which meet only there. -/
theorem exists_chart_of_halves {L : ℕ} {K₁ K₂ R₀ R₁ : Set ℂ} {f₁ fi₁ f₂ fi₂ : ℂ → ℂ}
    (hc₁ : ContinuousOn f₁ ringBox) (hc₂ : ContinuousOn f₂ ringBox) (hb₁ : BijOn f₁ ringBox K₁)
    (hb₂ : BijOn f₂ ringBox K₂) (hi₁ : InvOn fi₁ f₁ ringBox K₁) (hi₂ : InvOn fi₂ f₂ ringBox K₂)
    (hm₁ : MapsTo fi₁ K₁ ringBox) (hm₂ : MapsTo fi₂ K₂ ringBox)
    (hp₁ : HasPiecesOn L f₁ ringBox) (hp₂ : HasPiecesOn L f₂ ringBox)
    (hpi₁ : HasPiecesOn L fi₁ K₁) (hpi₂ : HasPiecesOn L fi₂ K₂)
    (hside : ∀ u ∈ Icc (0 : ℝ) 1, f₁ ⟨0, u⟩ = f₂ ⟨0, u⟩ ∧ f₁ ⟨1, u⟩ = f₂ ⟨1, u⟩)
    (hmeet : K₁ ∩ K₂ ⊆ f₁ '' (({0, 1} : Set ℝ) ×ℂ Icc 0 1))
    (h₀ : f₁ '' (Icc 0 1 ×ℂ {0}) ∪ f₂ '' (Icc 0 1 ×ℂ {0}) = R₀)
    (h₁ : f₁ '' (Icc 0 1 ×ℂ {1}) ∪ f₂ '' (Icc 0 1 ×ℂ {1}) = R₁) :
    ∃ Ψ Ψi, IsRingChart (L + L) (K₁ ∪ K₂) R₀ R₁ Ψ Ψi := by
  classical
  let lin : ℂ →ₗ[ℝ] ℂ := Complex.equivRealProdCLM.symm.toLinearMap.comp
    (((2 : ℝ) • Complex.reLm).prod Complex.imLm)
  let linh : ℂ →ₗ[ℝ] ℂ := Complex.equivRealProdCLM.symm.toLinearMap.comp
    (((1 / 2 : ℝ) • Complex.reLm).prod Complex.imLm)
  let α₁ : ℂ →ᵃ[ℝ] ℂ := lin.toAffineMap
  let conj' : ℂ →ᵃ[ℝ] ℂ := Complex.conjCLE.toLinearEquiv.toLinearMap.toAffineMap
  let α₂ : ℂ →ᵃ[ℝ] ℂ := α₁.comp (AffineMap.const ℝ ℂ 1 - conj')
  let γ₁ : ℂ →ᵃ[ℝ] ℂ := linh.toAffineMap
  let γ₂ : ℂ →ᵃ[ℝ] ℂ := (AffineMap.const ℝ ℂ 1 - conj').comp γ₁
  have hα₁ : ∀ z, α₁ z = ⟨2 * z.re, z.im⟩ := fun z => by
    apply Complex.ext <;> simp [α₁, lin]
  have hα₂ : ∀ z, α₂ z = ⟨2 - 2 * z.re, z.im⟩ := fun z => by
    apply Complex.ext <;> simp [α₂, conj', hα₁]
    ring
  have hγ₁ : ∀ z, γ₁ z = ⟨z.re / 2, z.im⟩ := fun z => by
    apply Complex.ext <;> simp [γ₁, linh]
    ring
  have hγ₂ : ∀ z, γ₂ z = ⟨1 - z.re / 2, z.im⟩ := fun z => by
    apply Complex.ext <;> simp [γ₂, conj', hγ₁]
  set H₁ : Set ℂ := ringBox ∩ {z | z.re ≤ 1 / 2}
  set H₂ : Set ℂ := ringBox ∩ {z | 1 / 2 ≤ z.re}
  have hmα₁ : MapsTo α₁ H₁ ringBox := fun z ⟨hz, hle⟩ => by
    obtain ⟨hre, him⟩ := mem_ringBox.1 hz
    rw [hα₁]
    exact mem_ringBox.2 ⟨⟨by linarith [hre.1], by linarith [show z.re ≤ 1 / 2 from hle]⟩, him⟩
  have hmα₂ : MapsTo α₂ H₂ ringBox := fun z ⟨hz, hle⟩ => by
    obtain ⟨hre, him⟩ := mem_ringBox.1 hz
    rw [hα₂]
    exact mem_ringBox.2 ⟨⟨by linarith [hre.2], by linarith [show 1 / 2 ≤ z.re from hle]⟩, him⟩
  have hhalf : H₁ ∪ H₂ = ringBox := by
    rw [← inter_union_distrib_left, inter_eq_left]
    exact fun z _ => le_total z.re (1 / 2)
  let Ψ : ℂ → ℂ := fun z => if z.re ≤ 1 / 2 then f₁ (α₁ z) else f₂ (α₂ z)
  let Ψi : ℂ → ℂ := fun y => if y ∈ K₁ then γ₁ (fi₁ y) else γ₂ (fi₂ y)
  have he₁ : EqOn (f₁ ∘ α₁) Ψ H₁ := fun z hz => (if_pos hz.2).symm
  have he₂ : EqOn (f₂ ∘ α₂) Ψ H₂ := fun z ⟨hz, hle⟩ => by
    rcases (show 1 / 2 ≤ z.re from hle).eq_or_lt with h | h
    · simp only [Function.comp_apply, Ψ, if_pos h.ge, hα₁, hα₂, ← h]
      norm_num
      exact (hside _ (mem_ringBox.1 hz).2).2.symm
    · simp only [Function.comp_apply, Ψ, if_neg (not_le.2 h)]
  have himg : ∀ v ∈ Icc (0 : ℝ) 1, Ψ '' (Icc 0 1 ×ℂ {v}) =
      f₁ '' (Icc 0 1 ×ℂ {v}) ∪ f₂ '' (Icc 0 1 ×ℂ {v}) := fun v hv => by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨z, ⟨hre, him⟩, rfl⟩
      have hzb : z ∈ ringBox := mem_ringBox.2 ⟨hre, mem_singleton_iff.1 him ▸ hv⟩
      rcases le_total z.re (1 / 2) with h | h
      · refine .inl ⟨α₁ z, ⟨(mem_ringBox.1 (hmα₁ ⟨hzb, h⟩)).1, ?_⟩, he₁ ⟨hzb, h⟩⟩
        simpa [hα₁] using him
      · refine .inr ⟨α₂ z, ⟨(mem_ringBox.1 (hmα₂ ⟨hzb, h⟩)).1, ?_⟩, he₂ ⟨hzb, h⟩⟩
        simpa [hα₂] using him
    · rintro _ (⟨z, ⟨hre, him⟩, rfl⟩ | ⟨z, ⟨hre, him⟩, rfl⟩)
      · have hm : (⟨z.re / 2, z.im⟩ : ℂ) ∈ H₁ := ⟨mem_ringBox.2 ⟨⟨by linarith [hre.1],
          by linarith [hre.2]⟩, mem_singleton_iff.1 him ▸ hv⟩,
          show z.re / 2 ≤ 1 / 2 by linarith [hre.2]⟩
        refine ⟨⟨z.re / 2, z.im⟩, ⟨(mem_ringBox.1 hm.1).1, him⟩, ?_⟩
        rw [← he₁ hm, Function.comp_apply, hα₁]
        exact congrArg f₁ (Complex.ext (show 2 * (z.re / 2) = z.re by ring) rfl)
      · have hm : (⟨1 - z.re / 2, z.im⟩ : ℂ) ∈ H₂ := ⟨mem_ringBox.2 ⟨⟨by linarith [hre.2],
          by linarith [hre.1]⟩, mem_singleton_iff.1 him ▸ hv⟩,
          show 1 / 2 ≤ 1 - z.re / 2 by linarith [hre.2]⟩
        refine ⟨⟨1 - z.re / 2, z.im⟩, ⟨(mem_ringBox.1 hm.1).1, him⟩, ?_⟩
        rw [← he₂ hm, Function.comp_apply, hα₂]
        exact congrArg f₂ (Complex.ext (show 2 - 2 * (1 - z.re / 2) = z.re by ring) rfl)
  have hclosed : IsClosed H₁ ∧ IsClosed H₂ :=
    ⟨isCompact_ringBox.isClosed.inter (isClosed_le Complex.continuous_re continuous_const),
      isCompact_ringBox.isClosed.inter (isClosed_le continuous_const Complex.continuous_re)⟩
  refine ⟨Ψ, Ψi, ⟨?_, ?_, fun y hy => ?_, fun y hy => ?_, fun u hu => ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [← hhalf]
    exact ((hc₁.comp α₁.continuous_of_finiteDimensional.continuousOn hmα₁).congr
      he₁.symm).union_of_isClosed ((hc₂.comp α₂.continuous_of_finiteDimensional.continuousOn
        hmα₂).congr he₂.symm) hclosed.1 hclosed.2
  · rw [← hhalf]
    rintro z (hz | hz)
    · exact .inl (he₁ hz ▸ hb₁.mapsTo (hmα₁ hz))
    · exact .inr (he₂ hz ▸ hb₂.mapsTo (hmα₂ hz))
  · by_cases h : y ∈ K₁
    · obtain ⟨hre, him⟩ := mem_ringBox.1 (hm₁ h)
      simp only [Ψi, if_pos h, hγ₁]
      exact mem_ringBox.2 ⟨⟨by linarith [hre.1], by linarith [hre.2]⟩, him⟩
    · obtain ⟨hre, him⟩ := mem_ringBox.1 (hm₂ (hy.resolve_left h))
      simp only [Ψi, if_neg h, hγ₂]
      exact mem_ringBox.2 ⟨⟨by linarith [hre.2], by linarith [hre.1]⟩, him⟩
  · by_cases h : y ∈ K₁
    · obtain ⟨hre, him⟩ := mem_ringBox.1 (hm₁ h)
      simp only [Ψi, if_pos h, hγ₁]
      rw [← he₁ (show (⟨(fi₁ y).re / 2, (fi₁ y).im⟩ : ℂ) ∈ H₁ from
        ⟨mem_ringBox.2 ⟨⟨by linarith [hre.1], by linarith [hre.2]⟩, him⟩,
          show (fi₁ y).re / 2 ≤ 1 / 2 by linarith [hre.2]⟩)]
      simp only [Function.comp_apply, hα₁, show 2 * ((fi₁ y).re / 2) = (fi₁ y).re by ring]
      exact hi₁.2 h
    · have h' := hy.resolve_left h
      obtain ⟨hre, him⟩ := mem_ringBox.1 (hm₂ h')
      simp only [Ψi, if_neg h, hγ₂]
      rw [← he₂ (show (⟨1 - (fi₂ y).re / 2, (fi₂ y).im⟩ : ℂ) ∈ H₂ from
        ⟨mem_ringBox.2 ⟨⟨by linarith [hre.2], by linarith [hre.1]⟩, him⟩,
          show 1 / 2 ≤ 1 - (fi₂ y).re / 2 by linarith [hre.2]⟩)]
      simp only [Function.comp_apply, hα₂,
        show 2 - 2 * (1 - (fi₂ y).re / 2) = (fi₂ y).re by ring]
      exact hi₂.2 h'
  · have hb : ∀ x ∈ Icc (0 : ℝ) 1, (⟨x, u⟩ : ℂ) ∈ ringBox := fun x hx => mem_ringBox.2 ⟨hx, hu⟩
    rw [← he₁ ⟨hb 0 (by simp), show (0 : ℝ) ≤ 1 / 2 by norm_num⟩,
      ← he₂ ⟨hb 1 (by simp), show (1 : ℝ) / 2 ≤ 1 by norm_num⟩]
    simp only [Function.comp_apply, hα₁, hα₂]
    norm_num
    exact (hside u hu).1
  · intro z hz w hw e
    have mixed : ∀ z w : ℂ, z ∈ Ico (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 →
        w ∈ Ico (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 → z.re ≤ 1 / 2 → 1 / 2 < w.re → Ψ z ≠ Ψ w := by
      intro z w ⟨hz₁, hz₂⟩ ⟨hw₁, hw₂⟩ hzl hwl e
      have hzb : z ∈ H₁ := ⟨mem_ringBox.2 ⟨Ico_subset_Icc_self hz₁, hz₂⟩, hzl⟩
      have hwb : w ∈ H₂ := ⟨mem_ringBox.2 ⟨Ico_subset_Icc_self hw₁, hw₂⟩, hwl.le⟩
      rw [← he₁ hzb, ← he₂ hwb, Function.comp_apply, Function.comp_apply] at e
      obtain ⟨p, ⟨hp, hpu⟩, hpe⟩ := hmeet ⟨hb₁.mapsTo (hmα₁ hzb), e ▸ hb₂.mapsTo (hmα₂ hwb)⟩
      have hpb : p ∈ ringBox := mem_ringBox.2 ⟨by
        rcases hp with h | h <;> rw [h] <;> simp, hpu⟩
      have e₁ := congrArg Complex.re (hb₁.injOn hpb (hmα₁ hzb) hpe)
      have e₂ : f₂ p = f₂ (α₂ w) := by
        rw [← e, ← hpe]
        rcases hp with h | h
        · rw [show p = ⟨0, p.im⟩ from Complex.ext h rfl]; exact (hside _ hpu).1.symm
        · rw [show p = ⟨1, p.im⟩ from Complex.ext h rfl]; exact (hside _ hpu).2.symm
      have e₃ := congrArg Complex.re (hb₂.injOn hpb (hmα₂ hwb) e₂)
      simp only [hα₁, hα₂] at e₁ e₃
      rcases hp with h | h <;> rw [h] at e₁ e₃ <;> linarith [hw₁.2, hwl]
    have hzb : z ∈ ringBox := mem_ringBox.2 ⟨Ico_subset_Icc_self hz.1, hz.2⟩
    have hwb : w ∈ ringBox := mem_ringBox.2 ⟨Ico_subset_Icc_self hw.1, hw.2⟩
    rcases le_or_gt z.re (1 / 2) with hzl | hzl <;> rcases le_or_gt w.re (1 / 2) with hwl | hwl
    · rw [← he₁ ⟨hzb, hzl⟩, ← he₁ ⟨hwb, hwl⟩] at e
      have := hb₁.injOn (hmα₁ ⟨hzb, hzl⟩) (hmα₁ ⟨hwb, hwl⟩) e
      rw [hα₁, hα₁, Complex.mk.injEq] at this
      exact Complex.ext (by linarith [this.1]) this.2
    · exact absurd e (mixed z w hz hw hzl hwl)
    · exact absurd e.symm (mixed w z hw hz hwl hzl)
    · rw [← he₂ ⟨hzb, hzl.le⟩, ← he₂ ⟨hwb, hwl.le⟩] at e
      have := hb₂.injOn (hmα₂ ⟨hzb, hzl.le⟩) (hmα₂ ⟨hwb, hwl.le⟩) e
      rw [hα₂, hα₂, Complex.mk.injEq] at this
      exact Complex.ext (by linarith [this.1]) this.2
  · exact (himg 0 (by simp)).trans h₀
  · exact (himg 1 (by simp)).trans h₁
  · rw [← hhalf]
    exact ((((hp₁.comp (hasPiecesOn_affine α₁ _) hmα₁).congr he₁).mono (Nat.mul_one L).le).union
      (((hp₂.comp (hasPiecesOn_affine α₂ _) hmα₂).congr he₂).mono (Nat.mul_one L).le))
  · have hd : K₁ ∪ K₂ = K₁ ∪ (K₂ \ K₁) := by rw [union_sdiff_self]
    rw [hd]
    refine ((((hasPiecesOn_affine γ₁ univ).comp hpi₁ fun _ _ => mem_univ _).congr ?_).mono
      (Nat.one_mul L).le).union ((((hasPiecesOn_affine γ₂ univ).comp (hpi₂.mono_set sdiff_subset)
        fun _ _ => mem_univ _).congr ?_).mono (Nat.one_mul L).le)
    · exact fun y hy => (if_pos hy).symm
    · exact fun y hy => (if_neg hy.2).symm

/-- The count of the pieces of the chart of a triangle with a hole of `K` pieces. -/
def ringBound (K : ℕ) : ℕ :=
  let L := K + K + 18
  let S := (2 * (4 * (L + 1)) ^ 2 + 4) ^ 2
  2 * (3 ^ (2 * (3 * S ^ 4 * (4 * L)) ^ 2) + 3 * S ^ 4 * (4 * L))

/-- **The chart of a triangle with a polygonal hole.** -/
theorem exists_ringChart (B : AffineBasis (Fin 3) ℝ ℂ) {K : ℕ} {θ : ℝ → ℂ}
    (hθ : HasPiecesOn K θ (Icc 0 1)) (hc : ContinuousOn θ (Icc 0 1)) (h01 : θ 0 = θ 1)
    (hinj : InjOn θ (Ico 0 1)) (hin : θ '' Icc 0 1 ⊆ interior (convexHull ℝ (range B))) :
    ∃ Ψ Ψi, IsRingChart (ringBound K) (convexHull ℝ (range B) \ inside (θ '' Icc 0 1))
      (frontier (convexHull ℝ (range B))) (θ '' Icc 0 1) Ψ Ψi := by
  set D := convexHull ℝ (range B)
  set P := θ '' Icc 0 1
  have hDc : IsCompact D := (finite_range B).isCompact_convexHull ℝ
  have hDv : Convex ℝ D := convex_convexHull ℝ _
  have hDi : (interior D).Nonempty := ⟨_, B.centroid_mem_interior_convexHull⟩
  set J := frontier D
  have hinJ : inside J = interior D := inside_frontier_of_convex hDv hDc hDi
  obtain ⟨t, ht, d, hd, hdt, hext⟩ := exists_extremes hc h01 hinj
  obtain ⟨s₁, hs₁, hu, hi₁⟩ := exists_exit hDv hDc (hin ht) Complex.I_ne_zero
  obtain ⟨s₂, hs₂, hl, hi₂⟩ := exists_exit hDv hDc (hin hd) (neg_ne_zero.2 Complex.I_ne_zero)
  set u := t + s₁ • Complex.I with hudef
  set l := d + s₂ • -Complex.I with hldef
  set ρ₁ : ℝ → ℂ := fun y => t + (s₁ * (1 - y)) • Complex.I with hρ₁
  set ρ₂ : ℝ → ℂ := fun y => d + (s₂ * (1 - y)) • -Complex.I with hρ₂
  -- what both rays share
  have hray : ∀ (p w : ℂ) (s : ℝ), 0 < s → p + s • w ∈ J → (∀ r ∈ Ico 0 s, p + r • w ∈ interior D) →
      w ≠ 0 → (∀ r : ℝ, 0 < r → p + r • w ∉ P) →
      let ρ : ℝ → ℂ := fun y => p + (s * (1 - y)) • w
      ContinuousOn ρ (Icc 0 1) ∧ InjOn ρ (Icc 0 1) ∧ HasPiecesOn 1 ρ (Icc 0 1) ∧
        (∀ y ∈ Ioc (0 : ℝ) 1, ρ y ∈ interior D) ∧ ∀ y ∈ Icc (0 : ℝ) 1, ρ y ∈ P → y = 1 := by
    intro p w s hs _ hi hw hP ρ
    refine ⟨by fun_prop, fun x _ y _ e => ?_, ?_, fun y hy => hi _ ⟨mul_nonneg hs.le (by
      linarith [hy.2]), by nlinarith [hy.1]⟩, fun y hy hyP => ?_⟩
    · have := smul_left_injective ℝ hw (add_left_cancel e)
      have := mul_left_cancel₀ hs.ne' this
      linarith
    · refine ⟨fun _ => AffineMap.lineMap (ρ 0) (ρ 1), fun y _ => ⟨0, ?_⟩⟩
      simp only [ρ, AffineMap.lineMap_apply_module]
      module
    · by_contra hne
      exact hP _ (mul_pos hs (sub_pos.2 (hy.2.lt_of_ne hne))) hyP
  obtain ⟨hc₁, hj₁, hp₁, hin₁, hP₁⟩ := hray t Complex.I s₁ hs₁ hu hi₁ Complex.I_ne_zero
    fun r hr hrP => by
      have := (hext _ hrP).2
      simp at this
      linarith
  obtain ⟨hc₂, hj₂, hp₂, hin₂, hP₂⟩ := hray d (-Complex.I) s₂ hs₂ hl hi₂
    (neg_ne_zero.2 Complex.I_ne_zero) fun r hr hrP => by
      have := (hext _ hrP).1
      simp at this
      linarith
  have e₁ : ρ₁ 0 = u ∧ ρ₁ 1 = t := ⟨by simp [hρ₁, hudef], by simp [hρ₁]⟩
  have e₂ : ρ₂ 0 = l ∧ ρ₂ 1 = d := ⟨by simp [hρ₂, hldef], by simp [hρ₂]⟩
  have hρJ₁ : ∀ y ∈ Icc (0 : ℝ) 1, ρ₁ y ∈ J → y = 0 := fun y hy h => by
    by_contra hne
    exact h.2 (hin₁ y ⟨hy.1.lt_of_ne' hne, hy.2⟩)
  have hρJ₂ : ∀ y ∈ Icc (0 : ℝ) 1, ρ₂ y ∈ J → y = 0 := fun y hy h => by
    by_contra hne
    exact h.2 (hin₂ y ⟨hy.1.lt_of_ne' hne, hy.2⟩)
  have hρρ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ρ₁ x ≠ ρ₂ y := fun x hx y hy e => by
    have := congrArg Complex.im e
    simp [hρ₁, hρ₂] at this
    nlinarith [mul_nonneg hs₁.le (sub_nonneg.2 hx.2), mul_nonneg hs₂.le (sub_nonneg.2 hy.2)]
  have hul : u ≠ l := fun e => hρρ 0 (by simp) 0 (by simp) (by rw [e₁.1, e₂.1, e])
  obtain ⟨τ, hτ, hτc, hτ01, hτinj, hτJ⟩ := exists_triangleLoop B
  obtain ⟨α, β, ⟨hαp, hβp⟩, ⟨hαc, hβc⟩, ⟨hαi, hβi⟩, ⟨hα0, hα1, hβ0, hβ1⟩, hαβ, hαβm⟩ :=
    exists_loop_split hτ hτc hτ01 hτinj (show u ∈ τ '' Icc 0 1 from hτJ.symm ▸ hu)
      (show l ∈ τ '' Icc 0 1 from hτJ.symm ▸ hl) hul
  rw [hτJ] at hαβ
  obtain ⟨a, b, ⟨hap, hbp⟩, ⟨hac, hbc⟩, ⟨hai, hbi⟩, ⟨ha0, ha1, hb0, hb1⟩, hab, habm⟩ :=
    exists_loop_split hθ hc h01 hinj ht hd (fun e => hdt.ne' (by rw [e]))
  -- which half of the triangle holds the second arc of the hole is a matter of names
  have hJJ : IsJordanCurve J := isJordanCurve_frontier_of_convex hDv hDc hDi
  set R₁ := ρ₁ '' Icc 0 1
  set R₂ := ρ₂ '' Icc 0 1
  set La := R₁ ∪ a '' Icc 0 1 ∪ R₂
  have hPint : ∀ {x}, x ∈ P → x ∈ interior D := fun hx => hin hx
  have haP : a '' Icc 0 1 ⊆ P := subset_union_left.trans hab.subset
  have hbP : b '' Icc 0 1 ⊆ P := subset_union_right.trans hab.subset
  have hR₁a : R₁ ∩ a '' Icc 0 1 = {t} := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨y, hy, rfl⟩, h⟩
      rw [hP₁ y hy (haP h), e₁.2]; rfl
    · rintro _ rfl
      exact ⟨⟨1, by simp, e₁.2⟩, 0, by simp, ha0⟩
  have hLa : IsArc La u l := by
    have hA₁ : IsArc R₁ u t := by
      have h : IsArc R₁ (ρ₁ 0) (ρ₁ 1) := IsArc.of_Icc zero_lt_one hc₁ hj₁
      rwa [e₁.1, e₁.2] at h
    have hAa : IsArc (a '' Icc 0 1) t d := ha0 ▸ ha1 ▸ IsArc.of_Icc zero_lt_one hac hai
    have hA₂ : IsArc R₂ d l := by
      have h : IsArc R₂ (ρ₂ 0) (ρ₂ 1) := IsArc.of_Icc zero_lt_one hc₂ hj₂
      rw [e₂.1, e₂.2] at h
      exact h.symm
    refine (hA₁.union hAa hR₁a).union hA₂ (subset_antisymm ?_ ?_)
    · rintro _ ⟨h, y, hy, rfl⟩
      rcases h with ⟨x, hx, hxy⟩ | h
      · exact absurd hxy (hρρ x hx y hy)
      · rw [hP₂ y hy (haP h), e₂.2]; rfl
    · rintro _ rfl
      exact ⟨.inr ⟨1, by simp, ha1⟩, 1, by simp, e₂.2⟩
  have hLain : La ⊆ inside J ∪ {u, l} := by
    rw [hinJ]
    rintro _ ((⟨y, hy, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨y, hy, rfl⟩)
    · rcases hy.1.eq_or_lt with rfl | h
      · exact .inr (.inl e₁.1)
      · exact .inl (hin₁ y ⟨h, hy.2⟩)
    · exact .inl (hPint (haP ⟨x, hx, rfl⟩))
    · rcases hy.1.eq_or_lt with rfl | h
      · exact .inr (.inr e₂.1)
      · exact .inl (hin₂ y ⟨h, hy.2⟩)
  have hinter : α '' Icc 0 1 ∩ β '' Icc 0 1 = {u, l} := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨x, hx, rfl⟩, y, hy, e⟩
      rcases hαβm x hx y hy e.symm with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [.inl hα0, .inr hα1]
    · rintro _ (rfl | rfl)
      exacts [⟨⟨0, by simp, hα0⟩, 0, by simp, hβ0⟩, ⟨⟨1, by simp, hα1⟩, 1, by simp, hβ1⟩]
  have hcut : IsCut J (α '' Icc 0 1) (β '' Icc 0 1) La u l :=
    ⟨hJJ, hα0 ▸ hα1 ▸ IsArc.of_Icc zero_lt_one hαc hαi,
      hβ0 ▸ hβ1 ▸ IsArc.of_Icc zero_lt_one hβc hβi, hαβ, hinter, hLa, hLain⟩
  have hbo : b '' Ioo 0 1 ⊆ inside (α '' Icc 0 1 ∪ La) ∪ inside (β '' Icc 0 1 ∪ La) := by
    rintro _ ⟨x, hx, rfl⟩
    have hbx : b x ∈ P := hbP ⟨x, Ioo_subset_Icc_self hx, rfl⟩
    have hi : b x ∈ inside J := hinJ.symm ▸ hPint hbx
    rw [hcut.inside_eq] at hi
    refine hi.resolve_right fun h => ?_
    rcases h.1 with (⟨y, hy, e⟩ | ⟨y, hy, e⟩) | ⟨y, hy, e⟩
    · rw [hP₁ y hy (mem_of_eq_of_mem e hbx), e₁.2, ← hb0] at e
      linarith [hbi (by simp) (Ioo_subset_Icc_self hx) e, hx.1]
    · rcases habm y hy x (Ioo_subset_Icc_self hx) e with ⟨-, h'⟩ | ⟨-, h'⟩ <;>
        linarith [hx.1, hx.2]
    · rw [hP₂ y hy (mem_of_eq_of_mem e hbx), e₂.2, ← hb1] at e
      linarith [hbi (by simp) (Ioo_subset_Icc_self hx) e, hx.2]
  suffices key : ∀ α β : ℝ → ℂ, HasPiecesOn 18 α (Icc 0 1) → HasPiecesOn 18 β (Icc 0 1) →
      ContinuousOn α (Icc 0 1) → ContinuousOn β (Icc 0 1) → InjOn α (Icc 0 1) →
      InjOn β (Icc 0 1) → α 0 = u → α 1 = l → β 0 = u → β 1 = l →
      IsCut J (α '' Icc 0 1) (β '' Icc 0 1) La u l →
      b '' Ioo 0 1 ⊆ inside (α '' Icc 0 1 ∪ La) →
      ∃ Ψ Ψi, IsRingChart (ringBound K) (D \ inside P) J P Ψ Ψi by
    rcases isPreconnected_iff_subset_of_disjoint.1
      (isPreconnected_Ioo.image b (hbc.mono Ioo_subset_Icc_self))
      (inside (α '' Icc 0 1 ∪ La)) (inside (β '' Icc 0 1 ∪ La))
      hcut.isJordanCurve_left.isOpen_inside hcut.isJordanCurve_right.isOpen_inside hbo
      (by rw [hcut.disjoint_inside.inter_eq, inter_empty]) with h | h
    · exact key α β hαp hβp hαc hβc hαi hβi hα0 hα1 hβ0 hβ1 hcut h
    · exact key β α hβp hαp hβc hαc hβi hαi hβ0 hβ1 hα0 hα1 hcut.symm h
  clear hαp hβp hαc hβc hαi hβi hα0 hα1 hβ0 hβ1 hαβ hαβm hinter hcut hbo α β
  intro α β hαp hβp hαc hβc hαi hβi hα0 hα1 hβ0 hβ1 hcut hb
  -- the two discs
  set L := K + K + 18
  set S := (2 * (4 * (L + 1)) ^ 2 + 4) ^ 2
  let rev : ℝ →ᵃ[ℝ] ℝ := AffineMap.const ℝ ℝ 1 - AffineMap.id ℝ ℝ
  have hrev : ∀ s, rev s = 1 - s := fun s => by simp [rev]
  have hrevm : MapsTo (fun s : ℝ => 1 - s) (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hquad : ∀ f g : ℝ → ℂ, f '' Icc 0 1 ⊆ J → g '' Icc 0 1 ⊆ P →
      HasPiecesOn 18 f (Icc 0 1) → HasPiecesOn (K + K) g (Icc 0 1) → ContinuousOn f (Icc 0 1) →
      ContinuousOn g (Icc 0 1) → InjOn f (Icc 0 1) → InjOn g (Icc 0 1) → f 0 = u → f 1 = l →
      g 0 = t → g 1 = d →
      IsQuad L ![f, ρ₂, fun s => g (1 - s), fun s => ρ₁ (1 - s)] ∧
      quadRim ![f, ρ₂, fun s => g (1 - s), fun s => ρ₁ (1 - s)] =
        f '' Icc 0 1 ∪ (R₁ ∪ g '' Icc 0 1 ∪ R₂) := by
    intro f g hfJ hgP hfp hgp hfc hgc hfi hgi hf0 hf1 hg0 hg1
    refine ⟨⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, ?_⟩, ?_⟩
    · have hm : MapsTo rev (Icc 0 1) (Icc 0 1) := fun s hs => hrev s ▸ hrevm hs
      fin_cases i
      · exact hfp.mono (by omega)
      · exact hp₂.mono (by omega)
      · exact ((hgp.comp (hasPiecesOn_affine rev _) hm).congr fun s _ => by simp [hrev]).mono
          (by omega)
      · exact ((hp₁.comp (hasPiecesOn_affine rev _) hm).congr fun s _ => by simp [hrev, hρ₁]).mono
          (by omega)
    · fin_cases i
      exacts [hfc, hc₂, hgc.comp (by fun_prop) hrevm, hc₁.comp (by fun_prop) hrevm]
    · fin_cases i
      exacts [hfi, hj₂, fun x hx y hy e => by linarith [hgi (hrevm hx) (hrevm hy) e],
        fun x hx y hy e => by linarith [hj₁ (hrevm hx) (hrevm hy) e]]
    · fin_cases i <;> simp [hf1, e₂.1, e₂.2, hg1, hg0, e₁.2, e₁.1, hf0]
    · intro i j hij x hx y hy e
      have c₁ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, f x = ρ₂ y → x = 1 ∧ y = 0 :=
        fun x hx y hy e => by
          obtain rfl := hρJ₂ y hy (e ▸ hfJ ⟨x, hx, rfl⟩)
          exact ⟨hfi hx (by simp) (by rw [e, e₂.1, hf1]), rfl⟩
      have c₂ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, f x = ρ₁ y → x = 0 ∧ y = 0 :=
        fun x hx y hy e => by
          obtain rfl := hρJ₁ y hy (e ▸ hfJ ⟨x, hx, rfl⟩)
          exact ⟨hfi hx (by simp) (by rw [e, e₁.1, hf0]), rfl⟩
      have c₃ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, f x ≠ g y := fun x hx y hy e =>
        (hfJ ⟨x, hx, rfl⟩).2 (e ▸ hPint (hgP ⟨y, hy, rfl⟩))
      have c₄ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ρ₂ x = g y → x = 1 ∧ y = 1 :=
        fun x hx y hy e => by
          obtain rfl := hP₂ x hx (mem_of_eq_of_mem e (hgP ⟨y, hy, rfl⟩))
          exact ⟨rfl, hgi hy (by simp) (by rw [← e, e₂.2, hg1])⟩
      have c₅ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ρ₁ x = g y → x = 1 ∧ y = 0 :=
        fun x hx y hy e => by
          obtain rfl := hP₁ x hx (mem_of_eq_of_mem e (hgP ⟨y, hy, rfl⟩))
          exact ⟨rfl, hgi hy (by simp) (by rw [← e, e₁.2, hg0])⟩
      fin_cases i <;> fin_cases j <;> simp at e hij ⊢
      all_goals first
        | exact c₁ _ hx _ hy e
        | exact (c₁ _ hy _ hx e.symm).imp id id
        | exact (c₃ _ hx _ (hrevm hy) e).elim
        | exact (c₃ _ hy _ (hrevm hx) e.symm).elim
        | exact (hρρ _ (hrevm hy) _ hx e.symm).elim
        | exact (hρρ _ (hrevm hx) _ hy e).elim
        | exact ((c₂ _ hx _ (hrevm hy) e).imp (fun h => by linarith) (fun h => by linarith)).symm
        | exact ((c₂ _ hy _ (hrevm hx) e.symm).imp
            (fun h => by linarith) (fun h => by linarith)).symm
        | exact (c₄ _ hx _ (hrevm hy) e).imp (fun h => by linarith) (fun h => by linarith)
        | exact (c₄ _ hy _ (hrevm hx) e.symm).imp (fun h => by linarith) (fun h => by linarith)
        | exact ((c₅ _ (hrevm hx) _ (hrevm hy) e).imp
            (fun h => by linarith) (fun h => by linarith)).symm
        | exact ((c₅ _ (hrevm hy) _ (hrevm hx) e.symm).imp
            (fun h => by linarith) (fun h => by linarith)).symm
    · have hflip : ∀ h : ℝ → ℂ, (fun s => h (1 - s)) '' Icc 0 1 = h '' Icc 0 1 := fun h => by
        rw [← image_image h fun s : ℝ => 1 - s]
        congr 1
        rw [image_const_sub_Icc]
        norm_num
      ext z
      simp only [quadRim, mem_iUnion, Fin.exists_fin_succ, Matrix.cons_val_zero,
        Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, mem_union]
      rw [hflip g, hflip ρ₁]
      tauto
  have hαJ : α '' Icc 0 1 ⊆ J := hcut.left_subset
  have hβJ : β '' Icc 0 1 ⊆ J := hcut.right_subset
  obtain ⟨hQ₁, hr₁⟩ := hquad β a hβJ haP hβp hap hβc hac hβi hai hβ0 hβ1 ha0 ha1
  obtain ⟨hQ₂, hr₂⟩ := hquad α b hαJ hbP hαp hbp hαc hbc hαi hbi hα0 hα1 hb0 hb1
  obtain ⟨f₁, fi₁, hf₁c, hf₁b, hf₁i, hf₁m, hf₁p, hfi₁p, hf₁s, -⟩ := hQ₁.exists_map (le_refl S)
  obtain ⟨f₂, fi₂, hf₂c, hf₂b, hf₂i, hf₂m, hf₂p, hfi₂p, hf₂s, -⟩ := hQ₂.exists_map (le_refl S)
  rw [hr₁] at hf₁b hf₁i hf₁m hfi₁p
  rw [hr₂] at hf₂b hf₂i hf₂m hfi₂p
  -- the second crosscut
  set J' := α '' Icc 0 1 ∪ La
  have hγ : IsArc (R₁ ∪ α '' Icc 0 1 ∪ R₂) t d := by
    have hA₁ : IsArc R₁ t u := by
      have h : IsArc R₁ (ρ₁ 0) (ρ₁ 1) := IsArc.of_Icc zero_lt_one hc₁ hj₁
      rw [e₁.1, e₁.2] at h
      exact h.symm
    have hA₂ : IsArc R₂ l d := by
      have h : IsArc R₂ (ρ₂ 0) (ρ₂ 1) := IsArc.of_Icc zero_lt_one hc₂ hj₂
      rwa [e₂.1, e₂.2] at h
    refine (hA₁.union hcut.left (subset_antisymm ?_ ?_)).union hA₂ (subset_antisymm ?_ ?_)
    · rintro _ ⟨⟨y, hy, rfl⟩, h⟩
      rw [hρJ₁ y hy (hαJ h), e₁.1]; rfl
    · rintro _ rfl
      exact ⟨⟨0, by simp, e₁.1⟩, 0, by simp, hα0⟩
    · rintro _ ⟨h, y, hy, rfl⟩
      rcases h with ⟨x, hx, hxy⟩ | h
      · exact absurd hxy (hρρ x hx y hy)
      · rw [hρJ₂ y hy (hαJ h), e₂.1]; rfl
    · rintro _ rfl
      exact ⟨.inr ⟨1, by simp, hα1⟩, 0, by simp, e₂.1⟩
  have hcut₂ : IsCut J' (a '' Icc 0 1) (R₁ ∪ α '' Icc 0 1 ∪ R₂) (b '' Icc 0 1) t d := by
    refine ⟨hcut.isJordanCurve_left, ha0 ▸ ha1 ▸ IsArc.of_Icc zero_lt_one hac hai, hγ, ?_, ?_,
      hb0 ▸ hb1 ▸ IsArc.of_Icc zero_lt_one hbc hbi, ?_⟩
    · ext z
      simp only [J', La, mem_union]
      tauto
    · refine subset_antisymm ?_ ?_
      · rintro z ⟨hza, (⟨y, hy, rfl⟩ | hzα) | ⟨y, hy, rfl⟩⟩
        · exact .inl ((congrArg ρ₁ (hP₁ y hy (haP hza))).trans e₁.2)
        · exact absurd (hPint (haP hza)) (hαJ hzα).2
        · exact .inr ((congrArg ρ₂ (hP₂ y hy (haP hza))).trans e₂.2)
      · rintro _ (rfl | rfl)
        · exact ⟨⟨0, by simp, ha0⟩, .inl (.inl ⟨1, by simp, e₁.2⟩)⟩
        · exact ⟨⟨1, by simp, ha1⟩, .inr ⟨1, by simp, e₂.2⟩⟩
    · rintro _ ⟨x, hx, rfl⟩
      rcases hx.1.eq_or_lt with rfl | h0
      · exact .inr (.inl hb0)
      rcases hx.2.eq_or_lt with rfl | h1
      · exact .inr (.inr hb1)
      exact .inl (hb ⟨x, ⟨h0, h1⟩, rfl⟩)
  have hγeq : R₁ ∪ α '' Icc 0 1 ∪ R₂ ∪ b '' Icc 0 1 =
      α '' Icc 0 1 ∪ (R₁ ∪ b '' Icc 0 1 ∪ R₂) := by
    ext z; simp only [mem_union]; tauto
  have habP : a '' Icc 0 1 ∪ b '' Icc 0 1 = P := hab
  set K₁ := cell (β '' Icc 0 1 ∪ La)
  set K₂ := cell (α '' Icc 0 1 ∪ (R₁ ∪ b '' Icc 0 1 ∪ R₂))
  have hK₂ : K₂ = cell (R₁ ∪ α '' Icc 0 1 ∪ R₂ ∪ b '' Icc 0 1) := by rw [hγeq]
  have hcellD : cell J = D := cell_frontier_of_convex hDv hDc hDi
  have hK₂sub : K₂ ⊆ cell J' := hK₂ ▸ hcut₂.cell_right_subset
  have hPin : inside P ⊆ inside J' := habP ▸ hcut₂.inside_left_subset
  have hJ'in : inside J' ⊆ interior D := hinJ ▸ hcut.inside_left_subset
  have hunion : K₁ ∪ K₂ = D \ inside P := by
    refine subset_antisymm ?_ fun z ⟨hz, hzP⟩ => ?_
    · rintro z (hz | hz)
      · refine ⟨hcellD ▸ hcut.cell_right_subset hz, fun h => ?_⟩
        rcases hz with hz | hz | hz
        · exact hcut.disjoint_inside.le_bot ⟨hPin h, hz⟩
        · exact (hβJ hz).2 (hJ'in (hPin h))
        · exact (hPin h).1 (.inr hz)
      · refine ⟨hcellD ▸ hcut.cell_left_subset (hK₂sub hz), fun h => ?_⟩
        rw [hK₂] at hz
        rw [← habP] at h
        rcases hz with hz | hz | hz
        · exact hcut₂.disjoint_inside.le_bot ⟨h, hz⟩
        · exact (hcut₂.inside_left_subset h).1 (hcut₂.right_subset hz)
        · exact h.1 (.inr hz)
    · rw [← hcellD] at hz
      rcases hz with hz | hz
      · rw [hcut.inside_eq] at hz
        rcases hz with (hz | hz) | hz
        · rw [hcut₂.inside_eq] at hz
          rw [hK₂]
          rcases hz with (hz | hz) | hz
          · exact absurd (habP ▸ hz) hzP
          · exact .inr (.inl hz)
          · exact .inr (.inr (.inr hz.1))
        · exact .inl (.inl hz)
        · exact .inl (.inr (.inr hz.1))
      · rw [← hcut.union_eq] at hz
        rcases hz with hz | hz
        · exact .inr (.inr (.inl hz))
        · exact .inl (.inr (.inl hz))
  have hmeet : K₁ ∩ K₂ ⊆ R₁ ∪ R₂ := by
    have hends : ∀ z ∈ ({u, l, t, d} : Set ℂ), z ∈ R₁ ∪ R₂ := by
      rintro _ (rfl | rfl | rfl | rfl)
      exacts [.inl ⟨0, by simp, e₁.1⟩, .inr ⟨0, by simp, e₂.1⟩, .inl ⟨1, by simp, e₁.2⟩,
        .inr ⟨1, by simp, e₂.2⟩]
    rintro z ⟨hz | hz | ((hz | hz) | hz), hz'⟩
    · rcases hK₂sub hz' with h | h | h
      · exact (hcut.disjoint_inside.le_bot ⟨h, hz⟩).elim
      · exact absurd (hinJ ▸ hcut.inside_right_subset hz) (hαJ h).2
      · exact absurd (.inr h) hz.1
    · rcases hz' with h | h | ((h | h) | h)
      · exact absurd (hJ'in (hcut₂.inside_right_subset (hγeq.symm ▸ h))) (hβJ hz).2
      · refine hends z ?_
        rcases hcut.inter_eq.subset ⟨h, hz⟩ with e | e
        exacts [.inl e, .inr (.inl e)]
      · exact .inl h
      · exact absurd (hPint (hbP h)) (hβJ hz).2
      · exact .inr h
    · exact .inl hz
    · rw [hK₂] at hz'
      rcases hz' with h | h | h
      · exact absurd (hcut₂.left_subset hz) (hcut₂.inside_right_subset h).1
      · refine hends z (.inr (.inr ?_))
        exact hcut₂.inter_eq ▸ (⟨hz, h⟩ : z ∈ a '' Icc 0 1 ∩ (R₁ ∪ α '' Icc 0 1 ∪ R₂))
      · obtain ⟨x, hx, rfl⟩ := hz
        obtain ⟨y, hy, e⟩ := h
        rcases habm x hx y hy e.symm with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact hends _ (.inr (.inr (.inl ha0)))
        · exact hends _ (.inr (.inr (.inr ha1)))
    · exact .inr hz
  rw [← hunion]
  have side₀ : ∀ (f : ℂ → ℂ) (g₀ g₂ : ℝ → ℂ), (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, f (squareSide i s) =
      ![g₀, ρ₂, fun s => g₂ (1 - s), fun s => ρ₁ (1 - s)] i s) →
      (∀ x ∈ Icc (0 : ℝ) 1, f ⟨x, 0⟩ = g₀ x ∧ f ⟨x, 1⟩ = g₂ x ∧ f ⟨0, x⟩ = ρ₁ x ∧
        f ⟨1, x⟩ = ρ₂ x) ∧ f '' (Icc 0 1 ×ℂ {0}) = g₀ '' Icc 0 1 ∧
        f '' (Icc 0 1 ×ℂ {1}) = g₂ '' Icc 0 1 := by
    intro f g₀ g₂ h
    have hx : ∀ x ∈ Icc (0 : ℝ) 1, f ⟨x, 0⟩ = g₀ x ∧ f ⟨x, 1⟩ = g₂ x ∧ f ⟨0, x⟩ = ρ₁ x ∧
        f ⟨1, x⟩ = ρ₂ x := fun x hx => by
      refine ⟨by simpa [squareSide] using h 0 x hx, ?_, ?_, by simpa [squareSide] using h 1 x hx⟩
      · simpa [squareSide] using h 2 (1 - x) (hrevm hx)
      · simpa [squareSide] using h 3 (1 - x) (hrevm hx)
    refine ⟨hx, ?_, ?_⟩
    · refine subset_antisymm ?_ ?_
      · rintro _ ⟨⟨x, y⟩, ⟨hx', (rfl : y = 0)⟩, rfl⟩
        exact ⟨x, hx', (hx x hx').1.symm⟩
      · rintro _ ⟨x, hx', rfl⟩
        exact ⟨⟨x, 0⟩, ⟨hx', rfl⟩, (hx x hx').1⟩
    · refine subset_antisymm ?_ ?_
      · rintro _ ⟨⟨x, y⟩, ⟨hx', (rfl : y = 1)⟩, rfl⟩
        exact ⟨x, hx', (hx x hx').2.1.symm⟩
      · rintro _ ⟨x, hx', rfl⟩
        exact ⟨⟨x, 1⟩, ⟨hx', rfl⟩, (hx x hx').2.1⟩
  obtain ⟨hx₁, hbot₁, htop₁⟩ := side₀ f₁ β a hf₁s
  obtain ⟨hx₂, hbot₂, htop₂⟩ := side₀ f₂ α b hf₂s
  obtain ⟨Ψ, Ψi, h⟩ := exists_chart_of_halves (R₀ := J) (R₁ := P)
    (L := 3 ^ (2 * (3 * S ^ 4 * (4 * L)) ^ 2) + 3 * S ^ 4 * (4 * L)) hf₁c hf₂c hf₁b hf₂b hf₁i
    hf₂i hf₁m hf₂m (hf₁p.mono (Nat.le_add_left _ _))
    (hf₂p.mono (Nat.le_add_left _ _)) (hfi₁p.mono (Nat.le_add_right _ _))
    (hfi₂p.mono (Nat.le_add_right _ _))
    (fun x hx => ⟨(hx₁ x hx).2.2.1.trans (hx₂ x hx).2.2.1.symm,
      (hx₁ x hx).2.2.2.trans (hx₂ x hx).2.2.2.symm⟩)
    (hmeet.trans (by
      rintro _ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact ⟨⟨0, y⟩, ⟨.inl rfl, hy⟩, (hx₁ y hy).2.2.1⟩
      · exact ⟨⟨1, y⟩, ⟨.inr rfl, hy⟩, (hx₁ y hy).2.2.2⟩))
    (by rw [hbot₁, hbot₂, union_comm]; exact hcut.union_eq)
    (by rw [htop₁, htop₂]; exact habP)
  exact ⟨Ψ, Ψi, h.mono (two_mul _).ge⟩

end LowDimensionalTopology.Tower.Plane
