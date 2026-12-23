import Canon.Other.Proofs.Lemmas.Manifold.Radial.OutwardStretch
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.Handles
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.CappedHeight

/-!
# Shrinking the chart about a handle

The box of a handle is stretched radially and along the level so that a small neighbourhood of the
closed handle becomes the wide box, fixing the cylinder, the middle and the handle. In the inverse
coordinates the chart is again one of the handle, with the same profile.

## Main definitions

* `Canon.Sutured.IsBoxShrink`

## Main results

* `Canon.Sutured.exists_boxShrink`, `Canon.Sutured.IsBoxShrink.isHandleChart`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- The box of a handle lies in the wide box. -/
theorem handleBox_subset_wideBox : handleBox ⊆ wideBox :=
  prod_mono_left (ball_subset_ball (by norm_num))

/-! ### Straight angles -/

namespace IsStraightAngle

variable {θ : ℝ → ℝ}

/-- The levels of a straight angle are between minus a half and a half. -/
theorem abs_lt_half_of_eq_one (hθ : IsStraightAngle θ) {t : ℝ}
    (h : Circle.exp (θ t) = 1) : |t| < 1 / 2 := by
  by_contra! ht
  rcases le_abs.1 ht with h' | h'
  · exact hθ.ne_one.2.2 (hθ.eq_of_ge t h' ▸ h)
  · exact hθ.ne_one.1 (hθ.eq_of_le t (by linarith) ▸ h)

/-- A straight angle sees no stretch of the level that fixes the middle. -/
theorem apply_stretch (hθ : IsStraightAngle θ) {s r : ℝ} (hr : 1 ≤ r)
    (h : |s| ≤ 1 → r * s = s) : θ (r * s) = θ s := by
  rcases le_or_gt |s| 1 with hs | hs
  · rw [h hs]
  rcases lt_abs.1 hs with h' | h'
  · rw [hθ.eq_of_ge s (by linarith), hθ.eq_of_ge (r * s) (by nlinarith)]
  · rw [hθ.eq_of_le s (by linarith), hθ.eq_of_le (r * s) (by nlinarith)]

end IsStraightAngle

/-! ### The shrink of a box -/

/-- `E` stretches a part of the box of a handle with profile `τ` over the wide box: it fixes the
cylinder, the middle and the core `Z`; `χ` is one on the part and vanishes off the compact `K`. -/
structure IsBoxShrink (τ : ℝ → ℝ) (ρ : ℝ) (E D : ℂ × ℝ → ℂ × ℝ) (χ : ℂ × ℝ → ℝ)
    (K Z : Set (ℂ × ℝ)) : Prop where
  contDiff : ContDiff ℝ ∞ E
  contDiff_inv : ContDiff ℝ ∞ D
  left_inv : LeftInverse D E
  right_inv : RightInverse D E
  bijective : ∀ q, Bijective (fderiv ℝ D q)
  fst : ∀ p, ‖p.1‖ ≤ 1 → (E p).1 = p.1
  one_lt : ∀ p, 1 < ‖p.1‖ → 1 < ‖(E p).1‖
  snd : ∀ p, ∃ r : ℝ, 1 ≤ r ∧ (E p).2 = r * p.2 ∧ (|p.2| ≤ 1 → r * p.2 = p.2)
  profile : ∀ p, E p ∈ wideBox → τ (E p).2 = τ p.2
  contDiff_weight : ContDiff ℝ ∞ χ
  weight_mem : ∀ p, χ p ∈ Icc (0 : ℝ) 1
  weight_eq_one : ∀ p, E p ∈ wideBox → χ p = 1
  weight_eq_zero : ∀ p, p ∉ K → χ p = 0
  isCompact : IsCompact K ∧ K ⊆ ball 0 (1 + ρ) ×ˢ Ioo (-2) 2
  isCompact_core : IsCompact Z ∧ ∀ p ∈ Z, E p ∈ wideBox
  mem_core : ∀ p ∈ handleBox, ‖p.1‖ < 1 → 0 ≤ handleHeight τ p → p ∈ Z
  eq_of_notMem : ∀ p ∈ handleBox, p ∉ Z →
    cappedHeight (fun _ => τ p.2) (E p) = ‖(E p).1‖ ^ 2 - 1

/-- A box can be stretched over the wide box from any neighbourhood of the cylinder. -/
theorem exists_boxShrink {τ : ℝ → ℝ} (hτ : IsHandleProfile τ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ E D χ K Z, IsBoxShrink τ ρ E D χ K Z := by
  obtain ⟨a, ha, b, hb, hab⟩ := hτ.exists_ends
  set T := max (-a) b
  have hT1 : 1 < T := hb.1.trans_le (le_max_right _ _)
  have hT2 : T < 2 := max_lt (by linarith [ha.1]) hb.2
  have hT0 : ∀ s ∈ Ioo (-2 : ℝ) 2, T ≤ |s| → τ s = 0 := fun s hs h => by
    refine (hab s hs).2 ?_
    rcases le_abs.1 h with h | h
    · exact .inr ((le_max_right _ _).trans h)
    · exact .inl (by linarith [le_max_left (-a) b])
  obtain ⟨S, hS1, hS2, hS3⟩ := exists_outwardStretch (E := ℂ) zero_le_one
    (show (1 : ℝ) < 1 + ρ / 3 by linarith) 5
  obtain ⟨L, hL1, hL2, hL3⟩ := exists_outwardStretch (E := ℝ) (zero_le_one.trans hT1.le)
    (show T < (T + 2) / 2 by linarith) 2
  simp only [Real.norm_eq_abs, smul_eq_mul] at hL1 hL2 hL3
  have hSle : ∀ w, ‖w‖ ≤ ‖S w‖ := fun w => by
    obtain ⟨r, hr, h⟩ := hS2 w
    rw [h, norm_smul, Real.norm_of_nonneg (zero_le_one.trans hr)]
    exact le_mul_of_one_le_left (norm_nonneg _) hr
  have hLle : ∀ s, |s| ≤ |L s| := fun s => by
    obtain ⟨r, hr, h⟩ := hL2 s
    rw [h, abs_mul, abs_of_nonneg (zero_le_one.trans hr)]
    exact le_mul_of_one_le_left (abs_nonneg _) hr
  set E : ℂ × ℝ → ℂ × ℝ := fun p => (S p.1, L p.2)
  set D : ℂ × ℝ → ℂ × ℝ := fun q => (S.symm q.1, L.symm q.2)
  have hDE : LeftInverse D E := fun p => by simp [E, D]
  have hED : RightInverse D E := fun p => by simp [E, D]
  have hEs : ContDiff ℝ ∞ E :=
    (S.contMDiff.contDiff.comp contDiff_fst).prodMk (L.contMDiff.contDiff.comp contDiff_snd)
  have hDs : ContDiff ℝ ∞ D := (S.symm.contMDiff.contDiff.comp contDiff_fst).prodMk
    (L.symm.contMDiff.contDiff.comp contDiff_snd)
  have hbij : ∀ q, Bijective (fderiv ℝ D q) := fun q => by
    have h1 := fderiv_comp q (hEs.differentiable (by simp) (D q)) (hDs.differentiable (by simp) q)
    rw [show E ∘ D = id from funext hED, fderiv_id] at h1
    have h2 := fderiv_comp (D q) (hDs.differentiable (by simp) (E (D q)))
      (hEs.differentiable (by simp) (D q))
    rw [show D ∘ E = id from funext hDE, fderiv_id, hED q] at h2
    exact bijective_iff_has_inverse.2 ⟨fderiv ℝ E (D q), fun v => (DFunLike.congr_fun h1 v).symm,
      fun v => (DFunLike.congr_fun h2 v).symm⟩
  set b₁ := 1 + ρ / 3 with hb₁
  set b₂ := 1 + ρ / 2 with hb₂
  set t₁ := (T + 2) / 2 with ht₁
  set t₂ := (t₁ + 2) / 2 with ht₂
  have hb12 : 0 < b₂ ^ 2 - b₁ ^ 2 := by rw [hb₁, hb₂]; nlinarith
  have ht12 : 0 < t₂ ^ 2 - t₁ ^ 2 := by rw [ht₂, ht₁]; nlinarith
  have hwide : ∀ p : ℂ × ℝ, E p ∈ wideBox → ‖p.1‖ < b₁ ∧ |p.2| < t₁ := fun p hp =>
    ⟨not_le.1 fun h => (mem_ball_zero_iff.1 hp.1).not_ge (hS3 _ h),
      not_le.1 fun h => (abs_lt.2 hp.2).not_ge (hL3 _ h)⟩
  refine ⟨E, D,
    fun p => Real.smoothTransition ((b₂ ^ 2 - ‖p.1‖ ^ 2) / (b₂ ^ 2 - b₁ ^ 2)) *
      Real.smoothTransition ((t₂ ^ 2 - p.2 ^ 2) / (t₂ ^ 2 - t₁ ^ 2)),
    closedBall 0 b₂ ×ˢ Icc (-t₂) t₂, D '' (closedBall 0 2 ×ˢ Icc (-T) T),
    { contDiff := hEs
      contDiff_inv := hDs
      left_inv := hDE
      right_inv := hED
      bijective := hbij
      fst := fun p hp => hS1 _ hp
      one_lt := fun p hp => hp.trans_le (hSle _)
      snd := fun p => ?_
      profile := fun p hp => ?_
      contDiff_weight := ?_
      weight_mem := fun p => ⟨mul_nonneg (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.nonneg _), mul_le_one₀ (Real.smoothTransition.le_one _)
          (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩
      weight_eq_one := fun p hp => ?_
      weight_eq_zero := fun p hp => ?_
      isCompact := ⟨(isCompact_closedBall _ _).prod isCompact_Icc, prod_mono
        (closedBall_subset_ball (by linarith)) (Icc_subset_Ioo (by linarith) (by linarith))⟩
      isCompact_core := ⟨((isCompact_closedBall _ _).prod isCompact_Icc).image hDs.continuous, ?_⟩
      mem_core := fun p hp hp1 h0 => ?_
      eq_of_notMem := fun p hp hpZ => ?_ }⟩
  · obtain ⟨r, hr, h⟩ := hL2 p.2
    exact ⟨r, hr, h, fun hs => h.symm.trans (hL1 _ (hs.trans hT1.le))⟩
  · rcases le_or_gt |p.2| T with h | h
    · exact congrArg τ (hL1 _ h)
    · have h2 : p.2 ∈ Ioo (-2 : ℝ) 2 :=
        abs_lt.1 ((hwide p hp).2.trans (by linarith))
      rw [hT0 _ h2 h.le, hT0 _ hp.2 (h.le.trans (hLle _))]
  · exact (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_fst.norm_sq ℝ)).div_const _)).mul
        (Real.smoothTransition.contDiff.comp
          ((contDiff_const.sub (contDiff_snd.pow 2)).div_const _))
  · obtain ⟨h1, h2⟩ := hwide p hp
    have h3 : p.2 ^ 2 ≤ t₁ ^ 2 := sq_le_sq.2 (h2.le.trans (le_abs_self _))
    have h4 : ‖p.1‖ ^ 2 ≤ b₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1.le 2
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hb12).2 (by linarith)),
      Real.smoothTransition.one_of_one_le ((one_le_div ht12).2 (by linarith)), mul_one]
  · rcases not_and_or.1 hp with h | h
    · rw [mem_closedBall_zero_iff, not_le] at h
      rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by nlinarith) hb12.le), zero_mul]
    · rw [mem_Icc, ← abs_le, not_le] at h
      have : t₂ ^ 2 ≤ p.2 ^ 2 := by nlinarith [sq_abs p.2]
      rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) ht12.le), mul_zero]
  · rintro _ ⟨q, hq, rfl⟩
    rw [hED q]
    exact ⟨closedBall_subset_ball (by norm_num) hq.1,
      Icc_subset_Ioo (by linarith) (by linarith) hq.2⟩
  · have hs : |p.2| ≤ T := not_lt.1 fun h => by
      rw [handleHeight, hT0 _ hp.2 h.le] at h0
      nlinarith [norm_nonneg p.1]
    refine ⟨p, ⟨mem_closedBall_zero_iff.2 (by linarith), abs_le.1 hs⟩, ?_⟩
    exact (congrArg D (Prod.ext (hS1 _ hp1.le) (hL1 _ hs)).symm).trans (hDE p)
  · have hE : ¬ (‖(E p).1‖ ≤ 2 ∧ |(E p).2| ≤ T) := fun h => hpZ
      ⟨E p, ⟨mem_closedBall_zero_iff.2 h.1, abs_le.1 h.2⟩, hDE p⟩
    refine cappedHeight_eq_sq_sub_one ?_
    rcases le_or_gt 2 ‖(E p).1‖ with h | h
    · exact .inl h
    · have h' : T < |L p.2| := not_le.1 fun h' => hE ⟨h.le, h'⟩
      exact .inr ⟨(hT1.trans h').le, hT0 _ hp.2 (not_lt.1 fun h'' => by
        rw [hL1 _ h''.le] at h'
        linarith)⟩

namespace IsBoxShrink

variable {τ : ℝ → ℝ} {ρ : ℝ} {E D : ℂ × ℝ → ℂ × ℝ} {χ : ℂ × ℝ → ℝ} {K Z : Set (ℂ × ℝ)}
  (h : IsBoxShrink τ ρ E D χ K Z) {p : ℂ × ℝ}
include h

/-- The stretched part lies in the compact part. -/
theorem mem_of_wide (hp : E p ∈ wideBox) : p ∈ K :=
  not_not.1 fun hn => zero_ne_one ((h.weight_eq_zero p hn).symm.trans (h.weight_eq_one p hp))

/-- The compact part lies in the box. -/
theorem subset_box (hρ : ρ ≤ 1) : K ⊆ handleBox :=
  h.isCompact.2.trans (prod_mono_left (ball_subset_ball (by linarith)))

/-- The stretch keeps the sides of the cylinder. -/
theorem norm_fst :
    (1 ≤ ‖(E p).1‖ ↔ 1 ≤ ‖p.1‖) ∧ (1 < ‖(E p).1‖ ↔ 1 < ‖p.1‖) ∧
      (‖(E p).1‖ = 1 ↔ ‖p.1‖ = 1) := by
  rcases le_or_gt ‖p.1‖ 1 with hp | hp
  · rw [h.fst p hp]
    exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  · have := h.one_lt p hp
    exact ⟨iff_of_true this.le hp.le, iff_of_true this hp, iff_of_false this.ne' hp.ne'⟩

/-- The stretch keeps the signs of the level and does not lower its size. -/
theorem snd_signs : (0 < (E p).2 ↔ 0 < p.2) ∧ ((E p).2 < 0 ↔ p.2 < 0) ∧
    ((E p).2 = 0 ↔ p.2 = 0) ∧ |p.2| ≤ |(E p).2| := by
  obtain ⟨r, hr, he, -⟩ := h.snd p
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  rw [he, abs_mul, abs_of_pos hr0]
  exact ⟨mul_pos_iff_of_pos_left hr0, smul_neg_iff_of_pos_left (α := ℝ) (β := ℝ) hr0,
    mul_eq_zero_iff_left hr0.ne', le_mul_of_one_le_left (abs_nonneg _) hr⟩

/-- The middle levels are fixed. -/
theorem snd_eq (hp : |p.2| ≤ 1) : (E p).2 = p.2 := by
  obtain ⟨r, -, he, hr⟩ := h.snd p
  rw [he, hr hp]

/-- The cylinder over the middle is fixed. -/
theorem eq_self (hp1 : ‖p.1‖ ≤ 1) (hp2 : |p.2| ≤ 1) : E p = p ∧ D p = p := by
  have he : E p = p := Prod.ext (h.fst p hp1) (h.snd_eq hp2)
  exact ⟨he, (congrArg D he).symm.trans (h.left_inv p)⟩

/-- The model of the handle has the same signs before and after the stretch. -/
theorem handleHeight_nonneg (hτ : IsHandleProfile τ) (hp : p ∈ handleBox)
    (hE : E p ∈ wideBox) :
    (0 ≤ handleHeight τ p ↔ 0 ≤ handleHeight τ (E p)) ∧
      (0 < handleHeight τ p ↔ 0 < handleHeight τ (E p)) ∧
      (handleHeight τ p = 0 ↔ handleHeight τ (E p) = 0) := by
  rcases le_or_gt ‖p.1‖ 1 with hp1 | hp1
  · rw [handleHeight, handleHeight, h.fst p hp1, h.profile p hE]
    exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  · have h1 : ∀ q : ℂ × ℝ, q.2 ∈ Ioo (-2 : ℝ) 2 → 1 < ‖q.1‖ → 0 < handleHeight τ q := fun q hq hn =>
      by rw [handleHeight]; nlinarith [hτ.nonneg _ hq]
    have h2 := h1 p hp.2 hp1
    have h3 := h1 (E p) hE.2 (h.one_lt p hp1)
    exact ⟨iff_of_true h2.le h3.le, iff_of_true h2 h3, iff_of_false h2.ne' h3.ne'⟩

/-- A point of the wide box comes from the box. -/
theorem mapsTo_inv (hρ : ρ ≤ 1) : MapsTo D wideBox handleBox := fun q hq =>
  h.subset_box hρ (h.mem_of_wide (by rw [h.right_inv q]; exact hq))

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {ι : N → M} {γ : ℝ → M} {P : Piece N} {Q : Piece M} {x : N} {e : ℂ × ℝ → M}

/-- In the shrunk coordinates a chart is defined on the wide box and is again one of the handle. -/
theorem isHandleChart (hρ : ρ ≤ 1) (hc : IsHandleChart ι γ P Q x e τ) :
    IsHandleChart ι γ P Q x (e ∘ D) τ ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (e ∘ D) wideBox ∧
      IsOpenEmbedding (wideBox.domRestrict (e ∘ D)) ∧
      (∀ q, D q ∈ handleBox → MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (e ∘ D) q ∧
        Bijective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (e ∘ D) q)) ∧
      ∀ q ∈ wideBox, ((e ∘ D) q ∈ ι '' P.side ↔ 1 ≤ ‖q.1‖) := by
  have hD := h.mapsTo_inv hρ
  have hwide : IsOpen wideBox := isOpen_ball.prod isOpen_Ioo
  have hbox : IsOpen handleBox := isOpen_ball.prod isOpen_Ioo
  have hbw := handleBox_subset_wideBox
  have hd : ∀ q, D q ∈ handleBox → MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (e ∘ D) q ∧
      Bijective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (e ∘ D) q) := fun q hq => by
    have hDd : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) D q :=
      (h.contDiff_inv.differentiable (by simp) q).mdifferentiableAt
    have hed : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e (D q) :=
      (hc.contMDiffOn.contMDiffAt (hbox.mem_nhds hq)).mdifferentiableAt (by simp)
    refine ⟨hed.comp q hDd, ?_⟩
    rw [mfderiv_comp q hed hDd, mfderiv_eq_fderiv]
    exact (hc.bijective _ hq).comp (h.bijective q)
  have hcont : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (e ∘ D) wideBox :=
    hc.contMDiffOn.comp h.contDiff_inv.contMDiff.contMDiffOn hD
  have hemb : IsOpenEmbedding (wideBox.domRestrict (e ∘ D)) := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuousOn_iff_continuous_domRestrict.1 hcont.continuousOn)
      (injOn_iff_injective.1 fun a ha b hb he => h.right_inv.injective
        (hc.injOn (hD ha) (hD hb) he)) fun s hs => ?_
    obtain ⟨T, hT, rfl⟩ := isOpen_induced_iff.1 hs
    have : wideBox.domRestrict (e ∘ D) '' (Subtype.val ⁻¹' T) = e '' (E ⁻¹' (T ∩ wideBox)) :=
      Set.ext fun m => ⟨fun ⟨⟨q, hq⟩, hqT, he⟩ => ⟨D q, by
          rw [mem_preimage, h.right_inv q]; exact ⟨hqT, hq⟩, he⟩,
        fun ⟨p, hp, he⟩ => ⟨⟨E p, hp.2⟩, hp.1, (congrArg e (h.left_inv p)).trans he⟩⟩
    rw [this]
    exact hc.isOpen_image ((hT.inter hwide).preimage h.contDiff.continuous)
      fun p hp => h.subset_box hρ (h.mem_of_wide hp.2)
  have hmem : ∀ q ∈ wideBox, (e ∘ D) q ∈ ι '' P.side ↔ 1 ≤ ‖q.1‖ := fun q hq => by
    have := h.norm_fst (p := D q)
    rw [h.right_inv q] at this
    exact (hc.mem_side _ (hD hq)).trans this.1.symm
  have hsnd : ∀ q, (0 < q.2 ↔ 0 < (D q).2) ∧ (q.2 = 0 ↔ (D q).2 = 0) ∧ |(D q).2| ≤ |q.2| :=
    fun q => by
      obtain ⟨h1, -, h2, h3⟩ := h.snd_signs (p := D q)
      rw [h.right_inv q] at h1 h2 h3
      exact ⟨h1, h2, h3⟩
  have hfix : ∀ z : ℂ, ∀ t : ℝ, ‖z‖ ≤ 1 → |t| ≤ 1 → (e ∘ D) (z, t) = e (z, t) :=
    fun z t hz ht => congrArg e (h.eq_self (p := (z, t)) hz ht).2
  have hmodel : ∀ q ∈ wideBox, (0 ≤ handleHeight τ (D q) ↔ 0 ≤ handleHeight τ q) ∧
      (handleHeight τ (D q) = 0 ↔ handleHeight τ q = 0) := fun q hq => by
    have := h.handleHeight_nonneg hc.isHandleProfile (hD hq) (by rw [h.right_inv q]; exact hq)
    rw [h.right_inv q] at this
    exact ⟨this.1, this.2.2⟩
  refine ⟨⟨hcont.mono hbw, hemb.comp (.inclusion hbw (hbox.preimage continuous_subtype_val)),
    fun q hq => (hd q (hD (hbw hq))).2, ?_, fun q hq => hmem q (hbw hq),
    fun q hq y hy hye => ?_, fun t ht => ?_, fun s hs => ?_, hc.isHandleProfile,
    fun q hq => (hc.mem_filling _ (hD (hbw hq))).trans (hmodel q (hbw hq)).1,
    fun q hq hq1 h0 => ?_⟩, hcont, hemb, hd, hmem⟩
  · rw [← hc.circle]
    refine image_congr fun q hq => ?_
    exact hfix q.1 q.2 (mem_sphere_zero_iff_norm.1 hq.1).le
      (by rw [mem_singleton_iff.1 hq.2, abs_zero]; exact zero_le_one)
  · obtain ⟨h1, h2⟩ := hc.sign_edge _ (hD (hbw hq)) y hy hye
    exact ⟨h1.trans (hsnd q).1.symm, h2.trans (hsnd q).2.1.symm⟩
  · rw [hfix 0 t (by simp) (abs_lt.2 ht).le]
    exact hc.axis t ht
  · obtain ⟨q, hq, hqs⟩ := hs
    have hqb : q ∈ handleBox := ⟨hq.1, Ioo_subset_Ioo (by norm_num) (by norm_num) hq.2⟩
    obtain ⟨V, hV, f, hf, hfV⟩ := hc.core s
      ⟨D q, ⟨(hD (hbw hqb)).1, abs_lt.1 ((hsnd q).2.2.trans_lt (abs_lt.2 hq.2))⟩, hqs⟩
    refine ⟨V, hV, f, hf, fun r hr => ⟨(hfV r hr).1, ?_⟩⟩
    rw [hfix 0 (f r) (by simp) (abs_lt.2 (hfV r hr).1).le]
    exact (hfV r hr).2
  · have h1 : ‖(D q).1‖ < 1 := not_le.1 fun hge => hq1.not_ge
      ((hmem q (hbw hq)).1 ((hc.mem_side _ (hD (hbw hq))).2 hge))
    obtain ⟨hs1, hs2⟩ := hc.sign_cap _ (hD (hbw hq)) h1 ((hmodel q (hbw hq)).2.2 h0)
    exact ⟨hs1.trans (hsnd q).1.symm, hs2⟩

end IsBoxShrink

end Canon.Sutured

end
