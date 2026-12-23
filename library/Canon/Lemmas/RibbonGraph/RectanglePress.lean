/-
Maps of space that press the cube into a neighbourhood of a rectangle in its middle plane.
-/
import Canon.Lemmas.RibbonGraph.RowSqueeze

/-!
# Pressing the cube onto a rectangle

A compactly supported diffeomorphism of the open cube presses the cube without a thin layer at its
boundary onto given heights and towards the plane of first coordinate `1 / 2`, and bends the
vertical lines of this plane as a given function says.  Another one carries a rectangle in this
plane into a given neighbourhood of its lower and its upper part and of the line between them.

## Main definitions

* `RibbonGraphB.weightedSecond`: the squeeze of the second coordinate with a variable weight.
* `RibbonGraphB.midRectangle`: a rectangle in the plane of first coordinate `1 / 2`.

## Main results

* `RibbonGraphB.exists_press`, `RibbonGraphB.exists_pinch`.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace RibbonGraphB

/-- The squeeze of the second coordinate with a weight that depends on the other two. -/
def weightedSecond (r a b c : ℝ) (w : ℝ × ℝ → ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (x.1, squeezeLine r a b c (w (x.1, x.2.2)) x.2.1, x.2.2)

section Weighted

variable {r a b c : ℝ} {w : ℝ × ℝ → ℝ}

theorem contDiff_weightedSecond (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (weightedSecond r a b c w) :=
  contDiff_fst.prodMk (((contDiff_squeezeLine r a b c).comp
    ((hw.comp (contDiff_fst.prodMk contDiff_snd.snd)).prodMk contDiff_snd.fst)).prodMk
    contDiff_snd.snd)

variable (hr : 0 < r) (h : a ≤ c ∧ c ≤ b) (hw1 : ∀ q, w q ∈ Ico (0 : ℝ) 1)
include hr h hw1

theorem weightedSecond_injective : Function.Injective (weightedSecond r a b c w) := by
  intro x y e
  simp only [weightedSecond, Prod.mk.injEq] at e
  obtain ⟨h1, h2, h3⟩ := e
  rw [h1, h3] at h2
  exact Prod.ext h1 (Prod.ext
    ((strictMono_squeezeLine hr h.1 h.2 (hw1 _).1 (hw1 _).2).injective h2) h3)

theorem det3_weightedSecond_pos (hw : ContDiff ℝ ∞ w) (x : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (weightedSecond r a b c w) x (1, 0, 0))
      (fderiv ℝ (weightedSecond r a b c w) x (0, 1, 0))
      (fderiv ℝ (weightedSecond r a b c w) x (0, 0, 1)) := by
  set g : ℝ × ℝ × ℝ → ℝ := fun x => (weightedSecond r a b c w x).2.1 with hg
  have hgd : Differentiable ℝ g := ((contDiff_weightedSecond hw).differentiable (by simp)).snd.fst
  have hF : HasFDerivAt (weightedSecond r a b c w)
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod ((fderiv ℝ g x).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) x :=
    hasFDerivAt_fst.prodMk ((hgd x).hasFDerivAt.prodMk hasFDerivAt_snd.snd)
  rw [hF.fderiv]
  simp only [det3, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  have := fderiv_squeeze_pos hr h.1 h.2 hgd (x := x) (line := fun t => (x.1, t, x.2.2)) rfl
    ((hasDerivAt_const x.2.1 x.1).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _)))
    (hw1 (x.1, x.2.2)) fun t => rfl
  linarith

end Weighted

/-- A contraction towards the centre keeps a symmetric interval. -/
theorem contract_mem_Icc {η v x : ℝ} (hv : 0 ≤ v) (hv1 : v ≤ 1) (hx : x ∈ Icc η (1 - η)) :
    1 / 2 + (1 - v) * (x - 1 / 2) ∈ Icc η (1 - η) := by
  obtain ⟨h1, h2⟩ := hx
  constructor <;> nlinarith

/-- A scaling about the centre carries the unit interval into a symmetric interval. -/
theorem half_add_mul_mem_Icc {g d x : ℝ} (hg : 0 ≤ g) (hd : g ≤ 2 * d) (hx : x ∈ Icc (0 : ℝ) 1) :
    1 / 2 + g * (x - 1 / 2) ∈ Icc (1 / 2 - d) (1 / 2 + d) := by
  obtain ⟨h1, h2⟩ := hx
  constructor <;> nlinarith

/-- **The press.**  The cube without a layer of width `η` is pressed onto the heights between `p₀`
and `p₁` and towards the plane of first coordinate `1 / 2`, and the vertical lines of this plane are
bent as the function `G` says. -/
theorem exists_press {η p₀ p₁ e : ℝ} (hη : 0 < η) (hη' : η < 1 / 4) (hp : p₀ < p₁)
    (hp₀ : 2 * η ≤ p₀) (hp₁ : p₁ ≤ 1 - 2 * η) (he : 0 < e) (he' : e ≤ 1) {G : ℝ → ℝ}
    (hGs : ContDiff ℝ ∞ G) (hG : ∀ u, G u ∈ Ioc (0 : ℝ) 1)
    (hGout : ∀ u, u ≤ η ∨ 1 - η ≤ u → G u = 1) :
    ∃ (k : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ)) (τ : ℝ → ℝ),
      (∃ K, IsCompact K ∧ K ⊆ openCube ∧ ∀ x ∉ K, k x = x) ∧
      (∀ x, 0 < det3 (fderiv ℝ k x (1, 0, 0)) (fderiv ℝ k x (0, 1, 0)) (fderiv ℝ k x (0, 0, 1))) ∧
      (∀ x ∈ Icc η (1 - η), ∀ a ∈ Icc η (1 - η), ∀ t ∈ Icc η (1 - η),
        k (x, a, t) = (1 / 2 + e * (x - 1 / 2), 1 / 2 + G (τ t) * (a - 1 / 2), τ t)) ∧
      BendsLines k τ (fun a u => 1 / 2 + G u * (a - 1 / 2)) (Icc η (1 - η)) ∧
      StrictMono τ ∧ Continuous τ ∧ τ 0 = 0 ∧ τ 1 = 1 ∧
      ∀ t ∈ Icc η (1 - η), τ t = p₀ + (p₁ - p₀) / (1 - 2 * η) * (t - η) := by
  -- the height
  set σ := (p₁ - p₀) / (1 - 2 * η) with hσ
  have hη1 : 0 < 1 - 2 * η := by linarith
  have hσ0 : 0 < σ := div_pos (by linarith) hη1
  have hσ1' : 0 < 1 - σ := sub_pos.2 ((div_lt_one hη1).2 (by linarith))
  have hση : σ * (1 - 2 * η) = p₁ - p₀ := div_mul_cancel₀ _ hη1.ne'
  set m := (p₀ - σ * η) / (1 - σ) with hm
  have hmσ : m * (1 - σ) = p₀ - σ * η := div_mul_cancel₀ _ hσ1'.ne'
  have hm0 : η ≤ m := (le_div_iff₀ hσ1').2 (by linarith)
  have hm1 : m ≤ 1 - η := (div_le_iff₀ hσ1').2 (by linarith)
  set τ : ℝ → ℝ := squeezeLine (η / 2) η (1 - η) m (1 - σ) with hτ
  have hr2 : 0 < η / 2 := by linarith
  have hs : 1 - σ ∈ Ico (0 : ℝ) 1 := ⟨hσ1'.le, by linarith⟩
  have hτin : ∀ t ∈ Icc η (1 - η), τ t = p₀ + σ * (t - η) := fun t ht => by
    rw [hτ, squeezeLine_eq hr2 ht.1 ht.2]
    linarith
  -- the stages
  have hs₁ : 1 - e ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  set H := squeezeHeight (η / 2) (η, η, η) (1 - η, 1 - η, 1 - η) (1 / 2, 1 / 2, m) (1 - σ) with hH
  set F := squeezeFirst (η / 2) (η, η, p₀) (1 - η, 1 - η, p₁) (1 / 2, 1 / 2, 1 / 2) (1 - e) with hF
  set w : ℝ × ℝ → ℝ := fun q => plateau (η / 2) η (1 - η) q.1 * (1 - G q.2) with hw
  have hws : ContDiff ℝ ∞ w := ((contDiff_plateau _ _ _).comp contDiff_fst).mul
    (contDiff_const.sub (hGs.comp contDiff_snd))
  have hw1 : ∀ q, w q ∈ Ico (0 : ℝ) 1 := fun q => by
    obtain ⟨h1, h2⟩ := hG q.2
    exact ⟨mul_nonneg (plateau_nonneg _ _ _ _) (by linarith),
      (mul_le_of_le_one_left (by linarith) (plateau_le_one _ _ _ _)).trans_lt (by linarith)⟩
  set S := weightedSecond (η / 2) η (1 - η) (1 / 2) w with hS
  have i₂ : η ≤ 1 / 2 ∧ 1 / 2 ≤ 1 - η := ⟨by linarith, by linarith⟩
  set f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => S (F (H x)) with hf
  have hfs : ContDiff ℝ ∞ f :=
    (contDiff_weightedSecond hws).comp (contDiff_squeezeFirst.comp contDiff_squeezeHeight)
  have hfi : Function.Injective f := (weightedSecond_injective hr2 i₂ hw1).comp
    ((squeezeFirst_injective hr2 hs₁ i₂).comp (squeezeHeight_injective hr2 hs ⟨hm0, hm1⟩))
  have hfd : ∀ x, 0 < det3 (fderiv ℝ f x (1, 0, 0)) (fderiv ℝ f x (0, 1, 0))
      (fderiv ℝ f x (0, 0, 1)) := fun x => by
    rw [hf, fderiv_fun_comp (g := S) (f := fun x => F (H x)) x
        ((contDiff_weightedSecond hws).differentiable (by simp) _)
        ((contDiff_squeezeFirst.differentiable (by simp)).comp
          (contDiff_squeezeHeight.differentiable (by simp)) x),
      fderiv_fun_comp (g := F) (f := H) x (contDiff_squeezeFirst.differentiable (by simp) _)
        (contDiff_squeezeHeight.differentiable (by simp) x)]
    simp only [ContinuousLinearMap.comp_apply]
    rw [det3_map, det3_map (fderiv ℝ F (H x))]
    exact mul_pos (det3_weightedSecond_pos hr2 i₂ hw1 hws _)
      (mul_pos (det3_squeezeFirst_pos hr2 hs₁ i₂ _) (det3_squeezeHeight_pos hr2 hs ⟨hm0, hm1⟩ x))
  set K : Set (ℝ × ℝ × ℝ) := Icc (η / 2) (1 - η / 2) ×ˢ Icc (η / 2) (1 - η / 2) ×ˢ
    Icc (η / 2) (1 - η / 2) with hK
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hffix : ∀ x ∉ K, f x = x := by
    intro x hx
    simp only [hK, mem_prod, mem_Icc, not_and_or, not_le] at hx
    rcases hx with h | h | h
    · have h0 := plateau_eq_zero hr2 (a := η) (b := 1 - η) (t := x.1)
        (h.imp (fun h => by linarith) fun h => by linarith)
      simp [hf, hH, hF, hS, hw, squeezeHeight, squeezeFirst, weightedSecond, squeezeLine, h0]
    · have h0 := plateau_eq_zero hr2 (a := η) (b := 1 - η) (t := x.2.1)
        (h.imp (fun h => by linarith) fun h => by linarith)
      simp [hf, hH, hF, hS, hw, squeezeHeight, squeezeFirst, weightedSecond, squeezeLine, h0]
    · have h0 := plateau_eq_zero hr2 (a := η) (b := 1 - η) (t := x.2.2)
        (h.imp (fun h => by linarith) fun h => by linarith)
      have h1 := plateau_eq_zero hr2 (a := p₀) (b := p₁) (t := x.2.2)
        (h.imp (fun h => by linarith) fun h => by linarith)
      have h2 := hGout x.2.2 (h.imp (fun h => by linarith) fun h => by linarith)
      simp [hf, hH, hF, hS, hw, squeezeHeight, squeezeFirst, weightedSecond, squeezeLine, h0, h1,
        h2]
  obtain ⟨k, hk⟩ := exists_diffeomorph_of_det3_pos hfs hfi hfd hKc hffix
  -- the map on the lines
  set v : ℝ → ℝ := fun t => (1 - e) * plateau (η / 2) p₀ p₁ (τ t) with hv
  set X : ℝ → ℝ → ℝ := fun t => squeezeLine (η / 2) η (1 - η) (1 / 2) (v t) with hX
  have hv1 : ∀ t, 0 ≤ v t ∧ v t < 1 := fun t =>
    ⟨mul_nonneg hs₁.1 (plateau_nonneg _ _ _ _),
      (mul_le_of_le_one_right hs₁.1 (plateau_le_one _ _ _ _)).trans_lt hs₁.2⟩
  have hXe : ∀ t, ∀ x ∈ Icc η (1 - η), X t x = 1 / 2 + (1 - v t) * (x - 1 / 2) :=
    fun t x hx => squeezeLine_eq hr2 hx.1 hx.2
  have hval : ∀ x ∈ Icc η (1 - η), ∀ a ∈ Icc η (1 - η), ∀ t,
      f (x, a, t) = (X t x, 1 / 2 + G (τ t) * (a - 1 / 2), τ t) := fun x hx a ha t => by
    have hXm : X t x ∈ Icc η (1 - η) :=
      hXe t x hx ▸ contract_mem_Icc (hv1 t).1 (hv1 t).2.le hx
    have e0 : H (x, a, t) = (x, a, τ t) := by
      simp only [hH, squeezeHeight, plateau_eq_one hr2 hx.1 hx.2, plateau_eq_one hr2 ha.1 ha.2,
        mul_one, hτ]
    have e1 : F (x, a, τ t) = (X t x, a, τ t) := by
      simp only [hF, squeezeFirst, plateau_eq_one hr2 ha.1 ha.2, mul_one, hX, hv]
    have e2 : S (X t x, a, τ t) = (X t x, 1 / 2 + G (τ t) * (a - 1 / 2), τ t) := by
      simp only [hS, weightedSecond, hw, plateau_eq_one hr2 hXm.1 hXm.2,
        squeezeLine_eq hr2 ha.1 ha.2, one_mul, sub_sub_cancel]
    simp only [hf, e0, e1, e2]
  have hτd : ∀ t, 0 < deriv τ t := fun t => deriv_squeezeLine_pos hr2 hm0 hm1 hs.1 hs.2
  refine ⟨k, τ, ⟨K, hKc, ?_, hk ▸ hffix⟩, hk ▸ hfd, fun x hx a ha t ht => ?_, ?_,
    strictMono_of_deriv_pos hτd, ?_, squeezeLine_eq_self hr2 (.inl (by linarith)),
    squeezeLine_eq_self hr2 (.inr (by linarith)), hτin⟩
  · have hI : Icc (η / 2) (1 - η / 2) ⊆ Ioo (0 : ℝ) 1 := Icc_subset_Ioo hr2 (by linarith)
    exact fun p hp => ⟨⟨hI hp.1, hI hp.2.1⟩, hI hp.2.2⟩
  · have h5 : 0 ≤ σ * (t - η) := mul_nonneg hσ0.le (by linarith [ht.1])
    have h6 : σ * (t - η) ≤ σ * (1 - 2 * η) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hσ0.le
    have h7 : v t = 1 - e := by
      rw [hv]
      simp only [hτin t ht]
      rw [plateau_eq_one hr2 (by linarith) (by linarith), mul_one]
    rw [hk, hval x hx a ha t, hXe t x hx, h7, sub_sub_cancel]
  · refine hk ▸ bendsLines_of_eventually (X := X) (hfs.differentiable (by simp))
      (fun t => differentiableAt_of_deriv_ne_zero (hτd t).ne') hτd
      (fun a => (differentiable_const _).add ((hGs.differentiable (by simp)).mul
        (differentiable_const _))) (fun t => by simp [hX, squeezeLine])
      (fun t => deriv_squeezeLine_pos hr2 i₂.1 i₂.2 (hv1 t).1 (hv1 t).2) fun a ha t => ?_
    filter_upwards [Icc_mem_nhds (show η < 1 / 2 by linarith) (show 1 / 2 < 1 - η by linarith)]
      with x hx using hval x hx a ha t
  · exact (contDiff_squeezeLine _ _ _ _).continuous.comp (continuous_const.prodMk continuous_id)

/-- A neighbourhood of a closed box contains a larger box. -/
theorem exists_wider_box_subset {a a' b b' c c' : ℝ} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c')
    {V : Set (ℝ × ℝ × ℝ)} (hV : IsOpen V) (h : Icc a a' ×ˢ Icc b b' ×ˢ Icc c c' ⊆ V) :
    ∃ ρ > (0 : ℝ), Icc (a - ρ) (a' + ρ) ×ˢ Icc (b - ρ) (b' + ρ) ×ˢ Icc (c - ρ) (c' + ρ) ⊆ V := by
  obtain ⟨ρ, hρ, hρV⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    ).exists_cthickening_subset_open hV h
  have key : ∀ {l u x : ℝ}, l ≤ u → x ∈ Icc (l - ρ) (u + ρ) → ∃ y ∈ Icc l u, dist x y ≤ ρ :=
    fun {l u x} hlu hx => by
      refine ⟨max l (min u x), ⟨le_max_left _ _, max_le hlu (min_le_left _ _)⟩, ?_⟩
      rw [Real.dist_eq, abs_le]
      rcases le_total u x with h1 | h1
      · rw [min_eq_left h1, max_eq_right hlu]
        constructor <;> linarith [hx.2]
      · rw [min_eq_right h1]
        rcases le_total l x with h2 | h2
        · rw [max_eq_right h2]
          constructor <;> linarith
        · rw [max_eq_left h2]
          constructor <;> linarith [hx.1]
  refine ⟨ρ, hρ, fun p hp => hρV ?_⟩
  obtain ⟨x, hx, hx'⟩ := key ha hp.1
  obtain ⟨y, hy, hy'⟩ := key hb hp.2.1
  obtain ⟨z, hz, hz'⟩ := key hc hp.2.2
  exact Metric.mem_cthickening_of_dist_le p (x, y, z) ρ _ ⟨hx, hy, hz⟩
    (max_le hx' (max_le hy' hz'))

/-- The rectangle in the middle plane, with the breadth of a coupon, between two heights. -/
def midRectangle (h₀ h₁ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Icc (1 / 2) (1 / 2) ×ˢ Icc (1 / 4) (3 / 4) ×ˢ Icc h₀ h₁

/-- The points of the rectangle in the middle plane. -/
theorem mem_midRectangle_iff {h₀ h₁ : ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ midRectangle h₀ h₁ ↔ p.1 = 1 / 2 ∧ p.2.1 ∈ Icc (1 / 4) (3 / 4) ∧ p.2.2 ∈ Icc h₀ h₁ := by
  rw [midRectangle, Icc_self]
  rfl

/-- **The pinch.**  A diffeomorphism carries the rectangle into a given neighbourhood of its lower
and upper part and of the line between them; it fixes the middle line and is the identity near
the two parts. -/
theorem exists_pinch {h₀ h₁ h₂ h₃ : ℝ} (h01 : h₀ ≤ h₁) (h12 : h₁ < h₂) (h23 : h₂ ≤ h₃) (h0 : 0 ≤ h₁)
    (h3 : h₂ ≤ 1) {V : Set (ℝ × ℝ × ℝ)} (hV : IsOpen V) (hl : midRectangle h₀ h₁ ⊆ V)
    (hu : midRectangle h₂ h₃ ⊆ V) (hm : ∀ u ∈ Icc h₁ h₂, ((1 / 2, 1 / 2, u) : ℝ × ℝ × ℝ) ∈ V) :
    ∃ N : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ),
      (∃ K, IsCompact K ∧ K ⊆ openCube ∧ ∀ x ∉ K, N x = x) ∧
      (∀ x, 0 < det3 (fderiv ℝ N x (1, 0, 0)) (fderiv ℝ N x (0, 1, 0)) (fderiv ℝ N x (0, 0, 1))) ∧
      midRectangle h₀ h₃ ⊆ N ⁻¹' V ∧
      (∀ p : ℝ × ℝ × ℝ, p.2.2 ≤ h₁ ∨ h₂ ≤ p.2.2 → ⇑N =ᶠ[𝓝 p] id) ∧
      ∀ x u, N (x, 1 / 2, u) = (x, 1 / 2, u) := by
  obtain ⟨ρ₁, hρ₁, hV₁⟩ := exists_wider_box_subset le_rfl (by norm_num) h01 hV hl
  obtain ⟨ρ₂, hρ₂, hV₂⟩ := exists_wider_box_subset le_rfl (by norm_num) h23 hV hu
  obtain ⟨ρ₃, hρ₃, hV₃⟩ := exists_wider_box_subset (a := 1 / 2) (a' := 1 / 2) (b := 1 / 2)
    (b' := 1 / 2) le_rfl le_rfl h12.le hV (by
      rintro ⟨x, y, u⟩ ⟨hx, hy, hu⟩
      obtain rfl : x = 1 / 2 := le_antisymm hx.2 hx.1
      obtain rfl : y = 1 / 2 := le_antisymm hy.2 hy.1
      exact hm u hu)
  obtain ⟨r, hr, hr'⟩ := exists_between
    (show 0 < min (min (ρ₁ / 2) (ρ₂ / 2)) (min (min ρ₃ (1 / 5)) ((h₂ - h₁) / 4)) by
      have : 0 < h₂ - h₁ := by linarith
      positivity)
  simp only [lt_min_iff] at hr'
  obtain ⟨⟨hr₁, hr₂⟩, ⟨hr₃, hr5⟩, hr4⟩ := hr'
  set N := squeezeSecond r (1 / 4, 1 / 4, h₁ + 2 * r) (3 / 4, 3 / 4, h₂ - 2 * r)
    (1 / 2, 1 / 2, 1 / 2) (1 - r) with hN
  have hs : 1 - r ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have i : (1 / 4 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 3 / 4 := by norm_num
  have hfix : ∀ x ∉ Icc (1 / 4 - r) (3 / 4 + r) ×ˢ Icc (1 / 4 - r) (3 / 4 + r) ×ˢ
      Icc (h₁ + r) (h₂ - r), N x = x := by
    intro x hx
    simp only [mem_prod, mem_Icc, not_and_or, not_le] at hx
    rcases hx with h | h | h <;> simp only [hN, squeezeSecond, squeezeLine]
    · rw [plateau_eq_zero hr (a := 1 / 4) (b := 3 / 4) (t := x.1) (h.imp le_of_lt le_of_lt)]
      simp
    · rw [plateau_eq_zero hr (a := 1 / 4) (b := 3 / 4) (t := x.2.1) (h.imp le_of_lt le_of_lt)]
      simp
    · rw [plateau_eq_zero hr (a := h₁ + 2 * r) (b := h₂ - 2 * r) (t := x.2.2)
        (h.imp (fun h => by linarith) fun h => by linarith)]
      simp
  obtain ⟨k, hk⟩ := exists_diffeomorph_of_det3_pos (f := N) contDiff_squeezeSecond
    (squeezeSecond_injective hr hs i) (det3_squeezeSecond_pos hr hs i)
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) hfix
  refine ⟨k, ⟨_, isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc), ?_, hk ▸ hfix⟩,
    hk ▸ det3_squeezeSecond_pos hr hs i, fun p hp => ?_, fun p hp => ?_, fun x u => ?_⟩
  · have hI : Icc (1 / 4 - r) (3 / 4 + r) ⊆ Ioo (0 : ℝ) 1 :=
      Icc_subset_Ioo (by linarith) (by linarith)
    exact fun p hp => ⟨⟨hI hp.1, hI hp.2.1⟩, by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩
  · obtain ⟨x, y, u⟩ := p
    obtain ⟨h1, h2, h3⟩ := mem_midRectangle_iff.1 hp
    obtain rfl : x = 1 / 2 := h1
    have e : N (1 / 2, y, u) = (1 / 2, 1 / 2 + (1 - (1 - r) *
        plateau r (h₁ + 2 * r) (h₂ - 2 * r) u) * (y - 1 / 2), u) := by
      simp only [hN, squeezeSecond]
      rw [squeezeLine_eq hr h2.1 h2.2, plateau_eq_one hr i.1 i.2, mul_one]
    rw [mem_preimage, hk, e]
    have h4 : 1 / 2 + (1 - (1 - r) * plateau r (h₁ + 2 * r) (h₂ - 2 * r) u) * (y - 1 / 2) ∈
        Icc (1 / 4) (1 - 1 / 4) :=
      contract_mem_Icc (mul_nonneg hs.1 (plateau_nonneg _ _ _ _))
        (mul_le_one₀ hs.2.le (plateau_nonneg _ _ _ _) (plateau_le_one _ _ _ _))
        ⟨h2.1, by linarith [h2.2]⟩
    rcases le_or_gt u (h₁ + 2 * r) with h | h
    · exact hV₁ ⟨⟨by linarith, by linarith⟩, ⟨by linarith [h4.1], by linarith [h4.2]⟩,
        by linarith [h3.1], by linarith⟩
    rcases le_or_gt (h₂ - 2 * r) u with h' | h'
    · exact hV₂ ⟨⟨by linarith, by linarith⟩, ⟨by linarith [h4.1], by linarith [h4.2]⟩,
        by linarith, by linarith [h3.2]⟩
    rw [plateau_eq_one hr h.le h'.le, mul_one, sub_sub_cancel]
    have h5 := half_add_mul_mem_Icc hr.le (d := ρ₃) (by linarith) (x := y)
      ⟨by linarith [h2.1], by linarith [h2.2]⟩
    exact hV₃ ⟨⟨by linarith, by linarith⟩, h5, by linarith, by linarith⟩
  · rw [hk]
    have : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 p, q.2.2 < h₁ + r ∨ h₂ - r < q.2.2 := by
      have hc : Continuous fun q : ℝ × ℝ × ℝ => q.2.2 := continuous_snd.snd
      rcases hp with hp | hp
      · filter_upwards [hc.continuousAt.preimage_mem_nhds
          (Iio_mem_nhds (by linarith : p.2.2 < h₁ + r))] with q hq using .inl hq
      · filter_upwards [hc.continuousAt.preimage_mem_nhds
          (Ioi_mem_nhds (by linarith : h₂ - r < p.2.2))] with q hq using .inr hq
    filter_upwards [this] with q hq
    refine hfix q fun h => ?_
    rcases hq with hq | hq
    · linarith [h.2.2.1]
    · linarith [h.2.2.2]
  · rw [hk, hN, squeezeSecond]
    simp [squeezeLine]

end RibbonGraphB
