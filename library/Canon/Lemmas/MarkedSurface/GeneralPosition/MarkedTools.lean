/-
Tools for the general position of two diagrams at a marked point: a twist of the unit disc, first
hits, the Alexander trick on the round disc, and isotopies implanted through a chart that keep
marked points fixed.
-/
import Canon.Lemmas.MarkedSurface.PlanarImplant
import Canon.Lemmas.Topology.AlexanderTrick
import Mathlib.Analysis.Complex.Basic

/-!
# Tools for general position at a marked point

* `MarkedSurface.twist c`: the homeomorphism of the plane which rotates the circle of radius `s`
  about the origin by the direction of `1 + c τ(s) i`, where `τ` is `1` up to `s = 1 / 2` and `0`
  from `s = 1` on.  It preserves the norm, is the identity off the open unit disc and the
  multiplication by `MarkedSurface.twistDir c` on the disc of radius `1 / 2`.
* `MarkedSurface.exists_twistDir_mul_notMem`: finitely many directions are moved off finitely
  many others by the twist with an arbitrarily small parameter.
* `MarkedSurface.exists_first_hit`: the last parameter at which a function on the unit interval
  takes a value between its values at the ends.
* `MarkedSurface.exists_isotopy_disc`: the Alexander trick for a homeomorphism of the plane which
  is the identity off the open unit disc, with the formula `z ↦ t • H (t⁻¹ • z)` of the isotopy.
* `MarkedSurface.exists_homeomorph_of_chart_isotopy`: the isotopy carried to a Hausdorff space by a
  chart into any space, relative to every set of marked points whose pictures are fixed.
-/

open Set Topology Complex

namespace MarkedSurface

/-! ### The twist -/

/-- The profile of the twist: `1` up to `1 / 2`, `0` from `1` on, linear in between. -/
noncomputable def twistProfile (s : ℝ) : ℝ := max 0 (min 1 (2 - 2 * s))

/-- The profile of the twist is continuous. -/
theorem continuous_twistProfile : Continuous twistProfile := by
  unfold twistProfile
  fun_prop

/-- The profile of the twist takes values between `0` and `1`. -/
theorem twistProfile_mem_Icc (s : ℝ) : twistProfile s ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The profile of the twist is `1` up to `1 / 2`. -/
theorem twistProfile_of_le {s : ℝ} (hs : s ≤ 1 / 2) : twistProfile s = 1 := by
  unfold twistProfile
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

/-- The profile of the twist is `0` from `1` on. -/
theorem twistProfile_of_ge {s : ℝ} (hs : 1 ≤ s) : twistProfile s = 0 := by
  unfold twistProfile
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

/-- The direction of `1 + x i`, a complex number of norm `1`. -/
noncomputable def twistDir (x : ℝ) : ℂ := (1 + (x : ℂ) * I) / (‖(1 + (x : ℂ) * I : ℂ)‖ : ℝ)

/-- The complex number `1 + x i` is not zero. -/
theorem one_add_mul_I_ne_zero (x : ℝ) : (1 + (x : ℂ) * I : ℂ) ≠ 0 := fun h => by
  have := congrArg Complex.re h
  simp at this

/-- The direction of `1 + x i` has norm `1`. -/
theorem norm_twistDir (x : ℝ) : ‖twistDir x‖ = 1 := by
  unfold twistDir
  rw [norm_div, Complex.norm_real, norm_norm]
  exact div_self (norm_ne_zero_iff.2 (one_add_mul_I_ne_zero x))

/-- The direction of `1 + x i` depends continuously on `x`. -/
theorem continuous_twistDir : Continuous twistDir := by
  unfold twistDir
  refine Continuous.div (by fun_prop) (by fun_prop) fun x => ?_
  exact_mod_cast norm_ne_zero_iff.2 (one_add_mul_I_ne_zero x)

/-- The direction of `1` is `1`. -/
theorem twistDir_zero : twistDir 0 = 1 := by
  simp [twistDir]

/-- The direction of `1 + x i` determines `x`. -/
theorem twistDir_injective : Function.Injective twistDir := by
  intro x y h
  unfold twistDir at h
  have hx : (‖(1 + (x : ℂ) * I : ℂ)‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 (one_add_mul_I_ne_zero x)
  have hy : (‖(1 + (y : ℂ) * I : ℂ)‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 (one_add_mul_I_ne_zero y)
  have hx' : ((‖(1 + (x : ℂ) * I : ℂ)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hx
  have hy' : ((‖(1 + (y : ℂ) * I : ℂ)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hy
  rw [div_eq_div_iff hx' hy'] at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [mul_re, add_re, one_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
    sub_zero, add_zero, mul_im, add_im, one_im, zero_add] at hre him
  rw [one_mul, one_mul] at hre
  rw [hre] at him
  exact mul_right_cancel₀ hx him

/-- The imaginary part of the product of the direction of `1 + x i` with `z` is positive as soon
as `|x| ‖z‖ < im z`. -/
theorem twistDir_mul_im_pos {x : ℝ} {z : ℂ} (h : |x| * ‖z‖ < z.im) : 0 < (twistDir x * z).im := by
  have hx : 0 < (‖(1 + (x : ℂ) * I : ℂ)‖ : ℝ) := norm_pos_iff.2 (one_add_mul_I_ne_zero x)
  have h1 : twistDir x * z = (1 + (x : ℂ) * I) * z / (‖(1 + (x : ℂ) * I : ℂ)‖ : ℝ) := by
    unfold twistDir
    ring
  rw [h1, Complex.div_ofReal_im]
  refine div_pos ?_ hx
  simp only [mul_im, add_re, one_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, one_mul, add_im, one_im, zero_add]
  have h2 : |x * z.re| ≤ |x| * ‖z‖ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z) (abs_nonneg x)
  have h3 := neg_abs_le (x * z.re)
  linarith

/-- The twist with parameter `c`: the circle of radius `s` about the origin is rotated by the
direction of `1 + c τ(s) i`, where the profile `τ` is `1` up to `s = 1 / 2` and `0` from `s = 1`
on. -/
noncomputable def twist (c : ℝ) : ℂ ≃ₜ ℂ where
  toFun z := twistDir (c * twistProfile ‖z‖) * z
  invFun z := (twistDir (c * twistProfile ‖z‖))⁻¹ * z
  left_inv z := by
    have h : ‖twistDir (c * twistProfile ‖z‖) * z‖ = ‖z‖ := by
      rw [norm_mul, norm_twistDir, one_mul]
    have h0 : twistDir (c * twistProfile ‖z‖) ≠ 0 := fun h0 => by
      simpa [h0] using norm_twistDir (c * twistProfile ‖z‖)
    simp only [h]
    rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]
  right_inv z := by
    have h0 : twistDir (c * twistProfile ‖z‖) ≠ 0 := fun h0 => by
      simpa [h0] using norm_twistDir (c * twistProfile ‖z‖)
    have h : ‖(twistDir (c * twistProfile ‖z‖))⁻¹ * z‖ = ‖z‖ := by
      rw [norm_mul, norm_inv, norm_twistDir, inv_one, one_mul]
    simp only [h]
    rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
  continuous_toFun := by
    have := continuous_twistDir
    have := continuous_twistProfile
    fun_prop
  continuous_invFun := by
    refine Continuous.mul (Continuous.inv₀ ?_ fun z h0 => ?_) continuous_id
    · have := continuous_twistDir
      have := continuous_twistProfile
      fun_prop
    · simpa [h0] using norm_twistDir (c * twistProfile ‖z‖)

/-- The value of the twist. -/
theorem twist_apply (c : ℝ) (z : ℂ) : twist c z = twistDir (c * twistProfile ‖z‖) * z := rfl

/-- The twist preserves the norm. -/
theorem norm_twist (c : ℝ) (z : ℂ) : ‖twist c z‖ = ‖z‖ := by
  rw [twist_apply, norm_mul, norm_twistDir, one_mul]

/-- The twist is the identity off the open unit disc. -/
theorem twist_of_one_le (c : ℝ) {z : ℂ} (hz : 1 ≤ ‖z‖) : twist c z = z := by
  rw [twist_apply, twistProfile_of_ge hz, mul_zero, twistDir_zero, one_mul]

/-- On the disc of radius `1 / 2` the twist is the multiplication by the direction of
`1 + c i`. -/
theorem twist_of_le_half (c : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : twist c z = twistDir c * z := by
  rw [twist_apply, twistProfile_of_le hz, mul_one]

/-- The twist fixes the origin. -/
theorem twist_zero (c : ℝ) : twist c 0 = 0 := by
  rw [twist_apply, mul_zero]

/-- The twist with parameter `c` maps a point `z` with `|c| ‖z‖ < im z` into the open upper
half-plane. -/
theorem twist_im_pos {c : ℝ} {z : ℂ} (h : |c| * ‖z‖ < z.im) : 0 < (twist c z).im := by
  rw [twist_apply]
  refine twistDir_mul_im_pos (lt_of_le_of_lt ?_ h)
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg z)
  rw [abs_mul]
  have h1 := twistProfile_mem_Icc ‖z‖
  calc |c| * |twistProfile ‖z‖| = |c| * twistProfile ‖z‖ := by rw [abs_of_nonneg h1.1]
    _ ≤ |c| * 1 := mul_le_mul_of_nonneg_left h1.2 (abs_nonneg c)
    _ = |c| := mul_one _

/-- Finitely many nonzero complex numbers are moved off a given finite set by the multiplication
with the direction of `1 + c i`, for some `c` in any interval `(0, δ)`. -/
theorem exists_twistDir_mul_notMem {B D : Set ℂ} (hB : B.Finite) (hD : D.Finite)
    (hB0 : ∀ b ∈ B, b ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c ∈ Ioo (0 : ℝ) δ, ∀ b ∈ B, twistDir c * b ∉ D := by
  have hbad : (⋃ b ∈ B, ⋃ v ∈ D, {c : ℝ | twistDir c * b = v}).Finite := by
    refine hB.biUnion fun b hb => hD.biUnion fun v _ => Set.Subsingleton.finite ?_
    intro c hc c' hc'
    have h : twistDir c * b = twistDir c' * b := hc.trans hc'.symm
    exact twistDir_injective (mul_right_cancel₀ (hB0 b hb) h)
  obtain ⟨c, hc, hcbad⟩ := ((Ioo_infinite hδ).sdiff hbad).nonempty
  refine ⟨c, hc, fun b hb hbD => hcbad ?_⟩
  simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
  exact ⟨b, hb, _, hbD, rfl⟩

/-! ### First hits -/

/-- **The first hit from the far end.**  A continuous function on the unit interval whose value
at `0` is below `r` and whose value at `1` is above `r` takes the value `r` at a last parameter,
strictly inside the interval, and is above `r` from there on. -/
theorem exists_first_hit {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) {r : ℝ} (h0 : g 0 < r)
    (h1 : r < g 1) : ∃ t ∈ Ioo (0 : ℝ) 1, g t = r ∧ ∀ s ∈ Ioc t 1, r < g s := by
  have hclosed : IsClosed (Icc (0 : ℝ) 1 ∩ g ⁻¹' Iic r) :=
    hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hcompact : IsCompact (Icc (0 : ℝ) 1 ∩ g ⁻¹' Iic r) :=
    isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  obtain ⟨t, ⟨ht, htr⟩, hmax⟩ := hcompact.exists_isGreatest
    ⟨0, left_mem_Icc.2 zero_le_one, h0.le⟩
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h => by
    rw [h] at htr
    exact absurd htr (not_le.2 h1)
  have habove : ∀ s ∈ Ioc t 1, r < g s := fun s hs => by
    by_contra hle
    exact absurd (hmax ⟨⟨ht.1.trans hs.1.le, hs.2⟩, not_lt.1 hle⟩) (not_le.2 hs.1)
  have heq : g t = r := by
    refine le_antisymm htr (not_lt.1 fun hlt => ?_)
    obtain ⟨s, hs, hsr⟩ := intermediate_value_Ioo ht1.le
      (hg.mono (Icc_subset_Icc ht.1 le_rfl)) ⟨hlt, h1⟩
    exact absurd hsr (habove s ⟨hs.1, hs.2.le⟩).ne'
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun h => ?_, ht1⟩, heq, habove⟩
  rw [← h] at heq
  exact absurd heq h0.ne

/-! ### The Alexander trick on the round disc -/

/-- **The Alexander trick on the round unit disc.**  A homeomorphism `H` of the plane which is
the identity off the open unit disc is the time-one map of a continuous family `G t`,
`0 ≤ t ≤ 1`, of bijections of the plane with continuous inverses `G' t`, which starts at the
identity, never moves a point off the open unit disc, and is `z ↦ t • H (t⁻¹ • z)` at a
time `t ≠ 0`. -/
theorem exists_isotopy_disc (H : ℂ ≃ₜ ℂ) (hH : ∀ z : ℂ, 1 ≤ ‖z‖ → H z = z) :
    ∃ G G' : unitInterval → ℂ → ℂ, Continuous (fun x : unitInterval × ℂ => G x.1 x.2) ∧
      (∀ t, Continuous (G' t)) ∧ (∀ t z, G' t (G t z) = z) ∧ (∀ t z, G t (G' t z) = z) ∧
      (∀ t z, 1 ≤ ‖z‖ → G t z = z) ∧ (∀ z, G 0 z = z) ∧ (∀ z, G 1 z = H z) ∧
      ∀ t : unitInterval, (t : ℝ) ≠ 0 → ∀ z, G t z = (t : ℝ) • H ((t : ℝ)⁻¹ • z) := by
  have hHs : ∀ z : ℂ, 1 ≤ ‖z‖ → H.symm z = z := fun z hz => by
    rw [H.symm_apply_eq, hH z hz]
  -- a homeomorphism which is the identity off the open disc preserves the closed disc
  have hball : ∀ F : ℂ ≃ₜ ℂ, (∀ z : ℂ, 1 ≤ ‖z‖ → F z = z) →
      ∀ x : Metric.closedBall (0 : ℂ) 1, F x ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro F hF x
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    have h1 : 1 ≤ ‖F x‖ := (not_le.1 hlt).le
    have h2 : F (F x) = F x := hF _ h1
    have h3 : F x = x := F.injective h2
    rw [h3] at hlt
    exact hlt (mem_closedBall_zero_iff.1 x.2)
  -- the restrictions to the closed disc, and the extensions of these restrictions
  let k : ∀ F : ℂ ≃ₜ ℂ, (∀ z : ℂ, 1 ≤ ‖z‖ → F z = z) →
      Metric.closedBall (0 : ℂ) 1 → Metric.closedBall (0 : ℂ) 1 :=
    fun F hF x => ⟨F x, hball F hF x⟩
  have hkc : ∀ (F : ℂ ≃ₜ ℂ) (hF : ∀ z : ℂ, 1 ≤ ‖z‖ → F z = z), Continuous (k F hF) :=
    fun F hF => (F.continuous.comp continuous_subtype_val).subtype_mk _
  have hkfix : ∀ (F : ℂ ≃ₜ ℂ) (hF : ∀ z : ℂ, 1 ≤ ‖z‖ → F z = z)
      (x : Metric.closedBall (0 : ℂ) 1), ‖(x : ℂ)‖ = 1 → k F hF x = x :=
    fun F hF x hx => Subtype.ext (hF x hx.ge)
  have hext : ∀ (F : ℂ ≃ₜ ℂ) (hF : ∀ z : ℂ, 1 ≤ ‖z‖ → F z = z) (y : ℂ),
      AlexanderTrick.ext (k F hF) y = F y := by
    intro F hF y
    rcases le_or_gt ‖y‖ 1 with hy | hy
    · rw [AlexanderTrick.ext_of_norm_le _ hy]
    · rw [AlexanderTrick.ext_of_one_le (hkfix F hF) hy.le, hF y hy.le]
  have hfam : ∀ (F : ℂ ≃ₜ ℂ) (hF : ∀ z : ℂ, 1 ≤ ‖z‖ → F z = z) (t : ℝ), t ≠ 0 → ∀ z : ℂ,
      AlexanderTrick.family (k F hF) (t, z) = t • F (t⁻¹ • z) := by
    intro F hF t ht z
    rw [AlexanderTrick.family_of_ne_zero _ ht, hext F hF]
  -- the families of `H` and of its inverse are inverse to each other
  have hinv : ∀ (F F' : ℂ ≃ₜ ℂ) (hF : ∀ z : ℂ, 1 ≤ ‖z‖ → F z = z)
      (hF' : ∀ z : ℂ, 1 ≤ ‖z‖ → F' z = z), (∀ z, F (F' z) = z) → ∀ (t : ℝ) (z : ℂ),
      AlexanderTrick.family (k F hF) (t, AlexanderTrick.family (k F' hF') (t, z)) = z := by
    intro F F' hF hF' hFF t z
    rcases eq_or_ne t 0 with rfl | ht
    · rw [AlexanderTrick.family_zero, AlexanderTrick.family_zero]
    · rw [hfam F hF t ht, hfam F' hF' t ht, smul_smul, inv_mul_cancel₀ ht, one_smul, hFF,
        smul_smul, mul_inv_cancel₀ ht, one_smul]
  refine ⟨fun t z => AlexanderTrick.family (k H hH) ((t : ℝ), z),
    fun t z => AlexanderTrick.family (k H.symm hHs) ((t : ℝ), z), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (AlexanderTrick.continuous_family (hkc H hH)).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  · intro t
    exact (AlexanderTrick.continuous_family (hkc H.symm hHs)).comp
      (continuous_const.prodMk continuous_id)
  · intro t z
    exact hinv H.symm H hHs hH H.symm_apply_apply t z
  · intro t z
    exact hinv H H.symm hH hHs H.apply_symm_apply t z
  · intro t z hz
    rcases eq_or_ne (t : ℝ) 0 with h0 | h0
    · show AlexanderTrick.family (k H hH) ((t : ℝ), z) = z
      rw [h0, AlexanderTrick.family_zero]
    · show AlexanderTrick.family (k H hH) ((t : ℝ), z) = z
      have h1 : 1 ≤ ‖(t : ℝ)⁻¹ • z‖ := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg t.2.1]
        have h2 : 1 ≤ (t : ℝ)⁻¹ := (one_le_inv₀ (lt_of_le_of_ne t.2.1 (Ne.symm h0))).2 t.2.2
        calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
          _ ≤ (t : ℝ)⁻¹ * ‖z‖ := mul_le_mul h2 hz zero_le_one (le_trans zero_le_one h2)
      rw [hfam H hH _ h0, hH _ h1, smul_smul, mul_inv_cancel₀ h0, one_smul]
  · intro z
    show AlexanderTrick.family (k H hH) (((0 : unitInterval) : ℝ), z) = z
    rw [Set.Icc.coe_zero, AlexanderTrick.family_zero]
  · intro z
    show AlexanderTrick.family (k H hH) (((1 : unitInterval) : ℝ), z) = H z
    rw [Set.Icc.coe_one, AlexanderTrick.family_one, hext H hH]
  · intro t ht z
    exact hfam H hH _ ht z

/-! ### Implanted isotopies that fix marked points -/

/-- **An implanted isotopy that keeps the marked points fixed.**  Let `G t` be a family as in
`exists_isotopy_of_chart`, with support in the compact subset `C` of the target of the chart `e`
of the Hausdorff space `S`, and let every `G t` fix the picture of every marked point of the
source of the chart.  Then the homeomorphism `h` of `S` which is `e.symm ∘ G 1 ∘ e` on the
source of the chart and the identity outside `e.symm '' C` carries every subset of `S` to an
ambient isotopic one. -/
theorem exists_homeomorph_of_chart_isotopy {S : Type*} [TopologicalSpace S] [T2Space S] {Y : Type*}
    [TopologicalSpace Y] (e : OpenPartialHomeomorph S Y) {C : Set Y} (hC : IsCompact C)
    (hCt : C ⊆ e.target) (G G' : unitInterval → Y → Y)
    (hG : Continuous fun x : unitInterval × Y => G x.1 x.2) (hG' : ∀ t, Continuous (G' t))
    (hl : ∀ t z, G' t (G t z) = z) (hr : ∀ t z, G t (G' t z) = z)
    (hsupp : ∀ t z, z ∉ C → G t z = z) (h0 : ∀ z, G 0 z = z) {M : Set S}
    (hM : ∀ x ∈ e.source ∩ M, ∀ t, G t (e x) = e x) :
    ∃ h : S ≃ₜ S, (∀ A : Set S, AmbientIsotopic M A (h '' A)) ∧
      (∀ x, x ∉ e.symm '' C → h x = x) ∧ ∀ x ∈ e.source, h x = e.symm (G 1 (e x)) := by
  obtain ⟨h, hcont, hrefl, hoff, hon⟩ :=
    exists_isotopy_of_chart e hC hCt G G' hG hG' hl hr hsupp h0
  refine ⟨h 1, fun A => ⟨h, hcont, hrefl, fun t x hx => ?_, rfl⟩, hoff 1, hon 1⟩
  by_cases hxs : x ∈ e.source
  · rw [hon t x hxs, hM x ⟨hxs, hx⟩ t, e.left_inv hxs]
  · refine hoff t x ?_
    rintro ⟨z, hz, rfl⟩
    exact hxs (e.map_target (hCt hz))

end MarkedSurface
