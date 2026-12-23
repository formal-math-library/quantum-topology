/-
Coordinates at the cusps of a uniformised surface.
-/
import Canon.Lemmas.Teichmuller.Penner.CuspArea
import Canon.Lemmas.Teichmuller.Penner.CuspNormalForm
import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
import Mathlib.Analysis.Convex.PathConnected

/-!
# Coordinates at cusps

A cusp coordinate at the point `v` for a group `Δ` and a map `q : ℍ → Sbar` is an element `c` of
`SL(2, ℝ)` such that the group contains the translation by `1` seen through `c`, moves a high
horoball `Teichmuller.cuspHoroball c Y` only by such translations to meet itself, and `q` sends
these horoballs to punctured neighbourhoods of `v` that shrink to `v`.

* `Teichmuller.IsCuspChart`.
* `Teichmuller.IsCuspChart.exists_subset_horoball`: a connected set that lies in the
  translates of a horoball lies in one of them.
* `Teichmuller.IsCuspChart.exists_eq_smul_trans`: two coordinates at one point differ by an
  element of the group and a translation.
-/

open UpperHalfPlane Topology Set Filter
open scoped MatrixGroups

namespace Teichmuller

/-- The horoball above the height `Y` in the coordinate `c`. -/
def cuspHoroball (c : SL(2, ℝ)) (Y : ℝ) : Set ℍ := {u | Y < (c⁻¹ • u).im}

/-- A point in coordinates lies in the horoball when it is high. -/
theorem smul_mem_cuspHoroball {c : SL(2, ℝ)} {Y : ℝ} {w : ℍ} :
    c • w ∈ cuspHoroball c Y ↔ Y < w.im := by
  simp [cuspHoroball]

/-- A horoball is open. -/
theorem isOpen_cuspHoroball (c : SL(2, ℝ)) (Y : ℝ) : IsOpen (cuspHoroball c Y) :=
  isOpen_lt continuous_const (UpperHalfPlane.continuous_im.comp (continuous_const_smul _))

/-- A higher horoball is smaller. -/
theorem cuspHoroball_anti (c : SL(2, ℝ)) {Y Y' : ℝ} (h : Y ≤ Y') :
    cuspHoroball c Y' ⊆ cuspHoroball c Y :=
  fun _ hu => h.trans_lt hu

/-- A horoball is connected. -/
theorem isPreconnected_cuspHoroball (c : SL(2, ℝ)) {Y : ℝ} (hY : 0 ≤ Y) :
    IsPreconnected (cuspHoroball c Y) := by
  have h : cuspHoroball c Y = (fun w : ℍ => c • w) '' {w | Y < w.im} := by
    ext u
    exact ⟨fun hu => ⟨c⁻¹ • u, hu, smul_inv_smul _ _⟩,
      by rintro ⟨w, hw, rfl⟩; exact smul_mem_cuspHoroball.2 hw⟩
  rw [h]
  refine IsPreconnected.image ?_ _ (continuous_const_smul c).continuousOn
  rw [← UpperHalfPlane.isEmbedding_coe.isInducing.isPreconnected_image]
  convert ((convex_Ioi Y).linear_preimage Complex.imLm).isPreconnected using 1
  ext z
  exact ⟨by rintro ⟨w, hw, rfl⟩; exact hw, fun hz => ⟨⟨z, hY.trans_lt hz⟩, hz, rfl⟩⟩

/-- A translate of a horoball. -/
theorem mem_cuspHoroball_mul {γ c : SL(2, ℝ)} {Y : ℝ} {u : ℍ} :
    u ∈ cuspHoroball (γ * c) Y ↔ γ⁻¹ • u ∈ cuspHoroball c Y := by
  simp [cuspHoroball, mul_smul]

/-- A Möbius map with upper triangular matrix is a scaling followed by a translation. -/
theorem smul_coe_of_lower_left_eq_zero {M : SL(2, ℝ)} (h : M 1 0 = 0) (w : ℍ) :
    ((M • w : ℍ) : ℂ) = ((M 0 0 ^ 2 : ℝ) : ℂ) * w + ((M 0 0 * M 0 1 : ℝ) : ℂ) := by
  have hdet : M 0 0 * M 1 1 = 1 := by
    have := sl2_det M
    rwa [h, mul_zero, sub_zero] at this
  have hd : (M 1 1 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (right_ne_zero_of_mul (hdet ▸ one_ne_zero))
  have hdet' : (M 0 0 : ℂ) * (M 1 1 : ℂ) = 1 := by exact_mod_cast hdet
  rw [sl2_smul_coe, h, Complex.ofReal_zero, zero_mul, zero_add, div_eq_iff hd]
  push_cast
  linear_combination -((M 0 0 : ℂ) * (w : ℂ) + (M 0 1 : ℂ)) * hdet'

/-- A Möbius map that carries all high points to high points fixes infinity. -/
theorem lower_left_eq_zero_of_forall_im {M : SL(2, ℝ)} {Y Y' : ℝ} (hY' : 0 < Y')
    (h : ∀ w : ℍ, Y < w.im → Y' < (M • w).im) : M 1 0 = 0 := by
  by_contra hc
  set y := max (max Y 0 + 1) (1 / (Y' * M 1 0 ^ 2))
  have hy : 0 < y := lt_max_of_lt_left (by linarith [le_max_right Y 0])
  let w : ℍ := ⟨⟨0, y⟩, hy⟩
  have hwY : Y < w.im :=
    (lt_add_one _).trans_le' (le_max_left Y 0) |>.trans_le (le_max_left _ _)
  have him : (M • w).im = y / (M 1 1 ^ 2 + (M 1 0 * y) ^ 2) := by
    have hcoe : ((M • w : ℍ) : ℂ) =
        ((M 0 0 : ℂ) * (w : ℂ) + (M 0 1 : ℂ)) / ((M 1 0 : ℂ) * (w : ℂ) + (M 1 1 : ℂ)) :=
      sl2_smul_coe M w
    rw [← coe_im, hcoe, Complex.div_im, ← sub_div]
    congr 1
    · have := sl2_det M
      simp [w]
      linear_combination y * this
    · simp [w, Complex.normSq_apply]
      ring
  have h1 := h w hwY
  rw [him] at h1
  have h2 : y / (M 1 1 ^ 2 + (M 1 0 * y) ^ 2) ≤ 1 / (M 1 0 ^ 2 * y) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (M 1 1)]
  have h3 : 1 / (M 1 0 ^ 2 * y) ≤ Y' := by
    have h4 : 1 / (Y' * M 1 0 ^ 2) ≤ y := le_max_right _ _
    rw [div_le_iff₀ (by positivity)] at h4 ⊢
    linarith
  linarith

/-- A cusp coordinate at `v`: in the coordinate `c` the group contains the translation by `1`,
only translations by integers move high points to high points, high points go near `v`, and
every horoball covers a punctured neighbourhood of `v`. -/
structure IsCuspChart {Sbar : Type*} [TopologicalSpace Sbar] (Δ : Subgroup SL(2, ℝ))
    (q : ℍ → Sbar) (v : Sbar) (c : SL(2, ℝ)) : Prop where
  /-- The group contains the translation by `1`. -/
  exists_trans : ∃ γ ∈ Δ, ∀ w : ℍ, γ • c • w = c • trans 1 • w
  /-- Only translations by integers move high points to high points. -/
  exists_height : ∃ Y : ℝ, 0 < Y ∧ ∀ γ ∈ Δ, ∀ w w' : ℍ, Y < w.im → Y < w'.im →
    γ • c • w = c • w' → ∃ n : ℤ, ∀ u : ℍ, γ • c • u = c • trans n • u
  /-- High points go near the point. -/
  tendsto_atImInfty : Tendsto (fun w : ℍ => q (c • w)) atImInfty (𝓝 v)
  /-- The image of a horoball is a punctured neighbourhood of the point. -/
  image_mem_nhdsWithin : ∀ Y : ℝ, q '' cuspHoroball c Y ∈ 𝓝[≠] v

namespace IsCuspChart

variable {Sbar : Type*} [TopologicalSpace Sbar] {Δ : Subgroup SL(2, ℝ)} {q : ℍ → Sbar}
  {v v' : Sbar} {c c' : SL(2, ℝ)}

/-- High horoballs go into any neighbourhood of the point. -/
theorem exists_image_subset (hc : IsCuspChart Δ q v c) {N : Set Sbar} (hN : N ∈ 𝓝 v) :
    ∃ Y : ℝ, q '' cuspHoroball c Y ⊆ N := by
  obtain ⟨A, hA⟩ := (atImInfty_mem _).1 (hc.tendsto_atImInfty hN)
  refine ⟨A, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  simpa using hA (c⁻¹ • u) (le_of_lt hu)

/-- A translate of a coordinate is a coordinate. -/
theorem translate (hc : IsCuspChart Δ q v c) (hq : ∀ γ ∈ Δ, ∀ u, q (γ • u) = q u)
    {γ : SL(2, ℝ)} (hγ : γ ∈ Δ) : IsCuspChart Δ q v (γ * c) where
  exists_trans := by
    obtain ⟨δ, hδ, h⟩ := hc.exists_trans
    exact ⟨γ * δ * γ⁻¹, Δ.mul_mem (Δ.mul_mem hγ hδ) (Δ.inv_mem hγ), fun w => by
      simp [mul_smul, h]⟩
  exists_height := by
    obtain ⟨Y, hY, h⟩ := hc.exists_height
    refine ⟨Y, hY, fun δ hδ w w' hw hw' e => ?_⟩
    obtain ⟨n, hn⟩ := h (γ⁻¹ * δ * γ) (Δ.mul_mem (Δ.mul_mem (Δ.inv_mem hγ) hδ) hγ) w w' hw hw'
      (by rw [mul_smul, mul_smul, ← mul_smul γ c w, e, mul_smul, inv_smul_smul])
    refine ⟨n, fun u => ?_⟩
    have := congrArg (γ • ·) (hn u)
    simpa [mul_smul] using this
  tendsto_atImInfty := by
    simpa [mul_smul, hq γ hγ] using hc.tendsto_atImInfty
  image_mem_nhdsWithin := fun Y => by
    refine mem_of_superset (hc.image_mem_nhdsWithin Y) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨γ • u, mem_cuspHoroball_mul.2 (by rwa [inv_smul_smul]), hq γ hγ u⟩

/-- Translates of a high horoball that meet have the same horoballs. -/
theorem cuspHoroball_mul_eq (hc : IsCuspChart Δ q v c) :
    ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∀ γ ∈ Δ, ∀ δ ∈ Δ,
      (cuspHoroball (γ * c) Y₀ ∩ cuspHoroball (δ * c) Y₀).Nonempty →
      ∀ Y, cuspHoroball (γ * c) Y = cuspHoroball (δ * c) Y := by
  obtain ⟨Y₀, hY₀, h⟩ := hc.exists_height
  refine ⟨Y₀, hY₀, fun γ hγ δ hδ ⟨u, hu, hu'⟩ Y => ?_⟩
  rw [mem_cuspHoroball_mul] at hu hu'
  obtain ⟨n, hn⟩ := h (δ⁻¹ * γ) (Δ.mul_mem (Δ.inv_mem hδ) hγ) (c⁻¹ • γ⁻¹ • u) (c⁻¹ • δ⁻¹ • u)
    hu hu' (by simp [mul_smul])
  ext x
  rw [mem_cuspHoroball_mul, mem_cuspHoroball_mul]
  have hx : δ⁻¹ • x = c • trans n • c⁻¹ • γ⁻¹ • x := by
    rw [← hn, smul_inv_smul, mul_smul, smul_inv_smul]
  rw [hx, smul_mem_cuspHoroball, trans_smul_im]
  rfl

/-- A connected set that lies in the translates of a high horoball lies in one of them. -/
theorem exists_subset_horoball (hc : IsCuspChart Δ q v c) :
    ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∀ Y, Y₀ ≤ Y → ∀ C : Set ℍ, IsPreconnected C →
      (∀ u ∈ C, ∃ δ ∈ Δ, u ∈ cuspHoroball (δ * c) Y₀) →
      ∀ γ ∈ Δ, (C ∩ cuspHoroball (γ * c) Y₀).Nonempty →
        (∀ u ∈ C, ∃ δ ∈ Δ, u ∈ cuspHoroball (δ * c) Y) → C ⊆ cuspHoroball (γ * c) Y := by
  obtain ⟨Y₀, hY₀, h⟩ := hc.cuspHoroball_mul_eq
  refine ⟨Y₀, hY₀, fun Y hY C hC hcov γ hγ hne hcovY => ?_⟩
  have hsub : C ⊆ cuspHoroball (γ * c) Y₀ := by
    refine hC.subset_left_of_subset_union (isOpen_cuspHoroball _ Y₀)
      (v := ⋃ δ ∈ {δ ∈ Δ | Disjoint (cuspHoroball (γ * c) Y₀) (cuspHoroball (δ * c) Y₀)},
        cuspHoroball (δ * c) Y₀)
      (isOpen_biUnion fun δ _ => isOpen_cuspHoroball _ _) ?_ ?_ hne
    · exact disjoint_iUnion₂_right.2 fun δ hδ => hδ.2
    · intro u hu
      obtain ⟨δ, hδ, huδ⟩ := hcov u hu
      by_cases hd : Disjoint (cuspHoroball (γ * c) Y₀) (cuspHoroball (δ * c) Y₀)
      · exact Or.inr (mem_biUnion ⟨hδ, hd⟩ huδ)
      · exact Or.inl (h γ hγ δ hδ (not_disjoint_iff.1 hd) Y₀ ▸ huδ)
  intro u hu
  obtain ⟨δ, hδ, huδ⟩ := hcovY u hu
  exact h γ hγ δ hδ ⟨u, hsub hu, cuspHoroball_anti _ hY huδ⟩ Y ▸ huδ

/-- Near the point every orbit meets a given horoball. -/
theorem exists_forall_mem_translate (hc : IsCuspChart Δ q v c) (hv : ∀ u, q u ≠ v)
    (hfib : ∀ u u', q u = q u' → ∃ γ ∈ Δ, γ • u = u') (Y : ℝ) :
    {x | ∀ u : ℍ, q u = x → ∃ γ ∈ Δ, u ∈ cuspHoroball (γ * c) Y} ∈ 𝓝 v := by
  refine mem_of_superset (mem_nhdsWithin_iff_eventually.1 (hc.image_mem_nhdsWithin Y))
    fun x hx u hu => ?_
  obtain ⟨z, hz, e⟩ := hx (hu ▸ hv u)
  obtain ⟨γ, hγ, rfl⟩ := hfib z u (e.trans hu.symm)
  exact ⟨γ, hγ, mem_cuspHoroball_mul.2 (by rwa [inv_smul_smul])⟩

/-- A horoball of a coordinate at the point lies, high up, in one translate of a horoball of
another coordinate at the same point. -/
theorem exists_mul_horoball_subset (hc : IsCuspChart Δ q v c)
    (hc' : IsCuspChart Δ q v c') (hv : ∀ u, q u ≠ v)
    (hfib : ∀ u u', q u = q u' → ∃ γ ∈ Δ, γ • u = u') :
    ∃ Y₀ : ℝ, ∃ γ ∈ Δ, ∀ Y, Y₀ ≤ Y → ∃ Y' : ℝ, ∀ w : ℍ, Y' < w.im →
      c' • w ∈ cuspHoroball (γ * c) Y := by
  obtain ⟨Y₀, hY₀, h⟩ := hc.exists_subset_horoball
  have hall : ∀ Y, ∃ Y' : ℝ, 0 ≤ Y' ∧ ∀ u ∈ cuspHoroball c' Y',
      ∃ γ ∈ Δ, u ∈ cuspHoroball (γ * c) Y := by
    intro Y
    obtain ⟨Y', hY'⟩ := hc'.exists_image_subset (hc.exists_forall_mem_translate hv hfib Y)
    exact ⟨max Y' 0, le_max_right _ _, fun u hu =>
      hY' (mem_image_of_mem q (cuspHoroball_anti _ (le_max_left _ _) hu)) u rfl⟩
  obtain ⟨Y₁, hY₁, h₁⟩ := hall Y₀
  let w₁ : ℍ := ⟨⟨0, Y₁ + 1⟩, show 0 < Y₁ + 1 by linarith⟩
  have hw₁ : c' • w₁ ∈ cuspHoroball c' Y₁ := smul_mem_cuspHoroball.2 (lt_add_one Y₁)
  obtain ⟨γ, hγ, hwγ⟩ := h₁ _ hw₁
  refine ⟨Y₀, γ, hγ, fun Y hY => ?_⟩
  obtain ⟨Y', -, hY'⟩ := hall Y
  refine ⟨max Y₁ Y', fun w hw => ?_⟩
  have hw' := max_lt_iff.1 hw
  have hγ₀ := h Y₀ le_rfl _ (isPreconnected_cuspHoroball c' hY₁) h₁ γ hγ ⟨_, hw₁, hwγ⟩ h₁
    (smul_mem_cuspHoroball.2 hw'.1)
  obtain ⟨δ, hδ, hwδ⟩ := hY' _ (smul_mem_cuspHoroball.2 hw'.2)
  exact h Y hY {c' • w} isPreconnected_singleton
    (by rintro u rfl; exact ⟨γ, hγ, hγ₀⟩) γ hγ ⟨_, rfl, hγ₀⟩
    (by rintro u rfl; exact ⟨δ, hδ, hwδ⟩) rfl

/-- **Uniqueness of the coordinate.** Two coordinates at one point differ by an element of the
group and a translation. -/
theorem exists_eq_smul_trans (hc : IsCuspChart Δ q v c) (hc' : IsCuspChart Δ q v c')
    (hv : ∀ u, q u ≠ v) (hfib : ∀ u u', q u = q u' → ∃ γ ∈ Δ, γ • u = u')
    (hinv : ∀ γ ∈ Δ, ∀ u, q (γ • u) = q u) :
    ∃ γ ∈ Δ, ∃ b : ℝ, ∀ w : ℍ, c' • w = γ • c • trans b • w := by
  obtain ⟨Y₀, γ, hγ, hsub⟩ := hc.exists_mul_horoball_subset hc' hv hfib
  have hd := hc.translate hinv hγ
  set d := γ * c with hd'
  set M := d⁻¹ * c' with hM
  obtain ⟨Y₂, hY₂, hh⟩ := hd.exists_height
  obtain ⟨Y₁, hY₁⟩ := hsub (max Y₀ Y₂) (le_max_left _ _)
  have hhigh : ∀ w : ℍ, Y₁ < w.im → Y₂ < (M • w).im := fun w hw => by
    have := hY₁ w hw
    rw [hM, mul_smul]
    exact (le_max_right _ _).trans_lt this
  have hlow : M 1 0 = 0 := lower_left_eq_zero_of_forall_im hY₂ hhigh
  set a := M 0 0 ^ 2 with ha
  have ha0 : 0 < a := by
    have hdet := sl2_det M
    rw [hlow, mul_zero, sub_zero] at hdet
    have : M 0 0 ≠ 0 := fun h0 => by rw [h0, zero_mul] at hdet; exact zero_ne_one hdet
    positivity
  have hMtrans : ∀ (t : ℝ) (w : ℍ), M • trans t • w = trans (a * t) • M • w := fun t w => by
    apply UpperHalfPlane.ext
    rw [trans_smul_coe, smul_coe_of_lower_left_eq_zero hlow, smul_coe_of_lower_left_eq_zero hlow,
      trans_smul_coe, ha]
    push_cast
    ring
  have hcM : ∀ w : ℍ, c' • w = d • M • w := fun w => by
    rw [hM, mul_smul d⁻¹ c', smul_inv_smul]
  -- the period of one coordinate is an integral multiple of that of the other
  obtain ⟨n, hn⟩ : ∃ n : ℤ, a = n := by
    obtain ⟨δ, hδ, hδt⟩ := hc'.exists_trans
    let w : ℍ := ⟨⟨0, max Y₁ 0 + 1⟩, show 0 < max Y₁ 0 + 1 by positivity⟩
    have hw : Y₁ < w.im := (le_max_left Y₁ 0).trans_lt (lt_add_one _)
    have e : δ • d • M • w = d • trans a • M • w := by
      rw [← hcM, hδt, hcM, hMtrans, mul_one]
    obtain ⟨n, hn⟩ := hh δ hδ (M • w) (trans a • M • w) (hhigh w hw)
      (by rw [trans_smul_im]; exact hhigh w hw) e
    have h2 := (smul_left_cancel_iff d).1 (e.symm.trans (hn (M • w)))
    refine ⟨n, ?_⟩
    have h3 := congrArg UpperHalfPlane.re h2
    rw [trans_smul_re, trans_smul_re] at h3
    linarith
  obtain ⟨m, hm⟩ : ∃ m : ℤ, a⁻¹ = m := by
    obtain ⟨δ, hδ, hδt⟩ := hd.exists_trans
    obtain ⟨Y₃, hY₃, hh'⟩ := hc'.exists_height
    let w : ℍ := ⟨⟨0, Y₃ + 1⟩, show 0 < Y₃ + 1 by positivity⟩
    have hw : Y₃ < w.im := lt_add_one _
    have e : δ • c' • w = c' • trans a⁻¹ • w := by
      rw [hcM, hδt, hcM, hMtrans, mul_inv_cancel₀ ha0.ne']
    obtain ⟨n, hn⟩ := hh' δ hδ w (trans a⁻¹ • w) hw (by rwa [trans_smul_im]) e
    have h2 := (smul_left_cancel_iff c').1 (e.symm.trans (hn w))
    refine ⟨n, ?_⟩
    have h3 := congrArg UpperHalfPlane.re h2
    rw [trans_smul_re, trans_smul_re] at h3
    linarith
  have h1 : a = 1 := by
    have hnm : n * m = 1 := by
      exact_mod_cast show (n : ℝ) * m = 1 by rw [← hn, ← hm, mul_inv_cancel₀ ha0.ne']
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hnm with rfl | rfl
    · exact_mod_cast hn
    · rw [hn] at ha0
      norm_num at ha0
  refine ⟨γ, hγ, M 0 0 * M 0 1, fun w => ?_⟩
  rw [hcM, hd', mul_smul]
  congr 2
  apply UpperHalfPlane.ext
  rw [smul_coe_of_lower_left_eq_zero hlow, trans_smul_coe, ← ha, h1]
  simp

end IsCuspChart

end Teichmuller
