import Canon.Other.Proofs.Lemmas.Analysis.MonotoneInterpolation
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.ChangeCoordinates
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.LayerTracks
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Shear

/-!
# Squeezing a compact set into the rectangle of some slots

A product of two maps of the line that fix a neighbourhood of the first slots squeezes any compact
set into the interior of their rectangle. Backwards it blows the rectangle up, so that lines over
many slots give lines over the first of them in any compact set.

## Main results

* `Canon.PlaneMotion.exists_squeeze`
* `Canon.PlaneMotion.MeetsInLines.exists_firstSlots`
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon.PlaneMotion

/-- A bounded part of the line goes into an interval by an increasing bijection that fixes a
smaller one. -/
private theorem exists_line_squeeze (R : ℝ) {a b a' b' : ℝ} (ha : a' < a) (hab : a ≤ b)
    (hb : b < b') :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧ Surjective g ∧
      (∀ t ∈ Icc a b, g t = t) ∧ ∀ t, |t| ≤ R → g t ∈ Ioo a' b' := by
  obtain ⟨g₁, h₁, d₁, s₁, fix₁, e₁⟩ :=
      exists_deriv_pos_interpolation_below (Finset.univ (α := Unit))
    (fun _ => min (-R) a - 1) (fun _ => (a' + a) / 2) (l := a)
    (fun _ _ => by linarith [min_le_right (-R) a]) (fun _ _ => by linarith)
    (fun _ _ _ _ h => absurd h (lt_irrefl _)) fun _ _ _ _ _ => rfl
  obtain ⟨g₂, h₂, d₂, fix₂, ⟨N, hN⟩, e₂⟩ :=
    exists_deriv_pos_interpolation_above (Finset.univ (α := Unit))
      (fun _ => max R b + 1) (fun _ => (b + b') / 2) (l := b)
      (fun _ _ => by linarith [le_max_right R b]) (fun _ _ => by linarith)
      (fun _ _ _ _ h => absurd h (lt_irrefl _)) fun _ _ _ _ _ => rfl
  have hs₂ : Surjective g₂ := h₂.continuous.surjective
    (Filter.tendsto_id.congr' ((Filter.eventually_ge_atTop N).mono fun t ht => (hN t ht).symm))
    (Filter.tendsto_id.congr' ((Filter.eventually_le_atBot b).mono fun t ht => (fix₂ t ht).symm))
  have hd : ∀ t, 0 < deriv (g₂ ∘ g₁) t := fun t => by
    rw [deriv_comp t (h₂.differentiable (by simp) _) (h₁.differentiable (by simp) _)]
    exact mul_pos (d₂ _) (d₁ _)
  have hm : StrictMono (g₂ ∘ g₁) := strictMono_of_deriv_pos hd
  refine ⟨g₂ ∘ g₁, h₂.comp h₁, hd, hs₂.comp s₁,
    fun t ht => by rw [comp_apply, fix₁ t ht.1, fix₂ t ht.2], fun t ht => ?_⟩
  obtain ⟨ht₀, ht₁⟩ := abs_le.1 ht
  have hlo := hm (show min (-R) a - 1 < t by linarith [min_le_left (-R) a])
  rw [comp_apply, e₁ () (Finset.mem_univ _), fix₂ _ (by linarith)] at hlo
  have hhi := hm (show t < max R b + 1 by linarith [le_max_left R b])
  rw [comp_apply (x := max R b + 1), fix₁ _ (by linarith [le_max_right R b]),
    e₂ () (Finset.mem_univ _)] at hhi
  exact ⟨by linarith, by linarith⟩

/-- A compact set is squeezed into the interior of the rectangle of `m` slots by a motion that
fixes a smaller rectangle round the slots at all times. -/
theorem exists_squeeze {K : Set ℂ} (hK : IsCompact K) (m : ℕ) :
    ∃ G : PlaneMotion, G.toFun 1 '' K ⊆ interior (rect m) ∧
      ∀ z, ∀ w : ℂ, w.re ∈ Icc (3 / 4 : ℝ) (m + 3 / 4) →
        w.im ∈ Icc (-19 / 20 : ℝ) (19 / 20) → G.toFun z w = w := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have hn := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  obtain ⟨g₀, c₀, d₀, s₀, f₀, i₀⟩ := exists_line_squeeze R (a' := 0) (a := 3 / 4)
    (b := (m : ℝ) + 3 / 4) (b' := m + 1) (by norm_num) (by linarith) (by linarith)
  obtain ⟨g₁, c₁, d₁, s₁, f₁, i₁⟩ := exists_line_squeeze R (a' := -1) (a := -19 / 20)
    (b := 19 / 20) (b' := 1) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨G, hG, hfix⟩ := exists_product c₀ c₁ d₀ d₁ s₀ s₁
  refine ⟨G, ?_, fun z w hre him => hfix z w (f₀ _ hre) (f₁ _ him)⟩
  rintro _ ⟨w, hw, rfl⟩
  have hwR : ‖w‖ ≤ R := by simpa using hR hw
  refine interior_maximal (s := rect m)
    (t := Complex.re ⁻¹' Ioo (0 : ℝ) (m + 1) ∩ Complex.im ⁻¹' Ioo (-1 : ℝ) 1)
    (fun u hu => ⟨Ioo_subset_Icc_self hu.1, Ioo_subset_Icc_self hu.2⟩)
    ((isOpen_Ioo.preimage Complex.continuous_re).inter
      (isOpen_Ioo.preimage Complex.continuous_im)) ?_
  rw [hG]
  exact ⟨i₀ _ ((Complex.abs_re_le_norm w).trans hwR), i₁ _ ((Complex.abs_im_le_norm w).trans hwR)⟩

/-- A knot in lines over many slots is isotopic to one in lines over the first `m` of them in any
given compact set with these in its interior. -/
theorem MeetsInLines.exists_firstSlots {K : Knot} {m m' : ℕ} {C : Set ℂ}
    (h : MeetsInLines K (rect m') (slots m')) (hm : m ≤ m') (hC : IsCompact C)
    (hS : slots m ⊆ interior C) :
    ∃ K₀ : Knot, MeetsInLines K₀ C (slots m) ∧ K₀.type = K.type := by
  obtain ⟨G, hG, hfix⟩ := exists_squeeze hC m
  have hm' : (m : ℝ) ≤ m' := by exact_mod_cast hm
  have hfix₁ : ∀ q ∈ slots m, G.toFun 1 q = q := by
    rintro _ ⟨p, rfl⟩
    have : (p : ℝ) + 1 ≤ m := by exact_mod_cast p.isLt
    have := (Nat.cast_nonneg (p : ℕ) : (0 : ℝ) ≤ _)
    refine hfix 1 _ ⟨?_, ?_⟩ (by simp [slotPoint]; norm_num) <;> simp [slotPoint] <;> linarith
  have himg : G.toFun 1 '' slots m = slots m := by rw [image_congr hfix₁, image_id']
  have hsub : G.toFun 1 '' C ⊆ rect m' := fun w hw =>
    let hw' := interior_subset (hG hw)
    ⟨⟨hw'.1.1, hw'.1.2.trans (by linarith)⟩, hw'.2⟩
  have hsl : slots m ⊆ slots m' := range_subset_iff.2 fun p => ⟨Fin.castLE hm p, rfl⟩
  have hint : slots m ⊆ interior (G.toFun 1 '' C) :=
    himg ▸ (image_mono hS).trans (G.endHomeomorph.image_interior C).subset
  have hK := h.restrict hsub (G.endHomeomorph.isClosedMap _ hC.isClosed) hint hsl (by
    rintro _ ⟨⟨p, rfl⟩, hp⟩
    have hlt : slotPoint p ∈ Complex.re ⁻¹' Iio ((m : ℝ) + 1) := by
      have := interior_mono (show rect m ⊆ Complex.re ⁻¹' Iic ((m : ℝ) + 1) from
        fun u hu => hu.1.2) (hG hp)
      rwa [← Complex.isOpenMap_re.preimage_interior_eq_interior_preimage Complex.continuous_re,
        interior_Iic] at this
    have hpm : (p : ℕ) < m := by
      have : ((p : ℕ) : ℝ) + 1 < m + 1 := hlt
      exact_mod_cast (by linarith : ((p : ℕ) : ℝ) < m)
    exact ⟨⟨p, hpm⟩, rfl⟩)
  obtain ⟨K₁, hK₁, ht, -⟩ := hK.exists_changeCoordinates G.symm
  have e₀ : G.symm.toFun 1 '' (G.toFun 1 '' C) = C := by simp [image_image, G.left_inv]
  have e₁ : G.symm.toFun 1 '' slots m = slots m := by
    conv_lhs => rw [← himg]
    simp [image_image, G.left_inv]
  exact ⟨K₁, e₁ ▸ e₀ ▸ hK₁, ht⟩

end Canon.PlaneMotion
