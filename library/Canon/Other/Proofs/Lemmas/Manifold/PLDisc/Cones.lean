import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Weights

/-!
# Cones on embedded families of segments

Segments in a vector space are grouped, each group with an apex from which every ray meets the
segments of the group once. If cones of two groups meet only in the segments themselves, the
triangles from the apices on the segments are embedded.

## Main results

* `Canon.PLDisc.isEmbedded_cones`
-/

noncomputable section

namespace Canon.PLDisc

open Finset TriangleSurface

variable {ι E : Type*} [DecidableEq E] [AddCommGroup E] [Module ℝ E]

/-- The triangles from the apex of each group on its segments. -/
def cones (J : Finset ι) (v : ι → E) (G : ι → Finset (Finset E)) : Finset (Finset E) :=
  J.biUnion fun j => (G j).image (insert (v j))

/-- Two ends of a segment have one weight for each point. -/
theorem weight_eq_of_card_two {e : Finset E} (he : e.card = 2) {w w' : E → ℝ}
    (hw : IsWeight e w) (hw' : IsWeight e w')
    (h : ∑ v ∈ e, w v • v = ∑ v ∈ e, w' v • v) : w = w' := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 he
  rw [sum_pair hab, sum_pair hab] at h
  have h₁ := hw.sum_eq
  have h₂ := hw'.sum_eq
  rw [sum_pair hab] at h₁ h₂
  have hd : (w a - w' a) • (a - b) = 0 := by
    rw [show w b = 1 - w a by linarith, show w' b = 1 - w' a by linarith] at h
    linear_combination (norm := module) h
  have ha : w a = w' a :=
    sub_eq_zero.1 ((smul_eq_zero.1 hd).resolve_right (sub_ne_zero.2 hab))
  funext u
  rcases eq_or_ne u a with rfl | hua
  · exact ha
  rcases eq_or_ne u b with rfl | hub
  · linarith
  · rw [hw.eq_zero u (by simp [hua, hub]), hw'.eq_zero u (by simp [hua, hub])]

/-- The triangles from apices on the segments of their groups are embedded if every ray from an
apex meets its group once, two segments meet in the hull of their common ends and cones of two
groups meet only in the segments. -/
theorem isEmbedded_cones {J : Finset ι} {v : ι → E} {G : ι → Finset (Finset E)}
    (hG : ∀ j ∈ J, ∀ e ∈ G j, e.card = 2)
    (hray : ∀ j ∈ J, ∀ e ∈ G j, ∀ f ∈ G j, ∀ y ∈ convexHull ℝ (e : Set E),
      ∀ y' ∈ convexHull ℝ (f : Set E), ∀ s : ℝ, 0 ≤ s → y' = v j + s • (y - v j) → s = 1)
    (hinter : ∀ i ∈ J, ∀ j ∈ J, ∀ e ∈ G i, ∀ f ∈ G j,
      convexHull ℝ (e : Set E) ∩ convexHull ℝ (f : Set E) ⊆
        convexHull ℝ ((e ∩ f : Finset E) : Set E))
    (hsep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ e ∈ G i, ∀ f ∈ G j, ∀ y ∈ convexHull ℝ (e : Set E),
      ∀ y' ∈ convexHull ℝ (f : Set E), ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        v i + s • (y - v i) = v j + t • (y' - v j) → s = 1 ∧ t = 1) :
    IsEmbedded (cones J v G) id := by
  have hnot : ∀ j ∈ J, ∀ e ∈ G j, v j ∉ e := fun j hj e he hv => by
    have hm : v j ∈ convexHull ℝ (e : Set E) := subset_convexHull ℝ _ hv
    exact zero_ne_one (hray j hj e he e he _ hm _ hm 0 le_rfl (by simp))
  have mem : ∀ {t : Finset E}, t ∈ cones J v G → ∃ j ∈ J, ∃ e ∈ G j, insert (v j) e = t := by
    simp [cones]
  -- a point of a cone is on the ray through a point of the segment
  have split : ∀ j ∈ J, ∀ e ∈ G j, ∀ w, IsWeight (insert (v j) e) w →
      ∃ y ω, IsWeight e ω ∧ ∑ u ∈ e, ω u • u = y ∧ ∑ u ∈ e, w u ∈ Set.Icc (0 : ℝ) 1 ∧
        ∑ u ∈ insert (v j) e, w u • id u = v j + (∑ u ∈ e, w u) • (y - v j) ∧
        ∀ u, w u = (1 - ∑ u ∈ e, w u) * Pi.single (M := fun _ => ℝ) (v j) 1 u +
          (∑ u ∈ e, w u) * ω u := by
    intro j hj e he w hw
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (hG j hj e he)
    have hn := hnot j hj _ he
    have hs := hw.sum_eq
    rw [sum_insert hn] at hs
    set s := ∑ u ∈ ({a, b} : Finset E), w u with hsdef
    have hs0 : 0 ≤ s := sum_nonneg fun u _ => hw.nonneg u
    have hs1 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0, by linarith [hw.nonneg (v j)]⟩
    by_cases h0 : s = 0
    · refine ⟨_, Pi.single a 1, IsWeight.single (by simp), rfl, hs1, ?_, fun u => ?_⟩
      all_goals have hz := (sum_eq_zero_iff_of_nonneg fun u _ => hw.nonneg u).1 h0
      · rw [sum_insert hn, sum_eq_zero fun u hu => by rw [hz u hu, zero_smul],
          show w (v j) = 1 by linarith]
        simp [h0]
      · rcases eq_or_ne u (v j) with rfl | hu
        · simp [h0, show w (v j) = 1 by linarith]
        · rw [Pi.single_eq_of_ne hu, h0, mul_zero, zero_mul, add_zero]
          by_cases hue : u ∈ ({a, b} : Finset E)
          exacts [hz u hue, hw.eq_zero u (by simp [hu, hue])]
    · refine ⟨_, fun u => if u ∈ ({a, b} : Finset E) then w u / s else 0,
        ⟨fun u => ?_, fun u hu => if_neg hu, ?_⟩, rfl, hs1, ?_, fun u => ?_⟩
      · split_ifs
        exacts [div_nonneg (hw.nonneg u) hs0, le_rfl]
      · rw [sum_congr rfl fun u hu => if_pos hu, ← sum_div, ← hsdef, div_self h0]
      · rw [sum_insert hn, smul_sub, smul_sum,
          sum_congr rfl fun u hu => show s • (if u ∈ ({a, b} : Finset E) then w u / s else 0) • u =
            w u • id u by rw [if_pos hu, smul_smul, mul_div_cancel₀ _ h0, id_eq],
          show w (v j) = 1 - s by linarith]
        simp only [id_eq]
        module
      · show w u = _ * _ + s * (if u ∈ ({a, b} : Finset E) then w u / s else 0)
        rcases eq_or_ne u (v j) with rfl | hu
        · rw [Pi.single_eq_same, if_neg hn, mul_one, mul_zero, add_zero]
          linarith
        · rw [Pi.single_eq_of_ne hu, mul_zero, zero_add]
          by_cases hue : u ∈ ({a, b} : Finset E)
          · rw [if_pos hue, mul_div_cancel₀ _ h0]
          · rw [if_neg hue, mul_zero, hw.eq_zero u (by simp [hu, hue])]
  -- a point of two segments has one weight
  have one : ∀ i ∈ J, ∀ j ∈ J, ∀ e ∈ G i, ∀ f ∈ G j, ∀ ω ω', IsWeight e ω → IsWeight f ω' →
      ∑ u ∈ e, ω u • u = ∑ u ∈ f, ω' u • u → ω = ω' := by
    intro i hi j hj e he f hf ω ω' hω hω' h
    have hy : ∑ u ∈ e, ω u • u ∈ convexHull ℝ (e : Set E) := by
      simpa using hω.sum_mem_convexHull id
    have hy' : ∑ u ∈ e, ω u • u ∈ convexHull ℝ (f : Set E) := by
      simpa [h] using hω'.sum_mem_convexHull id
    obtain ⟨π, hπ, hπy⟩ := exists_weight_of_mem_convexHull (x := id) (t := e ∩ f)
      (by simpa using hinter i hi j hj e he f hf ⟨hy, hy'⟩)
    obtain ⟨he', hes⟩ := hπ.mono (x := id) (inter_subset_left : e ∩ f ⊆ e)
    obtain ⟨hf', hfs⟩ := hπ.mono (x := id) (inter_subset_right : e ∩ f ⊆ f)
    exact (weight_eq_of_card_two (hG i hi e he) hω he' (hπy.symm.trans hes.symm)).trans
      (weight_eq_of_card_two (hG j hj f hf) hf' hω'
        (hfs.trans (hπy.trans h)))
  refine .of_weight_eq (fun t ht => ?_) fun T₁ h₁ T₂ h₂ w w' hw hw' h => ?_
  · obtain ⟨j, hj, e, he, rfl⟩ := mem ht
    rw [card_insert_of_notMem (hnot j hj e he), hG j hj e he]
  obtain ⟨i, hi, e, he, rfl⟩ := mem h₁
  obtain ⟨j, hj, f, hf, rfl⟩ := mem h₂
  obtain ⟨y, ω, hω, hy, hs, hp, hwu⟩ := split i hi e he w hw
  obtain ⟨y', ω', hω', hy', ht, hp', hwu'⟩ := split j hj f hf w' hw'
  rw [hp, hp'] at h
  have hye : y ∈ convexHull ℝ (e : Set E) := by simpa [hy] using hω.sum_mem_convexHull id
  have hyf : y' ∈ convexHull ℝ (f : Set E) := by simpa [hy'] using hω'.sum_mem_convexHull id
  set s := ∑ u ∈ e, w u
  set t := ∑ u ∈ f, w' u
  by_cases hij : i = j
  · subst hij
    replace h : s • (y - v i) = t • (y' - v i) := add_left_cancel h
    have hst : s = t := by
      rcases ht.1.eq_or_lt with h0 | h0
      · rw [← h0, zero_smul, smul_eq_zero] at h
        refine (h.resolve_right fun hv => ?_).trans h0
        have hv' : v i ∈ convexHull ℝ (e : Set E) := sub_eq_zero.1 hv ▸ hye
        exact zero_ne_one (hray i hi e he e he _ hv' _ hv' 0 le_rfl (by simp))
      · have hy'v : y' = v i + (s / t) • (y - v i) := by
          rw [div_eq_inv_mul, mul_smul, h, inv_smul_smul₀ h0.ne', add_sub_cancel]
        exact div_eq_one_iff_eq h0.ne' |>.1
          (hray i hi e he f hf y hye y' hyf _ (div_nonneg hs.1 ht.1) hy'v)
    funext u
    rcases eq_or_ne t 0 with h0 | h0
    · rw [hwu, hwu', hst, h0, zero_mul, zero_mul]
    · rw [hst] at h
      have : y = y' := sub_left_injective (smul_right_injective E h0 h)
      rw [hwu, hwu', one i hi i hi e he f hf ω ω' hω hω' (hy.trans (this.trans hy'.symm)), hst]
  · obtain ⟨hs1, ht1⟩ := hsep i hi j hj hij e he f hf y hye y' hyf s hs t ht h
    rw [hs1, ht1] at h
    have : y = y' := by simpa using h
    funext u
    rw [hwu, hwu', one i hi j hj e he f hf ω ω' hω hω' (hy.trans (this.trans hy'.symm)), hs1, ht1]
    ring

end Canon.PLDisc
