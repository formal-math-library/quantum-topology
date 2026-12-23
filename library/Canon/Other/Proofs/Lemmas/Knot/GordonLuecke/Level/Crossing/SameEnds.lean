import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Exchange.RimArc
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.LevelCount

/-!
# A low and a high disc with ends on the same strands

In a band free of critical values a knot consists of strands, each monotone. If a low disc at a
level of the band and a high disc at a level not below it have their ends on the same two strands,
the arcs of the two rims and the strands close up to the whole knot, so the level meets it in two
points.

## Main results

* `Canon.GordonLuecke.levelCount_eq_two_of_same_strands`
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon.GordonLuecke

open Canon.ThinPosition

variable {K : Knot} {lo hi : ℝ}

/-- Two points on a strand have parameters between which the height stays in the band. -/
theorem exists_uIcc_of_mem_strand {t₀ x y : ℝ} (ht₀ : height K t₀ ∉ Ioo lo hi)
    (hy : sphereCurve K y ∈ connectedComponentIn
      (K.1.sphereImage ∩ {p | p.1 3 ∈ Ioo lo hi}) (sphereCurve K x)) :
    ∃ k : ℤ, ∀ t ∈ uIcc x (y + k), height K t ∈ Ioo lo hi := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  set c := sphereCurve K
  have hper : Periodic c 1 := periodic_sphereCurve K
  have hemb := isEmbedding_sphereCurve_lift K
  set W := K.1.sphereImage ∩ {p | p.1 3 ∈ Ioo lo hi}
  have hx : c x ∈ W := by
    by_contra h
    rw [connectedComponentIn_eq_empty h] at hy
    exact hy
  set T : Set UnitAddCircle := hper.lift ⁻¹' connectedComponentIn W (c x) with hT
  have hsub : connectedComponentIn W (c x) ⊆ range hper.lift := fun p hp => by
    obtain ⟨t, rfl⟩ := (range_sphereCurve K).symm.subset (connectedComponentIn_subset _ _ hp).1
    exact ⟨t, hper.lift_coe t⟩
  have hTc : IsPreconnected T := hemb.isInducing.isPreconnected_image.1 (by
    rw [hT, image_preimage_eq_iff.2 hsub]
    exact isPreconnected_connectedComponentIn)
  set e := AddCircle.openPartialHomeomorphCoe (1 : ℝ) t₀
  have hTt : T ⊆ e.target := fun u hu he => by
    refine ht₀ ?_
    have h := (connectedComponentIn_subset W (c x) hu).2
    rwa [show u = (t₀ : UnitAddCircle) from he, hper.lift_coe] at h
  have hJ : IsPreconnected (e.symm '' T) := hTc.image _ (e.continuousOn_symm.mono hTt)
  have hJI : ∀ t ∈ e.symm '' T, height K t ∈ Ioo lo hi := by
    rintro t ⟨u, hu, rfl⟩
    have h := (connectedComponentIn_subset W (c x) hu).2
    rw [← e.right_inv (hTt hu)] at h
    rwa [show e (e.symm u) = ((e.symm u : ℝ) : UnitAddCircle) from rfl, hper.lift_coe] at h
  have hrep : ∀ z : ℝ, c z ∈ connectedComponentIn W (c x) →
      ∃ j : ℤ, z + j ∈ e.symm '' T := fun z hz => by
    have hzT : (z : UnitAddCircle) ∈ T := by
      rw [hT, Set.mem_preimage, hper.lift_coe]
      exact hz
    obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1
      ((QuotientAddGroup.eq).1 (e.right_inv (hTt hzT)).symm)
    simp only [zsmul_eq_mul, mul_one] at hj
    refine ⟨j, _, hzT, ?_⟩
    rw [hj]; ring
  obtain ⟨i, hi'⟩ := hrep x (mem_connectedComponentIn hx)
  obtain ⟨j, hj⟩ := hrep y hy
  refine ⟨j - i, fun t ht => ?_⟩
  have hmem : t + i ∈ uIcc (x + i) (y + j) := by
    rcases mem_uIcc.1 ht with h | h
    · exact mem_uIcc.2 (Or.inl (by push_cast at h; constructor <;> linarith [h.1, h.2]))
    · exact mem_uIcc.2 (Or.inr (by push_cast at h; constructor <;> linarith [h.1, h.2]))
  have := hJI _ (hJ.ordConnected.uIcc_subset hi' hj hmem)
  rwa [show height K (t + i) = height K t by simpa using (periodic_height K).int_mul i t] at this

/-- If a low disc and a high disc at a level not below its have their ends on the same strands,
the level meets the knot twice. -/
theorem levelCount_eq_two_of_same_strands
    (hreg : ∀ t, height K t ∈ Ioo lo hi → deriv (height K) t ≠ 0) {a a' : ℝ} (ha : lo < a)
    (haa : a ≤ a') (ha' : a' < hi) {D : LevelDisc K a} (hD : D.IsLow) {D' : LevelDisc K a'}
    (hD' : D'.IsHigh) {p q p' q' : SphereThree} (hends : D.ends = {p, q})
    (hends' : D'.ends = {p', q'})
    (hp : p' ∈ connectedComponentIn (K.1.sphereImage ∩ {w | w.1 3 ∈ Ioo lo hi}) p)
    (hq : q' ∈ connectedComponentIn (K.1.sphereImage ∩ {w | w.1 3 ∈ Ioo lo hi}) q) :
    levelCount K a = 2 := by
  have hfc : Continuous (height K) := (contDiff_height K).continuous
  have hfd : Differentiable ℝ (height K) := (contDiff_height K).differentiable (by simp)
  have hdc : Continuous (deriv (height K)) :=
    (contDiff_infty_iff_deriv.1 (contDiff_height K)).2.continuous
  have hper : Periodic (height K) 1 := periodic_height K
  have hperd : ∀ (t : ℝ) (k : ℤ), deriv (height K) (t + k) = deriv (height K) t := fun t k => by
    rw [← deriv_comp_add_const, show (fun u => height K (u + k)) = height K from
      funext fun u => by simpa using hper.int_mul k u]
  obtain ⟨x₁, x₂, hx, hx', hfx₁, hfx₂, -, hDe, -, -, hlow⟩ := D.exists_rim
  obtain ⟨y₁, y₂, hy, hy', hfy₁, hfy₂, -, hDe', -, hhigh, -⟩ := D'.exists_rim
  replace hlow := hlow hD
  replace hhigh := hhigh hD'
  have hIa : a ∈ Ioo lo hi := ⟨ha, haa.trans_lt ha'⟩
  have hIa' : a' ∈ Ioo lo hi := ⟨ha.trans_le haa, ha'⟩
  -- the signs of the derivative at the four ends
  have hright : ∀ {u v r : ℝ}, u < v → height K u = r → deriv (height K) u ≠ 0 →
      ((∀ t ∈ Ioo u v, height K t < r) → deriv (height K) u < 0) ∧
        ((∀ t ∈ Ioo u v, r < height K t) → 0 < deriv (height K) u) :=
    fun {u v r} huv hu hne => by
      have hslope := (hasDerivAt_iff_tendsto_slope.1 (hfd u).hasDerivAt).mono_left
        (nhdsWithin_mono u (fun t ht => ne_of_gt ht : Ioi u ⊆ {u}ᶜ))
      refine ⟨fun h => (le_of_tendsto hslope ?_).lt_of_ne hne,
        fun h => (ge_of_tendsto hslope ?_).lt_of_ne' hne⟩ <;>
      filter_upwards [Ioo_mem_nhdsGT huv] with t ht
      · rw [slope_def_field, hu]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith [h t ht]) (by linarith [ht.1])
      · rw [slope_def_field, hu]
        exact div_nonneg (by linarith [h t ht]) (by linarith [ht.1])
  have hleft : ∀ {u v r : ℝ}, u < v → height K v = r → deriv (height K) v ≠ 0 →
      ((∀ t ∈ Ioo u v, height K t < r) → 0 < deriv (height K) v) ∧
        ((∀ t ∈ Ioo u v, r < height K t) → deriv (height K) v < 0) :=
    fun {u v r} huv hv hne => by
      have hslope := (hasDerivAt_iff_tendsto_slope.1 (hfd v).hasDerivAt).mono_left
        (nhdsWithin_mono v (fun t ht => ne_of_lt ht : Iio v ⊆ {v}ᶜ))
      refine ⟨fun h => (ge_of_tendsto hslope ?_).lt_of_ne' hne,
        fun h => (le_of_tendsto hslope ?_).lt_of_ne hne⟩ <;>
      filter_upwards [Ioo_mem_nhdsLT huv] with t ht
      · rw [slope_def_field, hv]
        exact div_nonneg_of_nonpos (by linarith [h t ht]) (by linarith [ht.2])
      · rw [slope_def_field, hv]
        exact div_nonpos_of_nonneg_of_nonpos (by linarith [h t ht]) (by linarith [ht.2])
  have hd₁ : deriv (height K) x₁ < 0 := (hright hx hfx₁ (hreg _ (hfx₁.symm ▸ hIa))).1 hlow
  have hd₂ : 0 < deriv (height K) x₂ := (hleft hx hfx₂ (hreg _ (hfx₂.symm ▸ hIa))).1 hlow
  have he₁ : 0 < deriv (height K) y₁ := (hright hy hfy₁ (hreg _ (hfy₁.symm ▸ hIa'))).2 hhigh
  have he₂ : deriv (height K) y₂ < 0 := (hleft hy hfy₂ (hreg _ (hfy₂.symm ▸ hIa'))).2 hhigh
  obtain ⟨t₀, -, ht₀⟩ := exists_deriv_eq_zero (show (0 : ℝ) < 0 + 1 by norm_num) hfc.continuousOn
    (hper 0).symm
  have ht₀' : (height K) t₀ ∉ Ioo lo hi := fun h => hreg t₀ h ht₀
  -- the derivative keeps its sign along a strand
  have hsign : ∀ {u v : ℝ}, (∀ t ∈ uIcc u v, height K t ∈ Ioo lo hi) →
      ∀ t ∈ uIcc u v, 0 < deriv (height K) u → 0 < deriv (height K) t := fun {u v} hin t ht hu => by
    by_contra! h
    obtain ⟨w, hw, hw0⟩ := intermediate_value_uIcc hdc.continuousOn
      (show (0 : ℝ) ∈ uIcc (deriv (height K) t) (deriv (height K) u) from mem_uIcc_of_le h hu.le)
    exact hreg w (hin w (uIcc_subset_uIcc ht left_mem_uIcc hw)) hw0
  have hsign' : ∀ {u v : ℝ}, (∀ t ∈ uIcc u v, height K t ∈ Ioo lo hi) →
      ∀ t ∈ uIcc u v, deriv (height K) u < 0 → deriv (height K) t < 0 := fun {u v} hin t ht hu => by
    by_contra! h
    obtain ⟨w, hw, hw0⟩ := intermediate_value_uIcc hdc.continuousOn
      (show (0 : ℝ) ∈ uIcc (deriv (height K) u) (deriv (height K) t) from mem_uIcc_of_le hu.le h)
    exact hreg w (hin w (uIcc_subset_uIcc left_mem_uIcc ht hw)) hw0
  -- the strands join `x₂` to `y₁` and `x₁` to `y₂`
  obtain ⟨⟨k, hk⟩, m, hm⟩ : (∃ k : ℤ, ∀ t ∈ uIcc x₂ (y₁ + k), height K t ∈ Ioo lo hi) ∧
      ∃ m : ℤ, ∀ t ∈ uIcc x₁ (y₂ + m), height K t ∈ Ioo lo hi := by
    rw [hDe] at hends
    rw [hDe'] at hends'
    have hstrand : ∀ u v, sphereCurve K v ∈ connectedComponentIn
        (K.1.sphereImage ∩ {w | w.1 3 ∈ Ioo lo hi}) (sphereCurve K u) →
        ∃ k : ℤ, (∀ t ∈ uIcc u (v + k), height K t ∈ Ioo lo hi) ∧
          (0 < deriv (height K) u → 0 < deriv (height K) v) ∧
            (deriv (height K) u < 0 → deriv (height K) v < 0) := fun u v h => by
      obtain ⟨k, hk⟩ := exists_uIcc_of_mem_strand ht₀' h
      exact ⟨k, hk, fun h => hperd v k ▸ hsign hk _ right_mem_uIcc h,
        fun h => hperd v k ▸ hsign' hk _ right_mem_uIcc h⟩
    rcases Set.pair_eq_pair_iff.1 hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases Set.pair_eq_pair_iff.1 hends' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨-, -, -, h⟩ := hstrand _ _ hp
      exact absurd (h hd₁) he₁.not_gt
    · obtain ⟨m, hm, -⟩ := hstrand _ _ hp
      obtain ⟨k, hk, -⟩ := hstrand _ _ hq
      exact ⟨⟨k, hk⟩, m, hm⟩
    · obtain ⟨m, hm, -⟩ := hstrand _ _ hq
      obtain ⟨k, hk, -⟩ := hstrand _ _ hp
      exact ⟨⟨k, hk⟩, m, hm⟩
    · obtain ⟨-, -, -, h⟩ := hstrand _ _ hq
      exact absurd (h hd₁) he₁.not_gt
  have hshift : ∀ (t : ℝ) (k : ℤ), height K (t + k) = height K t :=
    fun t k => by simpa using hper.int_mul k t
  -- move the rim of the high disc behind `x₂`
  set Y₁ := y₁ + k with hY₁
  set Y₂ := y₂ + k with hY₂
  have hmono : StrictMonoOn (height K) (uIcc x₂ Y₁) := strictMonoOn_of_deriv_pos (convex_uIcc _ _)
    hfc.continuousOn fun t ht => hsign hk t (interior_subset ht) hd₂
  have hY : x₂ ≤ Y₁ := by
    by_contra! h
    have := hmono right_mem_uIcc left_mem_uIcc h
    rw [hY₁, hshift, hfy₁, hfx₂] at this
    linarith
  -- the falling strand ends one turn after `x₁`
  have hm' : ∀ t ∈ uIcc (x₁ + (k - m : ℤ)) Y₂, height K t ∈ Ioo lo hi := fun t ht => by
    rw [← hshift t (m - k)]
    refine hm _ ?_
    rcases mem_uIcc.1 ht with h | h
    · refine mem_uIcc.2 (Or.inl ?_)
      push_cast [hY₂] at h ⊢
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · refine mem_uIcc.2 (Or.inr ?_)
      push_cast [hY₂] at h ⊢
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
  set X := x₁ + (k - m : ℤ) with hX
  have hdX : deriv (height K) X < 0 := by rw [hX, hperd]; exact hd₁
  have hanti : StrictAntiOn (height K) (uIcc X Y₂) := strictAntiOn_of_deriv_neg (convex_uIcc _ _)
    hfc.continuousOn fun t ht => hsign' hm' t (interior_subset ht) hdX
  have hXY : Y₂ ≤ X := by
    by_contra! h
    have := hanti left_mem_uIcc right_mem_uIcc h
    rw [hX, hY₂, hshift, hshift, hfx₁, hfy₂] at this
    linarith
  have hbetween : ∀ t ∈ Ioo Y₁ Y₂, a < height K t := fun t ht => by
    have := hhigh (t - k) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [← hshift (t - k) k, sub_add_cancel] at this
    linarith
  have hlast : X ≤ x₁ + 1 := by
    by_contra! h
    have hval : (height K) (x₁ + 1) = a := (hper x₁).trans hfx₁
    have hdneg : deriv (height K) (x₁ + 1) < 0 := by
      have := hperd x₁ 1
      push_cast at this
      rw [this]; exact hd₁
    rcases le_or_gt (x₁ + 1) Y₁ with h₁ | h₁
    · exact hdneg.not_gt (hsign hk _ (mem_uIcc_of_le (by linarith) h₁) hd₂)
    rcases lt_or_ge (x₁ + 1) Y₂ with h₂ | h₂
    · exact (hbetween _ ⟨h₁, h₂⟩).ne' hval
    have := hanti (mem_uIcc_of_ge h₂ h.le) left_mem_uIcc h
    rw [hval, hX, hshift, hfx₁] at this
    exact lt_irrefl _ this
  -- the level meets one turn in `x₁` and `x₂`
  have hzeros : ∀ t ∈ Ico x₁ (x₁ + 1), height K t = a → t = x₁ ∨ t = x₂ := fun t ht hta => by
    by_contra! hne
    rcases lt_or_ge t x₂ with h₁ | h₁
    · exact (hlow t ⟨lt_of_le_of_ne ht.1 hne.1.symm, h₁⟩).ne hta
    rcases le_or_gt t Y₁ with h₂ | h₂
    · exact hne.2 (hmono.injOn (mem_uIcc_of_le h₁ h₂) left_mem_uIcc (hta.trans hfx₂.symm))
    rcases lt_or_ge t Y₂ with h₃ | h₃
    · exact (hbetween t ⟨h₂, h₃⟩).ne' hta
    rcases le_or_gt t X with h₄ | h₄
    · have hX' : X = x₁ + ((k : ℝ) - m) := by rw [hX]; push_cast; ring
      have := hanti.injOn (mem_uIcc_of_ge h₃ h₄) left_mem_uIcc
        (by rw [hta, hX, hshift, hfx₁])
      have hlt : ((k - m : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ht.2]
      have hge : ((0 : ℤ) : ℝ) < ((k - m : ℤ) : ℝ) := by push_cast; linarith
      rw [Int.cast_lt] at hlt hge
      omega
    · have hX' : X = x₁ + ((k : ℝ) - m) := by rw [hX]; push_cast; ring
      have hgt : ((0 : ℤ) : ℝ) < ((k - m : ℤ) : ℝ) := by push_cast; linarith
      have hle : ((k - m : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ht.2]
      rw [Int.cast_lt] at hgt hle
      omega
  have hne : Int.fract x₁ ≠ Int.fract x₂ := fun e => by
    obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 e
    have h₁ : ((-1 : ℤ) : ℝ) < (z : ℝ) := by push_cast; linarith
    have h₂ : (z : ℝ) < ((0 : ℤ) : ℝ) := by push_cast; linarith
    rw [Int.cast_lt] at h₁ h₂
    omega
  have hfract : ∀ t, height K (Int.fract t) = height K t := fun t => by
    rw [Int.fract, sub_eq_add_neg, ← Int.cast_neg, hshift]
  rw [levelCount, show {t ∈ Ico (0 : ℝ) 1 | height K t = a} = {Int.fract x₁, Int.fract x₂} from ?_,
    ncard_pair hne]
  refine Subset.antisymm (fun t ⟨ht, hta⟩ => ?_) ?_
  · obtain ⟨s, hs, e⟩ : ∃ s ∈ Ico x₁ (x₁ + 1), ∃ j : ℤ, t = s + j :=
      ⟨toIcoMod one_pos x₁ t, toIcoMod_mem_Ico one_pos x₁ t, toIcoDiv one_pos x₁ t, by
        rw [toIcoMod, zsmul_eq_mul, mul_one, sub_add_cancel]⟩
    obtain ⟨j, rfl⟩ := e
    have hfs : Int.fract s = s + j := by
      rw [← Int.fract_add_intCast s j, Int.fract_eq_self.2 ht]
    rcases hzeros s hs ((hshift s j).symm.trans hta) with rfl | rfl
    · exact Or.inl hfs.symm
    · exact Or.inr hfs.symm
  · rintro t (rfl | rfl)
    · exact ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, (hfract _).trans hfx₁⟩
    · exact ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, (hfract _).trans hfx₂⟩

end Canon.GordonLuecke

end
