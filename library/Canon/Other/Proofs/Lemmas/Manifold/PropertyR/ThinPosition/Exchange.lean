import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Exchange.Replaced
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Exchange.ExchangedKnot
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Exchange.StraightKnot

/-!
# A high disc and a low disc make a knot thinner

A high and a low disc at a regular level of a knot which meet at common ends at most show that
the knot is ambient isotopic to a thinner one, or, if both ends are common, is an unknot. So a
thin knot with such discs is an unknot.

## Main results

* `Canon.ThinPosition.exists_thinner_or_isUnknotInSphere`
* `Canon.ThinPosition.IsThin.isUnknotInSphere`
-/

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Canon.ThinPosition

/-- The width depends on the height alone. -/
lemma width_eq_of_height_eq {K K' : Knot} (h : height K' = height K) : width K' = width K := by
  simp only [width, critical, levelCount, h]

/-- A height equal to a generic one is generic, off the origin. -/
lemma HasGenericHeight.of_height_eq {K K' : Knot} (hK : HasGenericHeight K)
    (h : height K' = height K) (hne : ∀ t, K'.curve t ≠ 0) : HasGenericHeight K' := by
  refine ⟨hne, h ▸ hK.simple, ?_⟩
  have := hK.injOn
  simp only [critical] at this ⊢
  rwa [h]

/-- A height and its logarithmic radius have the same critical points. -/
lemma deriv_levelHeight_comp_eq_zero_iff {f : ℝ → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    deriv (fun u => levelHeight (f u)) t = 0 ↔ deriv f t = 0 := by
  rw [show (fun u => levelHeight (f u)) = levelHeight ∘ f from rfl,
    deriv_comp _ (hasDerivAt_levelHeight _).differentiableAt hf, mul_eq_zero,
    or_iff_right (deriv_levelHeight_pos _).ne']

/-- At a critical point the second derivative of the height vanishes with that of the logarithmic
radius. -/
lemma deriv_deriv_levelHeight_comp_ne_zero {f : ℝ → ℝ} {t : ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : deriv f t = 0) (h2 : deriv (deriv f) t ≠ 0) :
    deriv (deriv fun u => levelHeight (f u)) t ≠ 0 := by
  have hG : ContDiff ℝ ∞ (deriv levelHeight) := (contDiff_infty_iff_deriv.1 contDiff_levelHeight).2
  have hf' : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  have e : (deriv fun u => levelHeight (f u)) = fun u => deriv levelHeight (f u) * deriv f u :=
    funext fun u => deriv_comp u (hasDerivAt_levelHeight _).differentiableAt
      (hf.differentiable (by simp) u)
  rw [e]
  refine ne_of_eq_of_ne ((((hG.differentiable (by simp) _).comp t
    (hf.differentiable (by simp) t)).hasDerivAt.mul
      (hf'.differentiable (by simp) t).hasDerivAt).deriv) ?_
  rw [h0, mul_zero, zero_add]
  exact mul_ne_zero (deriv_levelHeight_pos _).ne' h2

/-- A high and a low disc at a regular level that meet at common ends at most make the knot
thinner, or show that it is an unknot. -/
theorem exists_thinner_or_isUnknotInSphere {K : Knot} {r : ℝ} (hK : HasGenericHeight K)
    (hr : ∀ t, height K t = r → deriv (height K) t ≠ 0) {D D' : LevelDisc K r} (hD : D.IsHigh)
    (hD' : D'.IsLow) (hDD : D.disc ∩ D'.disc ⊆ D.ends ∩ D'.ends) :
    (∃ K' : Knot, AreAmbientIsotopic K.1.sphereImage K'.1.sphereImage ∧ HasGenericHeight K' ∧
      width K' < width K) ∨ IsUnknotInSphere K.1.sphereImage := by
  obtain ⟨K₁, hiso, hheight, hne, E, E', hE, hE', hEE, R, c, y₀, δ, hc, hcp, hy, hδ, hcurve,
    hvert, htarget, htarget'⟩ := exists_straight_knot hK hr D D' hD hD' hDD
  by_cases hends : E.ends = E'.ends
  · exact Or.inr (AreAmbientIsotopic.trans (LevelDisc.isUnknotInSphere_of_ends_eq hEE hends)
      (AreAmbientIsotopic.symm hiso))
  have hK₁ : HasGenericHeight K₁ := hK.of_height_eq hheight hne
  have hr₁ : ∀ t, height K₁ t = r → deriv (height K₁) t ≠ 0 := hheight.symm ▸ hr
  rw [← width_eq_of_height_eq hheight]
  refine Or.inl ?_
  suffices h : ∃ K' : Knot, AreAmbientIsotopic K₁.1.sphereImage K'.1.sphereImage ∧
      HasGenericHeight K' ∧ width K' < width K₁ by
    obtain ⟨K', h1, h2, h3⟩ := h
    exact ⟨K', AreAmbientIsotopic.trans hiso h1, h2, h3⟩
  set L : ℝ → ℝ := fun t => Real.log ‖K.curve t‖
  have hL : ContDiff ℝ ∞ L :=
    (K.contDiff_curve.norm ℝ hK.curve_ne_zero).log fun t =>
      norm_ne_zero_iff.2 (hK.curve_ne_zero t)
  have hLp : Periodic L 1 := K.periodic_curve.comp fun x => Real.log ‖x‖
  have hht : ∀ t, height K₁ t = levelHeight (L t) := fun t => by
    show (toSphereThree (K₁.curve t)).1 3 = _
    rw [hcurve]
    exact height_chartMap R _
  have hlev : ∀ t, height K₁ t = r → L t = y₀ := fun t ht =>
    strictMono_levelHeight.injective (by rw [← hht, ht, hy])
  obtain ⟨a, b, hab, hb1, har, hbr, -, hEends, hEopen, hhigh', -⟩ := E.exists_rim
  obtain ⟨a₂, b₂, hab₂, hb₂, har₂, hbr₂, -, hEends₂, hEopen₂, -, hlow₂⟩ := E'.exists_rim
  have hhigh : ∀ t ∈ Ioo a b, y₀ < L t := fun t ht => strictMono_levelHeight.lt_iff_lt.1 (by
    rw [hy, ← hht]; exact hhigh' hE t ht)
  -- the low arc after the high one within a turn
  set k : ℤ := toIcoDiv one_pos a a₂
  set a' : ℝ := a₂ - k
  set b' : ℝ := b₂ - k
  have ha'mem : a' ∈ Ico a (a + 1) := by
    simpa [a', k] using sub_toIcoDiv_zsmul_mem_Ico one_pos a a₂
  have hshift : ∀ x : ℝ, sphereCurve K₁ (x - k) = sphereCurve K₁ x := fun x => by
    simpa using (periodic_sphereCurve K₁).sub_int_mul_eq k (x := x)
  have hhshift : ∀ x : ℝ, height K₁ (x - k) = height K₁ x := fun x =>
    congrArg (fun q : SphereThree => q.1 3) (hshift x)
  have hEopen' : E'.beta \ E'.ends = sphereCurve K₁ '' Ioo a' b' := by
    rw [hEopen₂, ← image_sub_const_Ioo (k : ℝ) a₂ b₂, image_image]
    exact image_congr fun x _ => (hshift x).symm
  have hEends' : E'.ends = {sphereCurve K₁ a', sphereCurve K₁ b'} := by
    rw [hEends₂, hshift, hshift]
  have hlow : ∀ t ∈ Ioo a' b', L t < y₀ := fun t ht => strictMono_levelHeight.lt_iff_lt.1 (by
    rw [hy, ← hht]
    have := hlow₂ hE' (t + k) ⟨by simp only [a'] at ht; linarith [ht.1],
      by simp only [b'] at ht; linarith [ht.2]⟩
    rwa [← hhshift (t + k), add_sub_cancel_right] at this)
  have ha : L a = y₀ := hlev a har
  have hb : L b = y₀ := hlev b hbr
  have ha' : L a' = y₀ := hlev a' ((hhshift a₂).trans har₂)
  have hb' : L b' = y₀ := hlev b' ((hhshift b₂).trans hbr₂)
  have hnz : ∀ t, L t = y₀ → deriv L t ≠ 0 := fun t ht =>
    (hvert t (show |L t - y₀| ≤ δ by simp [ht, hδ.le])).1
  obtain ⟨hda, hdb⟩ := deriv_signs_of_arc (hL.differentiable (by simp)) hab ha hb hhigh
    (hnz a ha) (hnz b hb)
  have hab' : a' < b' := by simp only [a', b']; linarith
  obtain ⟨hda', hdb'⟩ := deriv_signs_of_arc (L := fun t => -L t) (y₀ := -y₀)
    (hL.differentiable (by simp)).neg hab' (by simp [ha']) (by simp [hb'])
    (fun t ht => neg_lt_neg (hlow t ht)) (by simpa using hnz a' ha') (by simpa using hnz b' hb')
  simp only [deriv.fun_neg] at hda' hdb'
  have hba' : b ≤ a' := by
    by_contra! hlt
    rcases ha'mem.1.eq_or_lt with h | h
    · rw [← h] at hda'; linarith
    · exact (hhigh a' ⟨h, hlt⟩).ne' ha'
  have hb'a : b' ≤ a + 1 := by
    by_contra! hlt
    have := hlow (a + 1) ⟨ha'mem.2, hlt⟩
    rw [hLp a, ha] at this
    exact lt_irrefl _ this
  have hG := strictMono_levelHeight
  have hr12 : r ∈ Ioo (levelHeight (y₀ - δ)) (levelHeight (y₀ + δ)) := by
    rw [← hy]
    exact ⟨hG (by linarith), hG (by linarith)⟩
  have hband : ∀ u, height K₁ u ∈ Icc (levelHeight (y₀ - δ)) (levelHeight (y₀ + δ)) →
      deriv (height K₁) u ≠ 0 := fun u hu => by
    rw [hht, mem_Icc, hG.le_iff_le, hG.le_iff_le] at hu
    rw [funext hht, Ne, deriv_levelHeight_comp_eq_zero_iff (hL.differentiable (by simp) u)]
    exact (hvert u (show |L u - y₀| ≤ δ from abs_le.2 ⟨by linarith, by linarith⟩)).1
  have har' : height K₁ a' = r := (hhshift a₂).trans har₂
  have hbr' : height K₁ b' = r := (hhshift b₂).trans hbr₂
  have hhigh₁ := hhigh' hE
  have hlow₁ : ∀ t ∈ Ioo a' b', height K₁ t < r := fun t ht => by
    rw [hht, ← hy]; exact hG (hlow t ht)
  have hb1' : b' ≤ a' + 1 := by simp only [a', b']; linarith
  have hin₁ : ∀ W : Splice c L y₀ δ, ∀ t ∈ Ioo W.lo W.hi,
      levelHeight (W.profile t) ∈ Ioo (levelHeight (y₀ - δ)) (levelHeight (y₀ + δ)) :=
    fun W t ht => ⟨hG (by linarith [(abs_lt.1 (W.abs_profile t ht)).1]),
      hG (by linarith [(abs_lt.1 (W.abs_profile t ht)).2])⟩
  have hmono : ∀ W : Splice c L y₀ δ,
      (∀ t ∈ Ioo a b ∪ Ioo a' b', ∃ j : ℤ, t + j ∈ Ioo W.fst W.snd) → ∀ K' : Knot,
      AreAmbientIsotopic K₁.1.sphereImage K'.1.sphereImage → (∀ t, K'.curve t ≠ 0) →
      (∀ t ∈ Ioo W.lo W.hi, deriv W.profile t ≠ 0 ∧
        height K' =ᶠ[𝓝 t] fun u => levelHeight (W.profile u)) →
      (∀ t : ℝ, (∀ j : ℤ, t + j ∉ Ioo W.lo W.hi) → height K' =ᶠ[𝓝 t] height K₁) →
      ∃ K' : Knot, AreAmbientIsotopic K₁.1.sphereImage K'.1.sphereImage ∧
        HasGenericHeight K' ∧ width K' < width K₁ := by
    intro W hcov K' hiso' hne' hin hout
    obtain ⟨hgen, hw⟩ := width_lt_of_replaced_monotone (lo := W.lo) (hi := W.hi) hK₁ hne' hband
      (Ioo_subset_Icc_self hr12) hab hb1.le har hbr hhigh₁ hab' hb1' har' hbr' hlow₁
      (fun t ht => (hcov t ht).imp fun j hj =>
        ⟨W.lo_lt_fst.trans hj.1, hj.2.trans W.snd_lt_hi⟩) hout
      (fun t ht => (hin t ht).2.eq_of_nhds ▸ hin₁ W t ht) fun t ht => by
        rw [(hin t ht).2.deriv_eq, Ne,
          deriv_levelHeight_comp_eq_zero_iff (W.contDiff_profile.differentiable (by simp) t)]
        exact (hin t ht).1
    exact ⟨K', hiso', hgen, hw⟩
  rcases hba'.eq_or_lt with hbeq | hblt
  · rcases hb'a.eq_or_lt with h | h
    · exact absurd (by
        rw [hEends, hEends', ← hbeq, h, periodic_sphereCurve K₁ a, pair_comm]) hends
    · obtain ⟨W, hfst, hsnd, K', hiso', hne', hin, hout⟩ := exists_joined_knot hcurve hc hcp hL hLp
        hy hδ hvert hEE htarget htarget' (p := a) (q := b) (s := b') hab (by linarith) h ha hb hb'
        (mul_pos hda (by linarith)) hEopen hEends (by rw [hEopen', hbeq]) (by rw [hEends', hbeq])
      refine hmono W (fun t ht => ⟨0, ?_⟩) K' hiso' hne' hin hout
      simp only [Int.cast_zero, add_zero, hfst, hsnd]
      rcases ht with ht | ht
      · exact ⟨ht.1, by linarith [ht.2]⟩
      · exact ⟨by linarith [ht.1], ht.2⟩
  rcases hb'a.eq_or_lt with h | h
  · obtain ⟨W, hfst, hsnd, K', hiso', hne', hin, hout⟩ := exists_joined_knot hcurve hc hcp hL hLp
        hy hδ hvert (D := E') (D' := E) (by rwa [inter_comm, inter_comm E'.ends]) htarget' htarget
        (p := a') (q := a + 1) (s := b + 1) (ha'mem.2) (by linarith) (by linarith) ha'
        ((hLp a).trans ha) ((hLp b).trans hb)
        (mul_pos_of_neg_of_neg (by linarith) (by
          rw [show deriv L (b + 1) = deriv L b by
            rw [← deriv_comp_add_const]; exact congrArg (deriv · b) (funext hLp)]
          exact hdb))
        (by rw [hEopen', h]) (by rw [hEends', h])
        (by
          rw [hEopen, ← image_add_const_Ioo, image_image]
          exact image_congr fun x _ => (periodic_sphereCurve K₁ x).symm)
        (by rw [hEends, periodic_sphereCurve K₁ a, periodic_sphereCurve K₁ b])
    refine hmono W (fun t ht => ?_) K' hiso' hne' hin hout
    rw [hfst, hsnd]
    rcases ht with ht | ht
    · exact ⟨1, by push_cast; constructor <;> linarith [ht.1, ht.2, ha'mem.2]⟩
    · exact ⟨0, by simp only [Int.cast_zero, add_zero]; constructor <;> linarith [ht.1, ht.2]⟩
  · obtain ⟨W, W', hW, hW', hsep, K', hiso', hne', hin, hin', hout⟩ := exists_pair_knot hcurve hc
      hcp hL hLp hy hδ hvert hEE htarget htarget' hab hblt hab' h ha hb ha' hb' hhigh hlow hEopen
      hEends hEopen' hEends'
    obtain ⟨hfst, hsnd, hlo, -, -, -, hlt, m, hm, hm1, hm2, hm3⟩ := hW
    obtain ⟨hfst', hsnd', hlo', -, -, -, hlt', m', hm', hm1', hm2', hm3'⟩ := hW'
    have key : ∀ V : Splice c L y₀ δ, (∀ t ∈ Ioo V.lo V.hi,
        height K' =ᶠ[𝓝 t] fun u => levelHeight (V.profile u)) →
        (∃ m ∈ Ioo V.lo V.hi, deriv V.profile m = 0 ∧ deriv (deriv V.profile) m ≠ 0 ∧
          ∀ t ∈ Icc V.lo V.hi, t ≠ m → deriv V.profile t ≠ 0) →
        ∃ m ∈ Ioo V.lo V.hi, deriv (deriv (height K')) m ≠ 0 ∧
          ∀ t ∈ Ioo V.lo V.hi, deriv (height K') t = 0 → t = m := by
      rintro V hV ⟨m, hm, hm1, hm2, hm3⟩
      refine ⟨m, hm, ?_, fun t ht h => by_contra fun hne => ?_⟩
      · rw [(hV m hm).deriv.deriv_eq]
        exact deriv_deriv_levelHeight_comp_ne_zero V.contDiff_profile hm1 hm2
      · rw [(hV t ht).deriv_eq,
          deriv_levelHeight_comp_eq_zero_iff (V.contDiff_profile.differentiable (by simp) t)] at h
        exact hm3 t (Ioo_subset_Icc_self ht) hne h
    obtain ⟨hgen, hw⟩ := width_lt_of_replaced_pair (lo := W.lo) (hi := W.hi) (lo' := W'.lo)
      (hi' := W'.hi) hK₁ hne' hband hr12 hab hb1.le har hbr hhigh₁ hab' hb1' har' hbr' hlow₁
      (hfst ▸ W.lo_lt_fst) (hsnd ▸ W.snd_lt_hi.le) ((hht W.lo).trans (congrArg levelHeight hlo)).le
      (hfst' ▸ W'.lo_lt_fst) (hsnd' ▸ W'.snd_lt_hi.le)
        ((hht W'.lo).trans (congrArg levelHeight hlo')).ge
      (fun t ht j hj => hsep j t (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hj))
      (fun t ht => hout t (fun j => (ht j).1) fun j => (ht j).2)
      (fun t ht => by
        rw [(hin t ht).eq_of_nhds, ← hy]
        exact ⟨(hin₁ W t ht).1, hG (hlt t (Ioo_subset_Icc_self ht))⟩)
      (fun t ht => by
        rw [(hin' t ht).eq_of_nhds, ← hy]
        exact ⟨hG (hlt' t (Ioo_subset_Icc_self ht)), (hin₁ W' t ht).2⟩)
      (key W hin ⟨m, hm, hm1, hm2, hm3⟩) (key W' hin' ⟨m', hm', hm1', hm2', hm3'⟩)
    exact ⟨K', hiso', hgen, hw⟩

/-- A thin knot with a high and a low disc that meet at common ends at most is an unknot. -/
theorem IsThin.isUnknotInSphere {K : Knot} {r : ℝ} (hK : IsThin K)
    (hr : ∀ t, height K t = r → deriv (height K) t ≠ 0) {D D' : LevelDisc K r} (hD : D.IsHigh)
    (hD' : D'.IsLow) (hDD : D.disc ∩ D'.disc ⊆ D.ends ∩ D'.ends) :
    IsUnknotInSphere K.1.sphereImage :=
  (exists_thinner_or_isUnknotInSphere hK.generic hr hD hD' hDD).resolve_left
    fun ⟨K', h1, h2, h3⟩ => h3.not_ge (hK.width_le K' h1 h2)

end Canon.ThinPosition

end
