import Canon.Other.Proofs.Lemmas.Manifold.Isotopy
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Exchange.LevelCircle
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Exchange.RimArc
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Exchange.Slide

/-!
# A knot with two arcs slid into a level

When two level discs meet only in common ends, two slides carry the two arcs of the knot on their
rims to the arcs in the level. When both ends are common these make up the whole knot, which is
then a circle in the level, hence an unknot.

## Main results

* `Canon.ThinPosition.LevelDisc.areAmbientIsotopic_exchanged`
* `Canon.ThinPosition.LevelDisc.isUnknotInSphere_of_ends_eq`
-/

noncomputable section

open Set Function Topology

namespace Canon.ThinPosition

namespace LevelDisc

variable {K : Knot} {r : ℝ} (D D' : LevelDisc K r)

theorem alpha_subset_disc : D.alpha ⊆ D.disc := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, ⟨by simpa [abs_le] using hx, by simp⟩, rfl⟩

theorem ends_subset_alpha : D.ends ⊆ D.alpha := by
  rintro _ (rfl | rfl)
  · exact ⟨-1, by simp, by simp⟩
  · exact ⟨1, by simp, by simp⟩

theorem disc_inter_sphereImage : D.disc ∩ K.1.sphereImage = D.beta := D.inter_knot

theorem beta_subset_disc : D.beta ⊆ D.disc := image_mono fun _ h => ⟨h.1.le, h.2⟩

/-- Without the open arc on the rim the knot is closed. -/
theorem isClosed_sphereImage_sdiff : IsClosed (K.1.sphereImage \ (D.beta \ D.ends)) := by
  obtain ⟨a, b, hab, hb, -, -, -, -, hopen, -⟩ := D.exists_rim
  have hK : sphereCurve K '' Icc a (a + 1) = K.1.sphereImage :=
    ((periodic_sphereCurve K).image_Icc one_pos a).trans (range_sphereCurve K)
  have e : K.1.sphereImage \ (D.beta \ D.ends) =
      sphereCurve K '' Icc b (a + 1) ∪ {sphereCurve K a} := by
    rw [hopen, ← hK]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨t, ht, rfl⟩, hn⟩
      rcases ht.1.eq_or_lt with rfl | hat
      · exact Or.inr rfl
      · rcases le_or_gt b t with hbt | htb
        · exact Or.inl ⟨t, ⟨hbt, ht.2⟩, rfl⟩
        · exact absurd ⟨t, ⟨hat, htb⟩, rfl⟩ hn
    · rintro _ (⟨t, ht, rfl⟩ | rfl)
      · refine ⟨⟨t, ⟨hab.le.trans ht.1, ht.2⟩, rfl⟩, fun ⟨s, hs, hst⟩ => ?_⟩
        have := eq_of_sphereCurve_eq hst (abs_lt.2 ⟨by linarith [hs.1, ht.2], by
          linarith [hs.2, ht.1]⟩)
        linarith [hs.2, ht.1]
      · refine ⟨⟨a, left_mem_Icc.2 (by linarith), rfl⟩, fun ⟨s, hs, hst⟩ => ?_⟩
        have := eq_of_sphereCurve_eq hst (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
        linarith [hs.1]
  rw [e]
  exact (isCompact_Icc.image (continuous_sphereCurve K)).isClosed.union isClosed_singleton

theorem isClosed_alpha : IsClosed D.alpha :=
  (isCompact_Icc.image (D.isOpenEmbedding.continuous.comp
    (Complex.continuous_ofReal.prodMk continuous_const))).isClosed

theorem isClosed_disc : IsClosed D.disc := by
  refine (IsCompact.image ?_ (D.isOpenEmbedding.continuous.comp
    (continuous_id.prodMk continuous_const))).isClosed
  have : halfDisc = Metric.closedBall 0 1 ∩ {z | 0 ≤ z.im} := by
    ext z
    simp [halfDisc]
  rw [this]
  exact (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const Complex.continuous_im)

/-- An isotopy fixed on a closed set that meets the disc at the ends at most takes the arc of
the knot to the arc in the level. -/
theorem exists_slide_of_inter_subset {F : Set SphereThree} (hF : IsClosed F)
    (hFD : F ∩ D.disc ⊆ D.ends) :
    ∃ h : SphereThree ≃ₜ SphereThree, AreIsotopic (Homeomorph.refl _) h ∧ EqOn h id F ∧
      h '' D.beta = D.alpha := by
  obtain ⟨h, hiso, hfix, himg⟩ := exists_semicircle_slide D.isOpenEmbedding hF
    (hFD.trans (pair_comm _ _).subset)
  exact ⟨h, hiso, hfix, himg.trans (by rw [alpha, image_image])⟩

variable {D D'} (hDD : D.disc ∩ D'.disc ⊆ D.ends ∩ D'.ends)

include hDD in
/-- The end of the two slides. -/
theorem exists_exchange :
    ∃ h : SphereThree ≃ₜ SphereThree, AreIsotopic (Homeomorph.refl _) h ∧
      h '' K.1.sphereImage =
        (K.1.sphereImage \ ((D.beta \ D.ends) ∪ (D'.beta \ D'.ends))) ∪ D.alpha ∪ D'.alpha := by
  set X := K.1.sphereImage
  have hbK : D.beta ⊆ X := D.disc_inter_sphereImage.symm.subset.trans inter_subset_right
  have hbK' : D'.beta ⊆ X := D'.disc_inter_sphereImage.symm.subset.trans inter_subset_right
  have hmid : D'.beta ⊆ X \ (D.beta \ D.ends) := fun x hx => ⟨hbK' hx, fun hx' =>
    hx'.2 (hDD ⟨D.beta_subset_disc hx'.1, D'.beta_subset_disc hx⟩).1⟩
  -- the first slide
  obtain ⟨h, hiso, hfix, himg⟩ := D.exists_slide_of_inter_subset
    (D.isClosed_sphereImage_sdiff.union D'.isClosed_disc) (by
      rintro x ⟨hx | hx, hxD⟩
      · by_contra hne
        exact hx.2 ⟨D.disc_inter_sphereImage.subset ⟨hxD, hx.1⟩, hne⟩
      · exact (hDD ⟨hxD, hx⟩).1)
  -- the second slide
  obtain ⟨h', hiso', hfix', himg'⟩ := D'.exists_slide_of_inter_subset
    ((D.isClosed_sphereImage_sdiff.inter D'.isClosed_sphereImage_sdiff).union D.isClosed_alpha) (by
      rintro x ⟨⟨hx, hx'⟩ | hx, hxD⟩
      · by_contra hne
        exact hx'.2 ⟨D'.disc_inter_sphereImage.subset ⟨hxD, hx'.1⟩, hne⟩
      · exact (hDD ⟨D.alpha_subset_disc hx, hxD⟩).2)
  have hfX : h '' (X \ (D.beta \ D.ends)) = X \ (D.beta \ D.ends) :=
    (image_congr fun x hx => hfix (Or.inl hx)).trans (image_id _)
  have hfX' : h' '' ((X \ (D.beta \ D.ends)) ∩ (X \ (D'.beta \ D'.ends))) =
      (X \ (D.beta \ D.ends)) ∩ (X \ (D'.beta \ D'.ends)) :=
    (image_congr fun x hx => hfix' (Or.inl hx)).trans (image_id _)
  have hfa : h' '' D.alpha = D.alpha :=
    (image_congr fun x hx => hfix' (Or.inr hx)).trans (image_id _)
  have e₁ : X = (X \ (D.beta \ D.ends)) ∪ D.beta := by
    ext x
    exact ⟨fun hx => or_iff_not_imp_right.2 fun hn => ⟨hx, fun h => hn h.1⟩,
      fun hx => hx.elim (·.1) (hbK ·)⟩
  have e₂ : X \ (D.beta \ D.ends) =
      ((X \ (D.beta \ D.ends)) ∩ (X \ (D'.beta \ D'.ends))) ∪ D'.beta := by
    ext x
    exact ⟨fun hx => or_iff_not_imp_right.2 fun hn => ⟨hx, hx.1, fun h => hn h.1⟩,
      fun hx => hx.elim (·.1) (hmid ·)⟩
  refine ⟨h.trans h', hiso.trans_congr hiso', ?_⟩
  show (h' ∘ h) '' X = _
  rw [image_comp]
  conv_lhs => rw [e₁, image_union, hfX, himg, image_union, hfa]
  conv_lhs => rw [e₂, image_union, hfX', himg']
  rw [union_right_comm, ← sdiff_inter_sdiff]

include hDD in
/-- Two discs that meet only in common ends slide their two arcs of the knot into the level. -/
theorem areAmbientIsotopic_exchanged : AreAmbientIsotopic K.1.sphereImage
    ((K.1.sphereImage \ ((D.beta \ D.ends) ∪ (D'.beta \ D'.ends))) ∪ D.alpha ∪ D'.alpha) :=
  exists_exchange hDD

include hDD in
/-- Two discs with the same ends, meeting only there, show that the knot is an unknot. -/
theorem isUnknotInSphere_of_ends_eq (hE : D.ends = D'.ends) :
    IsUnknotInSphere K.1.sphereImage := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  obtain ⟨h, hiso, himg⟩ := exists_exchange hDD
  obtain ⟨a, b, hab, hb, har, hbr, -, hends, hopen, -⟩ := D.exists_rim
  obtain ⟨a', b', hab', hb', -, -, -, hends', hopen', -⟩ := D'.exists_rim
  have hper := periodic_sphereCurve K
  have hdisj : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a' b', sphereCurve K s ≠ sphereCurve K t :=
    fun s hs t ht he => by
      have h1 := hopen.symm.subset (mem_image_of_mem _ hs)
      have h2 := hopen'.symm.subset (mem_image_of_mem _ ht)
      rw [← he] at h2
      exact h1.2 (hDD ⟨D.beta_subset_disc h1.1, D'.beta_subset_disc h2.1⟩).1
  -- the ends of the second arc are those of the first, run the other way
  have hshift : ∀ n : ℤ, ∀ t, sphereCurve K (t + n) = sphereCurve K t := fun n t => by
    simpa using (hper.int_mul n) t
  have hmod : ∀ {s t}, sphereCurve K s = sphereCurve K t → ∃ n : ℤ, t = s + n := fun {s t} he => by
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1
      ((QuotientAddGroup.eq).1 (coe_eq_of_sphereCurve_eq he))
    exact ⟨n, by simp at hn; linarith⟩
  have ha' : sphereCurve K a' ∈ ({sphereCurve K a, sphereCurve K b} : Set SphereThree) := by
    rw [← hends, hE, hends']; exact Or.inl rfl
  have hb'' : sphereCurve K b' ∈ ({sphereCurve K a, sphereCurve K b} : Set SphereThree) := by
    rw [← hends, hE, hends']; exact Or.inr rfl
  have key : ∀ n : ℤ, a' ≠ a + n := fun n hn => by
    set s := (a + min b (b' - n)) / 2
    have hlt : a < min b (b' - n) := lt_min hab (by linarith)
    refine hdisj s ⟨by simp only [s]; linarith, by simp only [s]; linarith [min_le_left b (b' - n)]⟩
      (s + n) ⟨by simp only [s]; linarith, by simp only [s]; linarith [min_le_right b (b' - n)]⟩
      (hshift n s).symm
  obtain ⟨n, hn⟩ : ∃ n : ℤ, a' = b + n := by
    rcases ha' with h' | h'
    · obtain ⟨n, hn⟩ := hmod h'.symm
      exact absurd hn (key n)
    · exact hmod (h' : sphereCurve K a' = sphereCurve K b).symm
  have hb2 : b' = a + 1 + n := by
    rcases hb'' with h' | h'
    · obtain ⟨m, hm⟩ := hmod h'.symm
      have h1 : n < m := by exact_mod_cast (by linarith : (n : ℝ) < m)
      have h2 : m < n + 2 := by exact_mod_cast (by push_cast; linarith : (m : ℝ) < (n + 2 : ℤ))
      obtain rfl : m = n + 1 := by omega
      push_cast at hm
      linarith
    · obtain ⟨m, hm⟩ := hmod (h' : sphereCurve K b' = sphereCurve K b).symm
      have h1 : n < m := by exact_mod_cast (by linarith : (n : ℝ) < m)
      have h2 : m < n + 1 := by exact_mod_cast (by push_cast; linarith : (m : ℝ) < (n + 1 : ℤ))
      omega
  have hsub : K.1.sphereImage \ ((D.beta \ D.ends) ∪ (D'.beta \ D'.ends)) ⊆ D.ends := by
    rw [← range_sphereCurve K, ← hper.image_Icc one_pos a, hopen, hopen', hends]
    rintro _ ⟨⟨t, ht, rfl⟩, hn'⟩
    rcases lt_trichotomy t b with htb | rfl | htb
    · rcases ht.1.eq_or_lt with rfl | hat
      · exact Or.inl rfl
      · exact absurd (Or.inl ⟨t, ⟨hat, htb⟩, rfl⟩) hn'
    · exact Or.inr rfl
    · rcases ht.2.eq_or_lt with rfl | hlt
      · exact Or.inl (hper a)
      · exact absurd (Or.inr ⟨t + n, ⟨by linarith, by linarith⟩, hshift n t⟩) hn'
  have himg' : h '' K.1.sphereImage = D.alpha ∪ D'.alpha := by
    rw [himg, union_assoc, union_eq_right]
    exact hsub.trans (D.ends_subset_alpha.trans subset_union_left)
  -- the image is a circle in the level
  have hemb := isEmbedding_sphereCurve_lift K
  set φ := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  set γ : Circle → SphereThree := fun u => h (hper.lift (φ.symm u))
  have hγr : range γ = D.alpha ∪ D'.alpha := by
    rw [← himg', ← range_sphereCurve K]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      obtain ⟨t, ht⟩ : ∃ t : ℝ, (t : UnitAddCircle) = φ.symm u := QuotientAddGroup.mk_surjective _
      exact ⟨_, ⟨t, rfl⟩, by simp only [γ, ← ht, hper.lift_coe]⟩
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨φ (t : UnitAddCircle), by simp [γ]⟩
  have hlevel : ∀ u, (γ u).1 3 = r := fun u => by
    rcases hγr.subset (mem_range_self u) with ⟨x, hx, hxe⟩ | ⟨x, hx, hxe⟩
    · rw [← hxe]; exact D.height_diameter x hx
    · rw [← hxe]; exact D'.height_diameter x hx
  have hr1 : r < 1 := har ▸ lt_of_le_of_ne
    (by rw [height_eq]; exact sub_le_self _ (by positivity))
    (coe_toSphereThree_three_ne_one _)
  have hr0 : -1 < r := by
    by_contra! hle
    have hzero : ∀ t, height K t = r → K.curve t = 0 := fun t ht => by
      have h2 : (2 : ℝ) ≤ 2 / (‖K.curve t‖ ^ 2 + 1) := by
        rw [height_eq] at ht; linarith
      rw [le_div_iff₀ (by positivity)] at h2
      exact norm_eq_zero.1 (by nlinarith [norm_nonneg (K.curve t)])
    have := eq_of_sphereCurve_eq (K := K) (s := a) (t := b)
      (congrArg toSphereThree ((hzero a har).trans (hzero b hbr).symm))
      (abs_lt.2 ⟨by linarith, by linarith⟩)
    linarith
  have := isUnknotInSphere_range_of_height_eq
    (h.continuous.comp (hemb.continuous.comp φ.symm.continuous))
    (h.injective.comp (hemb.injective.comp φ.symm.injective)) hr0 hr1 hlevel
  exact AreAmbientIsotopic.trans this (hγr ▸ himg' ▸ AreAmbientIsotopic.symm ⟨h, hiso, rfl⟩)

end LevelDisc

end Canon.ThinPosition
