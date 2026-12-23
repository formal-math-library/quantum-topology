/-
Finitely many arcs from the origin of the plane are, near the origin, radii in suitable
coordinates.
-/
import Canon.Lemmas.MarkedSurface.GeneralPosition.Cone
import Canon.Lemmas.MarkedSurface.GeneralPosition.HalfCone
import Canon.Lemmas.MarkedSurface.Moves.ConeIsotopy
import Canon.MarkedSurface.CurveDiagram

/-!
# Germs of arcs at a point of the plane or of the half-plane

Finitely many continuous arcs of the plane which start at the origin and meet one another at the
origin only are, near the origin, the images of straight radii under a homeomorphism of the
plane which fixes the origin.  Each arc is cut at its first point on a small circle around the
origin, the cone lemma straightens the pieces in the disc, and the remainders are compact and
miss the origin.  In the closed upper half-plane the same holds for arcs which meet the real axis
at the origin only, by a homeomorphism which fixes the lower half-plane.

## Main results

* `MarkedSurface.exists_cutArcs`: the first pieces of the arcs in a small disc.
* `MarkedSurface.exists_homeomorph_germ_star`: the plane.
* `MarkedSurface.exists_homeomorph_germ_halfStar`: the half-plane.
-/

open Set Metric Topology

namespace MarkedSurface

variable {ι : Type*} [Finite ι] {γ : ι → ℝ → ℂ}

/-- **First hit of a circle.**  A path on the unit interval which starts at the origin and ends
off the closed disc of radius `r > 0` has a first parameter at which it is on the circle of
radius `r`. -/
theorem exists_first_norm_eq {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 1)) (h0 : g 0 = 0) {r : ℝ}
    (hr : 0 < r) (h1 : r < ‖g 1‖) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ‖g t‖ = r ∧ ∀ s ∈ Ico 0 t, ‖g s‖ < r := by
  have hn : ContinuousOn (fun s => ‖g s‖) (Icc 0 1) := hg.norm
  have hcompact : IsCompact (Icc (0 : ℝ) 1 ∩ (fun s => ‖g s‖) ⁻¹' Ici r) :=
    isCompact_Icc.of_isClosed_subset (hn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      inter_subset_left
  obtain ⟨t, ⟨ht, htr⟩, hmin⟩ := hcompact.exists_isLeast ⟨1, right_mem_Icc.2 zero_le_one, h1.le⟩
  have hbelow : ∀ s ∈ Ico 0 t, ‖g s‖ < r := fun s hs => not_le.1 fun hle =>
    absurd (hmin ⟨⟨hs.1, hs.2.le.trans ht.2⟩, hle⟩) (not_le.2 hs.2)
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h => by
    rw [mem_preimage, mem_Ici, ← h, h0, norm_zero] at htr
    exact absurd htr (not_le.2 hr)
  have heq : ‖g t‖ = r := by
    refine le_antisymm (not_lt.1 fun hlt => ?_) htr
    have hmem : r ∈ Ioo ‖g 0‖ ‖g t‖ := ⟨by rw [h0, norm_zero]; exact hr, hlt⟩
    obtain ⟨s, hs, hsr⟩ :=
      intermediate_value_Ioo ht.1 (hn.mono (Icc_subset_Icc le_rfl ht.2)) hmem
    exact absurd hsr (hbelow s ⟨hs.1.le, hs.2⟩).ne
  refine ⟨t, ⟨ht0, lt_of_le_of_ne ht.2 fun h => ?_⟩, heq, hbelow⟩
  rw [h] at heq
  exact h1.ne' heq

/-- **The first pieces of finitely many arcs in a small disc.**  Arcs from the origin which meet
one another in the origin only have, after a scaling by a factor `c > 0`, first pieces which are
arcs from the origin to different points of the unit circle and lie otherwise in the open unit
disc; near the origin they are all of the arcs. -/
theorem exists_cutArcs (hc : ∀ i, ContinuousOn (γ i) (Icc 0 1)) (h0 : ∀ i, γ i 0 = 0)
    (hinj : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      γ i s = γ j t → (i = j ∧ s = t) ∨ (s = 0 ∧ t = 0)) :
    ∃ (c : ℝ) (t₁ : ι → ℝ) (q : ι → ℂ), 0 < c ∧ (∀ i, t₁ i ∈ Ioo (0 : ℝ) 1) ∧
      (∀ i, ‖q i‖ = 1 ∧ q i = (c : ℂ) * γ i (t₁ i)) ∧ Function.Injective q ∧
      (∀ i, Jordan.IsArc ((fun s => (c : ℂ) * γ i s) '' Icc 0 (t₁ i)) 0 (q i)) ∧
      (∀ i, ∀ s ∈ Ico 0 (t₁ i), ‖(c : ℂ) * γ i s‖ < 1) ∧
      (∀ i j, i ≠ j → (fun s => (c : ℂ) * γ i s) '' Icc 0 (t₁ i) ∩
        (fun s => (c : ℂ) * γ j s) '' Icc 0 (t₁ j) = {0}) ∧
      ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ < δ →
        ((∃ i, z ∈ (fun s => (c : ℂ) * γ i s) '' Icc 0 1) ↔
          ∃ i, z ∈ (fun s => (c : ℂ) * γ i s) '' Icc 0 (t₁ i)) := by
  classical
  have := Fintype.ofFinite ι
  have hne : ∀ i, ∀ s ∈ Ioc (0 : ℝ) 1, γ i s ≠ 0 := fun i s hs h => by
    rcases hinj i i s (Ioc_subset_Icc_self hs) 0 (left_mem_Icc.2 zero_le_one) (h.trans (h0 i).symm)
      with ⟨-, h'⟩ | ⟨h', -⟩ <;> exact hs.1.ne' h'
  -- a radius below the far ends
  obtain ⟨r, hr, hrle⟩ : ∃ r : ℝ, 0 < r ∧ ∀ i, r < ‖γ i 1‖ := by
    rcases isEmpty_or_nonempty ι with he | hne'
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    obtain ⟨i₀, -, hi₀⟩ := (Finset.univ : Finset ι).exists_min_image (fun i => ‖γ i 1‖)
      Finset.univ_nonempty
    have hp : 0 < ‖γ i₀ 1‖ := norm_pos_iff.2 (hne i₀ 1 (right_mem_Ioc.2 zero_lt_one))
    exact ⟨‖γ i₀ 1‖ / 2, by linarith, fun i =>
      (half_lt_self hp).trans_le (hi₀ i (Finset.mem_univ i))⟩
  choose t₁ ht₁ hnorm hbelow using fun i => exists_first_norm_eq (hc i) (h0 i) hr (hrle i)
  have hr' : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (inv_pos.2 hr).ne'
  have hscale : ∀ z : ℂ, ‖((r⁻¹ : ℝ) : ℂ) * z‖ = r⁻¹ * ‖z‖ := fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hr).le]
  have hsub : ∀ i, Icc 0 (t₁ i) ⊆ Icc (0 : ℝ) 1 := fun i => Icc_subset_Icc le_rfl (ht₁ i).2.le
  have hself : ∀ i, InjOn (fun s => ((r⁻¹ : ℝ) : ℂ) * γ i s) (Icc 0 1) := fun i s hs t ht h => by
    rcases hinj i i s hs t ht (mul_left_cancel₀ hr' h) with ⟨-, h'⟩ | ⟨h', h''⟩
    · exact h'
    · exact h'.trans h''.symm
  -- the parts after the cuts are compact and miss the origin
  set R : Set ℂ := ⋃ i, (fun s => ((r⁻¹ : ℝ) : ℂ) * γ i s) '' Icc (t₁ i) 1 with hR
  have hRc : IsCompact R := isCompact_iUnion fun i =>
    isCompact_Icc.image_of_continuousOn
      ((continuousOn_const.mul (hc i)).mono (Icc_subset_Icc (ht₁ i).1.le le_rfl))
  have h0R : (0 : ℂ) ∉ R := by
    intro h
    obtain ⟨i, s, hs, hs0⟩ := mem_iUnion.1 h
    exact hne i s ⟨(ht₁ i).1.trans_le hs.1, hs.2⟩ ((mul_eq_zero.1 hs0).resolve_left hr')
  obtain ⟨δ, hδ, hδR⟩ : ∃ δ > 0, ball (0 : ℂ) δ ⊆ Rᶜ :=
    Metric.isOpen_iff.1 hRc.isClosed.isOpen_compl 0 h0R
  refine ⟨r⁻¹, t₁, fun i => ((r⁻¹ : ℝ) : ℂ) * γ i (t₁ i), inv_pos.2 hr, ht₁,
    fun i => ⟨?_, rfl⟩, ?_, fun i => ?_, fun i s hs => ?_, fun i j hij => ?_, min δ 1,
    ⟨lt_min hδ one_pos, min_le_right _ _⟩, fun z hz => ⟨?_, ?_⟩⟩
  · rw [hscale, hnorm, inv_mul_cancel₀ hr.ne']
  · intro i j hij
    rcases hinj i j _ (Ioo_subset_Icc_self (ht₁ i)) _ (Ioo_subset_Icc_self (ht₁ j))
      (mul_left_cancel₀ hr' hij) with ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h (ht₁ i).1.ne'
  · have h := Jordan.IsArc.of_Icc (ht₁ i).1 ((continuousOn_const.mul (hc i)).mono (hsub i))
      ((hself i).mono (hsub i))
    simpa [h0 i] using h
  · rw [hscale]
    calc r⁻¹ * ‖γ i s‖ < r⁻¹ * r := mul_lt_mul_of_pos_left (hbelow i s hs) (inv_pos.2 hr)
      _ = 1 := inv_mul_cancel₀ hr.ne'
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨s, hs, rfl⟩, t, ht, hst⟩
      rcases hinj j i t (hsub j ht) s (hsub i hs) (mul_left_cancel₀ hr' hst) with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h hij.symm
      · simp [h, h0 i]
    · rintro z rfl
      exact ⟨⟨0, left_mem_Icc.2 (ht₁ i).1.le, by simp [h0 i]⟩,
        ⟨0, left_mem_Icc.2 (ht₁ j).1.le, by simp [h0 j]⟩⟩
  · rintro ⟨i, s, hs, rfl⟩
    rcases le_total s (t₁ i) with h | h
    · exact ⟨i, s, ⟨hs.1, h⟩, rfl⟩
    · have hR' : ((r⁻¹ : ℝ) : ℂ) * γ i s ∈ R := mem_iUnion.2 ⟨i, s, ⟨h, hs.2⟩, rfl⟩
      exact absurd hR' (hδR (mem_ball_zero_iff.2 (hz.trans_le (min_le_left _ _))))
  · rintro ⟨i, s, hs, rfl⟩
    exact ⟨i, s, hsub i hs, rfl⟩

omit [Finite ι] in
/-- A homeomorphism of the plane which fixes the points off the open unit disc and maps the
segments from the origin to the points `q i` onto the sets `a i` turns, near the origin, the
union of the sets into the star on the directions `q i`. -/
theorem mem_iUnion_iff_symm_mem_star {q : ι → ℂ} {dirs : Finset ℂ}
    (hdirs : ∀ u, u ∈ dirs ↔ ∃ i, q i = u) (hq : ∀ i, ‖q i‖ = 1) {a : ι → Set ℂ} (H : ℂ ≃ₜ ℂ)
    (hH : ∀ z : ℂ, 1 ≤ ‖z‖ → H z = z) (hHa : ∀ i, H '' segment ℝ 0 (q i) = a i)
    {z : ℂ} (hz : ‖z‖ < 1) : (∃ i, z ∈ a i) ↔ H.symm z ∈ star dirs := by
  have hn : ∀ u ∈ dirs, ‖u‖ = 1 := fun u hu => by
    obtain ⟨i, rfl⟩ := (hdirs u).1 hu
    exact hq i
  have hb : H.symm z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (not_lt.1 fun h => by
    have h' := hH _ h.le
    rw [H.apply_symm_apply] at h'
    rw [← h'] at h
    linarith)
  constructor
  · rintro ⟨i, hi⟩
    rw [← hHa i] at hi
    obtain ⟨w, hw, rfl⟩ := hi
    rw [H.symm_apply_apply]
    exact segment_subset_star hn ((hdirs _).2 ⟨i, rfl⟩) hw
  · intro h
    have h' : H.symm z ∈ ⋃ u ∈ dirs, segment ℝ 0 u := star_inter_closedBall hn ▸ ⟨h, hb⟩
    obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.1 h'
    obtain ⟨i, rfl⟩ := (hdirs u).1 hu
    exact ⟨i, hHa i ▸ ⟨_, hzu, H.apply_symm_apply z⟩⟩

/-- **Germs of arcs at a point of the plane.**  Finitely many arcs from the origin which meet
one another in the origin only are, near the origin, a star after a change of coordinates which
fixes the origin. -/
theorem exists_homeomorph_germ_star (hc : ∀ i, ContinuousOn (γ i) (Icc 0 1))
    (h0 : ∀ i, γ i 0 = 0)
    (hinj : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      γ i s = γ j t → (i = j ∧ s = t) ∨ (s = 0 ∧ t = 0)) :
    ∃ (Φ : ℂ ≃ₜ ℂ) (dirs : Finset ℂ), Φ 0 = 0 ∧ (∀ u ∈ dirs, ‖u‖ = 1) ∧
      (Nonempty ι → dirs.Nonempty) ∧
      ∃ δ > 0, ∀ z : ℂ, ‖z‖ < δ → ((∃ i, z ∈ γ i '' Icc 0 1) ↔ Φ z ∈ star dirs) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨c, t₁, q, hc0, ht₁, hq, hqinj, harc, hball, hdisj, δ, hδ, hnear⟩ :=
    exists_cutArcs hc h0 hinj
  have hsub : ∀ i, (fun s => (c : ℂ) * γ i s) '' Icc 0 (t₁ i) ⊆ ball 0 1 ∪ {q i} := by
    rintro i _ ⟨s, hs, rfl⟩
    rcases hs.2.lt_or_eq with h | h
    · exact Or.inl (mem_ball_zero_iff.2 (hball i s ⟨hs.1, h⟩))
    · exact Or.inr (by simp [h, (hq i).2])
  obtain ⟨H, hH, hH0, hHa⟩ :=
    exists_homeomorph_cone q (fun i => (hq i).1) hqinj _ harc hsub hdisj
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc0.ne'
  refine ⟨(Homeomorph.mulLeft₀ (c : ℂ) hc').trans H.symm, Finset.univ.image q, ?_,
    fun u hu => ?_, fun h => Finset.univ_nonempty.image q, δ / c, div_pos hδ.1 hc0,
    fun z hz => ?_⟩
  · show H.symm ((c : ℂ) * 0) = 0
    rw [mul_zero, H.symm_apply_eq, hH0]
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
    exact (hq i).1
  · have hcz : ‖(c : ℂ) * z‖ < δ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
      rwa [lt_div_iff₀ hc0, mul_comm] at hz
    have key := (hnear _ hcz).trans (mem_iUnion_iff_symm_mem_star
      (dirs := Finset.univ.image q) (fun u => by simp) (fun i => (hq i).1) H hH hHa
      (hcz.trans_le hδ.2))
    refine Iff.trans ⟨?_, ?_⟩ key
    · rintro ⟨i, s, hs, rfl⟩
      exact ⟨i, s, hs, rfl⟩
    · rintro ⟨i, s, hs, h⟩
      exact ⟨i, s, hs, mul_left_cancel₀ hc' h⟩

/-- **Germs of arcs at a point of the edge of the half-plane.**  Finitely many arcs from the
origin which meet one another and the closed lower half-plane in the origin only are, near the
origin, a star on directions of the upper half-plane, after a change of coordinates which fixes
the origin and maps the closed upper half-plane onto itself. -/
theorem exists_homeomorph_germ_halfStar (hc : ∀ i, ContinuousOn (γ i) (Icc 0 1))
    (h0 : ∀ i, γ i 0 = 0) (him : ∀ i, ∀ t ∈ Ioc (0 : ℝ) 1, 0 < (γ i t).im)
    (hinj : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      γ i s = γ j t → (i = j ∧ s = t) ∨ (s = 0 ∧ t = 0)) :
    ∃ (Φ : ℂ ≃ₜ ℂ) (dirs : Finset ℂ), Φ 0 = 0 ∧ (∀ z, 0 ≤ (Φ z).im ↔ 0 ≤ z.im) ∧
      (∀ u ∈ dirs, ‖u‖ = 1) ∧ (∀ u ∈ dirs, 0 < u.im) ∧ (Nonempty ι → dirs.Nonempty) ∧
      ∃ δ > 0, ∀ z : ℂ, ‖z‖ < δ → ((∃ i, z ∈ γ i '' Icc 0 1) ↔ Φ z ∈ star dirs) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨c, t₁, q, hc0, ht₁, hq, hqinj, harc, hball, hdisj, δ, hδ, hnear⟩ :=
    exists_cutArcs hc h0 hinj
  have himc : ∀ i, ∀ s ∈ Ioc 0 (t₁ i), 0 < ((c : ℂ) * γ i s).im := fun i s hs => by
    rw [Complex.im_ofReal_mul]
    exact mul_pos hc0 (him i s ⟨hs.1, hs.2.trans (ht₁ i).2.le⟩)
  have hsub : ∀ i, (fun s => (c : ℂ) * γ i s) '' Icc 0 (t₁ i) ⊆
      {z | ‖z‖ < 1 ∧ 0 < z.im} ∪ {0, q i} := by
    rintro i _ ⟨s, hs, rfl⟩
    rcases hs.1.eq_or_lt with h | h
    · exact Or.inr (Or.inl (by simp [← h, h0 i]))
    rcases hs.2.lt_or_eq with h' | h'
    · exact Or.inl ⟨hball i s ⟨hs.1, h'⟩, himc i s ⟨h, hs.2⟩⟩
    · exact Or.inr (Or.inr (by simp [h', (hq i).2]))
  have hqim : ∀ i, 0 < (q i).im := fun i => by
    rw [(hq i).2]
    exact himc i _ ⟨(ht₁ i).1, le_rfl⟩
  obtain ⟨H, hH, hHa⟩ :=
    exists_homeomorph_halfCone q (fun i => (hq i).1) hqim hqinj _ harc hsub hdisj
  have hH' : ∀ z, z.im ≤ 0 → H.symm z = z := fun z hz => by
    rw [H.symm_apply_eq, hH z (Or.inr hz)]
  have hpos : ∀ (G : ℂ ≃ₜ ℂ), (∀ z, z.im ≤ 0 → G z = z) → ∀ z, 0 < z.im → 0 < (G z).im :=
    fun G hG z hz => not_le.1 fun h => hz.not_ge (by
      have h2 : G (G z) = G z := hG _ h
      rw [G.injective h2] at h
      exact h)
  have hHim : ∀ z, 0 ≤ (H.symm z).im ↔ 0 ≤ z.im := fun z => by
    rcases lt_trichotomy 0 z.im with h | h | h
    · exact iff_of_true (hpos _ hH' z h).le h.le
    · rw [hH' z h.symm.le]
    · rw [hH' z h.le]
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc0.ne'
  refine ⟨(Homeomorph.mulLeft₀ (c : ℂ) hc').trans H.symm, Finset.univ.image q, ?_, fun z => ?_,
    fun u hu => ?_, fun u hu => ?_, fun h => Finset.univ_nonempty.image q, δ / c,
    div_pos hδ.1 hc0, fun z hz => ?_⟩
  · show H.symm ((c : ℂ) * 0) = 0
    rw [mul_zero, hH' 0 le_rfl]
  · show 0 ≤ (H.symm ((c : ℂ) * z)).im ↔ _
    rw [hHim, Complex.im_ofReal_mul]
    exact mul_nonneg_iff_of_pos_left hc0
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
    exact (hq i).1
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
    exact hqim i
  · have hcz : ‖(c : ℂ) * z‖ < δ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
      rwa [lt_div_iff₀ hc0, mul_comm] at hz
    have key := (hnear _ hcz).trans (mem_iUnion_iff_symm_mem_star
      (dirs := Finset.univ.image q) (fun u => by simp) (fun i => (hq i).1) H
      (fun w hw => hH w (Or.inl hw)) hHa (hcz.trans_le hδ.2))
    refine Iff.trans ⟨?_, ?_⟩ key
    · rintro ⟨i, s, hs, rfl⟩
      exact ⟨i, s, hs, rfl⟩
    · rintro ⟨i, s, hs, h⟩
      exact ⟨i, s, hs, mul_left_cancel₀ hc' h⟩

end MarkedSurface
