/-
Straightening an arc that leaves the centre of a star in the plane, from the cone lemma.
-/
import Canon.Lemmas.MarkedSurface.GeneralPosition.HalfCone
import Canon.Lemmas.MarkedSurface.GeneralPosition.MarkedPlanar

/-!
# Straightening an arc at the centre of a star

Let `D` be a finite set of unit directions, and let `Γ` be an arc in the closed disc of radius
`R` about the origin, from the origin to a point `a` of the bounding circle, that meets the
circle only in `a` and the rays of `D` only in the origin.  The radii of the disc in the
directions of `D` together with `Γ` form a cone of arcs, and the cone lemma
(`MarkedSurface.exists_homeomorph_cone`), rescaled to the radius `R`, gives a homeomorphism of
the plane, the identity off the open disc, that maps each of the radii onto itself and `Γ` onto
the radius from the origin to `a`.  If the directions of `D` and the arc point into the open
upper half-plane, the homeomorphism can be taken to fix the closed lower half-plane pointwise.

* `Jordan.IsArc.exists_first_exit`: the part of an arc from the origin up to its first point on
  a circle about the origin.
* `MarkedSurface.exists_homeomorph_straighten`: straightening at a star.
* `MarkedSurface.exists_homeomorph_straighten_half`,
  `MarkedSurface.exists_homeomorph_straighten_halfPlane`: straightening at a star in the upper
  half-plane.
-/

open Set Metric Topology

namespace MarkedSurface

/-! ### Arcs from the origin -/

/-- An arc from the origin to a point at distance at least `R` contains an arc from the origin
to a point `a` at distance `R` that lies in the open disc of radius `R` apart from `a`, and
which is all of the arc near the origin. -/
theorem _root_.Jordan.IsArc.exists_first_exit {A : Set ℂ} {b : ℂ} (h : Jordan.IsArc A 0 b)
    {R : ℝ} (hR : 0 < R) (hb : R ≤ ‖b‖) :
    ∃ (A' : Set ℂ) (a : ℂ), A' ⊆ A ∧ Jordan.IsArc A' 0 a ∧ ‖a‖ = R ∧ A' ⊆ ball 0 R ∪ {a} ∧
      ∃ W : Set ℂ, IsOpen W ∧ (0 : ℂ) ∈ W ∧ A ∩ W ⊆ A' := by
  obtain ⟨γ, hγ, hinj, rfl, h0, rfl⟩ := h
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set s : Set ℝ := Icc 0 1 ∩ (fun t => ‖γ t‖) ⁻¹' Ici R with hs
  have hsc : IsClosed s :=
    (continuous_norm.comp_continuousOn hγ).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hsne : s.Nonempty := ⟨1, h11, hb⟩
  have hbdd : BddBelow s := ⟨0, fun t ht => ht.1.1⟩
  have ht₀s : sInf s ∈ s := hsc.csInf_mem hsne hbdd
  set t₀ := sInf s with ht₀
  have ht₀R : R ≤ ‖γ t₀‖ := ht₀s.2
  have ht₀pos : 0 < t₀ := by
    refine lt_of_le_of_ne ht₀s.1.1 fun h => ?_
    rw [← h, h0, norm_zero] at ht₀R
    linarith
  have hlt : ∀ t ∈ Ico 0 t₀, ‖γ t‖ < R := by
    intro t ht
    by_contra hge
    have hts : t ∈ s := ⟨⟨ht.1, ht.2.le.trans ht₀s.1.2⟩, not_lt.1 hge⟩
    exact absurd (csInf_le hbdd hts) (not_le.2 ht.2)
  have hsub : Icc 0 t₀ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl ht₀s.1.2
  have hnorm : ‖γ t₀‖ = R := by
    have hc : ContinuousOn (fun t => ‖γ t‖) (Icc 0 t₀) :=
      continuous_norm.comp_continuousOn (hγ.mono hsub)
    obtain ⟨t, ht, htR⟩ := intermediate_value_Icc ht₀pos.le hc
      (⟨by rw [h0, norm_zero]; exact hR.le, ht₀R⟩ : R ∈ Icc ‖γ 0‖ ‖γ t₀‖)
    rcases ht.2.eq_or_lt with h | h
    · rw [← h]
      exact htR
    · exact absurd htR (hlt t ⟨ht.1, h⟩).ne
  refine ⟨γ '' Icc 0 t₀, γ t₀, image_mono hsub, ?_, hnorm, ?_, (γ '' Icc t₀ 1)ᶜ, ?_, ?_, ?_⟩
  · have h := Jordan.IsArc.of_Icc ht₀pos (hγ.mono hsub) (hinj.mono hsub)
    rwa [h0] at h
  · rintro _ ⟨t, ht, rfl⟩
    rcases ht.2.eq_or_lt with h | h
    · right
      rw [h]
      rfl
    · left
      rw [mem_ball_zero_iff]
      exact hlt t ⟨ht.1, h⟩
  · exact (isCompact_Icc.image_of_continuousOn
      (hγ.mono (Icc_subset_Icc ht₀pos.le le_rfl))).isClosed.isOpen_compl
  · rintro ⟨t, ht, h⟩
    have h' := hinj ⟨ht₀pos.le.trans ht.1, ht.2⟩ h01 (h.trans h0.symm)
    linarith [ht.1]
  · rintro _ ⟨⟨t, ht, rfl⟩, hW⟩
    refine ⟨t, ⟨ht.1, ?_⟩, rfl⟩
    by_contra hlt'
    exact hW ⟨t, ⟨(not_le.1 hlt').le, ht.2⟩, rfl⟩

/-! ### Stars and radii -/

/-- The radius of the unit disc in a direction of a star lies on the star. -/
theorem mem_star_of_mem_segment {D : Finset ℂ} {u : ℂ} (hu : u ∈ D) {w : ℂ}
    (h : w ∈ segment ℝ 0 u) : w ∈ star D := by
  obtain ⟨s, hs0, -, rfl⟩ := HalfCone.mem_segment_zero.1 h
  exact ⟨u, hu, s, hs0, Complex.real_smul⟩

/-- A point of the open unit disc lies on a star with unit directions if and only if it lies on
the radius of the unit disc in one of the directions. -/
theorem mem_star_iff_exists_mem_segment {D : Finset ℂ} (hD : ∀ u ∈ D, ‖u‖ = 1) {w : ℂ}
    (hw : ‖w‖ < 1) : w ∈ star D ↔ ∃ u ∈ D, w ∈ segment ℝ 0 u := by
  constructor
  · rintro ⟨u, hu, t, ht, rfl⟩
    rw [norm_mul, hD u hu, mul_one, Complex.norm_real, Real.norm_of_nonneg ht] at hw
    exact ⟨u, hu, HalfCone.mem_segment_zero.2 ⟨t, ht, hw.le, Complex.real_smul⟩⟩
  · rintro ⟨u, hu, h⟩
    exact mem_star_of_mem_segment hu h

/-- In the open disc of radius `R`, the ray in the direction of a point `a` of the circle of
radius `R` is the radius from the origin to `a`. -/
theorem mem_star_singleton_iff_mem_segment {a : ℂ} {R : ℝ} (hR : 0 < R) (ha : ‖a‖ = R) {w : ℂ}
    (hw : ‖w‖ < R) : w ∈ star {R⁻¹ • a} ↔ w ∈ segment ℝ 0 a := by
  have hRi : 0 < R⁻¹ := inv_pos.2 hR
  rw [HalfCone.mem_segment_zero]
  constructor
  · rintro ⟨u, hu, t, ht, rfl⟩
    rw [Finset.mem_singleton] at hu
    subst hu
    rw [norm_mul, norm_smul, ha, Real.norm_of_nonneg hRi.le, inv_mul_cancel₀ hR.ne', mul_one,
      Complex.norm_real, Real.norm_of_nonneg ht] at hw
    refine ⟨t * R⁻¹, mul_nonneg ht hRi.le, ?_, ?_⟩
    · rw [← div_eq_mul_inv, div_le_one hR]
      exact hw.le
    · rw [mul_smul, Complex.real_smul]
  · rintro ⟨s, hs0, -, rfl⟩
    refine ⟨R⁻¹ • a, Finset.mem_singleton_self _, s * R, mul_nonneg hs0 hR.le, ?_⟩
    rw [← Complex.real_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hR.ne', mul_one]

/-! ### From the unit disc to the disc of radius `R` -/

/-- **Rescaling a cone homeomorphism.**  Let `H` be a homeomorphism of the plane that fixes the
origin and the points off the open unit disc, maps the radii of the unit disc in the directions
of `D` onto themselves, and the radius to `R⁻¹ • a` onto the arc `Γ` scaled by `R⁻¹`.  Then
`G z = R • H.symm (R⁻¹ • z)` is a homeomorphism of the plane that fixes the origin and the
points off the open disc of radius `R`, preserves the star of `D` in that disc, and maps `Γ`
onto the radius from the origin to `a`. -/
theorem exists_homeomorph_straighten_of_homeomorph {D : Finset ℂ} (hD : ∀ u ∈ D, ‖u‖ = 1)
    {R : ℝ} (hR : 0 < R) {Γ : Set ℂ} {a : ℂ} {H : ℂ ≃ₜ ℂ} (hH1 : ∀ z : ℂ, 1 ≤ ‖z‖ → H z = z)
    (hH0 : H 0 = 0) (hHD : ∀ u ∈ D, H '' segment ℝ 0 u = segment ℝ 0 u)
    (hHΓ : H '' segment ℝ 0 (R⁻¹ • a) = (fun z : ℂ => R⁻¹ • z) '' Γ) :
    ∃ G : ℂ ≃ₜ ℂ, (∀ z, G z = R • H.symm (R⁻¹ • z)) ∧ G 0 = 0 ∧ (∀ z, R ≤ ‖z‖ → G z = z) ∧
      (∀ z, ‖z‖ < R → (G z ∈ star D ↔ z ∈ star D)) ∧ ∀ z, G z ∈ segment ℝ 0 a ↔ z ∈ Γ := by
  have hR0 : R ≠ 0 := hR.ne'
  have hRi : 0 < R⁻¹ := inv_pos.2 hR
  -- the inverse of `H`
  have hS1 : ∀ z : ℂ, 1 ≤ ‖z‖ → H.symm z = z := fun z hz => by
    rw [H.symm_apply_eq, hH1 z hz]
  have hS0 : H.symm 0 = 0 := by rw [H.symm_apply_eq, hH0]
  have hSlt : ∀ z : ℂ, ‖z‖ < 1 → ‖H.symm z‖ < 1 := by
    intro z hz
    by_contra hge
    have h1 := hH1 _ (not_lt.1 hge)
    rw [H.apply_symm_apply] at h1
    rw [← h1] at hge
    exact hge hz
  have hSimg : ∀ {A B : Set ℂ}, H '' A = B → ∀ z, H.symm z ∈ A ↔ z ∈ B := by
    intro A B hAB z
    constructor
    · intro hz
      rw [← hAB]
      exact ⟨H.symm z, hz, H.apply_symm_apply z⟩
    · intro hz
      rw [← hAB] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      rwa [H.symm_apply_apply]
  have hnorm : ∀ z : ℂ, ‖R⁻¹ • z‖ = R⁻¹ * ‖z‖ := fun z => by
    rw [norm_smul, Real.norm_of_nonneg hRi.le]
  have hlt : ∀ z : ℂ, ‖z‖ < R → ‖R⁻¹ • z‖ < 1 := fun z hz => by
    rw [hnorm, inv_mul_lt_one₀ hR]
    exact hz
  refine ⟨(Homeomorph.smulOfNeZero R hR0).symm.trans (H.symm.trans (Homeomorph.smulOfNeZero R hR0)),
    fun z => ?_, ?_, fun z hz => ?_, fun z hz => ?_, fun z => ?_⟩
  · simp only [Homeomorph.trans_apply, Homeomorph.smulOfNeZero_symm_apply,
      Homeomorph.smulOfNeZero_apply]
  · simp only [Homeomorph.trans_apply, Homeomorph.smulOfNeZero_symm_apply,
      Homeomorph.smulOfNeZero_apply, smul_zero, hS0]
  · have h1 : 1 ≤ ‖R⁻¹ • z‖ := by
      rw [hnorm, ← div_eq_inv_mul, le_div_iff₀ hR, one_mul]
      exact hz
    simp only [Homeomorph.trans_apply, Homeomorph.smulOfNeZero_symm_apply,
      Homeomorph.smulOfNeZero_apply, hS1 _ h1, smul_smul, mul_inv_cancel₀ hR0, one_smul]
  · show R • H.symm (R⁻¹ • z) ∈ star D ↔ z ∈ star D
    rw [smul_mem_star_iff hR, mem_star_iff_exists_mem_segment hD (hSlt _ (hlt z hz)),
      ← smul_mem_star_iff (z := z) hRi, mem_star_iff_exists_mem_segment hD (hlt z hz)]
    exact exists_congr fun u => and_congr_right fun hu => hSimg (hHD u hu) _
  · show R • H.symm (R⁻¹ • z) ∈ segment ℝ 0 a ↔ z ∈ Γ
    have h1 : R • H.symm (R⁻¹ • z) ∈ segment ℝ 0 a ↔
        H.symm (R⁻¹ • z) ∈ segment ℝ 0 (R⁻¹ • a) := by
      rw [HalfCone.mem_segment_zero, HalfCone.mem_segment_zero]
      refine exists_congr fun s => and_congr_right fun _ => and_congr_right fun _ => ?_
      constructor
      · intro h
        rw [smul_comm, h, smul_smul, inv_mul_cancel₀ hR0, one_smul]
      · intro h
        rw [← h, smul_comm s, smul_smul, mul_inv_cancel₀ hR0, one_smul]
    rw [h1, hSimg hHΓ]
    constructor
    · rintro ⟨w, hw, h⟩
      have h2 : w = z := smul_right_injective ℂ hRi.ne' h
      rwa [← h2]
    · intro hz
      exact ⟨z, hz, rfl⟩

/-! ### The cone of the radii and the arc -/

/-- The radii of the unit disc in the directions of `D`, together with the arc `Γ` scaled to the
unit disc, form a cone of arcs, indexed by `Option D` with the arc at `none`. -/
private theorem exists_cone {D : Finset ℂ} (hD : ∀ u ∈ D, ‖u‖ = 1) {R : ℝ} (hR : 0 < R)
    {Γ : Set ℂ} {a : ℂ} (hΓ : Jordan.IsArc Γ 0 a) (ha : ‖a‖ = R) (hΓR : Γ ⊆ ball 0 R ∪ {a})
    (hΓD : Γ ∩ star D ⊆ {0}) :
    ∃ (q : Option D → ℂ) (b : Option D → Set ℂ), q none = R⁻¹ • a ∧ (∀ u : D, q (some u) = u) ∧
      b none = (fun z : ℂ => R⁻¹ • z) '' Γ ∧ (∀ u : D, b (some u) = segment ℝ 0 (u : ℂ)) ∧
      (∀ j, ‖q j‖ = 1) ∧ Function.Injective q ∧ (∀ j, Jordan.IsArc (b j) 0 (q j)) ∧
      (∀ j, b j ⊆ ball 0 1 ∪ {q j}) ∧ ∀ i j, i ≠ j → b i ∩ b j = {0} := by
  have hRi : 0 < R⁻¹ := inv_pos.2 hR
  have ha0 : a ≠ 0 := fun h => by
    rw [h, norm_zero] at ha
    exact hR.ne ha
  have hqa : ‖R⁻¹ • a‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg hRi.le, ha, inv_mul_cancel₀ hR.ne']
  have hu0 : ∀ u : D, (u : ℂ) ≠ 0 := fun u h => by
    have h1 := hD u u.2
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  -- the scaled arc meets the radii in the origin only
  have hmeet : ∀ u : D, (fun z : ℂ => R⁻¹ • z) '' Γ ∩ segment ℝ 0 (u : ℂ) = {0} := by
    intro u
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨z, hz, rfl⟩, hzu⟩
      have h2 : z = 0 :=
        hΓD ⟨hz, (smul_mem_star_iff hRi).1 (mem_star_of_mem_segment u.2 hzu)⟩
      show R⁻¹ • z = 0
      rw [h2, smul_zero]
    · rintro _ rfl
      exact ⟨⟨0, hΓ.left_mem, smul_zero _⟩, left_mem_segment ℝ 0 _⟩
  have hav : ∀ v : D, R⁻¹ • a ≠ (v : ℂ) := by
    intro v h
    have h1 : R⁻¹ • a ∈ star D := h ▸ mem_star_of_mem_segment v.2 (right_mem_segment ℝ 0 _)
    exact ha0 (hΓD ⟨hΓ.right_mem, (smul_mem_star_iff hRi).1 h1⟩)
  refine ⟨fun o => o.elim (R⁻¹ • a) fun u => (u : ℂ),
    fun o => o.elim ((fun z : ℂ => R⁻¹ • z) '' Γ) fun u => segment ℝ 0 (u : ℂ),
    rfl, fun _ => rfl, rfl, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | u)
    · exact hqa
    · exact hD u u.2
  · rintro (_ | u) (_ | v) h
    · rfl
    · exact absurd h (hav v)
    · exact absurd h.symm (hav u)
    · exact congrArg some (Subtype.ext h)
  · rintro (_ | u)
    · have h : Jordan.IsArc ((fun z : ℂ => R⁻¹ • z) '' Γ) (R⁻¹ • (0 : ℂ)) (R⁻¹ • a) :=
        hΓ.image (f := fun z : ℂ => R⁻¹ • z) (continuous_const_smul _).continuousOn
          (smul_right_injective ℂ hRi.ne').injOn
      rw [smul_zero] at h
      exact h
    · exact HalfCone.isArc_segment_zero (hu0 u)
  · rintro (_ | u)
    · rintro _ ⟨z, hz, rfl⟩
      rcases hΓR hz with h | h
      · left
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hRi.le, inv_mul_lt_one₀ hR]
        exact mem_ball_zero_iff.1 h
      · right
        rw [h]
        rfl
    · exact segment_zero_subset (hD u u.2)
  · rintro (_ | u) (_ | v) hne
    · exact absurd rfl hne
    · exact hmeet v
    · rw [inter_comm]
      exact hmeet u
    · exact segment_zero_inter (hD u u.2) (hD v v.2) fun h => hne (congrArg some (Subtype.ext h))

/-! ### Straightening -/

/-- **Straightening an arc at the centre of a star.**  Let `D` be a finite set of unit
directions and `Γ` an arc in the closed disc of radius `R` from the origin to a point `a` of the
circle, which meets the circle only in `a` and the rays of `D` only in the origin.  Then a
homeomorphism of the plane that fixes the origin and the complement of the open disc, and
preserves the star of `D` in the disc, maps `Γ` onto the radius from the origin to `a`. -/
theorem exists_homeomorph_straighten {D : Finset ℂ} (hD : ∀ u ∈ D, ‖u‖ = 1) {R : ℝ} (hR : 0 < R)
    {Γ : Set ℂ} {a : ℂ} (hΓ : Jordan.IsArc Γ 0 a) (ha : ‖a‖ = R) (hΓR : Γ ⊆ ball 0 R ∪ {a})
    (hΓD : Γ ∩ star D ⊆ {0}) :
    ∃ G : ℂ ≃ₜ ℂ, G 0 = 0 ∧ (∀ z, R ≤ ‖z‖ → G z = z) ∧
      (∀ z, ‖z‖ < R → (G z ∈ star D ↔ z ∈ star D)) ∧ ∀ z, G z ∈ segment ℝ 0 a ↔ z ∈ Γ := by
  obtain ⟨q, b, hq0, hqu, hb0, hbu, hq, hinj, hb, hball, hd⟩ := exists_cone hD hR hΓ ha hΓR hΓD
  obtain ⟨H, hH1, hH0, hH⟩ := exists_homeomorph_cone q hq hinj b hb hball hd
  obtain ⟨G, -, hG0, hG1, hGD, hGΓ⟩ := exists_homeomorph_straighten_of_homeomorph hD hR hH1 hH0
    (fun u hu => by
      have h := hH (some ⟨u, hu⟩)
      rwa [hqu, hbu] at h)
    (by
      have h := hH none
      rwa [hq0, hb0] at h)
  exact ⟨G, hG0, hG1, hGD, hGΓ⟩

/-- **Straightening an arc at the centre of a star in the upper half-plane.**  Let `D` be a
finite set of unit directions of the open upper half-plane and `Γ` an arc in the closed disc of
radius `R` from the origin to a point `a` of the circle, which meets the circle only in `a` and
the rays of `D` only in the origin, and lies in the open upper half-plane apart from the origin.
Then a homeomorphism of the plane that fixes the complement of the open disc and the closed lower
half-plane pointwise, and preserves the star of `D` in the disc, maps `Γ` onto the radius from
the origin to `a`. -/
theorem exists_homeomorph_straighten_half {D : Finset ℂ} (hD : ∀ u ∈ D, ‖u‖ = 1)
    (hD' : ∀ u ∈ D, 0 < u.im) {R : ℝ} (hR : 0 < R) {Γ : Set ℂ} {a : ℂ}
    (hΓ : Jordan.IsArc Γ 0 a) (ha : ‖a‖ = R) (hΓR : Γ ⊆ ball 0 R ∪ {a})
    (hΓD : Γ ∩ star D ⊆ {0}) (hΓim : ∀ z ∈ Γ, z ≠ 0 → 0 < z.im) :
    ∃ G : ℂ ≃ₜ ℂ, (∀ z : ℂ, R ≤ ‖z‖ ∨ z.im ≤ 0 → G z = z) ∧
      (∀ z, ‖z‖ < R → (G z ∈ star D ↔ z ∈ star D)) ∧ ∀ z, G z ∈ segment ℝ 0 a ↔ z ∈ Γ := by
  have hRi : 0 < R⁻¹ := inv_pos.2 hR
  have ha0 : a ≠ 0 := fun h => by
    rw [h, norm_zero] at ha
    exact hR.ne ha
  obtain ⟨q, b, hq0, hqu, hb0, hbu, hq, hinj, hb, hball, hd⟩ := exists_cone hD hR hΓ ha hΓR hΓD
  have hq' : ∀ j, 0 < (q j).im := by
    rintro (_ | u)
    · rw [hq0, Complex.smul_im]
      exact mul_pos hRi (hΓim a hΓ.right_mem ha0)
    · rw [hqu]
      exact hD' u u.2
  have hball' : ∀ j, b j ⊆ {z | ‖z‖ < 1 ∧ 0 < z.im} ∪ {0, q j} := by
    rintro (_ | u)
    · rw [hb0, hq0]
      rintro _ ⟨z, hz, rfl⟩
      by_cases hz0 : z = 0
      · right
        left
        show R⁻¹ • z = 0
        rw [hz0, smul_zero]
      rcases hΓR hz with h | h
      · left
        refine ⟨?_, ?_⟩
        · rw [norm_smul, Real.norm_of_nonneg hRi.le, inv_mul_lt_one₀ hR]
          exact mem_ball_zero_iff.1 h
        · rw [Complex.smul_im]
          exact mul_pos hRi (hΓim z hz hz0)
      · right
        right
        rw [h]
        rfl
    · rw [hbu, hqu]
      intro z hz
      obtain ⟨s, hs0, hs1, rfl⟩ := HalfCone.mem_segment_zero.1 hz
      rcases hs0.eq_or_lt with h | h
      · right
        left
        rw [← h, zero_smul]
      rcases hs1.eq_or_lt with h' | h'
      · right
        right
        rw [h', one_smul]
        rfl
      · left
        refine ⟨?_, ?_⟩
        · rw [norm_smul, hD u u.2, mul_one, Real.norm_of_nonneg hs0]
          exact h'
        · rw [Complex.smul_im]
          exact mul_pos h (hD' u u.2)
  obtain ⟨H, hH1, hH⟩ := exists_homeomorph_halfCone_of_cone q hq hq' hinj b hb hball' hd
    fun q' hq' hinj' b' hb' hball'' hd' => exists_homeomorph_cone q' hq' hinj' b' hb' hball'' hd'
  obtain ⟨G, hG, -, hG1, hGD, hGΓ⟩ := exists_homeomorph_straighten_of_homeomorph hD hR
    (fun z hz => hH1 z (Or.inl hz)) (hH1 0 (Or.inr (by simp)))
    (fun u hu => by
      have h := hH (some ⟨u, hu⟩)
      rwa [hqu, hbu] at h)
    (by
      have h := hH none
      rwa [hq0, hb0] at h)
  refine ⟨G, ?_, hGD, hGΓ⟩
  rintro z (hz | hz)
  · exact hG1 z hz
  · have h1 : (R⁻¹ • z).im ≤ 0 := by
      rw [Complex.smul_im]
      exact mul_nonpos_of_nonneg_of_nonpos hRi.le hz
    have h2 : H.symm (R⁻¹ • z) = R⁻¹ • z := by
      rw [H.symm_apply_eq, hH1 _ (Or.inr h1)]
    rw [hG, h2, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]

/-- **Straightening an arc at the centre of a star in the closed upper half-plane.**  The
homeomorphism of `exists_homeomorph_straighten_half` maps the closed upper half-plane onto
itself; here it comes with its restriction to the half-plane. -/
theorem exists_homeomorph_straighten_halfPlane {D : Finset ℂ} (hD : ∀ u ∈ D, ‖u‖ = 1)
    (hD' : ∀ u ∈ D, 0 < u.im) {R : ℝ} (hR : 0 < R) {Γ : Set ℂ} {a : ℂ}
    (hΓ : Jordan.IsArc Γ 0 a) (ha : ‖a‖ = R) (hΓR : Γ ⊆ ball 0 R ∪ {a})
    (hΓD : Γ ∩ star D ⊆ {0}) (hΓim : ∀ z ∈ Γ, z ≠ 0 → 0 < z.im) :
    ∃ (G : ℂ ≃ₜ ℂ) (Gt : halfPlane ≃ₜ halfPlane), (∀ t, (Gt t : ℂ) = G t) ∧ G 0 = 0 ∧
      (∀ z, R ≤ ‖z‖ → G z = z) ∧ (∀ z, ‖z‖ < R → (G z ∈ star D ↔ z ∈ star D)) ∧
      ∀ z, G z ∈ segment ℝ 0 a ↔ z ∈ Γ := by
  obtain ⟨G, hGfix, hGD, hGΓ⟩ :=
    exists_homeomorph_straighten_half hD hD' hR hΓ ha hΓR hΓD hΓim
  have hGiff : ∀ z : ℂ, z ∈ halfPlane ↔ G z ∈ halfPlane := by
    intro z
    constructor
    · intro hz
      by_contra hGz
      have h1 : G (G z) = G z := hGfix _ (Or.inr (not_le.1 hGz).le)
      rw [G.injective h1] at hGz
      exact hGz hz
    · intro hGz
      by_contra hz
      rw [hGfix z (Or.inr (not_le.1 hz).le)] at hGz
      exact hz hGz
  exact ⟨G, G.subtype hGiff, fun _ => rfl, hGfix 0 (Or.inr (by simp)),
    fun z hz => hGfix z (Or.inl hz), hGD, hGΓ⟩

end MarkedSurface
