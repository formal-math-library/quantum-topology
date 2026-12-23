/-
Any two arc systems of the square are exchanged by a homeomorphism of the square that fixes its
boundary; the local move between the pictures of a resolved crossing.
-/
import Canon.Lemmas.MarkedSurface.TriangleSector
import Canon.Lemmas.MarkedSurface.SquareIsotopy
import Canon.Lemmas.MarkedSurface.PlanarImplant
import Canon.Lemmas.MarkedSurface.ResolutionCharts

/-!
# Straightening an arc system

The square `|re z| + |im z| ≤ 1` is the union of four triangles, one in each quadrant.
Straightening the arcs of an arc system triangle by triangle gives a homeomorphism of the square,
fixing the boundary pointwise, which carries one arc system onto another.  By the Alexander
trick it is isotopic to the identity, and the isotopy can be implanted through a chart: two
subsets of a space that are pictures of arc systems in a chart, with the same pair of arcs, are
ambient isotopic.

* `MarkedSurface.exists_homeomorph_diamond`: the homeomorphism of the square.
* `MarkedSurface.ambientIsotopic_implantPicture`: the local move.
-/

open Set Topology Complex

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-! ### The homeomorphism of the square -/

/-- The powers of `i` indexed by `Fin 4` are multiplicative in the index. -/
private theorem I_pow_fin_add (j d : Fin 4) :
    I ^ ((j + d : Fin 4) : ℕ) = I ^ (j : ℕ) * I ^ (d : ℕ) := by
  rw [Fin.val_add, ← Complex.I_pow_eq_pow_mod, pow_add]

/-- The radial profile through `(ρ, r)` and `(1, 1)` maps `[0, 1]` into itself. -/
private theorem radialProfile_mem_Icc {ρ r : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hr : 0 < r)
    (hr1 : r < 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Jordan.radialProfile ρ r 1 s ∈ Icc (0 : ℝ) 1 := by
  rcases le_total s ρ with h | h
  · exact Icc_subset_Icc_right hr1.le (radialProfile_mapsTo_left hρ hr ⟨hs.1, h⟩)
  · exact Icc_subset_Icc_left hr.le (radialProfile_mapsTo_right hρ hρ1 hr1 ⟨h, hs.2⟩)

/-- The radial profile through `(ρ, r)` and `(1, 1)` maps `[ρ, 1]` onto `[r, 1]`. -/
private theorem image_radialProfile_Icc {ρ r : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hr : 0 < r)
    (hr1 : r < 1) : Jordan.radialProfile ρ r 1 '' Icc ρ 1 = Icc r 1 :=
  Subset.antisymm (radialProfile_mapsTo_right hρ hρ1 hr1).image_subset
    fun y hy => ⟨Jordan.radialProfile r ρ 1 y, radialProfile_mapsTo_right hr hr1 hρ1 hy,
      Jordan.radialProfile_radialProfile hr hr1 hρ hρ1 y⟩

/-- Homeomorphisms of finitely many closed pieces which agree on the overlaps, and under which
a point of one piece is mapped into another piece only if it lies in it, glue to a homeomorphism
of the union of the pieces. -/
private theorem exists_homeomorph_of_glue {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {T : ι → Set X} (hT : ∀ i, IsClosed (T i)) {G : ι → X → X} (hc : ∀ i, ContinuousOn (G i) (T i))
    (hinj : ∀ i, InjOn (G i) (T i)) (himg : ∀ i, G i '' T i = T i)
    (hcompat : ∀ i j, ∀ z ∈ T i, z ∈ T j → G i z = G j z)
    (hpull : ∀ i j, ∀ z ∈ T j, G j z ∈ T i → z ∈ T i) :
    ∃ H : X → X, ContinuousOn H (⋃ i, T i) ∧ InjOn H (⋃ i, T i) ∧
      H '' (⋃ i, T i) = ⋃ i, T i ∧ ∀ i, EqOn H (G i) (T i) := by
  classical
  let H : X → X := fun z => if hz : ∃ i, z ∈ T i then G (Classical.choose hz) z else z
  have hH : ∀ i, EqOn H (G i) (T i) := by
    intro i z hz
    have hex : ∃ i, z ∈ T i := ⟨i, hz⟩
    simp only [H, dif_pos hex]
    exact hcompat _ _ z (Classical.choose_spec hex) hz
  refine ⟨H, ?_, ?_, ?_, hH⟩
  · exact (locallyFinite_of_finite T).continuousOn_iUnion hT fun i => (hc i).congr (hH i)
  · intro z hz z' hz' hzz'
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    obtain ⟨j, hj⟩ := mem_iUnion.1 hz'
    rw [hH i hi, hH j hj] at hzz'
    have h1 : G i z ∈ T i := himg i ▸ mem_image_of_mem _ hi
    have h2 : z' ∈ T i := hpull i j z' hj (hzz' ▸ h1)
    rw [hcompat j i z' hj h2] at hzz'
    exact hinj i hi h2 hzz'
  · rw [image_iUnion]
    exact iUnion_congr fun i => by rw [(hH i).image_eq, himg i]

/-- `exists_homeomorph_sector` carried over to the triangle with corners `0`, `u`, `u * i` by
the similarity `z ↦ u * z`. -/
private theorem exists_homeomorph_mul_sector {u : ℂ} (hu : u ≠ 0) {a b a' b' : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) (ha' : 0 < a') (ha1' : a' < 1)
    (hb' : 0 < b') (hb1' : b' < 1) {β β' : Set ℂ}
    (hβ : Jordan.IsArc β (a * u) (b * (u * I)))
    (hβs : β ⊆ (fun z => u * z) '' openSector ∪ {(a : ℂ) * u, (b : ℂ) * (u * I)})
    (hβ' : Jordan.IsArc β' (a' * u) (b' * (u * I)))
    (hβs' : β' ⊆ (fun z => u * z) '' openSector ∪ {(a' : ℂ) * u, (b' : ℂ) * (u * I)}) :
    ∃ G : ℂ → ℂ, ContinuousOn G ((fun z => u * z) '' sector) ∧
      InjOn G ((fun z => u * z) '' sector) ∧
      G '' ((fun z => u * z) '' sector) = (fun z => u * z) '' sector ∧
      (∀ w ∈ sector, w.re + w.im = 1 → G (u * w) = u * w) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, G (r * u) = (Jordan.radialProfile a a' 1 r : ℝ) * u) ∧
      (∀ r ∈ Icc (0 : ℝ) 1,
        G (r * (u * I)) = (Jordan.radialProfile b b' 1 r : ℝ) * (u * I)) ∧
      G '' β = β' := by
  have harc : ∀ {A : Set ℂ} {p q : ℂ}, Jordan.IsArc A p q →
      Jordan.IsArc ((fun z => u⁻¹ * z) '' A) (u⁻¹ * p) (u⁻¹ * q) := by
    rintro A p q ⟨γ, hγ, hinj, rfl, rfl, rfl⟩
    exact ⟨fun s => u⁻¹ * γ s, continuousOn_const.mul hγ,
      fun s hs s' hs' h => hinj hs hs' (mul_left_cancel₀ (inv_ne_zero hu) h),
      by rw [image_image], rfl, rfl⟩
  have hsub : ∀ {A : Set ℂ} {a b : ℝ},
      A ⊆ (fun z => u * z) '' openSector ∪ {(a : ℂ) * u, (b : ℂ) * (u * I)} →
      (fun z => u⁻¹ * z) '' A ⊆ openSector ∪ {(a : ℂ), (b : ℂ) * I} := by
    rintro A a b hA _ ⟨z, hz, rfl⟩
    rcases hA hz with ⟨w, hw, rfl⟩ | rfl | rfl
    · left
      simpa only [inv_mul_cancel_left₀ hu] using hw
    · right
      left
      field_simp
    · right
      right
      rw [mem_singleton_iff]
      field_simp
  have hea : ∀ a : ℝ, u⁻¹ * ((a : ℂ) * u) = a := fun a => by field_simp
  have heb : ∀ b : ℝ, u⁻¹ * ((b : ℂ) * (u * I)) = b * I := fun b => by field_simp
  have h1 := harc hβ
  have h1' := harc hβ'
  rw [hea, heb] at h1 h1'
  obtain ⟨H, hc, hinj, himg, hfix, h0, hI, hβH⟩ := exists_homeomorph_sector ha ha1 hb hb1 ha'
    ha1' hb' hb1' h1 (hsub hβs) h1' (hsub hβs')
  refine ⟨fun z => u * H (u⁻¹ * z), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine continuousOn_const.mul (hc.comp (continuous_const.mul continuous_id).continuousOn ?_)
    rintro _ ⟨w, hw, rfl⟩
    simpa only [inv_mul_cancel_left₀ hu] using hw
  · rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ heq
    simp only [inv_mul_cancel_left₀ hu] at heq
    rw [hinj hw hw' (mul_left_cancel₀ hu heq)]
  · ext z
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      simp only [inv_mul_cancel_left₀ hu]
      exact ⟨H w, himg ▸ mem_image_of_mem H hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      rw [← himg] at hw
      obtain ⟨x, hx, rfl⟩ := hw
      exact ⟨u * x, ⟨x, hx, rfl⟩, by simp only [inv_mul_cancel_left₀ hu]⟩
  · intro w hw hw1
    simp only [inv_mul_cancel_left₀ hu]
    rw [hfix w hw hw1]
  · intro r hr
    simp only [hea]
    rw [h0 r hr, mul_comm]
  · intro r hr
    simp only [heb]
    rw [hI r hr]
    ring
  · have h2 : (fun z => u * H (u⁻¹ * z)) '' β =
        (fun z => u * z) '' (H '' ((fun z => u⁻¹ * z) '' β)) := by
      simp only [image_image]
    rw [h2, hβH, image_image]
    simp only [mul_inv_cancel_left₀ hu, image_id']

/-- Two different quadrants of the square meet in a common half-axis, or in the origin only:
a common point is `r * i ^ k` where `k` is a half-axis of both quadrants, or `r = 0`. -/
private theorem exists_ray_of_mem_inter {j j' : Fin 4} (hjj' : j ≠ j') {z : ℂ}
    (hz : z ∈ (fun z => I ^ (j : ℕ) * z) '' sector)
    (hz' : z ∈ (fun z => I ^ (j' : ℕ) * z) '' sector) :
    ∃ (k : Fin 4) (r : ℝ), r ∈ Icc (0 : ℝ) 1 ∧ z = r * I ^ (k : ℕ) ∧
      (k = j ∨ k = j + 1 ∨ r = 0) ∧ (k = j' ∨ k = j' + 1 ∨ r = 0) := by
  obtain ⟨d, rfl⟩ : ∃ d, j' = j + d := ⟨j' - j, by abel⟩
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨w', hw', hww'⟩ := hz'
  simp only [I_pow_fin_add, mul_assoc] at hww'
  have hw2 : w = I ^ (d : ℕ) * w' := (mul_left_cancel₀ (pow_ne_zero _ I_ne_zero) hww').symm
  obtain rfl | rfl | rfl | rfl := (by decide : ∀ d : Fin 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) d
  · exact absurd (add_zero j).symm hjj'
  · have hre : w.re = -w'.im := by simp [hw2]
    have h0 : w.re = 0 := le_antisymm (by linarith [hw'.2.1]) hw.1
    have hw3 : w = (w.im : ℂ) * I := Complex.ext (by simpa using h0) (by simp)
    refine ⟨j + 1, w.im, ⟨hw.2.1, by linarith [hw.1, hw.2.2]⟩, ?_, Or.inr (Or.inl rfl),
      Or.inl rfl⟩
    rw [I_pow_fin_add_one, mul_left_comm, ← hw3]
  · have hre : w.re = -w'.re := by simp [hw2]
    have him : w.im = -w'.im := by simp [hw2]
    have hre0 : w.re = 0 := le_antisymm (by linarith [hw'.1]) hw.1
    have him0 : w.im = 0 := le_antisymm (by linarith [hw'.2.1]) hw.2.1
    have h0 : w = 0 := Complex.ext (by simpa using hre0) (by simpa using him0)
    exact ⟨j, 0, left_mem_Icc.2 zero_le_one, by simp [h0], Or.inl rfl, Or.inr (Or.inr rfl)⟩
  · have him : w.im = -w'.re := by simp [hw2, pow_succ]
    have h0 : w.im = 0 := le_antisymm (by linarith [hw'.1]) hw.2.1
    have hw3 : w = (w.re : ℂ) := Complex.ext (by simp) (by simpa using h0)
    refine ⟨j, w.re, ⟨hw.1, by linarith [hw.2.1, hw.2.2]⟩, ?_, Or.inl rfl,
      Or.inr (Or.inl ((by decide : ∀ j : Fin 4, j = j + 3 + 1) j))⟩
    rw [mul_comm, ← hw3]

/-- **Any two arc systems of the square are homeomorphic.**  For two arc systems `(t, β)` and
`(t', β')` there is a homeomorphism `H` of the closed square `|re z| + |im z| ≤ 1` which fixes
the boundary pointwise, maps the part of each half-axis beyond `t j * i ^ j` onto the part
beyond `t' j * i ^ j`, and each arc `β j` onto `β' j`. -/
theorem exists_homeomorph_diamond {t t' : Fin 4 → ℝ} {β β' : Fin 4 → Set ℂ}
    (h : IsArcSystem t β) (h' : IsArcSystem t' β') :
    ∃ H : ℂ → ℂ, ContinuousOn H (diamond 1) ∧ InjOn H (diamond 1) ∧
      H '' diamond 1 = diamond 1 ∧ (∀ z : ℂ, |z.re| + |z.im| = 1 → H z = z) ∧
      ∀ j : Fin 4, H '' segment ℝ ((t j : ℂ) * I ^ (j : ℕ)) (I ^ (j : ℕ)) =
          segment ℝ ((t' j : ℂ) * I ^ (j : ℕ)) (I ^ (j : ℕ)) ∧ H '' β j = β' j := by
  have hu : ∀ j : Fin 4, I ^ (j : ℕ) ≠ 0 := fun j => pow_ne_zero _ I_ne_zero
  -- the homeomorphisms of the four quadrants
  have hq : ∀ j : Fin 4, ∃ G : ℂ → ℂ,
      ContinuousOn G ((fun z => I ^ (j : ℕ) * z) '' sector) ∧
      InjOn G ((fun z => I ^ (j : ℕ) * z) '' sector) ∧
      G '' ((fun z => I ^ (j : ℕ) * z) '' sector) = (fun z => I ^ (j : ℕ) * z) '' sector ∧
      (∀ w ∈ sector, w.re + w.im = 1 → G (I ^ (j : ℕ) * w) = I ^ (j : ℕ) * w) ∧
      (∀ r ∈ Icc (0 : ℝ) 1,
        G (r * I ^ (j : ℕ)) = (Jordan.radialProfile (t j) (t' j) 1 r : ℝ) * I ^ (j : ℕ)) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, G (r * (I ^ (j : ℕ) * I)) =
        (Jordan.radialProfile (t (j + 1)) (t' (j + 1)) 1 r : ℝ) * (I ^ (j : ℕ) * I)) ∧
      G '' β j = β' j := fun j => by
    have hβ := h.isArc j
    have hβs := h.subset j
    have hβ' := h'.isArc j
    have hβs' := h'.subset j
    rw [I_pow_fin_add_one] at hβ hβs hβ' hβs'
    exact exists_homeomorph_mul_sector (hu j) (h.pos j) (h.lt_one j) (h.pos (j + 1))
      (h.lt_one (j + 1)) (h'.pos j) (h'.lt_one j) (h'.pos (j + 1)) (h'.lt_one (j + 1))
      hβ hβs hβ' hβs'
  choose G hGc hGinj hGimg hGfix hG0 hG1 hGβ using hq
  -- the points of the half-axes of a quadrant, and the origin, lie in the quadrant
  have hraymem : ∀ j k : Fin 4, ∀ r ∈ Icc (0 : ℝ) 1, (k = j ∨ k = j + 1 ∨ r = 0) →
      (r : ℂ) * I ^ (k : ℕ) ∈ (fun z => I ^ (j : ℕ) * z) '' sector := by
    rintro j k r hr (rfl | rfl | rfl)
    · exact ⟨r, ⟨by simpa using hr.1, by simp, by simpa using hr.2⟩, mul_comm _ _⟩
    · refine ⟨r * I, ⟨by simp, by simpa using hr.1, by simpa using hr.2⟩, ?_⟩
      rw [I_pow_fin_add_one]
      ring
    · exact ⟨0, ⟨by simp, by simp, by simp⟩, by simp⟩
  -- there the homeomorphism of the quadrant is given by the radial profile
  have hray : ∀ j k : Fin 4, ∀ r ∈ Icc (0 : ℝ) 1, (k = j ∨ k = j + 1 ∨ r = 0) →
      G j ((r : ℂ) * I ^ (k : ℕ)) =
        (Jordan.radialProfile (t k) (t' k) 1 r : ℝ) * I ^ (k : ℕ) := by
    rintro j k r hr (rfl | rfl | rfl)
    · exact hG0 k r hr
    · rw [I_pow_fin_add_one]
      exact hG1 j r hr
    · have h00 := hG0 j 0 (left_mem_Icc.2 zero_le_one)
      rw [radialProfile_zero (h.pos j)] at h00
      simp only [ofReal_zero, zero_mul] at h00
      rw [radialProfile_zero (h.pos k)]
      simpa only [ofReal_zero, zero_mul] using h00
  have hcompat : ∀ i j : Fin 4, ∀ z ∈ (fun z => I ^ (i : ℕ) * z) '' sector,
      z ∈ (fun z => I ^ (j : ℕ) * z) '' sector → G i z = G j z := by
    intro i j z hzi hzj
    rcases eq_or_ne i j with rfl | hij
    · rfl
    obtain ⟨k, r, hr, rfl, hki, hkj⟩ := exists_ray_of_mem_inter hij hzi hzj
    rw [hray i k r hr hki, hray j k r hr hkj]
  have hpull : ∀ i j : Fin 4, ∀ z ∈ (fun z => I ^ (j : ℕ) * z) '' sector,
      G j z ∈ (fun z => I ^ (i : ℕ) * z) '' sector →
        z ∈ (fun z => I ^ (i : ℕ) * z) '' sector := by
    intro i j z hzj hGz
    rcases eq_or_ne i j with rfl | hij
    · exact hzj
    have hGzj : G j z ∈ (fun z => I ^ (j : ℕ) * z) '' sector :=
      hGimg j ▸ mem_image_of_mem _ hzj
    obtain ⟨k, r, hr, hzr, hki, hkj⟩ := exists_ray_of_mem_inter hij hGz hGzj
    have hr' : Jordan.radialProfile (t' k) (t k) 1 r ∈ Icc (0 : ℝ) 1 :=
      radialProfile_mem_Icc (h'.pos k) (h'.lt_one k) (h.pos k) (h.lt_one k) hr
    have hr0 : r = 0 → Jordan.radialProfile (t' k) (t k) 1 r = 0 := fun h0 => by
      rw [h0, radialProfile_zero (h'.pos k)]
    have hki' := hki.imp_right (Or.imp_right hr0)
    have hkj' := hkj.imp_right (Or.imp_right hr0)
    have hz : z = (Jordan.radialProfile (t' k) (t k) 1 r : ℝ) * I ^ (k : ℕ) := by
      refine hGinj j hzj (hraymem j k _ hr' hkj') ?_
      rw [hray j k _ hr' hkj',
        Jordan.radialProfile_radialProfile (h'.pos k) (h'.lt_one k) (h.pos k) (h.lt_one k), hzr]
    rw [hz]
    exact hraymem i k _ hr' hki'
  obtain ⟨H, hHc, hHinj, hHimg, hH⟩ := exists_homeomorph_of_glue
    (T := fun j : Fin 4 => (fun z => I ^ (j : ℕ) * z) '' sector)
    (fun j => (Homeomorph.mulLeft₀ _ (hu j)).isClosed_image.2 isClosed_sector) hGc hGinj
    hGimg hcompat hpull
  -- the four quadrants cover the square
  have hcover : (⋃ j : Fin 4, (fun z => I ^ (j : ℕ) * z) '' sector) = diamond 1 := by
    refine Subset.antisymm (iUnion_subset ?_) fun z hz => ?_
    · rintro j _ ⟨w, hw, rfl⟩
      show |(I ^ (j : ℕ) * w).re| + |(I ^ (j : ℕ) * w).im| ≤ 1
      rw [abs_re_add_abs_im_I_pow_mul, abs_of_nonneg hw.1, abs_of_nonneg hw.2.1]
      exact hw.2.2
    · have hz1 : |z.re| + |z.im| ≤ 1 := hz
      rcases le_total 0 z.re with hre | hre <;> rcases le_total 0 z.im with him | him
      · rw [abs_of_nonneg hre, abs_of_nonneg him] at hz1
        exact mem_iUnion.2 ⟨0, z, ⟨hre, him, hz1⟩, by simp⟩
      · rw [abs_of_nonneg hre, abs_of_nonpos him] at hz1
        refine mem_iUnion.2 ⟨3, I * z, ⟨by simpa using him, by simpa using hre, ?_⟩, ?_⟩
        · rw [I_mul_re, I_mul_im]
          linarith
        · simp [pow_succ, ← mul_assoc]
      · rw [abs_of_nonpos hre, abs_of_nonneg him] at hz1
        refine mem_iUnion.2 ⟨1, -(I * z), ⟨by simpa using him, by simpa using hre, ?_⟩, ?_⟩
        · rw [neg_re, neg_im, I_mul_re, I_mul_im]
          linarith
        · simp [← mul_assoc]
      · rw [abs_of_nonpos hre, abs_of_nonpos him] at hz1
        refine mem_iUnion.2 ⟨2, -z, ⟨by simpa using hre, by simpa using him, ?_⟩, ?_⟩
        · rw [neg_re, neg_im]
          linarith
        · simp
  rw [hcover] at hHc hHinj hHimg
  refine ⟨H, hHc, hHinj, hHimg, fun z hz => ?_, fun j => ⟨?_, ?_⟩⟩
  · have hzd : z ∈ ⋃ j : Fin 4, (fun z => I ^ (j : ℕ) * z) '' sector := by
      rw [hcover]
      exact hz.le
    obtain ⟨j, hj⟩ := mem_iUnion.1 hzd
    rw [hH j hj]
    obtain ⟨w, hw, rfl⟩ := hj
    refine hGfix j w hw ?_
    rw [abs_re_add_abs_im_I_pow_mul, abs_of_nonneg hw.1, abs_of_nonneg hw.2.1] at hz
    exact hz
  · rw [segment_ofReal_mul_self (h.lt_one j).le, segment_ofReal_mul_self (h'.lt_one j).le,
      ← image_radialProfile_Icc (h.pos j) (h.lt_one j) (h'.pos j) (h'.lt_one j), image_image,
      image_image]
    refine image_congr fun r hr => ?_
    have hr01 : r ∈ Icc (0 : ℝ) 1 := ⟨(h.pos j).le.trans hr.1, hr.2⟩
    rw [hH j (hraymem j j r hr01 (Or.inl rfl)), hray j j r hr01 (Or.inl rfl)]
  · have hsub : β j ⊆ (fun z => I ^ (j : ℕ) * z) '' sector := by
      intro z hz
      rcases h.subset j hz with ⟨w, hw, rfl⟩ | rfl | rfl
      · exact ⟨w, ⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩, rfl⟩
      · exact hraymem j j (t j) ⟨(h.pos j).le, (h.lt_one j).le⟩ (Or.inl rfl)
      · exact hraymem j (j + 1) (t (j + 1)) ⟨(h.pos _).le, (h.lt_one _).le⟩
          (Or.inr (Or.inl rfl))
    rw [((hH j).mono hsub).image_eq, hGβ j]

/-! ### The local move -/

/-- The picture of an arc system lies in the square `|re z| + |im z| ≤ 1`. -/
theorem IsArcSystem.picture_subset_diamond {t : Fin 4 → ℝ} {β : Fin 4 → Set ℂ}
    (h : IsArcSystem t β) (s : Fin 4) : picture t β s ⊆ diamond 1 := by
  have hpt : ∀ j : Fin 4, (t j : ℂ) * I ^ (j : ℕ) ∈ diamond 1 := fun j =>
    ofReal_mul_I_pow_mem_diamond (by rw [abs_of_pos (h.pos j)]; exact (h.lt_one j).le) _
  have hβ : ∀ j : Fin 4, β j ⊆ diamond 1 := by
    intro j z hz
    rcases h.subset j hz with ⟨w, hw, rfl⟩ | hz'
    · obtain ⟨hw1, hw2, hw3⟩ := hw
      change |(I ^ (j : ℕ) * w).re| + |(I ^ (j : ℕ) * w).im| ≤ 1
      rw [abs_re_add_abs_im_I_pow_mul, abs_of_pos hw1, abs_of_pos hw2]
      exact hw3.le
    · rcases hz' with rfl | rfl
      · exact hpt j
      · exact hpt (j + 1)
  intro z hz
  rcases hz with (hz | hz) | hz
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hz
    refine (convex_diamond 1).segment_subset (hpt j) ?_ hj
    have h1 := ofReal_mul_I_pow_mem_diamond (r := 1) abs_one.le (j : ℕ)
    rwa [ofReal_one, one_mul] at h1
  · exact hβ s hz
  · exact hβ (s + 2) hz

/-- Outside the source of the chart an implanted picture agrees with the given set. -/
theorem implantPicture_diff_source (f : OpenPartialHomeomorph S ℂ) (K : Set S) {P : Set ℂ}
    (hP : P ⊆ f.target) :
    implantPicture f K P \ f.source = (K \ f.symm '' diamond 1) \ f.source := by
  ext x
  constructor
  · rintro ⟨h1 | ⟨z, hz, rfl⟩, h2⟩
    · exact ⟨h1, h2⟩
    · exact absurd (f.map_target (hP hz)) h2
  · rintro ⟨h1, h2⟩
    exact ⟨Or.inl h1, h2⟩

/-- An implanted picture seen in the chart: the given set outside the square, and the picture
in the square. -/
theorem image_implantPicture_inter_source (f : OpenPartialHomeomorph S ℂ)
    (hD : diamond 1 ⊆ f.target) (K : Set S) {P : Set ℂ} (hP : P ⊆ diamond 1) :
    f '' (implantPicture f K P ∩ f.source) = (f '' (K ∩ f.source) \ diamond 1) ∪ P := by
  ext z
  constructor
  · rintro ⟨x, ⟨hx | ⟨w, hw, rfl⟩, hxs⟩, rfl⟩
    · exact Or.inl ⟨⟨x, ⟨hx.1, hxs⟩, rfl⟩, fun hfx => hx.2 ⟨f x, hfx, f.left_inv hxs⟩⟩
    · exact Or.inr (by rwa [f.right_inv (hD (hP hw))])
  · rintro (⟨⟨x, ⟨hxK, hxs⟩, rfl⟩, hz⟩ | hz)
    · refine ⟨x, ⟨Or.inl ⟨hxK, ?_⟩, hxs⟩, rfl⟩
      rintro ⟨w, hw, hwx⟩
      apply hz
      rw [← hwx, f.right_inv (hD hw)]
      exact hw
    · exact ⟨f.symm z, ⟨Or.inr ⟨z, hz, rfl⟩, f.map_target (hD (hP hz))⟩,
        f.right_inv (hD (hP hz))⟩

/-- **The local move.**  Let `f` be a planar chart of the Hausdorff space `S` whose target
contains the square `|re z| + |im z| ≤ 1`, with no marked point over that square.  Then
implanting the pictures of two arc systems, with the same index of the pair of arcs, gives
ambient isotopic subsets of `S`. -/
theorem ambientIsotopic_implantPicture [T2Space S] {M : Set S} (f : OpenPartialHomeomorph S ℂ)
    (hD : diamond 1 ⊆ f.target) (hM : ∀ x ∈ f.source ∩ M, 1 < |(f x).re| + |(f x).im|)
    {t t' : Fin 4 → ℝ} {β β' : Fin 4 → Set ℂ} (h : IsArcSystem t β) (h' : IsArcSystem t' β')
    (s : Fin 4) (K : Set S) :
    AmbientIsotopic M (implantPicture f K (picture t β s))
      (implantPicture f K (picture t' β' s)) := by
  obtain ⟨H, hHc, hHinj, hHimg, hHfix, hH⟩ := exists_homeomorph_diamond h h'
  obtain ⟨G, G', hG, hG', hl, hr, hsupp, h0, h1⟩ :=
    exists_isotopy_diamond hHc hHinj hHimg hHfix
  have hP := h.picture_subset_diamond s
  have hP' := h'.picture_subset_diamond s
  have hHP : H '' picture t β s = picture t' β' s := by
    simp only [picture, image_union, image_iUnion, (hH _).1, (hH _).2]
  refine ambientIsotopic_of_chart f isCompact_square hD G G' hG hG' hl hr hsupp h0
    (fun x hx hfx => not_le_of_gt (hM x hx) hfx) ?_ ?_
  · rw [implantPicture_diff_source f K (hP'.trans hD),
      implantPicture_diff_source f K (hP.trans hD)]
  · rw [image_implantPicture_inter_source f hD K hP',
      image_implantPicture_inter_source f hD K hP, image_union, ← hHP]
    congr 1
    · exact ((image_congr fun z hz => hsupp 1 z hz.2).trans (image_id' _)).symm
    · exact image_congr fun z hz => (h1 z (hP hz)).symm

end MarkedSurface
