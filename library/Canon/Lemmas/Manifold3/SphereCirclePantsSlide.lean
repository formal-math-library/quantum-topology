/-
A handleslide on the Heegaard torus of the product of the 2-sphere and the circle.
-/
import Canon.Lemmas.Manifold3.SphereCirclePantsDiagram

/-!
# A handleslide of genus one on `S² × S¹`

On the Heegaard torus of the product of the 2-sphere and the circle, with the two basepoints
`annulusMap (41 / 20)` and `annulusMap 1`, the equator over the lowest point of the circle is
slid over the small circle about the second basepoint: the result is the equator at height
`1 / 5`, the image of the circle of radius `13 / 10` about `0` of the annulus, which passes
between the two basepoints.  The three circles bound the image of the part of the annulus
between the radii `1 / 4` and `13 / 10` without the small disc about `1`, a pair of pants that
contains no basepoint.

## Main definitions and results

* `Manifold3.SphereCircle.isPointedHeegaardDiagram_equator_hole_right`: an equator over a point
  of the open right half of the circle that passes between the two basepoints, and a small
  circle, as lower circles of a pointed Heegaard diagram.
* `Manifold3.SphereCircle.slidePants`: the pair of pants between the equator over the lowest
  point, the small circle and the equator at height `1 / 5`.
-/

open Set Metric Topology

noncomputable section

namespace Manifold3

namespace SphereCircle

/-! ### An equator between the two basepoints -/

/-- An equator whose points have a norm greater than `1 + r` in the annulus does not meet the
small circle of radius `r`. -/
theorem disjoint_range_equator_hole_of_lt {c : Circle} {r : ℝ} (hr : 0 ≤ r) (hr' : r < 3 / 4)
    (h : 1 + r < radius (c : ℂ).im) : Disjoint (range (equator c)) (range (hole r)) := by
  rw [disjoint_left]
  rintro _ ⟨u, rfl⟩ h'
  have h1 := ((mem_range_hole_iff hr hr' (equator_mem c u)).1 h').2
  have h2 := norm_sub_norm_le (annulusInv (equator c u)) 1
  rw [norm_annulusInv (equator_mem c u), norm_one, equator_snd] at h2
  linarith

/-- Every piece of the Heegaard torus cut along an equator over a point `c` of the open right
half of the circle and along the small circle of radius `r` holds exactly one basepoint, if
the equator passes between the small circle and the first basepoint. -/
theorem components_equator_hole_right {c : Circle} (hc : 0 < (c : ℂ).re) {r : ℝ} (hr : 0 < r)
    (hr' : r < 3 / 4) (h1 : 1 + r < radius (c : ℂ).im) (h2 : radius (c : ℂ).im < 41 / 20) :
    (∀ i, pantsBasepoints i ∈ (lower ∩ upper) \ circleSet ![equator c, hole r]) ∧
      ∀ x ∈ (lower ∩ upper) \ circleSet ![equator c, hole r], ∃! i, pantsBasepoints i ∈
        connectedComponentIn ((lower ∩ upper) \ circleSet ![equator c, hole r]) x := by
  rw [SphereSlide.circleSet_pair]
  set ρ : ℝ := radius (c : ℂ).im with hρ
  set R₁ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :=
    annulusMap '' {z : ℂ | ‖z‖ ∈ Ico (1 / 4 : ℝ) ρ ∧ r < ‖z - 1‖} with hR₁
  set R₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :=
    annulusMap '' {z : ℂ | ‖z‖ ∈ Ioc ρ (3 : ℝ) ∧ r < ‖z - 1‖} with hR₂
  set L : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :=
    (fun z => mirror (annulusMap z)) '' {z : ℂ | ‖z‖ ∈ Icc (1 / 4 : ℝ) 3} with hL
  have hR₁c : IsPreconnected R₁ :=
    isPreconnected_annulusMap_image isPreconnected_Ico (fun t ht => ht.1) (by linarith)
  have hR₂c : IsPreconnected R₂ :=
    isPreconnected_annulusMap_image isPreconnected_Ioc (fun t ht => by linarith [ht.1])
      (by linarith)
  have hLc : IsPreconnected L :=
    isPreconnected_mirror_annulusMap_image isPreconnected_Icc fun t ht => ht.1
  have hq : annulusMap ((1 / 4 : ℝ) : ℂ) ∈ R₁ ∩ L := by
    have hn : ‖((1 / 4 : ℝ) : ℂ)‖ = 1 / 4 := Complex.norm_of_nonneg (by norm_num)
    refine ⟨⟨_, ⟨?_, ?_⟩, rfl⟩, ⟨_, ?_, mirror_annulusMap_quarter⟩⟩
    · rw [hn]
      exact ⟨le_rfl, by linarith⟩
    · rw [norm_ofReal_sub_one]
      norm_num
      linarith
    · change ‖((1 / 4 : ℝ) : ℂ)‖ ∈ Icc (1 / 4 : ℝ) 3
      rw [hn]
      exact ⟨le_rfl, by norm_num⟩
  have h3 : annulusMap ((3 : ℝ) : ℂ) ∈ R₂ ∩ L := by
    have hn : ‖((3 : ℝ) : ℂ)‖ = 3 := Complex.norm_of_nonneg (by norm_num)
    refine ⟨⟨_, ⟨?_, ?_⟩, rfl⟩, ⟨_, ?_, mirror_annulusMap_three⟩⟩
    · rw [hn]
      exact ⟨by linarith, le_rfl⟩
    · rw [norm_ofReal_sub_one]
      norm_num
      linarith
    · change ‖((3 : ℝ) : ℂ)‖ ∈ Icc (1 / 4 : ℝ) 3
      rw [hn]
      exact ⟨by norm_num, le_rfl⟩
  have hTc : IsPreconnected (R₁ ∪ L ∪ R₂) :=
    IsPreconnected.union _ (Or.inr h3.2) h3.1 (IsPreconnected.union _ hq.1 hq.2 hR₁c hLc) hR₂c
  -- a point of the annulus lies over `c` only if its norm is `ρ`
  have hnorm : ∀ z : ℂ, 1 / 4 ≤ ‖z‖ → ‖z‖ ≤ 3 → (annulusMap z).2 = c → ‖z‖ = ρ := by
    intro z hz1 hz3 h
    have h' := im_annulusMap_snd hz1 hz3
    rw [h] at h'
    rw [hρ, h', radius_height hz1]
  refine existsUnique_pantsBasepoints hr hr' hTc ?_ ?_ ?_ ?_
  · -- the set lies off the two circles
    rintro p ((⟨z, ⟨hzs, hzr⟩, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨z, ⟨hzs, hzr⟩, rfl⟩)
    · have hz3 : ‖z‖ ≤ 3 := by linarith [hzs.2]
      refine ⟨annulusMap_mem z, ?_⟩
      rintro (h | h)
      · exact hzs.2.ne (hnorm z hzs.1 hz3 (mem_range_equator_iff.1 h).2)
      · exact hzr.ne' ((annulusMap_mem_range_hole_iff hr.le hr' hzs.1 hz3).1 h)
    · refine ⟨mirror_mem (annulusMap_mem z), ?_⟩
      rintro (h | h)
      · have h4 := re_mirror_snd (annulusMap z)
        rw [(mem_range_equator_iff.1 h).2] at h4
        linarith [re_annulusMap_snd_nonneg z]
      · have h4 := ((mem_range_hole_iff hr.le hr' (mirror_mem (annulusMap_mem z))).1 h).1
        rw [re_mirror_snd] at h4
        linarith [re_annulusMap_snd_nonneg z]
    · have hz1 : 1 / 4 ≤ ‖z‖ := by linarith [hzs.1]
      refine ⟨annulusMap_mem z, ?_⟩
      rintro (h | h)
      · exact hzs.1.ne' (hnorm z hz1 hzs.2 (mem_range_equator_iff.1 h).2)
      · exact hzr.ne' ((annulusMap_mem_range_hole_iff hr.le hr' hz1 hzs.2).1 h)
  · -- the set contains the points off the equator outside the small circle
    rintro p ⟨hp, hpc⟩ h
    have hI := norm_annulusInv_mem_Icc hp
    rcases le_or_gt (p.2 : ℂ).re 0 with h0 | h0
    · exact Or.inl (Or.inr ⟨annulusInv p, hI, mirror_annulusMap_annulusInv hp h0⟩)
    · have hr1 : r < ‖annulusInv p - 1‖ := h.resolve_left (not_lt.2 h0.le)
      have hne : p.2 ≠ c := fun h' => hpc (mem_range_equator_iff.2 ⟨hp, h'⟩)
      have hne' := norm_annulusInv_ne_of_ne hp (mul_nonneg h0.le hc.le) hne
      rcases lt_or_gt_of_ne hne' with h4 | h4
      · exact Or.inl (Or.inl ⟨annulusInv p, ⟨⟨hI.1, h4⟩, hr1⟩, annulusMap_annulusInv hp h0.le⟩)
      · exact Or.inr ⟨annulusInv p, ⟨⟨h4, hI.2⟩, hr1⟩, annulusMap_annulusInv hp h0.le⟩
  · -- the first basepoint
    refine Or.inr ⟨_, ⟨?_, ?_⟩, rfl⟩
    · rw [norm_basepoint]
      exact ⟨h2, by norm_num⟩
    · rw [norm_basepoint_sub_one]
      linarith
  · -- the disc inside the small circle lies off the equator
    intro z hz h
    have hI := norm_mem_Icc_of_norm_sub_one_le hz.le
    have h4 := hnorm z (by linarith [hI.1]) (by linarith [hI.2]) (mem_range_equator_iff.1 h).2
    linarith [hI.2]

/-- An equator over a point `c` of the open right half of the circle that passes between the
two basepoints, and the small circle of radius `r`, as lower circles, with the equator over a
point `b` of the closed left half and the small circle of radius `r'` as upper circles, form a
pointed Heegaard diagram of genus one with two basepoints.  No lower circle meets an upper
circle. -/
theorem isPointedHeegaardDiagram_equator_hole_right {c b : Circle} (hc : 0 < (c : ℂ).re)
    (hb : (b : ℂ).re ≤ 0) {r r' : ℝ} (hr : 0 < r) (hr3 : r < 3 / 4) (hr' : 0 < r')
    (hr3' : r' < 3 / 4) (hrr : r ≠ r') (h1 : 1 + r < radius (c : ℂ).im)
    (h1' : 1 + r' < radius (c : ℂ).im) (h2 : radius (c : ℂ).im < 41 / 20) :
    IsPointedHeegaardDiagram 1 2 lower upper ![equator c, hole r] ![equator b, hole r']
      pantsBasepoints := by
  have h2' : ∀ P : Fin 2 → Prop, P 0 → P 1 → ∀ i, P i := by
    intro P h0 h1 i
    fin_cases i <;> assumption
  have hpw : ∀ R : Fin 2 → Fin 2 → Prop, R 0 1 → R 1 0 → Pairwise R := by
    intro R h01 h10 i j hij
    fin_cases i <;> fin_cases j <;> first | exact h01 | exact h10 | exact absurd rfl hij
  have hcb : c ≠ b := fun h => by
    rw [h] at hc
    linarith
  have hlow := components_equator_hole_right hc hr hr3 h1 h2
  have hup := components_equator_hole hb hr' hr3'
  exact
    { isHeegaardSplitting := isHeegaardSplitting_sphereCircle
      lower_isEmbedding := h2' _ (isEmbedding_equator c) (isEmbedding_hole hr hr3)
      upper_isEmbedding := h2' _ (isEmbedding_equator b) (isEmbedding_hole hr' hr3')
      lower_subset := h2' _ (range_subset_iff.2 (equator_mem c)) (range_subset_iff.2 (hole_mem r))
      upper_subset := h2' _ (range_subset_iff.2 (equator_mem b))
        (range_subset_iff.2 (hole_mem r'))
      lower_disjoint := hpw _ (disjoint_range_equator_hole_of_lt hr.le hr3 h1)
        (disjoint_range_equator_hole_of_lt hr.le hr3 h1).symm
      upper_disjoint := hpw _ (disjoint_range_equator_hole hb hr'.le hr3')
        (disjoint_range_equator_hole hb hr'.le hr3').symm
      lower_bounds := h2' _ (exists_disc_equator_lower c)
        (exists_disc_hole (σ := -1) (by norm_num) (fun p => by simp [lower])
          (fun p => by simp [upper]) hr hr3)
      upper_bounds := h2' _ (exists_disc_equator_upper b)
        (exists_disc_hole (σ := 1) (by norm_num) (fun p => by simp [upper])
          (fun p => by simp [lower]) hr' hr3')
      transverse := by
        rintro p ⟨hp, hp'⟩
        exfalso
        rw [SphereSlide.circleSet_pair] at hp hp'
        rcases hp with hp | hp <;> rcases hp' with hp' | hp'
        · exact (disjoint_range_equator hcb).le_bot ⟨hp, hp'⟩
        · exact (disjoint_range_equator_hole_of_lt hr'.le hr3' h1').le_bot ⟨hp, hp'⟩
        · exact (disjoint_range_equator_hole hb hr.le hr3).le_bot ⟨hp', hp⟩
        · exact (disjoint_range_hole hr.le hr3 hr'.le hr3' hrr).le_bot ⟨hp, hp'⟩
      basepoint_pos := by norm_num
      basepoint_injective := pantsBasepoints_injective
      basepoint_mem := fun i => ⟨(hlow.1 i).1, fun h => h.elim (hlow.1 i).2 (hup.1 i).2⟩
      lower_component := hlow.2
      upper_component := hup.2 }

/-- The height of the point of the circle with the parameter `arcsin (1 / 5)`. -/
theorem im_exp_arcsin_fifth : ((Circle.exp (Real.arcsin (1 / 5)) : Circle) : ℂ).im = 1 / 5 := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_arcsin (by norm_num) (by norm_num)]

/-- The point of the circle with the parameter `arcsin (1 / 5)` lies in the open right half. -/
theorem re_exp_arcsin_fifth_pos : 0 < ((Circle.exp (Real.arcsin (1 / 5)) : Circle) : ℂ).re := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_arcsin]
  exact Real.sqrt_pos.2 (by norm_num)

/-- The norm in the annulus that belongs to the height `1 / 5`. -/
theorem radius_fifth : radius (1 / 5) = 13 / 10 := by
  norm_num [radius]

/-- The diagram after the slide: the lower circles are the equator at height `1 / 5` and the
small circle of radius `1 / 4`, the upper circles the equator over `-1` and the small circle of
radius `1 / 8`. -/
theorem isPointedHeegaardDiagram_slide :
    IsPointedHeegaardDiagram 1 2 lower upper
      ![equator (Circle.exp (Real.arcsin (1 / 5))), hole (1 / 4)] ![equator (-1), hole (1 / 8)]
      ![annulusMap (41 / 20), annulusMap 1] := by
  refine isPointedHeegaardDiagram_equator_hole_right re_exp_arcsin_fifth_pos (by simp)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ <;>
  · rw [im_exp_arcsin_fifth, radius_fifth]
    norm_num

/-! ### The pair of pants of the slide -/

/-- The norms of the points of the annulus between the radii `1 / 4` and `3` are squeezed to
the norms between `1 / 4` and `13 / 10`: the norms up to `5 / 4` stay as they are. -/
def squeezeRadius (t : ℝ) : ℝ := min t (5 / 4 + (t - 5 / 4) / 35)

/-- The norms up to `5 / 4` stay as they are. -/
theorem squeezeRadius_of_le {t : ℝ} (ht : t ≤ 5 / 4) : squeezeRadius t = t :=
  min_eq_left (by linarith)

/-- The norms from `5 / 4` on are squeezed. -/
theorem squeezeRadius_of_ge {t : ℝ} (ht : 5 / 4 ≤ t) :
    squeezeRadius t = 5 / 4 + (t - 5 / 4) / 35 :=
  min_eq_right (by linarith)

/-- Different norms are squeezed to different norms. -/
theorem squeezeRadius_injective : Function.Injective squeezeRadius := by
  intro s t h
  rcases le_total s (5 / 4) with hs | hs <;> rcases le_total t (5 / 4) with ht | ht
  · rwa [squeezeRadius_of_le hs, squeezeRadius_of_le ht] at h
  · rw [squeezeRadius_of_le hs, squeezeRadius_of_ge ht] at h
    linarith
  · rw [squeezeRadius_of_ge hs, squeezeRadius_of_le ht] at h
    linarith
  · rw [squeezeRadius_of_ge hs, squeezeRadius_of_ge ht] at h
    linarith

/-- The squeezed norms lie between `1 / 4` and `13 / 10`. -/
theorem squeezeRadius_mem_Icc {t : ℝ} (h1 : 1 / 4 ≤ t) (h3 : t ≤ 3) :
    squeezeRadius t ∈ Icc (1 / 4 : ℝ) (13 / 10) := by
  rcases le_total t (5 / 4) with ht | ht
  · rw [squeezeRadius_of_le ht]
    exact ⟨h1, by linarith⟩
  · rw [squeezeRadius_of_ge ht]
    exact ⟨by linarith, by linarith⟩

/-- The radial map of the plane that squeezes the norms. -/
def squeeze (z : ℂ) : ℂ := ((squeezeRadius ‖z‖ / ‖z‖ : ℝ) : ℂ) * z

/-- The norm of a squeezed point. -/
theorem norm_squeeze {z : ℂ} (hz : 1 / 4 ≤ ‖z‖) : ‖squeeze z‖ = squeezeRadius ‖z‖ := by
  have h0 : 0 < ‖z‖ := by linarith
  have h1 : 0 ≤ squeezeRadius ‖z‖ / ‖z‖ :=
    div_nonneg (le_min h0.le (by
      rcases le_total ‖z‖ (5 / 4) with h | h <;> linarith)) h0.le
  rw [squeeze, norm_mul, Complex.norm_of_nonneg h1, div_mul_cancel₀ _ h0.ne']

/-- The points of norm at most `5 / 4` stay where they are. -/
theorem squeeze_of_le {z : ℂ} (hz : 1 / 4 ≤ ‖z‖) (h : ‖z‖ ≤ 5 / 4) : squeeze z = z := by
  have h0 : ‖z‖ ≠ 0 := by linarith
  rw [squeeze, squeezeRadius_of_le h, div_self h0, Complex.ofReal_one, one_mul]

/-- The point of norm `3` in a direction is squeezed to the point of norm `13 / 10` in that
direction. -/
theorem squeeze_three (u : Circle) :
    squeeze (((3 : ℝ) : ℂ) * (u : ℂ)) = ((13 / 10 : ℝ) : ℂ) * (u : ℂ) := by
  have hn : ‖((3 : ℝ) : ℂ) * (u : ℂ)‖ = 3 := by
    rw [norm_mul, Complex.norm_of_nonneg (by norm_num), Circle.norm_coe, mul_one]
  rw [squeeze, hn, squeezeRadius_of_ge (by norm_num), ← mul_assoc, ← Complex.ofReal_mul]
  norm_num

/-- The squeeze is injective on the points of norm at least `1 / 4`. -/
theorem squeeze_injOn {z z' : ℂ} (hz : 1 / 4 ≤ ‖z‖) (hz' : 1 / 4 ≤ ‖z'‖)
    (h : squeeze z = squeeze z') : z = z' := by
  have h1 := congrArg norm h
  rw [norm_squeeze hz, norm_squeeze hz'] at h1
  have h2 := squeezeRadius_injective h1
  rw [squeeze, squeeze, ← h2] at h
  refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (div_ne_zero ?_ (by linarith))) h
  rcases le_total ‖z‖ (5 / 4) with h4 | h4
  · rw [squeezeRadius_of_le h4]
    linarith
  · rw [squeezeRadius_of_ge h4]
    linarith

/-- The squeeze is continuous on the disc with two holes. -/
theorem continuous_squeeze : Continuous fun z : discWithHoles 2 => squeeze (z : ℂ) := by
  have h1 : Continuous fun z : discWithHoles 2 => squeezeRadius ‖(z : ℂ)‖ / ‖(z : ℂ)‖ := by
    refine Continuous.div ?_ (by fun_prop) fun z => ?_
    · unfold squeezeRadius
      fun_prop
    · have := (mem_discWithHoles_two_iff.1 z.2).2.1
      linarith
  exact (Complex.continuous_ofReal.comp h1).mul continuous_subtype_val

/-- The pair of pants of the slide: the annulus map after the squeeze, on the disc with two
holes.  Its image is the part of the annulus between the radii `1 / 4` and `13 / 10` without
the small disc about `1`. -/
def slidePants : C(discWithHoles 2, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :=
  ⟨fun z => annulusMap (squeeze z), continuous_annulusMap_comp continuous_squeeze fun z h => by
    have h1 := (mem_discWithHoles_two_iff.1 z.2).2.1
    have h2 := (squeezeRadius_mem_Icc h1 (mem_discWithHoles_two_iff.1 z.2).1).1
    rw [← norm_squeeze h1, h, norm_zero] at h2
    norm_num at h2⟩

/-- The norm of a squeezed point of the disc with two holes. -/
theorem norm_squeeze_mem_Icc (z : discWithHoles 2) :
    ‖squeeze (z : ℂ)‖ ∈ Icc (1 / 4 : ℝ) (13 / 10) := by
  have h := mem_discWithHoles_two_iff.1 z.2
  rw [norm_squeeze h.2.1]
  exact squeezeRadius_mem_Icc h.2.1 h.1

/-- The inverse of the annulus map takes a point of the pair of pants to the squeezed
parameter. -/
theorem annulusInv_slidePants (z : discWithHoles 2) :
    annulusInv (slidePants z) = squeeze (z : ℂ) :=
  annulusInv_annulusMap (norm_squeeze_mem_Icc z).1 (by linarith [(norm_squeeze_mem_Icc z).2])

/-- The pair of pants of the slide is embedded. -/
theorem isEmbedding_slidePants : IsEmbedding slidePants := by
  have : CompactSpace (discWithHoles 2) :=
    isCompact_iff_compactSpace.1 (isCompact_discWithHoles 2)
  refine IsEmbedding.of_comp slidePants.continuous continuous_annulusInv ?_
  have h : annulusInv ∘ slidePants = fun z : discWithHoles 2 => squeeze (z : ℂ) :=
    funext annulusInv_slidePants
  rw [h]
  exact (continuous_squeeze.isClosedEmbedding fun z z' hzz => Subtype.ext
    (squeeze_injOn (mem_discWithHoles_two_iff.1 z.2).2.1 (mem_discWithHoles_two_iff.1 z'.2).2.1
      hzz)).isEmbedding

/-- The pair of pants of the slide lies on the Heegaard torus and contains no basepoint. -/
theorem range_slidePants_subset :
    range slidePants ⊆ (lower ∩ upper) \ range ![annulusMap (41 / 20), annulusMap 1] := by
  rintro _ ⟨z, rfl⟩
  refine ⟨annulusMap_mem _, ?_⟩
  have hz := mem_discWithHoles_two_iff.1 z.2
  have hI := norm_squeeze_mem_Icc z
  rintro ⟨i, hi⟩
  have h1 := congrArg annulusInv hi
  rw [annulusInv_slidePants] at h1
  fin_cases i
  · have h2 : annulusInv (annulusMap (41 / 20)) = squeeze (z : ℂ) := h1
    rw [annulusInv_annulusMap_basepoint] at h2
    rw [← h2, norm_basepoint] at hI
    linarith [hI.2]
  · have h2 : annulusInv (annulusMap 1) = squeeze (z : ℂ) := h1
    rw [annulusInv_annulusMap_one] at h2
    have h3 : ‖(z : ℂ)‖ ≤ 5 / 4 := by
      by_contra hlt
      have h4 := norm_squeeze hz.2.1
      rw [← h2, norm_one, squeezeRadius_of_ge (not_le.1 hlt).le] at h4
      linarith [not_le.1 hlt]
    rw [squeeze_of_le hz.2.1 h3] at h2
    have h5 := hz.2.2
    rw [← h2, sub_self, norm_zero] at h5
    norm_num at h5

/-- The outer boundary circle of the pair of pants of the slide is the equator at height
`1 / 5`. -/
theorem slidePants_image_outer :
    slidePants '' {z | ‖(z : ℂ)‖ = 3} = range (equator (Circle.exp (Real.arcsin (1 / 5)))) := by
  have hm : ∀ u : Circle, annulusMap (((13 / 10 : ℝ) : ℂ) * (u : ℂ)) =
      equator (Circle.exp (Real.arcsin (1 / 5))) u := fun u => by
    rw [annulusMap_mul_coe (by norm_num), ← radius_fifth, height_radius (by norm_num)]
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' : ‖(z : ℂ)‖ = 3 := hz
    refine ⟨dir z, ?_⟩
    rw [← hm, ← squeeze_three]
    change _ = annulusMap (squeeze (z : ℂ))
    rw [← hz', norm_mul_dir]
  · rintro ⟨u, rfl⟩
    refine ⟨pantsOuter u, ?_, ?_⟩
    · change ‖((3 : ℝ) : ℂ) * (u : ℂ)‖ = 3
      rw [norm_mul, Complex.norm_real, Circle.norm_coe]
      norm_num
    · change annulusMap (squeeze (((3 : ℝ) : ℂ) * (u : ℂ))) = _
      rw [squeeze_three, hm]

/-- On the points of norm at most `5 / 4` the pair of pants of the slide is the annulus map. -/
theorem slidePants_of_le {z : discWithHoles 2} (h : ‖(z : ℂ)‖ ≤ 5 / 4) :
    slidePants z = torusPants z := by
  change annulusMap (squeeze (z : ℂ)) = annulusMap (z : ℂ)
  rw [squeeze_of_le (mem_discWithHoles_two_iff.1 z.2).2.1 h]

/-- The boundary circle of the pair of pants of the slide about `0` is the equator over the
point `-i` of the circle. -/
theorem slidePants_image_zero :
    slidePants '' {z | ‖(z : ℂ)‖ = 1 / 4} = range (equator (Circle.exp (-(Real.pi / 2)))) := by
  rw [← torusPants_image_zero]
  refine image_congr fun z hz => slidePants_of_le ?_
  have hz' : ‖(z : ℂ)‖ = 1 / 4 := hz
  rw [hz']
  norm_num

/-- The boundary circle of the pair of pants of the slide about `1` is the small circle of
radius `1 / 4`. -/
theorem slidePants_image_one :
    slidePants '' {z | ‖(z : ℂ) - 1‖ = 1 / 4} = range (hole (1 / 4)) := by
  rw [← torusPants_image_one]
  refine image_congr fun z hz => slidePants_of_le ?_
  have hz' : ‖(z : ℂ) - 1‖ = 1 / 4 := hz
  have h := (norm_mem_Icc_of_norm_sub_one_le hz'.le).2
  linarith

end SphereCircle

end Manifold3
