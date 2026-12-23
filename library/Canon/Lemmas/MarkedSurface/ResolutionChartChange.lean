/-
The two resolutions of a crossing do not depend on the chart, up to ambient isotopy.
-/
import Canon.Lemmas.MarkedSurface.SquareStraightening
import Canon.Lemmas.MarkedSurface.CrossChartChange
import Canon.Lemmas.MarkedSurface.Isotopy

/-!
# The resolutions of a crossing do not depend on the chart

The two resolutions of a curve diagram at a crossing are defined through a planar chart at the
crossing.  On a Hausdorff space with a closed set of marked points, another chart gives the same
two subsets up to ambient isotopy, possibly in the other order.

The proof has three steps.  A chart of a resolution can be rescaled so that the resolutions are
the two standard pictures of some size `c < 1` in the square `|re z| + |im z| ≤ 1`, with no
marked point over the square.  The standard pictures of a small size `ρ` in one chart are the
pictures of some arc system in the other chart.  Finally pictures of arc systems in one chart
with the same pair of arcs are ambient isotopic.

* `MarkedSurface.IsResolution.exists_chart`: the normalised chart.
* `MarkedSurface.exists_implantPicture_eq`: changing the chart.
* `MarkedSurface.IsResolution.ambientIsotopic_or`: the resolutions do not depend on the chart.
-/

open Set Topology Complex

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-! ### Normalising the chart -/

/-- The square `|re z| + |im z| ≤ r` is compact. -/
private theorem isCompact_diamond (r : ℝ) : IsCompact (diamond r) := by
  have hcl : IsClosed (diamond r) :=
    isClosed_le ((continuous_abs.comp Complex.continuous_re).add
      (continuous_abs.comp Complex.continuous_im)) continuous_const
  refine Metric.isCompact_of_isClosed_isBounded hcl
    ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := r)).subset fun z hz => ?_)
  rw [mem_closedBall_zero_iff]
  exact (Complex.norm_le_abs_re_add_abs_im z).trans hz

/-- A closed subset of the plane that misses the unit square misses a larger square. -/
private theorem exists_disjoint_diamond {F : Set ℂ} (hF : IsClosed F)
    (hd : Disjoint F (diamond 1)) : ∃ R : ℝ, 1 < R ∧ Disjoint F (diamond R) := by
  rcases (F ∩ diamond 2).eq_empty_or_nonempty with h | h
  · exact ⟨2, one_lt_two, disjoint_iff_inter_eq_empty.2 h⟩
  · have hcont : ContinuousOn (fun z : ℂ => |z.re| + |z.im|) (F ∩ diamond 2) :=
      ((continuous_abs.comp Complex.continuous_re).add
        (continuous_abs.comp Complex.continuous_im)).continuousOn
    obtain ⟨z₀, hz₀, hmin⟩ := ((isCompact_diamond 2).inter_left hF).exists_isMinOn h hcont
    have h1 : 1 < |z₀.re| + |z₀.im| := not_le.1 (disjoint_left.1 hd hz₀.1)
    have h2 : |z₀.re| + |z₀.im| ≤ 2 := hz₀.2
    refine ⟨(1 + (|z₀.re| + |z₀.im|)) / 2, by linarith, disjoint_left.2 fun z hzF hz => ?_⟩
    have hz' : |z.re| + |z.im| ≤ (1 + (|z₀.re| + |z₀.im|)) / 2 := hz
    have h3 : |z₀.re| + |z₀.im| ≤ |z.re| + |z.im| :=
      isMinOn_iff.1 hmin z ⟨hzF, show |z.re| + |z.im| ≤ 2 by linarith⟩
    linarith

/-- A smoothing in the chart `e` is the scaled smoothing implanted through the scaled chart. -/
private theorem eq_implantPicture_of_smul {e f : OpenPartialHomeomorph S ℂ} {c : ℝ} (hc : 0 < c)
    (hc1 : c < 1) (hs : f.source = e.source) (hf : ∀ x, f x = c • e x)
    (hD : diamond 1 ⊆ f.target) {K K' : Set S} {ε : ℝ}
    (hK : e '' (K ∩ e.source) = cross ∩ e.target)
    (hK' : e '' (K' ∩ e.source) = smoothing ε ∩ e.target)
    (hd : K' \ e.source = K \ e.source) :
    K' = implantPicture f K ({z : ℂ | (c⁻¹ : ℝ) • z ∈ smoothing ε} ∩ diamond 1) := by
  have hsymm : ∀ {X : Set ℂ}, X ⊆ f.target → ∀ {x}, x ∈ f.source →
      (x ∈ f.symm '' X ↔ f x ∈ X) := by
    intro X hX x hx
    constructor
    · rintro ⟨z, hz, rfl⟩
      rwa [f.right_inv (hX hz)]
    · intro hfx
      exact ⟨f x, hfx, f.left_inv hx⟩
  have hnot : ∀ {X : Set ℂ}, X ⊆ f.target → ∀ {x}, x ∉ e.source → x ∉ f.symm '' X := by
    rintro X hX x hx ⟨z, hz, rfl⟩
    exact hx (hs ▸ f.map_target (hX hz))
  have hD' : {z : ℂ | (c⁻¹ : ℝ) • z ∈ smoothing ε} ∩ diamond 1 ⊆ f.target :=
    inter_subset_right.trans hD
  ext x
  rw [implantPicture, mem_union, mem_sdiff]
  by_cases hx : x ∈ e.source
  · have hxf : x ∈ f.source := hs ▸ hx
    rw [hsymm hD hxf, hsymm hD' hxf, (image_inter_source_eq_iff e).1 hK' x hx,
      (image_inter_source_eq_iff e).1 hK x hx, mem_inter_iff, mem_ofPred_eq, hf x,
      inv_smul_smul₀ hc.ne']
    by_cases hd1 : c • e x ∈ diamond 1
    · simp only [hd1, not_true_eq_false, and_false, false_or, and_true]
    · have h1 : 1 < c * (|(e x).re| + |(e x).im|) := by
        rw [← abs_re_add_abs_im_smul hc.le]
        exact not_le.1 hd1
      have h0 : 0 ≤ |(e x).re| + |(e x).im| := add_nonneg (abs_nonneg _) (abs_nonneg _)
      have h2 : 1 < |(e x).re| + |(e x).im| := by nlinarith
      have hsm : e x ∈ smoothing ε ↔ e x ∈ cross := by
        constructor
        · rintro (⟨-, h⟩ | ⟨h, -⟩)
          · exact h
          · exact absurd h h2.ne'
        · exact fun h => Or.inl ⟨h2.le, h⟩
      simp only [hd1, not_false_eq_true, and_true, and_false, or_false, hsm]
  · have h1 : x ∈ K' ↔ x ∈ K := by
      have h2 : x ∈ K' \ e.source ↔ x ∈ K \ e.source := by rw [hd]
      simpa only [mem_sdiff, hx, not_false_eq_true, and_true] using h2
    simp only [h1, hnot hD hx, hnot hD' hx, not_false_eq_true, and_true, or_false]

/-- **A resolution in a normalised chart.**  If the set of marked points is closed, the two
resolutions of `K` at the crossing `p` are obtained, in a planar chart `f` at `p` in which `K`
is the cross, whose target contains the square `|re z| + |im z| ≤ 1` and which has no marked
point over that square, by implanting the two standard pictures of some size `c < 1`. -/
theorem IsResolution.exists_chart {M K K₁ K₂ : Set S} {p : S} (hM : IsClosed M)
    (h : IsResolution M K p K₁ K₂) :
    ∃ (f : OpenPartialHomeomorph S ℂ) (c : ℝ), 0 < c ∧ c < 1 ∧ p ∈ f.source ∧ f p = 0 ∧
      diamond 1 ⊆ f.target ∧ (∀ x ∈ f.source ∩ M, 1 < |(f x).re| + |(f x).im|) ∧
      f '' (K ∩ f.source) = cross ∩ f.target ∧
      K₁ = implantPicture f K (picture (fun _ => c) (stdArc c) 0) ∧
      K₂ = implantPicture f K (picture (fun _ => c) (stdArc c) 1) := by
  obtain ⟨e, hp, hp0, hsq, hMe, hK, hK₁, hK₂, hd₁, hd₂⟩ := h
  have hF : IsClosed (e.targetᶜ ∪ e '' (e.source ∩ M)) := by
    have hcompl : (e.targetᶜ ∪ e '' (e.source ∩ M))ᶜ = e.target ∩ e.symm ⁻¹' Mᶜ := by
      ext z
      simp only [compl_union, compl_compl, mem_inter_iff, mem_compl_iff, mem_preimage]
      refine and_congr_right fun hz => not_congr ⟨?_, fun hm =>
        ⟨e.symm z, ⟨e.map_target hz, hm⟩, e.right_inv hz⟩⟩
      rintro ⟨x, ⟨hx, hxM⟩, rfl⟩
      rwa [e.left_inv hx]
    rw [← isOpen_compl_iff, hcompl]
    exact e.isOpen_inter_preimage_symm hM.isOpen_compl
  have hFd : Disjoint (e.targetᶜ ∪ e '' (e.source ∩ M)) (diamond 1) := by
    refine disjoint_left.2 fun z hz hz1 => ?_
    rcases hz with hz | ⟨x, hx, rfl⟩
    · exact hz (hsq hz1)
    · exact not_lt.2 hz1 (hMe x hx)
  obtain ⟨R, hR1, hRd⟩ := exists_disjoint_diamond hF hFd
  have hR0 : 0 < R := by linarith
  have hc : 0 < R⁻¹ := inv_pos.2 hR0
  have hc1 : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR1
  have hft : ∀ z, z ∈ (e.transHomeomorph (Homeomorph.smulOfNeZero R⁻¹ hc.ne')).target ↔
      (R⁻¹)⁻¹ • z ∈ e.target := fun z => by
    rw [OpenPartialHomeomorph.transHomeomorph_target, mem_preimage,
      Homeomorph.smulOfNeZero_symm_apply]
  have hD : diamond 1 ⊆ (e.transHomeomorph (Homeomorph.smulOfNeZero R⁻¹ hc.ne')).target := by
    intro z hz
    rw [hft]
    by_contra hne
    refine disjoint_left.1 hRd (Or.inl hne) ?_
    rw [diamond, mem_ofPred_eq, abs_re_add_abs_im_smul (inv_nonneg.2 hc.le), inv_inv]
    exact mul_le_of_le_one_right hR0.le hz
  refine ⟨e.transHomeomorph (Homeomorph.smulOfNeZero R⁻¹ hc.ne'), R⁻¹, hc, hc1, hp, ?_, hD,
    ?_, ?_, ?_, ?_⟩
  · change R⁻¹ • e p = 0
    rw [hp0, smul_zero]
  · rintro x ⟨hx, hxM⟩
    change 1 < |(R⁻¹ • e x).re| + |(R⁻¹ • e x).im|
    rw [abs_re_add_abs_im_smul hc.le]
    have h1 : R < |(e x).re| + |(e x).im| :=
      not_le.1 (disjoint_left.1 hRd (Or.inr ⟨x, ⟨hx, hxM⟩, rfl⟩))
    calc (1 : ℝ) = R⁻¹ * R := (inv_mul_cancel₀ hR0.ne').symm
      _ < R⁻¹ * (|(e x).re| + |(e x).im|) := mul_lt_mul_of_pos_left h1 hc
  · ext z
    constructor
    · rintro ⟨x, ⟨hxK, hxs⟩, rfl⟩
      refine ⟨?_, OpenPartialHomeomorph.map_source _ hxs⟩
      change R⁻¹ • e x ∈ cross
      rw [smul_mem_cross_iff hc.ne']
      exact (hK.subset (mem_image_of_mem e ⟨hxK, hxs⟩)).1
    · rintro ⟨hzc, hzt⟩
      rw [hft] at hzt
      obtain ⟨x, hx, hxe⟩ := hK.superset ⟨(smul_mem_cross_iff (inv_ne_zero hc.ne')).2 hzc, hzt⟩
      refine ⟨x, hx, ?_⟩
      change R⁻¹ • e x = z
      rw [hxe, smul_inv_smul₀ hc.ne']
  · rw [picture_stdArc_zero hc hc1]
    exact eq_implantPicture_of_smul (e := e)
      (f := e.transHomeomorph (Homeomorph.smulOfNeZero R⁻¹ hc.ne')) hc hc1 rfl (fun _ => rfl) hD
      hK hK₁ hd₁
  · rw [picture_stdArc_one hc hc1]
    exact eq_implantPicture_of_smul (e := e)
      (f := e.transHomeomorph (Homeomorph.smulOfNeZero R⁻¹ hc.ne')) hc hc1 rfl (fun _ => rfl) hD
      hK hK₂ hd₂

/-! ### Changing the chart -/

/-- A point of a half-axis other than the origin determines the half-axis and its distance from
the origin. -/
private theorem ofReal_mul_I_pow_inj {r r' : ℝ} {j j' : Fin 4} (hr : 0 < r) (hr' : 0 ≤ r')
    (h : (r : ℂ) * I ^ (j : ℕ) = (r' : ℂ) * I ^ (j' : ℕ)) : j = j' ∧ r = r' := by
  have h1 := abs_re_add_abs_im_ofReal_mul_I_pow r j
  rw [h, abs_re_add_abs_im_ofReal_mul_I_pow, abs_of_nonneg hr', abs_of_pos hr] at h1
  subst h1
  exact ⟨I_pow_fin_injective (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') h), rfl⟩

/-- The squares `|re z| + |im z| ≤ r` grow with `r`. -/
private theorem diamond_subset_diamond {a b : ℝ} (h : a ≤ b) : diamond a ⊆ diamond b :=
  fun _ hz => le_trans hz h

/-- Each of the four points of an arc system on the half-axes is an end point of one of two
opposite arcs. -/
private theorem IsArcSystem.endpoint_mem_union {t : Fin 4 → ℝ} {β : Fin 4 → Set ℂ}
    (h : IsArcSystem t β) (s j : Fin 4) : (t j : ℂ) * I ^ (j : ℕ) ∈ β s ∪ β (s + 2) := by
  have hcases : ∀ s j : Fin 4, j = s ∨ j = s + 1 ∨ j = s + 2 ∨ j = s + 2 + 1 := by decide
  rcases hcases s j with rfl | rfl | rfl | rfl
  · exact Or.inl (h.isArc j).left_mem
  · exact Or.inl (h.isArc s).right_mem
  · exact Or.inr (h.isArc (s + 2)).left_mem
  · exact Or.inr (h.isArc (s + 2)).right_mem

/-- In a chart in which `K` is the cross, the point over a point `w` of the target lies in `K`
if and only if `w` lies on the cross. -/
private theorem symm_mem_iff_mem_cross {K : Set S} (g : OpenPartialHomeomorph S ℂ)
    (hK : g '' (K ∩ g.source) = cross ∩ g.target) {w : ℂ} (hw : w ∈ g.target) :
    g.symm w ∈ K ↔ w ∈ cross := by
  rw [(image_inter_source_eq_iff g).1 hK _ (g.map_target hw), g.right_inv hw]

/-- Implanting the picture of an arc system through a chart in which `K` is the cross removes
from `K` the part over any subset `E` of the square that meets the cross in the four segments
from the origin to the points of the arc system on the half-axes, and adds the two arcs. -/
private theorem implantPicture_picture_eq {K : Set S} (g : OpenPartialHomeomorph S ℂ)
    (hD : diamond 1 ⊆ g.target) (hK : g '' (K ∩ g.source) = cross ∩ g.target)
    {t : Fin 4 → ℝ} {β : Fin 4 → Set ℂ} (h : IsArcSystem t β) (s : Fin 4) {E : Set ℂ}
    (hE : E ⊆ diamond 1)
    (hEc : cross ∩ E = ⋃ j : Fin 4, segment ℝ 0 ((t j : ℂ) * I ^ (j : ℕ))) :
    implantPicture g K (picture t β s) = (K \ g.symm '' E) ∪ g.symm '' (β s ∪ β (s + 2)) := by
  ext x
  constructor
  · rintro (⟨hxK, hx1⟩ | ⟨w, hw, rfl⟩)
    · exact Or.inl ⟨hxK, fun ⟨w, hw, hwx⟩ => hx1 ⟨w, hE hw, hwx⟩⟩
    · simp only [picture, mem_union, mem_iUnion] at hw
      rcases hw with (⟨j, hj⟩ | hw) | hw
      · rw [segment_ofReal_mul_self (h.lt_one j).le] at hj
        obtain ⟨r, ⟨hr1, hr2⟩, rfl⟩ := hj
        have hr0 : 0 < r := lt_of_lt_of_le (h.pos j) hr1
        have hwD : (r : ℂ) * I ^ (j : ℕ) ∈ diamond 1 :=
          ofReal_mul_I_pow_mem_diamond (by rwa [abs_of_pos hr0]) j
        have hxK : g.symm ((r : ℂ) * I ^ (j : ℕ)) ∈ K :=
          (symm_mem_iff_mem_cross g hK (hD hwD)).mpr (ofReal_mul_I_pow_mem_cross r j)
        by_cases hxE : g.symm ((r : ℂ) * I ^ (j : ℕ)) ∈ g.symm '' E
        · obtain ⟨w', hw', hww⟩ := hxE
          have hw'' : w' = (r : ℂ) * I ^ (j : ℕ) := g.symm.injOn (hD (hE hw')) (hD hwD) hww
          rw [hw''] at hw'
          have hc : (r : ℂ) * I ^ (j : ℕ) ∈ cross ∩ E := ⟨ofReal_mul_I_pow_mem_cross r j, hw'⟩
          rw [hEc, mem_iUnion] at hc
          obtain ⟨j', hj'⟩ := hc
          rw [segment_zero_ofReal_mul (h.pos j').le] at hj'
          obtain ⟨r', ⟨hr'1, hr'2⟩, he⟩ := hj'
          obtain ⟨rfl, rfl⟩ := ofReal_mul_I_pow_inj hr0 hr'1 he.symm
          have hrt : r = t j := le_antisymm hr'2 hr1
          rw [hrt]
          exact Or.inr ⟨_, h.endpoint_mem_union s j, rfl⟩
        · exact Or.inl ⟨hxK, hxE⟩
      · exact Or.inr ⟨w, Or.inl hw, rfl⟩
      · exact Or.inr ⟨w, Or.inr hw, rfl⟩
  · rintro (⟨hxK, hxE⟩ | ⟨w, hw, rfl⟩)
    · by_cases hx1 : x ∈ g.symm '' diamond 1
      · obtain ⟨w, hw, rfl⟩ := hx1
        have hwc : w ∈ cross := (symm_mem_iff_mem_cross g hK (hD hw)).mp hxK
        obtain ⟨j, hj⟩ := exists_eq_norm_mul_I_pow hwc
        have hr1 : ‖w‖ ≤ 1 := (Complex.norm_le_abs_re_add_abs_im w).trans hw
        by_cases hrt : ‖w‖ ≤ t j
        · have hc : w ∈ cross ∩ E := by
            rw [hEc, mem_iUnion]
            refine ⟨j, ?_⟩
            rw [segment_zero_ofReal_mul (h.pos j).le]
            exact ⟨_, ⟨norm_nonneg w, hrt⟩, hj.symm⟩
          exact absurd ⟨w, hc.2, rfl⟩ hxE
        · refine Or.inr ⟨w, ?_, rfl⟩
          simp only [picture, mem_union, mem_iUnion]
          refine Or.inl (Or.inl ⟨j, ?_⟩)
          rw [segment_ofReal_mul_self (h.lt_one j).le]
          exact ⟨_, ⟨(not_le.mp hrt).le, hr1⟩, hj.symm⟩
      · exact Or.inl ⟨hxK, hx1⟩
    · refine Or.inr ⟨w, ?_, rfl⟩
      simp only [picture, mem_union, mem_iUnion]
      rcases hw with hw | hw
      · exact Or.inl (Or.inr hw)
      · exact Or.inr hw

/-- **Changing the chart.**  Let `f` and `f'` be two planar charts at the point `p` in which `K`
is the cross, both with targets containing the square `|re z| + |im z| ≤ 1`.  Then the two
standard pictures of a small size `ρ`, implanted through `f`, are also obtained by implanting
through `f'` the two pictures of an arc system. -/
theorem exists_implantPicture_eq {K : Set S} {p : S} (f f' : OpenPartialHomeomorph S ℂ)
    (hp : p ∈ f.source) (hp0 : f p = 0) (hD : diamond 1 ⊆ f.target)
    (hK : f '' (K ∩ f.source) = cross ∩ f.target)
    (hp' : p ∈ f'.source) (hp0' : f' p = 0) (hD' : diamond 1 ⊆ f'.target)
    (hK' : f' '' (K ∩ f'.source) = cross ∩ f'.target) :
    ∃ (ρ : ℝ) (t : Fin 4 → ℝ) (β : Fin 4 → Set ℂ) (s : Fin 4), 0 < ρ ∧ ρ < 1 ∧
      IsArcSystem t β ∧
      implantPicture f K (picture (fun _ => ρ) (stdArc ρ) 0) =
        implantPicture f' K (picture t β s) ∧
      implantPicture f K (picture (fun _ => ρ) (stdArc ρ) 1) =
        implantPicture f' K (picture t β (s + 1)) := by
  have hχs : ∀ z ∈ (f.symm.trans f').source, z ∈ f.target ∧ f.symm z ∈ f'.source := by
    intro z hz
    rw [OpenPartialHomeomorph.trans_source] at hz
    exact hz
  have hfs0 : f.symm 0 = p := by rw [← hp0, f.left_inv hp]
  have h0s : (0 : ℂ) ∈ (f.symm.trans f').source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨hD ?_, ?_⟩
    · show |(0 : ℂ).re| + |(0 : ℂ).im| ≤ 1
      simp
    · rw [mem_preimage, hfs0]
      exact hp'
  have hχ0 : f.symm.trans f' 0 = 0 := by
    rw [OpenPartialHomeomorph.trans_apply, hfs0, hp0']
  have hiff : ∀ z ∈ (f.symm.trans f').source, (f.symm.trans f' z ∈ cross ↔ z ∈ cross) := by
    intro z hz
    obtain ⟨h1, h2⟩ := hχs z hz
    have h3 := symm_mem_iff_mem_cross f' hK' (f'.map_source h2)
    rw [f'.left_inv h2] at h3
    rw [OpenPartialHomeomorph.trans_apply, ← h3, symm_mem_iff_mem_cross f hK h1]
  have hcross : f.symm.trans f' '' (cross ∩ (f.symm.trans f').source) =
      cross ∩ (f.symm.trans f').target := by
    ext w
    constructor
    · rintro ⟨z, ⟨hzc, hzs⟩, rfl⟩
      exact ⟨(hiff z hzs).mpr hzc, (f.symm.trans f').map_source hzs⟩
    · rintro ⟨hwc, hwt⟩
      have h1 := hiff _ ((f.symm.trans f').map_target hwt)
      rw [(f.symm.trans f').right_inv hwt] at h1
      exact ⟨_, ⟨h1.mp hwc, (f.symm.trans f').map_target hwt⟩, (f.symm.trans f').right_inv hwt⟩
  obtain ⟨ρ, hρ0, hρ1, hsub, himg⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      diamond ρ ⊆ (f.symm.trans f').source ∧
      ∀ z ∈ diamond ρ, |(f.symm.trans f' z).re| + |(f.symm.trans f' z).im| < 1 := by
    have hopen : IsOpen {w : ℂ | |w.re| + |w.im| < 1} :=
      isOpen_lt ((continuous_abs.comp Complex.continuous_re).add
        (continuous_abs.comp Complex.continuous_im)) continuous_const
    have hU : (f.symm.trans f').source ∩ f.symm.trans f' ⁻¹' {w : ℂ | |w.re| + |w.im| < 1} ∈
        𝓝 (0 : ℂ) :=
      Filter.inter_mem ((f.symm.trans f').open_source.mem_nhds h0s)
        (((f.symm.trans f').continuousAt h0s).preimage_mem_nhds
          (hopen.mem_nhds (by rw [hχ0]; simp)))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    have hin : ∀ z ∈ diamond (min (ε / 2) (1 / 2)), z ∈ Metric.ball (0 : ℂ) ε := by
      intro z hz
      have hz' : |z.re| + |z.im| ≤ min (ε / 2) (1 / 2) := hz
      rw [Metric.mem_ball, dist_zero_right]
      have := Complex.norm_le_abs_re_add_abs_im z
      have := min_le_left (ε / 2) (1 / 2)
      linarith
    refine ⟨min (ε / 2) (1 / 2), lt_min (by positivity) (by norm_num),
      lt_of_le_of_lt (min_le_right _ _) (by norm_num), fun z hz => (hball (hin z hz)).1,
      fun z hz => (hball (hin z hz)).2⟩
  obtain ⟨t, β, s, hsys, hin, h02, h13⟩ :=
    exists_isArcSystem_of_chart (f.symm.trans f') hχ0 hcross hρ0 hsub himg
  have hE : f.symm.trans f' '' diamond ρ ⊆ diamond 1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact (himg z hz).le
  have hEc : cross ∩ f.symm.trans f' '' diamond ρ =
      ⋃ j : Fin 4, segment ℝ 0 ((t j : ℂ) * I ^ (j : ℕ)) := by
    rw [← hin]
    ext w
    constructor
    · rintro ⟨hwc, z, hz, rfl⟩
      exact ⟨z, ⟨(hiff z (hsub hz)).mp hwc, hz⟩, rfl⟩
    · rintro ⟨z, ⟨hzc, hz⟩, rfl⟩
      exact ⟨(hiff z (hsub hz)).mpr hzc, z, hz, rfl⟩
  have hsymm : ∀ X ⊆ diamond ρ, f'.symm '' (f.symm.trans f' '' X) = f.symm '' X := by
    intro X hX
    rw [image_image]
    exact image_congr fun z hz => f'.left_inv (hχs z (hsub (hX hz))).2
  have hstd := isArcSystem_stdArc hρ0 hρ1
  have hA : ∀ j k : Fin 4, stdArc ρ j ∪ stdArc ρ k ⊆ diamond ρ := fun j k =>
    union_subset (stdArc_subset_diamond hρ0.le j) (stdArc_subset_diamond hρ0.le k)
  have h3 : ∀ s : Fin 4, s + 1 + 2 = s + 3 := by decide
  refine ⟨ρ, t, β, s, hρ0, hρ1, hsys, ?_, ?_⟩
  · rw [implantPicture_picture_eq f hD hK hstd 0 (diamond_subset_diamond hρ1.le)
      (cross_inter_diamond hρ0.le), implantPicture_picture_eq f' hD' hK' hsys s hE hEc, ← h02,
      hsymm _ subset_rfl, hsymm _ (hA 0 2)]
    rfl
  · rw [implantPicture_picture_eq f hD hK hstd 1 (diamond_subset_diamond hρ1.le)
      (cross_inter_diamond hρ0.le), implantPicture_picture_eq f' hD' hK' hsys (s + 1) hE hEc,
      h3, ← h13, hsymm _ subset_rfl, hsymm _ (hA 1 3)]
    rfl

/-! ### The theorem -/

/-- **The resolutions of a crossing do not depend on the chart.**  On a Hausdorff space with a
closed set of marked points, two pairs of resolutions of `K` at the same crossing agree up to
ambient isotopy, possibly after exchanging the two members of one pair. -/
theorem IsResolution.ambientIsotopic_or [T2Space S] {M K K₁ K₂ K₁' K₂' : Set S} {p : S}
    (hM : IsClosed M) (h : IsResolution M K p K₁ K₂) (h' : IsResolution M K p K₁' K₂') :
    (AmbientIsotopic M K₁ K₁' ∧ AmbientIsotopic M K₂ K₂') ∨
      (AmbientIsotopic M K₁ K₂' ∧ AmbientIsotopic M K₂ K₁') := by
  obtain ⟨f, c, hc, hc1, hp, hp0, hD, hfM, hK, rfl, rfl⟩ := h.exists_chart hM
  obtain ⟨f', c', hc', hc1', hp', hp0', hD', hfM', hK', rfl, rfl⟩ := h'.exists_chart hM
  obtain ⟨ρ, t, β, s, hρ, hρ1, hβ, e0, e1⟩ :=
    exists_implantPicture_eq f f' hp hp0 hD hK hp' hp0' hD' hK'
  have a0 : AmbientIsotopic M (implantPicture f K (picture (fun _ => c) (stdArc c) 0))
      (implantPicture f' K (picture (fun _ => c') (stdArc c') s)) := by
    have h1 := ambientIsotopic_implantPicture f hD hfM (isArcSystem_stdArc hc hc1)
      (isArcSystem_stdArc hρ hρ1) 0 K
    rw [e0] at h1
    exact exists_isotopy_trans h1
      (ambientIsotopic_implantPicture f' hD' hfM' hβ (isArcSystem_stdArc hc' hc1') s K)
  have a1 : AmbientIsotopic M (implantPicture f K (picture (fun _ => c) (stdArc c) 1))
      (implantPicture f' K (picture (fun _ => c') (stdArc c') (s + 1))) := by
    have h1 := ambientIsotopic_implantPicture f hD hfM (isArcSystem_stdArc hc hc1)
      (isArcSystem_stdArc hρ hρ1) 1 K
    rw [e1] at h1
    exact exists_isotopy_trans h1
      (ambientIsotopic_implantPicture f' hD' hfM' hβ (isArcSystem_stdArc hc' hc1') (s + 1) K)
  have h2 : picture (fun _ => c') (stdArc c') 2 = picture (fun _ => c') (stdArc c') 0 :=
    picture_add_two _ _ 0
  have h3 : picture (fun _ => c') (stdArc c') 3 = picture (fun _ => c') (stdArc c') 1 :=
    picture_add_two _ _ 1
  fin_cases s
  · exact Or.inl ⟨a0, a1⟩
  · refine Or.inr ⟨a0, ?_⟩
    have a1' := a1
    change AmbientIsotopic M _ (implantPicture f' K (picture (fun _ => c') (stdArc c') 2))
      at a1'
    rwa [h2] at a1'
  · refine Or.inl ⟨?_, ?_⟩
    · have a0' := a0
      change AmbientIsotopic M _ (implantPicture f' K (picture (fun _ => c') (stdArc c') 2))
        at a0'
      rwa [h2] at a0'
    · have a1' := a1
      change AmbientIsotopic M _ (implantPicture f' K (picture (fun _ => c') (stdArc c') 3))
        at a1'
      rwa [h3] at a1'
  · refine Or.inr ⟨?_, ?_⟩
    · have a0' := a0
      change AmbientIsotopic M _ (implantPicture f' K (picture (fun _ => c') (stdArc c') 3))
        at a0'
      rwa [h3] at a0'
    · have a1' := a1
      change AmbientIsotopic M _ (implantPicture f' K (picture (fun _ => c') (stdArc c') 0))
        at a1'
      exact a1'

end MarkedSurface
