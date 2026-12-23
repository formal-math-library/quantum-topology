/-
The image of the unit circle under a homeomorphism of the plane is made round by an isotopy of
the one-point compactification.
-/
import Canon.Lemmas.Surface.CurveToCircle
import Canon.Lemmas.Topology.SphereMappingClass.Extension

/-!
# Making the image of the unit circle round

A homeomorphism `g` of the plane maps the unit circle onto a Jordan curve with `g 0` inside.  A
translation moves `g 0` to the origin, an isotopy of the plane with compact support
(`Surface.exists_isotopy_sphere_of_isJordanCurve`, from the Jordan–Schoenflies theorem) moves
the curve onto a round circle about the origin, and a dilation makes its radius `1`.  Each of
the three steps is the last stage of a family of homeomorphisms of the plane that starts at the
identity and is proper uniformly in the time, so it does not change the isotopy class of the
extension of `g` to the one-point compactification of the plane.

## Main statements

* `Homeomorph.isotopicB_onePointCongr_trans`: following a homeomorphism of the plane by the last
  stage of such a family does not change the isotopy class of its extension.
* `Homeomorph.exists_isotopicB_image_sphere`: a homeomorphism of the plane is isotopic, on the
  one-point compactification, to one that maps the unit circle onto itself.
-/

open Metric OnePoint Set

namespace Homeomorph

/-- A homeomorphism of the plane is proper: the points of large norm have images of large
norm. -/
theorem exists_forall_lt_norm_apply (g : ℂ ≃ₜ ℂ) (R : ℝ) :
    ∃ R' : ℝ, ∀ z, R' < ‖z‖ → R < ‖g z‖ := by
  have hc : IsCompact (g ⁻¹' closedBall (0 : ℂ) R) := by
    rw [← Homeomorph.image_symm]
    exact (isCompact_closedBall 0 R).image g.symm.continuous
  obtain ⟨R', hR'⟩ := hc.isBounded.subset_closedBall (0 : ℂ)
  refine ⟨R', fun z hz => ?_⟩
  by_contra hle
  have hmem : z ∈ g ⁻¹' closedBall (0 : ℂ) R := by
    rw [mem_preimage, mem_closedBall_zero_iff]
    exact not_lt.mp hle
  exact absurd (mem_closedBall_zero_iff.mp (hR' hmem)) (not_le.mpr hz)

/-- A homeomorphism of the plane followed by the last stage of a family of homeomorphisms of
the plane that starts at the identity, is continuous in the time and the point, and is proper
uniformly in the time, is isotopic to it on the one-point compactification. -/
theorem isotopicB_onePointCongr_trans (g : ℂ ≃ₜ ℂ) (A : unitInterval → ℂ ≃ₜ ℂ)
    (hA : Continuous fun p : unitInterval × ℂ => A p.1 p.2) (h0 : A 0 = Homeomorph.refl ℂ)
    (hprop : ∀ R : ℝ, ∃ R' : ℝ, ∀ t z, R' < ‖z‖ → R < ‖A t z‖) :
    g.onePointCongr.IsotopicB (g.trans (A 1)).onePointCongr := by
  refine isotopicB_onePointCongr_of_proper g (g.trans (A 1))
    ⟨fun p => A p.1 (g p.2), hA.comp (continuous_fst.prodMk (g.continuous.comp continuous_snd))⟩
    (fun z => ?_) (fun z => rfl) (fun t => (g.trans (A t)).isHomeomorph) fun R => ?_
  · change A 0 (g z) = g z
    rw [h0]
    rfl
  · obtain ⟨R₁, hR₁⟩ := hprop R
    obtain ⟨R', hR'⟩ := exists_forall_lt_norm_apply g R₁
    exact ⟨R', fun t z hz => hR₁ t (g z) (hR' z hz)⟩

/-- The translations `z ↦ z - t c`, `0 ≤ t ≤ 1`. -/
noncomputable def translationFamily (c : ℂ) (t : unitInterval) : ℂ ≃ₜ ℂ :=
  Homeomorph.subRight (((t : ℝ) : ℂ) * c)

theorem translationFamily_apply (c : ℂ) (t : unitInterval) (z : ℂ) :
    translationFamily c t z = z - ((t : ℝ) : ℂ) * c :=
  rfl

/-- The dilations `z ↦ (1 - t + t s) z`, `0 ≤ t ≤ 1`, for `s > 0`. -/
noncomputable def dilationFamily {s : ℝ} (hs : 0 < s) (t : unitInterval) : ℂ ≃ₜ ℂ :=
  Homeomorph.mulLeft₀ (((1 - (t : ℝ) + (t : ℝ) * s : ℝ)) : ℂ) (by
    have h0 := t.2.1
    have h1 := t.2.2
    have : 0 < 1 - (t : ℝ) + (t : ℝ) * s := by
      rcases eq_or_lt_of_le h0 with h | h
      · rw [← h]; norm_num
      · have := mul_pos h hs
        linarith
    exact_mod_cast this.ne')

theorem dilationFamily_apply {s : ℝ} (hs : 0 < s) (t : unitInterval) (z : ℂ) :
    dilationFamily hs t z = ((1 - (t : ℝ) + (t : ℝ) * s : ℝ) : ℂ) * z :=
  rfl

/-- **Making the image of the unit circle round.**  A homeomorphism of the plane is isotopic, on
the one-point compactification, to a homeomorphism that maps the unit circle onto itself. -/
theorem exists_isotopicB_image_sphere (g : ℂ ≃ₜ ℂ) :
    ∃ g' : ℂ ≃ₜ ℂ, g' '' sphere 0 1 = sphere 0 1 ∧
      g.onePointCongr.IsotopicB g'.onePointCongr := by
  -- the translation that moves `g 0` to the origin
  set c : ℂ := g 0 with hc
  have hT : g.onePointCongr.IsotopicB (g.trans (translationFamily c 1)).onePointCongr := by
    refine isotopicB_onePointCongr_trans g (translationFamily c) ?_ ?_ fun R => ?_
    · simp only [translationFamily_apply]
      fun_prop
    · ext z
      simp [translationFamily_apply]
    · refine ⟨R + ‖c‖, fun t z hz => ?_⟩
      rw [translationFamily_apply]
      have h1 : ‖((t : ℝ) : ℂ) * c‖ ≤ ‖c‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg t.2.1]
        exact mul_le_of_le_one_left (norm_nonneg c) t.2.2
      have h2 := norm_sub_norm_le z (((t : ℝ) : ℂ) * c)
      linarith
  set g₁ : ℂ ≃ₜ ℂ := g.trans (translationFamily c 1) with hg₁
  have hg₁0 : g₁ 0 = 0 := by
    change translationFamily c 1 (g 0) = 0
    rw [translationFamily_apply, ← hc]
    simp
  -- the image of the unit circle is a Jordan curve around the origin
  set J : Set ℂ := g₁ '' sphere 0 1 with hJ
  have hJc : Jordan.IsJordanCurve J := (Jordan.isJordanCurve_sphere one_pos).image g₁
  have h0J : (0 : ℂ) ∈ Jordan.inside J := by
    rw [hJ, Jordan.inside_image, Jordan.inside_sphere one_pos]
    exact ⟨0, mem_ball_self one_pos, hg₁0⟩
  obtain ⟨a, ha, hball⟩ : ∃ a > 0, closedBall (0 : ℂ) a ⊆ Jordan.inside J := by
    obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.1 hJc.isOpen_inside 0 h0J
    exact ⟨δ / 2, half_pos hδ, (closedBall_subset_ball (half_lt_self hδ)).trans hδsub⟩
  obtain ⟨b, hb⟩ := hJc.isCompact.isBounded.subset_ball (0 : ℂ)
  obtain ⟨K, hKc, hK0, hK1, -, hKout⟩ :=
    Surface.exists_isotopy_sphere_of_isJordanCurve hJc ha hball hb
  have hKiso : g₁.onePointCongr.IsotopicB (g₁.trans (K 1)).onePointCongr := by
    refine isotopicB_onePointCongr_trans g₁ K hKc hK0 fun R => ⟨max R b, fun t z hz => ?_⟩
    rw [hKout t z ((le_max_right R b).trans hz.le)]
    exact (le_max_left R b).trans_lt hz
  -- the dilation that makes the radius `1`
  set r : ℝ := 17 * a / 18 with hr
  have hr0 : 0 < r := by positivity
  have hs : 0 < r⁻¹ := inv_pos.mpr hr0
  set g₂ : ℂ ≃ₜ ℂ := g₁.trans (K 1) with hg₂
  have hD : g₂.onePointCongr.IsotopicB (g₂.trans (dilationFamily hs 1)).onePointCongr := by
    refine isotopicB_onePointCongr_trans g₂ (dilationFamily hs) ?_ ?_ fun R => ?_
    · simp only [dilationFamily_apply]
      fun_prop
    · ext z
      simp [dilationFamily_apply]
    · have hm : 0 < min 1 r⁻¹ := lt_min one_pos hs
      refine ⟨|R| / min 1 r⁻¹, fun t z hz => ?_⟩
      rw [dilationFamily_apply, norm_mul, Complex.norm_real]
      have h0 := t.2.1
      have h1 := t.2.2
      have hge : min 1 r⁻¹ ≤ 1 - (t : ℝ) + (t : ℝ) * r⁻¹ := by
        have h2 : (t : ℝ) * min 1 r⁻¹ ≤ (t : ℝ) * r⁻¹ :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) h0
        have h3 : (1 - (t : ℝ)) * min 1 r⁻¹ ≤ (1 - (t : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
        nlinarith
      have hpos : 0 < 1 - (t : ℝ) + (t : ℝ) * r⁻¹ := hm.trans_le hge
      rw [Real.norm_of_nonneg hpos.le]
      have h4 : |R| < min 1 r⁻¹ * ‖z‖ := by
        rwa [div_lt_iff₀ hm, mul_comm] at hz
      calc R ≤ |R| := le_abs_self R
        _ < min 1 r⁻¹ * ‖z‖ := h4
        _ ≤ (1 - (t : ℝ) + (t : ℝ) * r⁻¹) * ‖z‖ :=
          mul_le_mul_of_nonneg_right hge (norm_nonneg z)
  refine ⟨g₂.trans (dilationFamily hs 1), ?_, hT.trans (hKiso.trans hD)⟩
  -- the image of the unit circle
  have himg : g₂ '' sphere 0 1 = sphere 0 r := by
    have h : ⇑g₂ = K 1 ∘ g₁ := rfl
    rw [h, image_comp, ← hJ, hK1]
  have h : ⇑(g₂.trans (dilationFamily hs 1)) = dilationFamily hs 1 ∘ g₂ := rfl
  rw [h, image_comp, himg]
  ext z
  simp only [mem_image, mem_sphere_iff_norm, sub_zero, dilationFamily_apply, Set.Icc.coe_one,
    sub_self, zero_add, one_mul]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le, hw, inv_mul_cancel₀ hr0.ne']
  · intro hz
    refine ⟨(r : ℂ) * z, ?_, ?_⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hz, mul_one]
    · rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hr0.ne', Complex.ofReal_one, one_mul]

end Homeomorph
