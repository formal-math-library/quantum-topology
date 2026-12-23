/-
The perturbation of a collared family of tangles by ambient maps of the box has collars.
-/
import Canon.Lemmas.Tangle.PertFamily

/-!
# Collars of a perturbed family of tangles

Let `F` be a smooth family of tangles with collars, constant before the time `0` and after the
time `1`, and let `G` be its perturbation (`TangleB.IsPertFamily`) by small coefficients, for the
cut-off function of a box whose heights stay away from the top and bottom faces.  Near the two
ends of each arc the heights are close to those of the end points, uniformly in the time, so the
cut-off function vanishes there and `G` agrees with `F`: the arcs of `G` are vertical near their
ends.  The other points of the arcs of `F` stay at a positive distance from the two faces, by
compactness, and the perturbation moves the points at which the cut-off function does not vanish
by less than their distance from the faces.  Hence `G` has collars
(`TangleB.IsPertFamily.isCollared`).
-/

open Set Filter Topology Reidemeister.Smooth
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-- A finite family of positive numbers has a positive lower bound. -/
theorem exists_pos_forall_le_of_finite {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ m > 0, ∀ i, m ≤ f i := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min f
    exact ⟨f i₀, hf i₀, hi₀⟩

/-- Every member of a family that is constant before the time `0` and after the time `1` is a
member at a time of the unit interval. -/
theorem exists_mem_Icc_eq {F : ℝ → TangleB a c} (hconst0 : ∀ u ≤ 0, F u = F 0)
    (hconst1 : ∀ u, 1 ≤ u → F u = F 1) (u : ℝ) : ∃ u' ∈ Icc (0 : ℝ) 1, F u = F u' := by
  rcases le_total u 0 with h0 | h0
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, hconst0 u h0⟩
  · rcases le_total 1 u with h1 | h1
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, hconst1 u h1⟩
    · exact ⟨u, ⟨h0, h1⟩, rfl⟩

/-- In a smooth family that is constant before the time `0` and after the time `1`, the heights
of the points of the arcs near their two ends are uniformly close to the heights of the ends. -/
theorem exists_forall_abs_height_sub_lt {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    (hconst0 : ∀ u ≤ 0, F u = F 0) (hconst1 : ∀ u, 1 ≤ u → F u = F 1) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ δ > 0, ∀ u i t, (|t| < δ → |((F u).arc i t).2.2 - ((F u).arc i 0).2.2| < ζ) ∧
      (|t - 1| < δ → |((F u).arc i t).2.2 - ((F u).arc i 1).2.2| < ζ) := by
  have hc : ∀ i, Continuous fun z : ℝ × ℝ => (F z.2).arc i z.1 := fun i =>
    (hF.contDiff_arc i).continuous.comp (continuous_snd.prodMk continuous_fst)
  have key : ∀ (t₀ : ℝ) (i : Fin a), ∀ᶠ t in 𝓝 t₀, ∀ u ∈ Icc (0 : ℝ) 1,
      |((F u).arc i t).2.2 - ((F u).arc i t₀).2.2| < ζ := by
    intro t₀ i
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun u _ => ?_
    have h1 : Continuous fun z : ℝ × ℝ => |((F z.2).arc i z.1).2.2 - ((F z.2).arc i t₀).2.2| :=
      ((hc i).snd.snd.sub (((hc i).comp (continuous_const.prodMk continuous_snd)).snd.snd)).abs
    have h2 : |((F u).arc i t₀).2.2 - ((F u).arc i t₀).2.2| < ζ := by simpa using hζ
    exact (h1.tendsto (t₀, u)).eventually (gt_mem_nhds h2)
  have h0 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, ∀ u ∈ Icc (0 : ℝ) 1,
      |((F u).arc i t).2.2 - ((F u).arc i 0).2.2| < ζ := eventually_all.2 (key 0)
  have h1 : ∀ᶠ t in 𝓝 (1 : ℝ), ∀ i, ∀ u ∈ Icc (0 : ℝ) 1,
      |((F u).arc i t).2.2 - ((F u).arc i 1).2.2| < ζ := eventually_all.2 (key 1)
  obtain ⟨δ₀, hδ₀, h0'⟩ := Metric.eventually_nhds_iff.1 h0
  obtain ⟨δ₁, hδ₁, h1'⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun u i t => ?_⟩
  obtain ⟨u', hu', hFu⟩ := exists_mem_Icc_eq hconst0 hconst1 u
  rw [hFu]
  refine ⟨fun ht => h0' (y := t) ?_ i u' hu', fun ht => h1' (y := t) ?_ i u' hu'⟩
  · rw [Real.dist_eq, sub_zero]
    exact ht.trans_le (min_le_left _ _)
  · rw [Real.dist_eq]
    exact ht.trans_le (min_le_right _ _)

/-- In a smooth family that is constant before the time `0` and after the time `1`, the points
of the arcs at the parameters of a closed interval strictly inside the unit interval stay at a
positive distance from the top and bottom faces. -/
theorem exists_forall_le_height {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    (hconst0 : ∀ u ≤ 0, F u = F 0) (hconst1 : ∀ u, 1 ≤ u → F u = F 1) {η : ℝ} (hη : 0 < η) :
    ∃ ζ₁ > 0, ∀ u i, ∀ t ∈ Icc η (1 - η),
      ζ₁ ≤ ((F u).arc i t).2.2 ∧ ((F u).arc i t).2.2 ≤ (F 0).height - ζ₁ := by
  have key : ∀ i : Fin a, ∃ m > 0, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc η (1 - η),
      m ≤ min ((F z.1).arc i z.2).2.2 ((F 0).height - ((F z.1).arc i z.2).2.2) := by
    intro i
    have hc : Continuous fun z : ℝ × ℝ => (F z.1).arc i z.2 := (hF.contDiff_arc i).continuous
    have hg : Continuous fun z : ℝ × ℝ =>
        min ((F z.1).arc i z.2).2.2 ((F 0).height - ((F z.1).arc i z.2).2.2) :=
      hc.snd.snd.min (continuous_const.sub hc.snd.snd)
    have hpos : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc η (1 - η),
        0 < min ((F z.1).arc i z.2).2.2 ((F 0).height - ((F z.1).arc i z.2).2.2) := by
      intro z hz
      obtain ⟨-, -, -, -, h5, h6⟩ := (F z.1).arc_mem_openBox i z.2
        ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
      rw [hF.height_eq z.1 0] at h6
      exact lt_min h5 (by linarith)
    obtain ⟨m, hm, hle⟩ := (isCompact_Icc.prod isCompact_Icc).exists_forall_le' hg.continuousOn
      hpos
    exact ⟨m, hm, hle⟩
  choose mi hmi hle using key
  obtain ⟨m₀, hm₀, hm₀le⟩ := exists_pos_forall_le_of_finite mi hmi
  refine ⟨m₀, hm₀, fun u i t ht => ?_⟩
  obtain ⟨u', hu', hFu⟩ := exists_mem_Icc_eq hconst0 hconst1 u
  rw [hFu]
  have hb := (hm₀le i).trans (hle i (u', t) ⟨hu', ht⟩)
  rw [le_min_iff] at hb
  exact ⟨hb.1, by linarith [hb.2]⟩

/-- **The perturbed family has collars.**  The perturbation of a collared smooth family, constant
before the time `0` and after the time `1`, by small coefficients and for a cut-off function that
vanishes at the heights near the top and bottom faces, is a collared family. -/
theorem IsPertFamily.isCollared {F G : ℝ → TangleB a c} {S D : ℕ}
    {p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)} {m ζ ε η : ℝ}
    (h : IsPertFamily S D (boxCut m ζ (F 0).width (F 0).height) p F G)
    (hF : IsSmoothFamily F) (hcol : IsCollared F η (2 * ζ))
    (hconst0 : ∀ u ≤ 0, F u = F 0) (hconst1 : ∀ u, 1 ≤ u → F u = F 1) (hε : ε ≤ ζ / 2)
    (hp : IsSmallPert S D (boxCut m ζ (F 0).width (F 0).height) (F 0).width (F 0).height ε p) :
    ∃ η' ζ', IsCollared G η' ζ' := by
  obtain ⟨hη, hη2, hζ2, hbot, htop, hmid, hcirc⟩ := hcol
  have hζ : 0 < ζ := by linarith
  obtain ⟨δ, hδ, hnear⟩ := exists_forall_abs_height_sub_lt hF hconst0 hconst1 hζ
  obtain ⟨η', hη', hη'le, hη'δ⟩ : ∃ η' > 0, η' ≤ η ∧ η' < δ :=
    ⟨min η (δ / 2), lt_min hη (by positivity), min_le_left _ _,
      lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
  obtain ⟨ζ₁, hζ₁, hfar⟩ := exists_forall_le_height hF hconst0 hconst1 hη'
  -- near the ends of the arcs the cut-off function vanishes
  have hcut0 : ∀ u i t, t ∈ Icc 0 η' ∨ t ∈ Icc (1 - η') 1 →
      boxCut m ζ (F 0).width (F 0).height ((F u).arc i t) = 0 := by
    intro u i t ht
    by_contra hne
    obtain ⟨-, -, h5, h6⟩ := boxCut_ne_zero_iff.1 hne
    rcases ht with ht | ht
    · have h1 := (hnear u i t).1 (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])
      have h2 := ((F u).arc_zero_mem i).2.2.2
      rw [hF.height_eq u 0] at h2
      rw [abs_sub_lt_iff] at h1
      rcases h2 with h2 | h2 <;> rw [h2] at h1 <;> linarith [h1.1, h1.2]
    · have h1 := (hnear u i t).2 (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])
      have h2 := ((F u).arc_one_mem i).2.2.2
      rw [hF.height_eq u 0] at h2
      rw [abs_sub_lt_iff] at h1
      rcases h2 with h2 | h2 <;> rw [h2] at h1 <;> linarith [h1.1, h1.2]
  have hGarc : ∀ u i t, t ∈ Icc 0 η' ∨ t ∈ Icc (1 - η') 1 → (G u).arc i t = (F u).arc i t :=
    fun u i t ht => (h.curve_eq u (Sum.inl i) t).trans (pertMap_of_eq_zero (hcut0 u i t ht) p _)
  -- the perturbation keeps the points away from the top and bottom faces
  have hheight : ∀ u (k : Fin a ⊕ Fin c) t, t ∈ familyDomain k → ∀ lo, lo ≤ ζ / 2 →
      lo ≤ (familyCurve F k u t).2.2 → (familyCurve F k u t).2.2 ≤ (F 0).height - lo →
      lo ≤ (familyCurve G k u t).2.2 ∧ (familyCurve G k u t).2.2 ≤ (F 0).height - lo := by
    intro u k t ht lo hlo h1 h2
    rw [h.curve_eq]
    by_cases h0 : boxCut m ζ (F 0).width (F 0).height (familyCurve F k u t) = 0
    · rw [pertMap_of_eq_zero h0]
      exact ⟨h1, h2⟩
    · obtain ⟨-, -, h5, h6⟩ := boxCut_ne_zero_iff.1 h0
      have hlt := hp.norm_pertMap_sub_lt (abs_damping_le_one u)
        (hF.familyCurve_mem_closedBox u ht)
      have hdz : |(pertMap S D (boxCut m ζ (F 0).width (F 0).height) p (damping u)
          (familyCurve F k u t)).2.2 - (familyCurve F k u t).2.2| < ε :=
        lt_of_le_of_lt ((norm_snd_le (_ - _ : ℝ × ℝ × ℝ).2).trans (norm_snd_le _)) hlt
      rw [abs_sub_lt_iff] at hdz
      constructor <;> linarith [hdz.1, hdz.2]
  refine ⟨η', min ζ₁ (ζ / 2), hη', lt_of_le_of_lt hη'le hη2, lt_min hζ₁ (by positivity),
    fun u i t ht => ?_, fun u i t ht => ?_, fun u i t ht => ?_, fun u j t => ?_⟩
  · rw [hGarc u i t (Or.inl ht), hGarc u i 0 (Or.inl ⟨le_rfl, hη'.le⟩)]
    exact hbot u i t ⟨ht.1, ht.2.trans hη'le⟩
  · rw [hGarc u i t (Or.inr ht), hGarc u i 1 (Or.inr ⟨by linarith, le_rfl⟩)]
    exact htop u i t ⟨by linarith [ht.1], ht.2⟩
  · rw [h.height_eq, hF.height_eq u 0]
    have h1 : ζ₁ ≤ (familyCurve F (Sum.inl i) u t).2.2 ∧
        (familyCurve F (Sum.inl i) u t).2.2 ≤ (F 0).height - ζ₁ := hfar u i t ht
    exact hheight u (Sum.inl i) t ⟨by linarith [ht.1], by linarith [ht.2]⟩ _ (min_le_right _ _)
      ((min_le_left _ _).trans h1.1) (by linarith [h1.2, min_le_left ζ₁ (ζ / 2)])
  · rw [h.height_eq, hF.height_eq u 0]
    have h1 : 2 * ζ ≤ (familyCurve F (Sum.inr j) u t).2.2 ∧
        (familyCurve F (Sum.inr j) u t).2.2 ≤ (F u).height - 2 * ζ := hcirc u j t
    rw [hF.height_eq u 0] at h1
    exact hheight u (Sum.inr j) t (mem_univ _) _ (min_le_right _ _)
      (by linarith [min_le_right ζ₁ (ζ / 2), h1.1])
      (by linarith [min_le_right ζ₁ (ζ / 2), h1.2])

end TangleB
