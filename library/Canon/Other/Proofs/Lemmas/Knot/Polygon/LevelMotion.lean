import Canon.Other.Proofs.Lemmas.Knot.Polygon.LevelDirection
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.PolygonRounding

/-!
# Directed motions between polygons with level directions

Disjoint embedded polygons with level directions are carried by a directed motion onto their small
roundings with the velocities as directions, and an isotopy of links is one of their velocities.
So two families of polygons whose roundings are isotopic are joined, with their level directions,
by one directed motion.

## Main results

* `Canon.Link.IsIsotopic.exists_isDirectedMotion`
* `Canon.Polygon.exists_isDirectedMotion_of_isIsotopic`
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff RealInnerProductSpace

namespace Canon

private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The unit velocities of closed curves. -/
private def unitVelocity {ι : Type*} (γ : ι → ℝ → Space) (i : ι) (t : ℝ) : Space :=
  ‖deriv (γ i) t‖⁻¹ • deriv (γ i) t

/-- **An isotopy is a directed motion**, with the velocities as directions. -/
theorem Link.IsIsotopic.exists_isDirectedMotion {L L' : Link} (h : L.IsIsotopic L') :
    ∃ (e : Fin L.numComponents ≃ Fin L'.numComponents)
      (H V : ℝ → Fin L.numComponents → ℝ → Space), IsDirectedMotion H V ∧
      H 0 = L.curve ∧ V 0 = (fun i t => ‖deriv (L.curve i) t‖⁻¹ • deriv (L.curve i) t) ∧
      H 1 = (fun i => L'.curve (e i)) ∧
      V 1 = fun i t => ‖deriv (L'.curve (e i)) t‖⁻¹ • deriv (L'.curve (e i)) t := by
  obtain ⟨e, F, G, hK, hF0, hF1, hG1⟩ := h.exists_smooth_motions
  obtain ⟨hFs, hFp, hFr, hFi⟩ := hK F (by simp)
  obtain ⟨hGs, hGp, hGr, hGi⟩ := hK G (by simp)
  have hm := (isDirectedMotion_smooth hFs hFp hFr hFi).trans
    (isDirectedMotion_smooth hGs hGp hGr hGi) (by simp [hF1]) (by simp [hF1])
  refine ⟨e, _, _, hm, ?_, ?_, ?_, ?_⟩ <;> norm_num [hF0, hG1]

namespace Polygon

/-- Curves of hinges have bounded speed. -/
private theorem exists_speed {m : ℕ} {p : ℕ → Space} {τ : ℕ → ℝ} {r : ℝ → ℝ}
    (hr : ∀ x y, |r x - r y| ≤ |x - y|) (hc : Continuous (curve m p τ r)) :
    ∃ C, ∀ s t, |t - s| < 1 → ‖curve m p τ r t - curve m p τ r s‖ ≤ C * |t - s| := by
  set C := ‖velocity m p τ (m - 1)‖ + ∑ l ∈ Finset.range (m + 1), ‖bend m p τ l‖
  refine ⟨C, fun s t hst => norm_sub_le_of_periodic (curve_periodic _) (fun s hs t ht => ?_) hst⟩
  have h01 : ∀ a b, a ∈ Ico (0 : ℝ) 1 → b ∈ Ico (0 : ℝ) 1 →
      ‖curve m p τ r b - curve m p τ r a‖ ≤ C * |b - a| := fun a b ha hb => by
    simp only [curve, Int.fract_eq_self.2 ha, Int.fract_eq_self.2 hb, hinged]
    rw [show p 0 + b • velocity m p τ (m - 1) +
        ∑ k ∈ Finset.range (m + 1), r (b - τ k) • bend m p τ k -
        (p 0 + a • velocity m p τ (m - 1) +
          ∑ k ∈ Finset.range (m + 1), r (a - τ k) • bend m p τ k) =
      (b - a) • velocity m p τ (m - 1) +
        ∑ k ∈ Finset.range (m + 1), (r (b - τ k) - r (a - τ k)) • bend m p τ k by
        simp only [sub_smul, Finset.sum_sub_distrib]; abel, add_mul, Finset.sum_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun k _ => ?_))) <;> rw [norm_smul, Real.norm_eq_abs, mul_comm]
    refine mul_le_mul_of_nonneg_left ((hr _ _).trans_eq ?_) (norm_nonneg _)
    rw [sub_sub_sub_cancel_right]
  have hcont : Continuous fun x => ‖curve m p τ r t - curve m p τ r x‖ :=
    (continuous_const.sub hc).norm
  have hlim : ∀ a ∈ Ico (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      ‖curve m p τ r b - curve m p τ r a‖ ≤ C * |b - a| := fun a ha b hb => by
    have hb' : b ∈ closure (Ico (0 : ℝ) 1) := by rwa [closure_Ico zero_ne_one]
    refine le_on_closure (f := fun y => ‖curve m p τ r y - curve m p τ r a‖)
      (g := fun y => C * |y - a|) (fun y hy => h01 a y ha hy)
      (hc.sub continuous_const).norm.continuousOn (by fun_prop) hb'
  have hs' : s ∈ closure (Ico (0 : ℝ) 1) := by rwa [closure_Ico zero_ne_one]
  exact le_on_closure (f := fun x => ‖curve m p τ r t - curve m p τ r x‖)
    (g := fun x => C * |t - x|) (fun x hx => hlim x hx t ht) hcont.continuousOn (by fun_prop) hs'

variable {k : ℕ} {m : Fin k → ℕ} {p : Fin k → ℕ → Space} {v : Fin k → ℝ → Space}
  (he : ∀ i, IsEmbedded (m i) (p i))
  (hd : ∀ i j, i ≠ j → Disjoint (pointSet (m i) (p i)) (pointSet (m j) (p j)))
  (hv : ∀ i, IsLevelDirection (m i) (p i) (v i))
include he hd hv

/-- Polygons at rest, with their level directions. -/
theorem isDirectedMotion_polygons :
    IsDirectedMotion (fun _ i => curve (m i) (p i) (uniformTime (m i)) (max · 0)) fun _ => v := by
  have hτ := fun i => isTimed_uniformTime (he i).pos (he i).closed
  obtain ⟨δ₀, hδ₀, H⟩ := exists_rounding_width he hd
  obtain ⟨-, -, hinj⟩ := H (δ₀ / 2) ⟨half_pos hδ₀, half_lt_self hδ₀⟩
  choose c hc r hr δ hδ hP _ using fun i => (hv i).exists_directed (he i)
  have hev : ∀ i, ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ c i ∧ η ≤ r i := fun i => by
    filter_upwards [Ioo_mem_nhdsGT (hc i), Ioo_mem_nhdsGT (hr i)] with η h h'
      using ⟨h.2.le, h'.2.le⟩
  obtain ⟨η, hη, hall⟩ := (eventually_mem_nhdsWithin.and (eventually_all.2 hev)).exists
  refine ⟨fun i => (hτ i).continuous_curve.comp continuous_snd, fun _ i => curve_periodic _,
    fun _ _ i j s t e => hinj _ (.inl rfl) i j s t e,
    fun i => (hv i).continuous.comp continuous_snd, fun _ i => (hv i).periodic,
    fun _ i t => (hv i).norm_eq t, ⟨η, hη, η, hη, fun u _ i s t hst => ?_⟩, ?_⟩
  rotate_left
  · choose C hC using fun i => exists_speed
      (fun x y => abs_max_sub_max_le_abs x y 0) (hτ i).continuous_curve
    obtain ⟨C₀, hC₀⟩ := Finite.exists_le C
    exact ⟨C₀, 1, one_pos, fun _ _ i s t hst => (hC i s t hst).trans
      (mul_le_mul_of_nonneg_right (hC₀ i) (abs_nonneg _))⟩
  exact (mul_le_mul_of_nonneg_right (hall i).1 (sq_nonneg _)).trans
    (hP i s t (hst.trans_le (hall i).2))

/-- **Polygons with level directions move onto their small roundings**, which end with their
velocities as directions. -/
private theorem exists_isDirectedMotion_rounding : ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀,
    ∃ H V : ℝ → Fin k → ℝ → Space, IsDirectedMotion H V ∧
      H 0 = (fun i => curve (m i) (p i) (uniformTime (m i)) (max · 0)) ∧ V 0 = v ∧
      H 1 = (fun i => curve (m i) (p i) (uniformTime (m i)) (smoothedMax δ)) ∧
      V 1 = unitVelocity fun i => curve (m i) (p i) (uniformTime (m i)) (smoothedMax δ) := by
  have hτ := fun i => isTimed_uniformTime (he i).pos (he i).closed
  set F := fun i => curve (m i) (p i) (uniformTime (m i)) (max · 0)
  have hF := isDirectedMotion_polygons he hd hv
  obtain ⟨δ₁, hδ₁, hW⟩ := exists_rounding_width he hd
  choose c hc r hr δ₂ hδ₂ _ hγ using fun i => (hv i).exists_directed (he i)
  choose c' hc' r' hr' δ₃ hδ₃ hmove using fun i => (hv i).exists_motion (he i)
  set B := fun i => ∑ l ∈ Finset.range (m i + 1), ‖bend (m i) (p i) (uniformTime (m i)) l‖
  -- distinct polygons are apart
  have hsep : ∀ i j, ∀ᶠ δ in 𝓝[>] (0 : ℝ), i ≠ j → ∀ s t, δ * B i + δ * B j < ‖F i s - F j t‖ := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · exact Eventually.of_forall fun _ h => absurd rfl h
    obtain ⟨d, hd0, hdd⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)) |>.exists_forall_le' (a := 0)
        (f := fun z : ℝ × ℝ => ‖F i z.1 - F j z.2‖)
        (((hτ i).continuous_curve.comp continuous_fst).sub
          ((hτ j).continuous_curve.comp continuous_snd)).norm.continuousOn
        fun z _ => norm_pos_iff.2 (sub_ne_zero.2 fun e => (hd i j hij).ne_of_mem
          (range_curve_max_uniformTime (hτ i) ▸ mem_range_self z.1)
          (range_curve_max_uniformTime (hτ j) ▸ mem_range_self z.2) e)
    refine (((continuous_id.mul continuous_const).add (continuous_id.mul
      continuous_const)).tendsto' 0 (0 : ℝ) (by simp) |>.eventually_lt_const hd0 |>.filter_mono
        nhdsWithin_le_nhds).mono fun δ hδ _ s t => hδ.trans_le ?_
    have := hdd (Int.fract s, Int.fract t) ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
      Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    simpa [F, curve] using this
  obtain ⟨δ₀, hδ₀, hall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((Eventually.and (eventually_all.2 fun i => eventually_all.2 (hsep i)) (Ioo_mem_nhdsGT hδ₁)).and
      (eventually_all.2 fun i => Eventually.and (Ioo_mem_nhdsGT (hδ₂ i)) (Ioo_mem_nhdsGT (hδ₃ i))))
  refine ⟨δ₀, hδ₀, fun δ hδ => ?_⟩
  obtain ⟨⟨hfar, hw⟩, hsmall⟩ := hall hδ
  obtain ⟨hgap, hreg, hinj⟩ := hW δ hw
  set G := fun i => curve (m i) (p i) (uniformTime (m i)) (smoothedMax δ)
  have hGs : ∀ i, ContDiff ℝ ∞ (G i) := fun i => (contDiff_curve_smoothedMax (U := ℝ)
    (P := fun _ => p i) (T := fun _ => uniformTime (m i)) (δ := fun _ => δ)
    (fun _ => contDiff_const) (fun _ => contDiff_const) contDiff_const (fun _ => hτ i)
    (fun _ => hδ.1) fun _ => hgap i).comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)
  have hclose : ∀ i t, ‖G i t - F i t‖ ≤ δ * B i := fun i t =>
    IsTimed.norm_curve_smoothedMax_sub_le hδ.1 t
  have hev : ∀ i, ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ c i ∧ η ≤ r i := fun i => by
    filter_upwards [Ioo_mem_nhdsGT (hc i), Ioo_mem_nhdsGT (hr i)] with η h h'
      using ⟨h.2.le, h'.2.le⟩
  obtain ⟨η, hη, hη'⟩ := (eventually_mem_nhdsWithin.and (eventually_all.2 hev)).exists
  have hsm : IsDirectedMotion (fun _ => G) fun _ => unitVelocity G :=
    isDirectedMotion_smooth (Γ := fun _ => G) (fun i => (hGs i).comp contDiff_snd)
      (fun _ i => curve_periodic _) (fun _ _ => hreg) fun _ _ i j s t e =>
        hinj _ (.inr ⟨δ, ⟨hδ.1, le_rfl⟩, rfl⟩) i j s t e
  have hG : IsDirectedMotion (fun _ => G) fun _ => v :=
    ⟨fun i => (hGs i).continuous.comp continuous_snd, fun _ i => curve_periodic _,
      fun _ _ i j s t e => hinj _ (.inr ⟨δ, ⟨hδ.1, le_rfl⟩, rfl⟩) i j s t e, hF.continuous_dir,
      hF.periodic_dir, hF.norm_dir, ⟨η, hη, η, hη, fun u _ i s t hst =>
        (mul_le_mul_of_nonneg_right (hη' i).1 (sq_nonneg _)).trans
          (hγ i δ (hsmall i).1 s t (hst.trans_le (hη' i).2)).1⟩, hsm.lipschitz⟩
  have h1 := hF.straight hG fun u hu i j s t e => by
    by_cases hij : i = j
    · subst hij
      exact ⟨rfl, (hmove i δ (hsmall i).2 u hu).2 s t e⟩
    · refine absurd ?_ (hfar i j hij s t).not_ge
      rw [show F i s - F j t = -(u • (G i s - F i s)) + u • (G j t - F j t) by
        have := sub_eq_zero.2 e
        linear_combination (norm := module) this]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
        simp only [norm_neg, norm_smul, Real.norm_of_nonneg hu.1] <;>
        exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans (hclose _ _)
  have h2 := hG.changeDirection hsm
  have hm := h1.trans h2 (by funext i t; simp [G]) (by rw [mixDirection_zero fun i t =>
    (hv i).norm_eq t])
  refine ⟨_, _, hm, ?_, ?_, ?_, ?_⟩
  · funext i t; norm_num [F]
  · norm_num
  · norm_num
  · norm_num [mixDirection_one (d' := unitVelocity G) fun i t => hsm.norm_dir 0 i t]

omit he hd hv

/-- **Polygons with isotopic roundings are joined by one directed motion**, which starts and ends
with their level directions. -/
theorem exists_isDirectedMotion_of_isIsotopic {k' : ℕ} {m' : Fin k' → ℕ}
    {p' : Fin k' → ℕ → Space} {v' : Fin k' → ℝ → Space}
    (he : ∀ i, IsEmbedded (m i) (p i))
    (hd : ∀ i j, i ≠ j → Disjoint (pointSet (m i) (p i)) (pointSet (m j) (p j)))
    (hv : ∀ i, IsLevelDirection (m i) (p i) (v i))
    (he' : ∀ i, IsEmbedded (m' i) (p' i))
    (hd' : ∀ i j, i ≠ j → Disjoint (pointSet (m' i) (p' i)) (pointSet (m' j) (p' j)))
    (hv' : ∀ i, IsLevelDirection (m' i) (p' i) (v' i)) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ δ' ∈ Ioo 0 δ₀, ∀ (L L' : Link) (h : L.numComponents = k)
      (h' : L'.numComponents = k'),
      (∀ i, L.curve i = curve (m (Fin.cast h i)) (p (Fin.cast h i))
        (uniformTime (m (Fin.cast h i))) (smoothedMax δ)) →
      (∀ i, L'.curve i = curve (m' (Fin.cast h' i)) (p' (Fin.cast h' i))
        (uniformTime (m' (Fin.cast h' i))) (smoothedMax δ')) →
      L.IsIsotopic L' →
      ∃ (e : Fin k ≃ Fin k') (H V : ℝ → Fin k → ℝ → Space), IsDirectedMotion H V ∧
        H 0 = (fun i => curve (m i) (p i) (uniformTime (m i)) (max · 0)) ∧ V 0 = v ∧
        H 1 = (fun i => curve (m' (e i)) (p' (e i)) (uniformTime (m' (e i))) (max · 0)) ∧
        V 1 = fun i => v' (e i) := by
  obtain ⟨a, ha, hA⟩ := exists_isDirectedMotion_rounding he hd hv
  obtain ⟨b, hb, hB⟩ := exists_isDirectedMotion_rounding he' hd' hv'
  refine ⟨min a b, lt_min ha hb, fun δ hδ δ' hδ' L L' h h' hL hL' hiso => ?_⟩
  subst h h'
  simp only [Fin.cast_eq_self] at hL hL'
  obtain ⟨H₁, V₁, m₁, a₁, b₁, c₁, d₁⟩ := hA δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
  obtain ⟨H₂, V₂, m₂, a₂, b₂, c₂, d₂⟩ := hB δ' ⟨hδ'.1, hδ'.2.trans_le (min_le_right _ _)⟩
  obtain ⟨e, H₃, V₃, m₃, a₃, b₃, c₃, d₃⟩ := hiso.exists_isDirectedMotion
  -- the second motion backwards, in the numbering of the first family
  have m₂' := m₂.comp_time (a := fun u => 1 - u) (continuous_const.sub continuous_id)
    fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have m₂e : IsDirectedMotion (fun u i => H₂ (1 - u) (e i)) fun u i => V₂ (1 - u) (e i) := by
    obtain ⟨c, hc, r, hr, hs⟩ := m₂'.separates
    obtain ⟨C, r', hr', hl⟩ := m₂'.lipschitz
    exact ⟨fun i => m₂'.continuous (e i), fun u i => m₂'.periodic u (e i),
      fun u hu i j s t eq => (m₂'.injective u hu _ _ s t eq).imp_left (e.injective ·),
      fun i => m₂'.continuous_dir (e i), fun u i => m₂'.periodic_dir u (e i),
      fun u i => m₂'.norm_dir u (e i), ⟨c, hc, r, hr, fun u hu i => hs u hu (e i)⟩,
      C, r', hr', fun u hu i => hl u hu (e i)⟩
  have h13 := m₁.trans m₃ (by rw [c₁, a₃]; exact funext fun i => (hL i).symm)
    (by rw [d₁, b₃]; funext i t; simp [unitVelocity, hL i])
  have hall := h13.trans m₂e (by
      norm_num [c₃]
      rw [c₂]
      exact funext fun i => hL' (e i))
    (by
      norm_num [d₃]
      rw [d₂]
      funext i t
      simp [unitVelocity, hL' (e i)])
  refine ⟨e, _, _, hall, ?_, ?_, ?_, ?_⟩ <;> norm_num [a₁, b₁, a₂, b₂]

end Polygon

end Canon
