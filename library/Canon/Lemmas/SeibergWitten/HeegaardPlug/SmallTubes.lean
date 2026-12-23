/-
Small tubes about the closed orbits of an ellipsoid.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Chart
import Canon.Lemmas.SeibergWitten.LargeField.TubeDiscs

/-!
# Small tubes about the closed orbits

* `SeibergWitten.HeegaardPlug.exists_disjoint_image`: small tubes about two closed orbits.
* `SeibergWitten.HeegaardPlug.Ellipsoid.IsBox.exists_radius`: small tubes about the two closed
  orbits of an ellipsoid are disjoint, and they do not meet the box.
-/

open Complex Filter Manifold Metric Set Topology SeibergWitten.VortexLine
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]

/-- A closed tube is compact, and it contains the open one. -/
theorem exists_isCompact_image {e : Fin 3 → (x : X) → TangentSpace (𝓡 3) x} (L : LinearTube e)
    {r : ℝ} (hr : r < L.radius) :
    ∃ K, IsCompact K ∧ L.image r ⊆ K ∧ ∀ r', r < r' → K ⊆ L.image r' := by
  refine ⟨L '' (Icc 0 L.period ×ˢ closedBall 0 r), ?_, ?_, ?_⟩
  · exact (isCompact_Icc.prod (isCompact_closedBall _ _)).image_of_continuousOn
      (L.contMDiffOn.continuousOn.mono fun p hp =>
        (mem_closedBall_zero_iff.1 hp.2).trans_lt hr)
  · rintro _ ⟨p, hp, rfl⟩
    have hp' : ‖p.2‖ < r := hp
    obtain ⟨n, hn, -⟩ := existsUnique_sub_zsmul_mem_Ico L.period_pos p.1 0
    refine ⟨(p.1 - n • L.period, p.2), ⟨⟨hn.1, by simpa using hn.2.le⟩,
      mem_closedBall_zero_iff.2 hp'.le⟩, ?_⟩
    exact (L.eq_iff (p.1 - n • L.period, p.2) p (hp'.trans hr) (hp'.trans hr)).2 ⟨rfl, n, by simp⟩
  · rintro r' hr' _ ⟨p, hp, rfl⟩
    exact ⟨p, (mem_closedBall_zero_iff.1 hp.2).trans_lt hr', rfl⟩

/-- The core of a tube runs through its closed orbit. -/
private theorem range_core_eq_orbit {e : Fin 3 → (x : X) → TangentSpace (𝓡 3) x}
    (L : LinearTube e) : range (fun t : ℝ => L (t, 0)) = L.orbit := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨n, hn, -⟩ := existsUnique_sub_zsmul_mem_Ico L.period_pos t 0
    have h0 : ‖(0 : ℂ)‖ < L.radius := by simpa using L.radius_pos
    have h1 := (L.eq_iff (t - n • L.period, 0) (t, 0) h0 h0).2 ⟨rfl, n, by simp⟩
    first
    | exact ⟨t, rfl⟩
    | exact ⟨(t, 0), rfl, rfl⟩
    | exact ⟨(t, 0), by simp, rfl⟩
    | exact ⟨t - n • L.period, ⟨hn.1, by simpa using hn.2.le⟩, h1⟩
    | exact ⟨t - n • L.period, ⟨hn.1, by simpa using hn.2⟩, h1⟩
    | exact ⟨(t - n • L.period, 0), ⟨⟨hn.1, by simpa using hn.2.le⟩, rfl⟩, h1⟩
  · intro h
    first
    | (obtain ⟨t, rfl⟩ := h
       exact ⟨t, rfl⟩)
    | (obtain ⟨t, -, rfl⟩ := h
       exact ⟨t, rfl⟩)
    | (obtain ⟨⟨t, z⟩, hz, rfl⟩ := h
       obtain rfl : z = 0 := by
         first
         | exact hz
         | exact hz.2
         | simpa using hz
       exact ⟨t, rfl⟩)

/-- **Small tubes about different closed orbits** are disjoint. -/
theorem exists_disjoint_image [T2Space X] {e e' : Fin 3 → (x : X) → TangentSpace (𝓡 3) x}
    (L : LinearTube e) (L' : LinearTube e') (h : Disjoint L.orbit L'.orbit) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, Disjoint (L.image r) (L'.image r) := by
  have hc : IsCompact L'.orbit := by
    have h1 : L'.orbit = (fun t => L' (t, 0)) '' Icc 0 L'.period := by
      rw [← range_core_eq_orbit L']
      refine (image_subset_range _ _).antisymm' ?_
      rintro _ ⟨t, rfl⟩
      obtain ⟨n, hn, -⟩ := existsUnique_sub_zsmul_mem_Ico L'.period_pos t 0
      have h0 : ‖(0 : ℂ)‖ < L'.radius := by simpa using L'.radius_pos
      exact ⟨t - n • L'.period, ⟨hn.1, by simpa using hn.2.le⟩,
        (L'.eq_iff (t - n • L'.period, 0) (t, 0) h0 h0).2 ⟨rfl, n, by simp⟩⟩
    rw [h1]
    refine isCompact_Icc.image_of_continuousOn (L'.contMDiffOn.continuousOn.comp
      (by fun_prop) fun t _ => ?_)
    simpa using L'.radius_pos
  obtain ⟨r, hr, h0, h1⟩ := ((L.eventually_forall_notMem_image hc fun y hy hy' =>
    h.le_bot ⟨hy', hy⟩).and (Ioo_mem_nhdsGT L.radius_pos)).exists
  obtain ⟨K, hK, h2, h3⟩ := exists_isCompact_image L ((half_lt_self h0).trans h1)
  filter_upwards [L'.eventually_forall_notMem_image hK fun y hy hy' =>
    hr y hy' (h3 r (half_lt_self h0) hy), Ioo_mem_nhdsGT (half_pos h0)] with δ hδ hδ'
  refine disjoint_left.2 fun y hy => hδ y (h2 ?_)
  obtain ⟨p, hp, rfl⟩ := hy
  exact ⟨p, lt_trans hp hδ'.2, rfl⟩

variable [IsManifold (𝓡 3) ∞ X] {o : Manifold.Orientation (𝓡 3) X} {T s : ℝ}
  {E : Ellipsoid o T} {β : OpenPartialHomeomorph (ℂ × ℝ) X}

theorem Ellipsoid.winding_ne_zero (E : Ellipsoid o T) (p : ℂ × ℝ) : E.winding (E.line p) ≠ 0 := by
  rw [E.winding_line]
  exact exp_ne_zero _

/-- **Small tubes about the closed orbits** of an ellipsoid are disjoint, and they miss the box. -/
theorem Ellipsoid.IsBox.exists_radius [T2Space X] (hβ : E.IsBox s β) (hs : 0 < s)
    (hs1 : s < 1 / 8) : ∃ r > 0, r ≤ E.short.radius ∧ r ≤ E.long.radius ∧
      Disjoint (E.short.image r) (E.long.image r) ∧
        ∀ x ∈ β '' cylinder 1 0 3, x ∉ E.short.image r ∧ x ∉ E.long.image r := by
  have hc : IsCompact (β '' cylinder 1 0 3) :=
    ((isCompact_closedBall _ _).prod isCompact_Icc).image_of_continuousOn
      (β.continuousOn.mono (hβ.cylinder_subset hs hs1))
  have h1 (t : ℝ) : E.winding (E.short (t, 0)) = 0 := (E.winding_eq_zero_iff _).2 ⟨t, rfl⟩
  have h2 : Disjoint E.short.orbit E.long.orbit := by
    rw [← range_core_eq_orbit E.short, ← range_core_eq_orbit E.long, disjoint_left]
    rintro _ ⟨t, rfl⟩ ⟨t', h⟩
    exact E.winding_ne_zero (0, t')
      ((congrArg E.winding ((E.long_eq t').symm.trans h)).trans (h1 t))
  have h3 : ∀ x ∈ β '' cylinder 1 0 3, x ∉ E.short.orbit := by
    rintro _ ⟨p, hp, rfl⟩ h
    obtain ⟨t, ht⟩ := (range_core_eq_orbit E.short).ge h
    exact E.winding_ne_zero (1 / 2 + s * p.1, p.2) ((congrArg E.winding
      ((hβ.apply p (hβ.cylinder_subset hs hs1 hp)).symm.trans ht.symm)).trans (h1 t))
  have h4 : ∀ x ∈ β '' cylinder 1 0 3, x ∉ E.long.orbit := by
    rintro _ ⟨p, hp, rfl⟩ h
    obtain ⟨t, ht⟩ := (range_core_eq_orbit E.long).ge h
    have h5 : E.line (0, t) = E.line (1 / 2 + s * p.1, p.2) :=
      ((E.long_eq t).symm.trans ht).trans (hβ.apply p (hβ.cylinder_subset hs hs1 hp))
    obtain ⟨k, hk⟩ := (E.line_eq_iff _ _).1 h5
    have h6 : (1 / 2 : ℂ) = -(s * p.1) := by
      have h6 := congrArg Prod.fst hk
      simp only [mul_zero] at h6
      exact eq_neg_of_add_eq_zero_left h6
    have h7 := congrArg norm h6
    rw [norm_neg, norm_mul, norm_real, Real.norm_of_nonneg hs.le] at h7
    have h8 := mem_closedBall_zero_iff.1 hp.1
    norm_num at h7
    nlinarith
  obtain ⟨r, ⟨⟨hr1, hr2⟩, hr3⟩, hr0, hr4⟩ := (((E.short.eventually_forall_notMem_image hc h3).and
    (E.long.eventually_forall_notMem_image hc h4)).and (exists_disjoint_image _ _ h2)).and
      (Ioo_mem_nhdsGT (lt_min E.short.radius_pos E.long.radius_pos)) |>.exists
  exact ⟨r, hr0, hr4.le.trans (min_le_left _ _), hr4.le.trans (min_le_right _ _), hr3,
    fun x hx => ⟨hr1 x hx, hr2 x hx⟩⟩

end SeibergWitten.HeegaardPlug
