/-
The curves of a curve diagram without crossings are curve diagrams.
-/
import Canon.Lemmas.MarkedSurface.PlanarLocal
import Canon.Lemmas.MarkedSurface.SimpleCurves
import Canon.Lemmas.MarkedSurface.StateSum.TransverseParts

/-!
# The parts of a diagram without crossings

A curve diagram `K` without crossings is a finite union of simple closed curves and of simple
arcs between marked points, which meet one another at most in marked points
(`MarkedSurface.IsCurveDiagram.exists_finite_simple_curves`).  Here each of these curves is
shown to be a curve diagram of its own, connected off the marked points and, off the marked
points, a relatively open part of `K`.

Off the marked points a curve agrees with `K` near each of its points, so the charts of `K`
serve.  At a marked point an arc is one or two arcs from that point inside `K`, which is a star
there, so the arc is the star on some of the rays
(`MarkedSurface.IsStarChart.exists_subset_of_hasArcs`).

## Main results

* `MarkedSurface.hasArcs_range_of_continuous`: a path which meets the marked points at its two
  ends only is, near a marked point on it, a union of one or two arcs from that point.
* `MarkedSurface.IsCurveDiagram.of_subset_of_hasArcs`: a compact part of a curve diagram which
  is relatively open off the marked points, and is a union of arcs at its marked points, is a
  curve diagram.
* `MarkedSurface.IsCurveDiagram.exists_finite_parts`: a curve diagram without crossings is a
  finite union of curve diagrams, each connected off the marked points.
-/

open Topology Set

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- A path which meets the marked points at its two ends only is, near a marked point `p` on
it, a union of arcs from `p`: one for each of the two ends of the path which lie at `p`. -/
theorem hasArcs_range_of_continuous [T2Space S] {γ : unitInterval → S} (hγ : Continuous γ)
    (hγM : ∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M) {p : S} (hpM : p ∈ M) (hp : p ∈ range γ) :
    ∃ I : Finset Bool, I.Nonempty ∧ HasArcs (range γ) p I := by
  classical
  set g : ℝ → S := IccExtend zero_le_one γ with hg
  have hgc : Continuous g := hγ.Icc_extend'
  have hgr : ∀ s, g s ∈ range γ := fun s => ⟨_, rfl⟩
  have hgM : ∀ s, 0 < s → s < 1 → g s ∉ M := by
    intro s h0 h1
    rw [hg, IccExtend_of_mem zero_le_one γ ⟨h0.le, h1.le⟩]
    refine hγM _ (fun h => h0.ne' (congrArg Subtype.val h)) fun h => h1.ne (congrArg Subtype.val h)
  have hgs : ∀ s : unitInterval, g s = γ s := fun s => IccExtend_val zero_le_one γ s
  -- the ends of the path which lie at `p`
  refine ⟨Finset.univ.filter fun b : Bool => g (bif b then 1 else 0) = p, ?_, fun V hV => ?_⟩
  · obtain ⟨t, rfl⟩ := hp
    by_cases h0 : t = 0
    · exact ⟨false, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [h0, ← hgs]; rfl⟩⟩
    · by_cases h1 : t = 1
      · exact ⟨true, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [h1, ← hgs]; rfl⟩⟩
      · exact absurd hpM (hγM t h0 h1)
  -- the length of the arcs
  have hex : ∀ a : ℝ, ∃ η > 0, g a = p → ∀ s, |s - a| < η → g s ∈ V := by
    intro a
    by_cases ha : g a = p
    · have h1 : g ⁻¹' V ∈ 𝓝 a := hgc.continuousAt.preimage_mem_nhds (by rw [ha]; exact hV)
      obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 h1
      exact ⟨η, hη, fun _ s hs => hball (by rwa [Metric.mem_ball, Real.dist_eq])⟩
    · exact ⟨1, one_pos, fun h => absurd h ha⟩
  obtain ⟨η₀, hη₀, hV₀⟩ := hex 0
  obtain ⟨η₁, hη₁, hV₁⟩ := hex 1
  obtain ⟨ε, hε, hε₀, hε₁, hε2⟩ : ∃ ε > 0, ε < η₀ ∧ ε < η₁ ∧ ε ≤ 1 / 2 := by
    refine ⟨min (min η₀ η₁ / 2) (1 / 2), by positivity, ?_, ?_, min_le_right _ _⟩
    · exact (min_le_left _ _).trans_lt
        ((half_lt_self (lt_min hη₀ hη₁)).trans_le (min_le_left _ _))
    · exact (min_le_left _ _).trans_lt
        ((half_lt_self (lt_min hη₀ hη₁)).trans_le (min_le_right _ _))
  have hpar : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ ε * t ∧ ε * t ≤ ε := fun t ht =>
    ⟨mul_nonneg hε.le ht.1, mul_le_of_le_one_right hε.le ht.2⟩
  -- the part of the path away from the ends at `p`
  set Z : Set unitInterval := {s | (g 0 = p → ε ≤ (s : ℝ)) ∧ (g 1 = p → (s : ℝ) ≤ 1 - ε)}
    with hZ
  have hZc : IsClosed Z := by
    have h0 : IsClosed {s : unitInterval | g 0 = p → ε ≤ (s : ℝ)} := by
      by_cases h : g 0 = p
      · simpa [h] using isClosed_le continuous_const continuous_subtype_val
      · simp [h]
    have h1 : IsClosed {s : unitInterval | g 1 = p → (s : ℝ) ≤ 1 - ε} := by
      by_cases h : g 1 = p
      · simpa [h] using isClosed_le continuous_subtype_val continuous_const
      · simp [h]
    exact h0.inter h1
  have hpZ : p ∉ γ '' Z := by
    rintro ⟨s, hs, hsp⟩
    by_cases h0 : s = 0
    · have h2 := hs.1 (by rw [← hsp, h0, ← hgs]; rfl)
      rw [h0] at h2
      exact absurd h2 (not_le.2 hε)
    · by_cases h1 : s = 1
      · have h2 := hs.2 (by rw [← hsp, h1, ← hgs]; rfl)
        rw [h1] at h2
        have h3 : ((1 : unitInterval) : ℝ) = 1 := rfl
        linarith
      · exact hγM s h0 h1 (hsp ▸ hpM)
  refine ⟨fun b t => g (bif b then 1 - ε * t else ε * t), fun b _ => ?_, fun b hb => ?_,
    fun b _ t ht hpt => ?_, fun b hb t ht => ⟨hgr _, ?_⟩, (γ '' Z)ᶜ,
    (hZc.isCompact.image hγ).isClosed.isOpen_compl.mem_nhds hpZ, ?_⟩
  · cases b
    · exact (hgc.comp (f := fun t : ℝ => ε * t) (by fun_prop)).continuousOn
    · exact (hgc.comp (f := fun t : ℝ => 1 - ε * t) (by fun_prop)).continuousOn
  · have hb' := (Finset.mem_filter.1 hb).2
    cases b
    · simpa using hb'
    · simpa using hb'
  · have h1 := hpar t (Ioc_subset_Icc_self ht)
    have h2 : 0 < ε * t := mul_pos hε ht.1
    refine absurd hpM ?_
    rw [← hpt]
    cases b
    · exact hgM (ε * t) h2 (by linarith)
    · exact hgM (1 - ε * t) (by linarith) (by linarith)
  · have h1 := hpar t ht
    have hb' := (Finset.mem_filter.1 hb).2
    cases b
    · refine hV₀ hb' _ ?_
      rw [cond_false, sub_zero, abs_of_nonneg h1.1]
      exact h1.2.trans_lt hε₀
    · refine hV₁ hb' _ ?_
      rw [cond_true, sub_sub_cancel_left, abs_neg, abs_of_nonneg h1.1]
      exact h1.2.trans_lt hε₁
  · rintro _ ⟨⟨s, rfl⟩, hsZ⟩
    have hs : s ∉ Z := fun h => hsZ ⟨s, h, rfl⟩
    rcases not_and_or.1 hs with hs | hs
    · push Not at hs
      refine mem_iUnion₂.2 ⟨false, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs.1⟩,
        (s : ℝ) / ε, ⟨div_nonneg s.2.1 hε.le, (div_le_one hε).2 hs.2.le⟩, ?_⟩
      change g (ε * ((s : ℝ) / ε)) = γ s
      rw [mul_div_cancel₀ _ hε.ne', hgs]
    · push Not at hs
      refine mem_iUnion₂.2 ⟨true, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs.1⟩,
        (1 - (s : ℝ)) / ε, ⟨div_nonneg (sub_nonneg.2 s.2.2) hε.le,
          (div_le_one hε).2 (by linarith [hs.2])⟩, ?_⟩
      change g (1 - ε * ((1 - (s : ℝ)) / ε)) = γ s
      rw [mul_div_cancel₀ _ hε.ne', sub_sub_cancel, hgs]

/-- A compact part `C` of a curve diagram `K` which is relatively open in `K` off the marked
points, and is near each of its marked points a union of arcs from that point, at least one, is
a curve diagram. -/
theorem IsCurveDiagram.of_subset_of_hasArcs [T1Space S] {ι : Type*} {K C : Set S}
    (hK : IsCurveDiagram M K) (hCK : C ⊆ K) (hC : IsCompact C)
    (hopen : ∃ U : Set S, IsOpen U ∧ C \ M = (K \ M) ∩ U)
    (harcs : ∀ p ∈ C, p ∈ M → ∃ I : Finset ι, I.Nonempty ∧ HasArcs C p I) :
    IsCurveDiagram M C := by
  refine ⟨hC, fun p hp hpM => ?_, fun p hp hpM => ?_,
    hK.finite_marked.subset (inter_subset_inter_left M hCK)⟩
  · -- off the marked points the part agrees with the diagram near its points
    obtain ⟨U, hU, hCU⟩ := hopen
    have hV : IsOpen (U ∩ (K ∩ M)ᶜ) := hU.inter hK.finite_marked.isClosed.isOpen_compl
    have hpV : p ∈ U ∩ (K ∩ M)ᶜ :=
      ⟨((hCU ▸ (⟨hp, hpM⟩ : p ∈ C \ M) : p ∈ (K \ M) ∩ U)).2, fun h => hpM h.2⟩
    have heq : K ∩ (U ∩ (K ∩ M)ᶜ) = C ∩ (U ∩ (K ∩ M)ᶜ) := by
      ext x
      refine ⟨fun hx => ⟨?_, hx.2⟩, fun hx => ⟨hCK hx.1, hx.2⟩⟩
      have h1 : x ∈ (K \ M) ∩ U := ⟨⟨hx.1, fun h => hx.2.2 ⟨hx.1, h⟩⟩, hx.2.1⟩
      rw [← hCU] at h1
      exact h1.1
    exact (hK.unmarked p (hCK hp) hpM).imp (fun h => PlanarAt.of_inter_eq h hV hpV heq)
      fun h => PlanarAt.of_inter_eq h hV hpV heq
  · -- at a marked point the part is the star on some of the rays of the diagram
    obtain ⟨I, hI, hIarcs⟩ := harcs p hp hpM
    obtain ⟨D, -, hD1, ⟨e, hpe, hp0, hKe⟩ | ⟨him, e, hpe, hp0, hKe⟩⟩ := hK.marked p (hCK hp) hpM
    · rw [image_inter_source_eq_iff] at hKe
      obtain ⟨D', hD'D, hD'ne, δ, hδ, hiff⟩ :=
        (isStarChart_of_isometry isometry_id e hpe hp0 hKe).exists_subset_of_hasArcs hD1 hCK
          hIarcs
      obtain ⟨e', hpe', hp0', h', -⟩ := exists_chart_of_forall_of_isOpen e hpe
        (e.isOpen_inter_preimage Metric.isOpen_ball)
        (⟨hpe, by rw [mem_preimage, hp0]; exact Metric.mem_ball_self hδ⟩ :
          p ∈ e.source ∩ e ⁻¹' Metric.ball 0 δ)
        (Homeomorph.refl ℂ) (K₁ := C) (K₂ := C) (A₁ := star D') (A₂ := star D')
        (fun x hx hxU => hiff x hx (by simpa using hxU.2))
        (fun x hx hxU => hiff x hx (by simpa using hxU.2))
      exact ⟨D', hD'ne hI, fun u hu => hD1 u (hD'D hu), Or.inl ⟨e', hpe', hp0'.trans hp0, h'⟩⟩
    · rw [image_inter_source_eq_iff] at hKe
      obtain ⟨D', hD'D, hD'ne, δ, hδ, hiff⟩ :=
        (isStarChart_of_isometry isometry_subtype_coe e hpe hp0 hKe).exists_subset_of_hasArcs
          hD1 hCK hIarcs
      have hopen' : IsOpen {z : halfPlane | ‖(z : ℂ)‖ < δ} :=
        isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
      obtain ⟨e', hpe', hp0', h', -⟩ := exists_chart_of_forall_of_isOpen e hpe
        (e.isOpen_inter_preimage hopen')
        (⟨hpe, by change ‖(e p : ℂ)‖ < δ; rw [hp0, norm_zero]; exact hδ⟩ :
          p ∈ e.source ∩ e ⁻¹' {z : halfPlane | ‖(z : ℂ)‖ < δ})
        (Homeomorph.refl halfPlane) (K₁ := C) (K₂ := C)
        (A₁ := (fun z : halfPlane => (z : ℂ)) ⁻¹' star D')
        (A₂ := (fun z : halfPlane => (z : ℂ)) ⁻¹' star D')
        (fun x hx hxU => hiff x hx hxU.2) (fun x hx hxU => hiff x hx hxU.2)
      exact ⟨D', hD'ne hI, fun u hu => hD1 u (hD'D hu), Or.inr ⟨fun u hu => him u (hD'D hu),
        e', hpe', (congrArg Subtype.val hp0').trans hp0, h'⟩⟩

/-- A curve diagram without crossings is a finite union of curve diagrams that meet one another
at most in marked points; each of them is connected off the marked points and is, off the
marked points, a relatively open part of the diagram.  The parts are the simple closed curves
and the simple arcs of `MarkedSurface.IsCurveDiagram.exists_finite_simple_curves`. -/
theorem IsCurveDiagram.exists_finite_parts [T2Space S] {K : Set S}
    (hK : IsCurveDiagram M K) (hc : ∀ p, ¬ IsCrossing M K p) :
    ∃ 𝒞 : Set (Set S), 𝒞.Finite ∧ ⋃₀ 𝒞 = K ∧
      (∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, C ≠ C' → C ∩ C' ⊆ M) ∧
      ∀ C ∈ 𝒞, IsCurveDiagram M C ∧ IsConnected (C \ M) ∧
        ∃ U : Set S, IsOpen U ∧ C \ M = (K \ M) ∩ U := by
  obtain ⟨𝒞, h𝒞, hu, hd, hcurve⟩ := hK.exists_finite_simple_curves hc
  have hsub : ∀ C ∈ 𝒞, C ⊆ K := fun C hC => hu ▸ subset_sUnion_of_mem hC
  -- every curve is compact
  have hcomp : ∀ C ∈ 𝒞, IsCompact C := by
    intro C hC
    rcases hcurve C hC with ⟨-, γ, hγ, rfl⟩ | ⟨γ, hγ, rfl, -⟩
    · exact isCompact_range hγ.continuous
    · exact isCompact_range hγ
  -- every curve is relatively open in the diagram off the marked points
  have hopen : ∀ C ∈ 𝒞, ∃ U : Set S, IsOpen U ∧ C \ M = (K \ M) ∩ U := by
    intro C hC
    refine ⟨(⋃₀ (𝒞 \ {C}))ᶜ, ?_, ?_⟩
    · rw [isOpen_compl_iff, sUnion_eq_biUnion]
      exact (h𝒞.subset sdiff_subset).isClosed_biUnion fun C' hC' => (hcomp C' hC'.1).isClosed
    · ext x
      constructor
      · rintro ⟨hxC, hxM⟩
        refine ⟨⟨hsub C hC hxC, hxM⟩, ?_⟩
        rintro ⟨C', ⟨hC', hne⟩, hxC'⟩
        exact hxM (hd C hC C' hC' (fun h => hne h.symm) ⟨hxC, hxC'⟩)
      · rintro ⟨⟨hxK, hxM⟩, hx⟩
        rw [← hu] at hxK
        obtain ⟨C', hC', hxC'⟩ := hxK
        by_cases h : C' = C
        · exact ⟨h ▸ hxC', hxM⟩
        · exact absurd ⟨C', ⟨hC', h⟩, hxC'⟩ hx
  refine ⟨𝒞, h𝒞, hu, hd, fun C hC => ⟨?_, ?_, hopen C hC⟩⟩
  · -- every curve is a curve diagram
    refine hK.of_subset_of_hasArcs (ι := Bool) (hsub C hC) (hcomp C hC) (hopen C hC)
      fun p hp hpM => ?_
    rcases hcurve C hC with ⟨hCM, -⟩ | ⟨γ, hγ, rfl, -, -, hγM, -⟩
    · exact (eq_empty_iff_forall_notMem.1 hCM p ⟨hp, hpM⟩).elim
    · exact hasArcs_range_of_continuous hγ hγM hpM hp
  · -- every curve is connected off the marked points
    rcases hcurve C hC with ⟨hCM, γ, hγ, rfl⟩ | ⟨γ, hγ, rfl, h0, h1, hγM, -⟩
    · have h : range γ \ M = range γ := by
        rw [sdiff_eq_left, disjoint_iff_inter_eq_empty]
        exact hCM
      rw [h]
      exact isConnected_range hγ.continuous
    · have h : range γ \ M = γ '' (Subtype.val ⁻¹' Ioo (0 : ℝ) 1) := by
        ext x
        constructor
        · rintro ⟨⟨t, rfl⟩, hxM⟩
          have ht0 : t ≠ 0 := fun h => hxM (h ▸ h0)
          have ht1 : t ≠ 1 := fun h => hxM (h ▸ h1)
          exact ⟨t, ⟨lt_of_le_of_ne t.2.1 fun h => ht0 (Subtype.ext h.symm),
            lt_of_le_of_ne t.2.2 fun h => ht1 (Subtype.ext h)⟩, rfl⟩
        · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
          exact ⟨mem_range_self t, hγM t (fun h => ht0.ne' (congrArg Subtype.val h))
            fun h => ht1.ne (congrArg Subtype.val h)⟩
      rw [h]
      have hconn : IsConnected (Subtype.val ⁻¹' Ioo (0 : ℝ) 1 : Set unitInterval) := by
        refine ⟨⟨⟨1 / 2, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, ?_⟩
        rw [← IsInducing.subtypeVal.isPreconnected_image,
          image_preimage_eq_of_subset (fun s hs => ⟨⟨s, hs.1.le, hs.2.le⟩, rfl⟩)]
        exact isPreconnected_Ioo
      exact hconn.image γ hγ.continuousOn

end MarkedSurface
