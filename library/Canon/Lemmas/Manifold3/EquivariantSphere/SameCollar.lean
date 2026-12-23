/-
Two bicollared spheres with the same collar region bound balls together.
-/
import Canon.Lemmas.Manifold3.EquivariantSphere.Descent
import Canon.Lemmas.Manifold3.Transport
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Spheres of one collar region

Two open embeddings of the sphere times the line with the same range have central spheres which
separate the two ends of that range.  So if one of them bounds a ball, its open ball holds a far
slice of the other, which bounds a ball by Alexander's theorem, and a push along the collar takes
that slice to the central one.

## Main results

* `Manifold3.exists_homeomorph_slide`: a push along a collar.
* `Manifold3.boundsBall_of_range_eq`: central spheres of one region bound balls together.
-/

open Set Metric Topology

noncomputable section

namespace Manifold3

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : Type*} [TopologicalSpace X] [T2Space X] {c c' : sphere (0 : E3) 1 × ℝ → X}

/-- A push along a collar takes the central sphere to a given slice. -/
theorem exists_homeomorph_slide (hc : IsOpenEmbedding c) (s : ℝ) :
    ∃ H : X ≃ₜ X, ∀ z, H (c (z, 0)) = c (z, s) := by
  classical
  set R := |s| + 1 with hR
  have hR0 : 0 < R := by positivity
  -- a shift by `s` at the origin which rests off a bounded interval
  set τ : ℝ → ℝ := fun t => t + s * max 0 (1 - |t| / R) with hτ
  have hout : ∀ t, R ≤ |t| → τ t = t := fun t ht => by
    simp [hτ, max_eq_left (sub_nonpos.2 ((one_le_div hR0).2 ht))]
  have hmono : StrictMono τ := fun a b hab => by
    have h1 : |max 0 (1 - |b| / R) - max 0 (1 - |a| / R)| ≤ (b - a) / R := by
      refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
      · rw [sub_self, abs_zero]
        exact div_nonneg (sub_nonneg.2 hab.le) hR0.le
      · rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos hR0,
          ← abs_of_pos (sub_pos.2 hab), abs_sub_comm b a]
        exact div_le_div_of_nonneg_right (abs_abs_sub_abs_le_abs_sub a b) hR0.le
    have h2 : |s * (max 0 (1 - |b| / R) - max 0 (1 - |a| / R))| < b - a := by
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left h1 (abs_nonneg s)).trans_lt ?_
      rw [mul_div_left_comm, ← lt_div_iff₀' (sub_pos.2 hab), div_self (sub_pos.2 hab).ne']
      exact (div_lt_one hR0).2 (lt_add_one _)
    rw [abs_lt] at h2
    simp only [hτ]
    rw [mul_sub] at h2
    linarith
  have hcont : Continuous τ := by fun_prop
  have hsurj : Function.Surjective τ := fun y => by
    have h1 : τ (-(|y| + R)) ≤ y := by
      rw [hout _ (by rw [abs_neg, abs_of_nonneg (by positivity)]; linarith [abs_nonneg y])]
      linarith [neg_abs_le y]
    have h2 : y ≤ τ (|y| + R) := by
      rw [hout _ (by rw [abs_of_nonneg (by positivity)]; linarith [abs_nonneg y])]
      linarith [le_abs_self y]
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by linarith [abs_nonneg y, hR0]) hcont.continuousOn
      ⟨h1, h2⟩
    exact ⟨t, ht⟩
  let e : ℝ ≃ₜ ℝ := (StrictMono.orderIsoOfSurjective τ hmono hsurj).toHomeomorph
  have he : ∀ t, e t = τ t := fun t => rfl
  -- its extension by the identity
  let K : Set X := c '' (univ ×ˢ Icc (-R) R)
  have : CompactSpace (sphere (0 : E3) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have hK : IsClosed K := ((isCompact_univ.prod isCompact_Icc).image hc.continuous).isClosed
  let F : (ℝ ≃ₜ ℝ) → X → X := fun g x =>
    if h : x ∈ range c then c (h.choose.1, g h.choose.2) else x
  have hF : ∀ (g : ℝ ≃ₜ ℝ) z t, F g (c (z, t)) = c (z, g t) := fun g z t => by
    have h : c (z, t) ∈ range c := mem_range_self _
    simp only [F, dif_pos h, hc.injective h.choose_spec]
  have hrest : ∀ g : ℝ ≃ₜ ℝ, (∀ t, R ≤ |t| → g t = t) → Continuous (F g) := fun g hg => by
    have hid : ∀ x ∉ K, F g x = x := fun x hx => by
      by_cases h : x ∈ range c
      · obtain ⟨⟨z, t⟩, rfl⟩ := h
        rw [hF, hg t ?_]
        by_contra hlt
        exact hx ⟨(z, t), ⟨mem_univ z, abs_le.1 (le_of_lt (not_le.1 hlt))⟩, rfl⟩
      · exact dif_neg h
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ range c
    · obtain ⟨⟨z, t⟩, rfl⟩ := hx
      have heq : F g ∘ c = c ∘ Prod.map id g := funext fun a => hF g a.1 a.2
      refine hc.continuousAt_iff.1 ?_
      rw [heq]
      exact (hc.continuous.comp (continuous_id.prodMap g.continuous)).continuousAt
    · have hxK : x ∉ K := fun ⟨a, _, ha⟩ => hx ⟨a, ha⟩
      exact continuousAt_id.congr
        (Filter.eventually_of_mem (hK.isOpen_compl.mem_nhds hxK) fun y hy => (hid y hy).symm)
  have he' : ∀ t, R ≤ |t| → e.symm t = t := fun t ht => e.injective <| by
    rw [e.apply_symm_apply, he, hout t ht]
  have hinv : ∀ g : ℝ ≃ₜ ℝ, ∀ x, F g.symm (F g x) = x := fun g x => by
    by_cases hx : x ∈ range c
    · obtain ⟨⟨z, t⟩, rfl⟩ := hx
      rw [hF, hF, g.symm_apply_apply]
    · simp only [F, dif_neg hx]
  refine ⟨⟨⟨F e, F e.symm, hinv e, fun x => hinv e.symm x⟩,
    hrest e fun t ht => (he t).trans (hout t ht), hrest e.symm he'⟩, fun z => ?_⟩
  refine (hF e z 0).trans (congrArg c (Prod.ext rfl ?_))
  show e 0 = s
  rw [he]
  simp [hτ]

/-- If the central sphere of a collar bounds a ball, so does that of every collar with the same
range. -/
theorem boundsBall_of_range_eq (hc : IsOpenEmbedding c) (hc' : IsOpenEmbedding c')
    (hr : range c' = range c) (hb : BoundsBall (range fun z => c' (z, 0))) :
    BoundsBall (range fun z => c (z, 0)) := by
  have : CompactSpace (sphere (0 : E3) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have : CompactSpace (closedBall (0 : E3) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have : ConnectedSpace (sphere (0 : E3) 1) := isConnected_iff_connectedSpace.1
    (isConnected_sphere one_lt_rank_euclidean 0 zero_le_one)
  obtain ⟨f, hf, hfo, hfS⟩ := hb
  set S := range fun z => c' (z, 0) with hS
  -- a far slice lies within the bound of the central sphere of `c'`
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ z t, c (z, t) ∈ S → |t| ≤ R := by
    have hcpt : IsCompact (c ⁻¹' S) := hc.isEmbedding.isInducing.isCompact_preimage'
      (isCompact_range (hc'.continuous.comp (continuous_id.prodMk continuous_const)))
      (hr ▸ range_comp_subset_range (fun z => (z, (0 : ℝ))) c')
    obtain ⟨R, hR⟩ := ((hcpt.image continuous_snd).image continuous_abs).bddAbove
    exact ⟨R, fun z t h => hR ⟨t, ⟨(z, t), h, rfl⟩, rfl⟩⟩
  -- one half of `c'` lies in the open ball
  obtain ⟨U, hUc, hU0, hUsign, hUI⟩ : ∃ U : Set ℝ, ¬ BddAbove ((|·|) '' U) ∧ (0 : ℝ) ∉ U ∧
      (∀ u ∈ U, ∀ u', 0 < u * u' → u' ∈ U) ∧
      c' '' (univ ×ˢ U) ⊆ f '' {x | ‖(x : E3)‖ < 1} := by
    obtain ⟨x, hx⟩ : ∃ x : closedBall (0 : E3) 1, ‖(x : E3)‖ = 1 :=
      ⟨⟨EuclideanSpace.single 0 1, by simp⟩, by simp⟩
    have hfx : f x ∈ range c' := by
      obtain ⟨z, hz⟩ := hfS.subset (mem_image_of_mem f hx)
      exact ⟨(z, 0), hz⟩
    obtain ⟨y, hy, hyn⟩ : ∃ y, f y ∈ range c' ∧ ‖(y : E3)‖ < 1 := by
      obtain ⟨r, hr0, hrsub⟩ := Metric.isOpen_iff.1 (hc'.isOpen_range.preimage hf.continuous) x hfx
      set t := min (1 / 2 : ℝ) (r / 2) with ht
      have ht0 : 0 < t := lt_min one_half_pos (half_pos hr0)
      have hn : ‖(1 - t) • (x : E3)‖ = 1 - t := by
        rw [norm_smul, hx, mul_one, Real.norm_eq_abs,
          abs_of_nonneg (by linarith [min_le_left (1 / 2 : ℝ) (r / 2)])]
      refine ⟨⟨(1 - t) • (x : E3), mem_closedBall_zero_iff.2 (by rw [hn]; linarith)⟩,
        hrsub ?_, show ‖(1 - t) • (x : E3)‖ < 1 by rw [hn]; linarith⟩
      rw [mem_ball, Subtype.dist_eq, dist_eq_norm]
      show ‖(1 - t) • (x : E3) - x‖ < r
      rw [sub_smul, one_smul, sub_sub_cancel_left, norm_neg, norm_smul, hx, mul_one,
        Real.norm_eq_abs, abs_of_pos ht0]
      linarith [min_le_right (1 / 2 : ℝ) (r / 2)]
    obtain ⟨⟨z, t⟩, hzt⟩ := hy
    have hmem : c' (z, t) ∈ f '' {x | ‖(x : E3)‖ < 1} := hzt ▸ mem_image_of_mem f hyn
    have ht : t ≠ 0 := by
      rintro rfl
      exact disjoint_left.1 (disjoint_image_sphere hf) hmem (hfS.superset ⟨z, rfl⟩)
    obtain ⟨U, hU, hbdd, h0, hsign, htU⟩ : ∃ U : Set ℝ, IsConnected U ∧
        ¬ BddAbove ((|·|) '' U) ∧ (0 : ℝ) ∉ U ∧ (∀ u ∈ U, ∀ u', 0 < u * u' → u' ∈ U) ∧
        t ∈ U := by
      rcases ht.lt_or_gt with h | h
      · refine ⟨Iio 0, isConnected_Iio, fun ⟨b, hb⟩ => ?_, fun h => lt_irrefl (0 : ℝ) h,
          fun u hu u' h' => neg_of_mul_pos_right h' (le_of_lt hu), h⟩
        have hm : |(-(|b| + 1))| ≤ b :=
          hb ⟨-(|b| + 1), show -(|b| + 1) < 0 by linarith [abs_nonneg b], rfl⟩
        rw [abs_neg, abs_of_nonneg (by positivity)] at hm
        linarith [le_abs_self b]
      · refine ⟨Ioi 0, isConnected_Ioi, fun ⟨b, hb⟩ => ?_, fun h => lt_irrefl (0 : ℝ) h,
          fun u hu u' h' => pos_of_mul_pos_right h' (le_of_lt hu), h⟩
        have hm : |(|b| + 1)| ≤ b :=
          hb ⟨|b| + 1, show 0 < |b| + 1 by linarith [abs_nonneg b], rfl⟩
        rw [abs_of_nonneg (by positivity)] at hm
        linarith [le_abs_self b]
    refine ⟨U, hbdd, h0, hsign, ?_⟩
    have hH : IsPreconnected (c' '' (univ ×ˢ U)) :=
      (isPreconnected_univ.prod hU.isPreconnected).image c' hc'.continuous.continuousOn
    refine hH.subset_left_of_subset_union hfo (isCompact_range hf.continuous).isClosed.isOpen_compl
      (disjoint_compl_right_iff_subset.2 (image_subset_range _ _)) ?_ ⟨_, ⟨(z, t), ⟨mem_univ z, htU⟩,
        rfl⟩, hmem⟩
    rintro _ ⟨⟨w, u⟩, ⟨-, hu⟩, rfl⟩
    by_cases hw : c' (w, u) ∈ range f
    · rw [range_eq_image_union_image f, hfS] at hw
      refine Or.inl (hw.resolve_right fun ⟨v, hv⟩ => h0 ?_)
      exact (show (0 : ℝ) = u from congrArg Prod.snd (hc'.injective hv)) ▸ hu
    · exact Or.inr hw
  -- each end of `c` lies in one half of `c'`, and not both ends miss the half in the ball
  set H := c' '' (univ ×ˢ U) with hH
  have hHo : ∀ V : Set ℝ, IsPreconnected V → (∀ t ∈ V, R < |t|) →
      c '' (univ ×ˢ V) ⊆ H ∨ Disjoint (c '' (univ ×ˢ V)) H := fun V hV hVR => by
    have hpre : IsPreconnected (c' ⁻¹' (c '' (univ ×ˢ V))) :=
      ((isPreconnected_univ.prod hV).image c hc.continuous.continuousOn).preimage_of_isOpenMap
        hc'.injective hc'.isOpenMap (hr ▸ image_subset_range _ _)
    have h0 : ∀ a ∈ c' ⁻¹' (c '' (univ ×ˢ V)), a.2 ≠ 0 := by
      rintro ⟨w, u⟩ ⟨⟨v, t⟩, ⟨-, htV⟩, hvt⟩ (rfl : u = 0)
      exact (hR v t (hvt ▸ ⟨w, rfl⟩)).not_gt (hVR t htV)
    have hsnd := hpre.image Prod.snd continuous_snd.continuousOn
    rcases (c '' (univ ×ˢ V) ∩ H).eq_empty_or_nonempty with he | ⟨q, hqV, ⟨w, u⟩, ⟨-, hu⟩, rfl⟩
    · exact Or.inr (disjoint_iff_inter_eq_empty.2 he)
    left
    intro q hq
    obtain ⟨⟨w', u'⟩, rfl⟩ : q ∈ range c' := hr ▸ image_subset_range _ _ hq
    have hu' : u' ∈ U := by
      by_contra hnU
      have hconv := hsnd.ordConnected.uIcc_subset ⟨(w, u), hqV, rfl⟩ ⟨(w', u'), hq, rfl⟩
      obtain ⟨a, ha, hau⟩ : (0 : ℝ) ∈ Prod.snd '' (c' ⁻¹' (c '' (univ ×ˢ V))) := hconv (by
        rcases le_or_gt (u * u') 0 with h | h
        · exact mem_uIcc.2 ((mul_nonpos_iff.1 h).symm.imp id fun h => ⟨h.2, h.1⟩)
        · exact absurd (hUsign u hu u' h) hnU)
      exact h0 a ha hau
    exact ⟨(w', u'), ⟨mem_univ _, hu'⟩, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, (range fun z => c (z, s)) ⊆ f '' {x | ‖(x : E3)‖ < 1} := by
    rcases hHo (Ioi |R|) isPreconnected_Ioi
      (fun t ht => (le_abs_self R).trans_lt ((mem_Ioi.1 ht).trans_le (le_abs_self t))) with h | h
    · exact ⟨|R| + 1, range_subset_iff.2 fun z => hUI (h ⟨(z, |R| + 1),
        ⟨mem_univ z, show |R| < |R| + 1 from lt_add_one _⟩, rfl⟩)⟩
    rcases hHo (Iio (-|R|)) isPreconnected_Iio (fun t ht => by
      rw [mem_Iio] at ht
      linarith [le_abs_self R, neg_abs_le t]) with h' | h'
    · exact ⟨-|R| - 1, range_subset_iff.2 fun z => hUI (h' ⟨(z, -|R| - 1),
        ⟨mem_univ z, show -|R| - 1 < -|R| by linarith⟩, rfl⟩)⟩
    -- otherwise the half would be bounded
    have hsub : univ ×ˢ U ⊆ c' ⁻¹' (c '' (univ ×ˢ Icc (-|R|) |R|)) := fun a ha => by
      obtain ⟨⟨v, t⟩, hvt⟩ : c' a ∈ range c := hr ▸ mem_range_self a
      refine ⟨(v, t), ⟨mem_univ v, ?_, ?_⟩, hvt⟩
      · by_contra hlt
        exact disjoint_left.1 h' ⟨(v, t), ⟨mem_univ v, not_le.1 hlt⟩, hvt⟩
          (mem_image_of_mem c' ha)
      · by_contra hlt
        exact disjoint_left.1 h ⟨(v, t), ⟨mem_univ v, not_le.1 hlt⟩, hvt⟩
          (mem_image_of_mem c' ha)
    have hcpt : IsCompact (c' ⁻¹' (c '' (univ ×ˢ Icc (-|R|) |R|))) :=
      hc'.isEmbedding.isInducing.isCompact_preimage'
        ((isCompact_univ.prod isCompact_Icc).image hc.continuous) (hr ▸ image_subset_range _ _)
    refine absurd (((hcpt.image continuous_snd).image continuous_abs).bddAbove.mono ?_) hUc
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨u, ⟨((⟨EuclideanSpace.single 0 1, by simp⟩ : sphere (0 : E3) 1), u),
      hsub ⟨mem_univ _, hu⟩, rfl⟩, rfl⟩
  -- that slice bounds a ball, hence so does the central sphere
  have hsh : IsOpenEmbedding fun a : sphere (0 : E3) 1 × ℝ => c (a.1, a.2 + s) :=
    hc.comp (IsOpenEmbedding.id.prodMap (Homeomorph.addRight s).isOpenEmbedding)
  obtain ⟨g, hg, hgo, hgS, -⟩ := exists_ball_in_open_ball hf hfo hsh (by simpa using hs)
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_slide hc s
  refine (Transport.boundsBall_image_iff Φ).1 ⟨g, hg, hgo, ?_⟩
  rw [hgS, ← range_comp]
  exact congrArg range (funext fun z => by simp [hΦ])

end Manifold3
