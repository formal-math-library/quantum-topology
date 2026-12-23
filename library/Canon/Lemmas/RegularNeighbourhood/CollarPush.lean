/-
A product between two collared sets gives an isotopy.
-/
import Canon.Lemmas.RegularNeighbourhood.ProductPush

/-!
# Collared sets with a product between them

Let a closed set lie in the interior of another one, let both have collars along their frontiers,
and let the region between them be a product from one frontier to the other.  With the outer half of
the outer collar and the inner half of the inner one the region is a longer product, through which
the larger set is pushed onto the smaller one.

## Main results

* `ComparisonTheorems.RegularNeighbourhood.isotopic_of_collars`
-/

open Set Function Topology
open scoped unitInterval

noncomputable section

namespace ComparisonTheorems.RegularNeighbourhood

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {Y Y' : Set X}
  {c c' : Z × ℝ → X} {G : Z × I → X}

/-- **A product between two collared sets gives an isotopy.** -/
theorem isotopic_of_collars [T2Space X] [CompactSpace Z] (hY : IsClosed Y) (hc : IsOpenEmbedding c)
    (hc' : IsOpenEmbedding c') (hcY : ∀ z t, c (z, t) ∈ Y ↔ t ≤ 0)
    (hcY' : ∀ z t, c' (z, t) ∈ Y' ↔ t ≤ 0) (hfr : frontier Y ⊆ range fun z => c (z, 0))
    (hfr' : frontier Y' ⊆ range fun z => c' (z, 0)) (hsub : Y ⊆ interior Y') (hG : Continuous G)
    (hGi : Injective G) (hG0 : ∀ z, G (z, 0) = c (z, 0)) (hG1 : ∀ z, G (z, 1) = c' (z, 0))
    (hGr : range G = Y' \ interior Y) : Surface.IsotopicWithCompactSupport Y' Y := by
  have hcont := hc.continuous
  have hcont' := hc'.continuous
  have hGmem : ∀ p, G p ∈ Y' \ interior Y := fun p => hGr.subset (mem_range_self p)
  -- the two sides of the collars
  have hcint : ∀ z t, t < 0 → c (z, t) ∈ interior Y := fun z t ht =>
    interior_maximal (by
      rintro _ ⟨⟨w, s⟩, ⟨-, hs⟩, rfl⟩
      exact (hcY w s).2 (le_of_lt hs)) (hc.isOpenMap _ (isOpen_univ.prod isOpen_Iio))
      ⟨(z, t), ⟨trivial, ht⟩, rfl⟩
  have hcint' : ∀ z t, t < 0 → c' (z, t) ∈ interior Y' := fun z t ht =>
    interior_maximal (by
      rintro _ ⟨⟨w, s⟩, ⟨-, hs⟩, rfl⟩
      exact (hcY' w s).2 (le_of_lt hs)) (hc'.isOpenMap _ (isOpen_univ.prod isOpen_Iio))
      ⟨(z, t), ⟨trivial, ht⟩, rfl⟩
  have hout : ∀ z t, 0 ≤ t → c' (z, t) ∉ interior Y' := fun z t ht h => by
    have h1 : ∀ᶠ s : ℝ in 𝓝 t, c' (z, s) ∈ interior Y' :=
      ((hcont'.comp (Continuous.prodMk_right z)).tendsto t).eventually (isOpen_interior.mem_nhds h)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h1
    have h2 := (hcY' z (t + ε / 2)).1 (interior_subset (hball (by simp [abs_of_pos hε, hε])))
    linarith
  -- the outer collar and the product
  obtain ⟨H, hH, hHi, hHr, hHF, hHG⟩ := exists_glued_product
    (F := fun p : Z × I => c' (p.1, 1 - p.2)) (G := fun p => G (p.1, unitInterval.symm p.2))
    (by fun_prop) (by fun_prop) (fun p q h => by
      have h' := Prod.ext_iff.1 (hc'.injective h)
      exact Prod.ext h'.1 (Subtype.ext (by simpa using h'.2)))
    (fun p q h => by
      have h' := Prod.ext_iff.1 (hGi h)
      exact Prod.ext h'.1 (unitInterval.symm_bijective.1 h'.2))
    (fun x => by simp [hG1]) fun p q h => .inl (by
      have h1 := (hcY' _ _).1 (h ▸ (hGmem _).1)
      exact Subtype.ext (le_antisymm p.2.2.2 (by simpa using h1)))
  have hlo : lowerHalf 1 = 1 := Subtype.ext (by simp [lowerHalf, projIcc_of_right_le])
  have hup : upperHalf 1 = 1 := Subtype.ext (by rw [coe_upperHalf (by norm_num)]; norm_num)
  -- and the inner collar
  obtain ⟨L, hL, hLi, hLr, hLH, hLK⟩ := exists_glued_product (F := H)
    (G := fun p : Z × I => c (p.1, -p.2)) hH (by fun_prop) hHi (fun p q h => by
      have h' := Prod.ext_iff.1 (hc.injective h)
      exact Prod.ext h'.1 (Subtype.ext (by simpa using h'.2)))
    (fun x => by rw [hHG _ (by norm_num), hup]; simp [hG0]) fun p q h => .inr (by
      have h1 : c (q.1, -q.2) ∈ Y := (hcY _ _).2 (by simpa using q.2.2.1)
      rcases hHr.subset ⟨p, h⟩ with ⟨w, hw⟩ | ⟨w, hw⟩
      · exact absurd (hw ▸ hsub h1) (hout _ _ (by simpa using w.2.2.2))
      · refine Subtype.ext (le_antisymm ?_ q.2.2.1)
        by_contra! h2
        exact (hGmem _).2 (hw ▸ hcint q.1 _ (by simpa using h2)))
  -- the three parts
  have e1 : ∀ p : Z × I, (p.2 : ℝ) ≤ 1 / 4 → L p = c' (p.1, 1 - 4 * p.2) := fun p hp => by
    have h1 : (p.2 : ℝ) ≤ 1 / 2 := by linarith
    have h2 := coe_lowerHalf h1
    have h3 : (lowerHalf p.2 : ℝ) ≤ 1 / 2 := by linarith
    rw [hLH p h1, hHF _ h3]
    simp only [coe_lowerHalf h3, h2]
    ring_nf
  have e2 : ∀ p : Z × I, 1 / 4 ≤ (p.2 : ℝ) → (p.2 : ℝ) ≤ 1 / 2 →
      ∃ s : I, (s : ℝ) = 2 - 4 * p.2 ∧ L p = G (p.1, s) := fun p hp hp' => by
    have h2 := coe_lowerHalf hp'
    have h3 : 1 / 2 ≤ (lowerHalf p.2 : ℝ) := by linarith
    refine ⟨unitInterval.symm (upperHalf (lowerHalf p.2)), ?_, by rw [hLH p hp', hHG _ h3]⟩
    rw [unitInterval.coe_symm_eq, coe_upperHalf h3, h2]
    ring
  have e3 : ∀ p : Z × I, 1 / 2 ≤ (p.2 : ℝ) → L p = c (p.1, 1 - 2 * p.2) := fun p hp => by
    rw [hLK p hp]
    simp only [coe_upperHalf hp]
    ring_nf
  have hfrG : ∀ z s, G (z, s) ∈ Y → s = 0 := fun z s h => by
    obtain ⟨w, hw⟩ := hfr (hY.frontier_eq.symm.subset ⟨h, (hGmem _).2⟩)
    exact (congrArg Prod.snd (hGi ((hG0 w).trans hw))).symm
  have hY1 : ∀ p : Z × I, L p ∈ Y ↔ (1 / 2 : ℝ) ≤ p.2 := fun p => by
    constructor
    · intro h
      by_contra! h'
      rcases le_total (p.2 : ℝ) (1 / 4) with h1 | h1
      · exact hout _ _ (by linarith) (e1 p h1 ▸ hsub h)
      · obtain ⟨s, hs, hp⟩ := e2 p h1 h'.le
        have := hfrG _ _ (hp ▸ h)
        rw [this] at hs
        simp only [Icc.coe_zero] at hs
        linarith
    · intro h
      rw [e3 p h, hcY]
      linarith
  have hY2 : ∀ p : Z × I, L p ∈ Y' ↔ (1 / 4 : ℝ) ≤ p.2 := fun p => by
    rcases le_total (p.2 : ℝ) (1 / 4) with h1 | h1
    · rw [e1 p h1, hcY']
      constructor <;> intro h <;> linarith
    · refine ⟨fun _ => h1, fun _ => ?_⟩
      rcases le_total (p.2 : ℝ) (1 / 2) with h2 | h2
      · obtain ⟨s, -, hp⟩ := e2 p h1 h2
        exact hp ▸ (hGmem _).1
      · exact interior_subset (hsub ((hY1 p).2 h2))
  have hrange : Y' \ Y ⊆ range L := fun x hx => by
    obtain ⟨p, hp⟩ := hGr.superset ⟨hx.1, fun h => hx.2 (interior_subset h)⟩
    exact hLr.superset (.inl (hHr.superset
      (.inr ⟨(p.1, unitInterval.symm p.2), by simpa using hp⟩)))
  have hopen : L '' {p | p.2 ≠ 0 ∧ p.2 ≠ 1} =
      (Y \ c '' (univ ×ˢ Ioi (-1)))ᶜ ∩ ((interior Y')ᶜ \ c' '' (univ ×ˢ Iio 1))ᶜ := by
    ext x
    constructor
    · rintro ⟨p, ⟨hp0, hp1⟩, rfl⟩
      have h0 : 0 < (p.2 : ℝ) := unitInterval.pos_iff_ne_zero.2 hp0
      have h1 : (p.2 : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 hp1
      refine ⟨fun h => h.2 ?_, fun h => h.2 ?_⟩
      · have h2 := (hY1 p).1 h.1
        exact ⟨_, ⟨trivial, by simp only [mem_Ioi]; linarith⟩, (e3 p h2).symm⟩
      · rcases le_total (p.2 : ℝ) (1 / 4) with h2 | h2
        · exact ⟨_, ⟨trivial, by simp only [mem_Iio]; linarith⟩, (e1 p h2).symm⟩
        · obtain ⟨w, hw⟩ := hfr' ⟨subset_closure ((hY2 p).2 h2), h.1⟩
          exact ⟨(w, 0), ⟨trivial, mem_Iio.2 one_pos⟩, hw⟩
    · rintro ⟨h1, h2⟩
      by_cases hxY : x ∈ Y
      · obtain ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ : x ∈ c '' (univ ×ˢ Ioi (-1)) :=
          by_contra fun h => h1 ⟨hxY, h⟩
        have ht0 := (hcY z t).1 hxY
        have ht1 : -1 < t := ht
        let s : I := ⟨(1 - t) / 2, by linarith, by linarith⟩
        refine ⟨(z, s), ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
        · have := congrArg Subtype.val h
          simp only [s, Icc.coe_zero] at this
          linarith
        · have := congrArg Subtype.val h
          simp only [s, Icc.coe_one] at this
          linarith
        · rw [e3 _ (by simp only [s]; linarith)]
          simp only [s]
          ring_nf
      · by_cases hxY' : x ∈ interior Y'
        · obtain ⟨p, rfl⟩ := hrange ⟨interior_subset hxY', hxY⟩
          refine ⟨p, ⟨fun h => ?_, fun h => ?_⟩, rfl⟩
          · have h3 := (hY2 p).1 (interior_subset hxY')
            rw [h] at h3
            norm_num at h3
          · refine hxY ((hY1 p).2 ?_)
            rw [h]
            norm_num
        · obtain ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ : x ∈ c' '' (univ ×ˢ Iio 1) :=
            by_contra fun h => h2 ⟨hxY', h⟩
          have ht1 : t < 1 := ht
          have ht0 : 0 ≤ t := not_lt.1 fun h => hxY' (hcint' z t h)
          let s : I := ⟨(1 - t) / 4, by linarith, by linarith⟩
          refine ⟨(z, s), ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
          · have := congrArg Subtype.val h
            simp only [s, Icc.coe_zero] at this
            linarith
          · have := congrArg Subtype.val h
            simp only [s, Icc.coe_one] at this
            linarith
          · rw [e1 _ (by simp only [s]; linarith)]
            simp only [s]
            ring_nf
  refine isotopic_of_product hL hLi ?_ (a := ⟨1 / 4, by norm_num⟩) (b := ⟨1 / 2, by norm_num⟩)
    (fun h => ?_) (fun h => ?_) (fun h => ?_) (fun h => ?_) hY2 hY1
    fun x hx => ⟨fun h => ?_, fun h => interior_subset (hsub h)⟩
  · rw [hopen]
    exact (hY.sdiff (hc.isOpenMap _ (isOpen_univ.prod isOpen_Ioi))).isOpen_compl.inter
      (isOpen_interior.isClosed_compl.sdiff
        (hc'.isOpenMap _ (isOpen_univ.prod isOpen_Iio))).isOpen_compl
  iterate 4
    have := congrArg Subtype.val h
    norm_num at this
  · by_contra h'
    exact hx (hrange ⟨h, h'⟩)

end ComparisonTheorems.RegularNeighbourhood
