import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.PinNormal
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Run
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Slide

/-!
# Crossings slid into a band

A crossing of a neighbour of a circle is slid along the neighbour into the band of the circle, by
an isotopy which keeps every circle and moves nothing near the other vertex.

## Main results

* `Canon.Necklace.exists_slide_crossing`: the slide into the band.
* `Canon.Necklace.eq_or_eq_of_mem_core`: the circles through a fibre at a vertex.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.Necklace

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  {n : ℕ} {N : Necklace F n}

omit [T2Space F] in
/-- The two neighbours of a circle differ. -/
theorem add_one_ne_sub_one (N : Necklace F n) (i : ZMod n) : i + 1 ≠ i - 1 := fun e => by
  have h2 : ((2 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination e
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff _ _).1 h2)
  have := N.four_le
  omega

/-- A point of a fibre at a vertex is on no circles but that of the band and the neighbour
there. -/
theorem eq_or_eq_of_mem_core {i k : ZMod n} {b : Bool} {y : ℝ}
    (h : N.band i (bif b then 1 / 2 else 0, y) ∈ N.core k) :
    k = i ∨ k = bif b then i + 1 else i - 1 := by
  rw [N.mem_band_iff] at h
  cases b <;> simp only [cond_true, cond_false] at h ⊢ <;>
    rcases h with ⟨-, h⟩ | ⟨⟨m, hm⟩, h⟩ | ⟨⟨m, hm⟩, h⟩
  exacts [.inl h, .inr h, absurd hm fun hm => by
      have : ((2 * m + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
      norm_cast at this; omega,
    .inl h, absurd hm fun hm => by
      have : ((2 * m - 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
      norm_cast at this; omega, .inr h]

/-- A crossing of a neighbour is slid along it into the band, fixing the other circles and all
points near the other vertex. -/
theorem exists_slide_crossing {i : ZMod n} {J : Set (ZMod n)} {b : Bool} {u : ℝ → F} {t : ℝ}
    (hu : N.IsCrossing u t (bif b then i + 1 else i - 1)) (hJ : u t ∉ ⋃ j ∈ J, N.core j) :
    ∃ g : F → F, IsSmoothlyIsotopicToId (𝓡 2) (⋃ j ∈ J, N.core j) g ∧
      (∀ k z, g z ∈ N.core k ↔ z ∈ N.core k) ∧
      (∀ k, k ≠ (bif b then i + 1 else i - 1) → ∀ z ∈ N.core k, g z = z) ∧
      (∀ᶠ z in 𝓝 (N.band i (bif !b then 1 / 2 else 0, 0)), g z = z) ∧
      g (u t) ∈ range (N.band i) := by
  have hπ := Real.pi_pos
  set j := bif b then i + 1 else i - 1 with hj
  set m : ℤ := bif b then 0 else 1 with hm
  obtain ⟨e, he, x, hx, hux, he0⟩ : ∃ e, N.IsCircleBand e j ∧ ∃ x ∈ Ioo (0 : ℝ) (1 / 2),
      u t = e (x, 0) ∧ e (0, 0) = N.band i (bif b then 1 / 2 else 0, 0) := by
    have h0 : ∀ σ : ℝ, N.band j (σ * 0 + m / 2, 1 * 0) =
        N.band i (bif b then 1 / 2 else 0, 0) := fun σ => by
      cases b
      · simp only [hm, hj, cond_false, mul_zero, zero_add, Int.cast_one, N.band_zero]
        rfl
      · simp only [hm, hj, cond_true, mul_zero, zero_add, Int.cast_zero, zero_div, N.band_half]
    obtain ⟨x, hx, hs⟩ := hu.exists_axis
      (e := fun q => N.band j (1 * q.1 + m / 2, 1 * q.2))
      ⟨1, 1, m, .inl rfl, .inl rfl, fun _ => rfl⟩
    have hr0 : Int.fract x ≠ 0 := fun h => hs (by
      rw [← Int.floor_add_fract x, h, add_zero,
        show 2 * π * (⌊x⌋ : ℝ) = ((2 * ⌊x⌋ : ℤ) : ℝ) * π by push_cast; ring]
      exact Real.sin_int_mul_pi _)
    have hr1 : Int.fract x ≠ 1 / 2 := fun h => hs (by
      rw [← Int.floor_add_fract x, h,
        show 2 * π * ((⌊x⌋ : ℝ) + 1 / 2) = π + ⌊x⌋ * (2 * π) by ring,
        Real.sin_add_int_mul_two_pi, Real.sin_pi])
    simp only [one_mul] at hx
    have hfr : u t = N.band j (Int.fract x + m / 2, 0) := by
      rw [hx, ← (N.isAnnularBand j).apply_add_int (Int.fract x + m / 2) 0 ⌊x⌋,
        show Int.fract x + (m : ℝ) / 2 + ⌊x⌋ = x + m / 2 by rw [Int.fract]; ring]
    rcases lt_or_gt_of_ne hr1 with h | h
    · exact ⟨_, ⟨1, 1, m, .inl rfl, .inl rfl, fun _ => rfl⟩, Int.fract x,
        ⟨(Int.fract_nonneg x).lt_of_ne' hr0, h⟩, by simpa using hfr, h0 1⟩
    · refine ⟨fun q => N.band j (-1 * q.1 + m / 2, 1 * q.2),
        ⟨-1, 1, m, .inr rfl, .inl rfl, fun _ => rfl⟩, 1 - Int.fract x,
        ⟨by linarith [Int.fract_lt_one x], by linarith⟩, ?_, h0 (-1)⟩
      show u t = N.band j (-1 * (1 - Int.fract x) + m / 2, 1 * 0)
      rw [hfr, one_mul,
        ← (N.isAnnularBand j).apply_add_int (-1 * (1 - Int.fract x) + m / 2) 0 1]
      congr 2; push_cast; ring
  have hec : Continuous fun s => e (s, 0) :=
    he.isAnnularBand.contMDiff.continuous.comp (by fun_prop)
  obtain ⟨d, hd, hdr⟩ : ∃ d > 0, ∀ s, |s| < d → e (s, 0) ∈ range (N.band i) := by
    have h := hec.continuousAt (x := 0) |>.eventually_mem
      ((N.isAnnularBand i).isLocalDiffeomorph.isOpenMap.isOpen_range.mem_nhds
        (show e (0, 0) ∈ range (N.band i) from ⟨_, he0.symm⟩))
    obtain ⟨d, hd, hdr⟩ := Metric.eventually_nhds_iff.1 h
    exact ⟨d, hd, fun s hs => hdr (by rwa [Real.dist_eq, sub_zero])⟩
  set ε := min x (d / 2) with hεdef
  have hε : 0 < ε := lt_min hx.1 (half_pos hd)
  set S : Set F := (fun s => e (s, 0)) '' Icc ε x
  have hS : ∀ z ∈ S, ∀ k, z ∈ N.core k → k = j := by
    rintro _ ⟨s, hs, rfl⟩ k hk
    by_contra hkj
    exact (Real.sin_pos_of_pos_of_lt_pi (show 0 < 2 * π * s by nlinarith [hs.1])
      (by nlinarith [hs.2, hx.2])).ne' (he.sin_eq_zero_of_mem_core hk hkj)
  have hij : i ≠ j := fun h => by
    have := congrArg N.plane h
    cases b <;> simp [hj, N.plane_sub_one, N.plane_add_one] at this
  have hjJ : j ∉ J := fun h => hJ (mem_biUnion h (hu.mem_core_iff.2 rfl))
  have hv : N.band i (bif !b then 1 / 2 else 0, 0) ∉ S := fun h => hij (hS _ h i ⟨_, rfl⟩)
  obtain ⟨U, V, hU, hV, hSU, hvV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_Icc.image hec) (isCompact_singleton (x := N.band i (bif !b then 1 / 2 else 0, 0)))
    (disjoint_singleton_right.2 hv)
  set P : Set F := ⋃ j ∈ J, N.core j
  obtain ⟨g, hgout, hgP, hgk, hgc, -, hgx⟩ := he.exists_slide hε (min_le_left _ _) hx.2
    (U := U ∩ Pᶜ) (hU.inter (isCompact_biUnion_core J).isClosed.isOpen_compl) (by
      rintro _ ⟨⟨s, y⟩, ⟨hs, rfl : y = 0⟩, rfl⟩
      refine ⟨hSU ⟨s, hs, rfl⟩, fun h => ?_⟩
      obtain ⟨k, hk, hkm⟩ := mem_iUnion₂.1 h
      exact hjJ (hS _ ⟨s, hs, rfl⟩ k hkm ▸ hk))
  refine ⟨g, hgP _ fun z hz => .inl fun h => h.2 hz, hgc, hgk, ?_, ?_⟩
  · filter_upwards [hV.mem_nhds (singleton_subset_iff.1 hvV)] with z hz
    exact hgout z fun h => disjoint_left.1 hUV h.1 hz
  · rw [hux, hgx]
    exact hdr ε (by
      rw [abs_of_pos hε]
      exact (min_le_right _ _).trans_lt (half_lt_self hd))

end Canon.Necklace

end
