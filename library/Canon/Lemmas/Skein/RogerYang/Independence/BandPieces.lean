/-
The pieces cut out by the doubled system of a crossingless link.
-/
import Canon.Lemmas.Manifold.ImplantFamily
import Canon.Lemmas.Skein.ChebyshevFrobenius.BandCollapse
import Canon.Lemmas.Skein.RogerYang.Independence.Doubling
import Canon.Lemmas.Skein.RogerYang.Independence.Layers
import Canon.Lemmas.Skein.RogerYang.Independence.Pieces

/-!
# The pieces of a doubling

The open bands and the open discs of a doubling are pieces for its doubled system: beyond a
boundary circle of a band a small half-disc misses the system.  A homeomorphism that carries one
band onto another carries each boundary circle onto a boundary circle.

## Main definitions

* `Skein.RogerYang.ArcDetermined.openBand A`, `endSet w`: the open band and the end points.

## Main statements

* `Skein.RogerYang.ArcDetermined.IsDoubling.isPieces`: the pieces.
* `Skein.RogerYang.ArcDetermined.IsDoubling.exists_circle_eq`: boundary circles of equal bands.
-/

open scoped Manifold ContDiff Topology
open Set Topology

noncomputable section

namespace Skein.RogerYang.ArcDetermined

open Straighten

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar} {p q p' q' : ℕ} {k : Fin p → ℝ × ℝ → Sbar × ℝ}
  {w : Fin q → ℝ × ℝ → Sbar × ℝ} {A : Fin p → ℝ × ℝ → Sbar} {e : Fin q → ℂ → Sbar}
  {k' : Fin p' → ℝ × ℝ → Sbar × ℝ} {w' : Fin q' → ℝ × ℝ → Sbar × ℝ}
  {A' : Fin p' → ℝ × ℝ → Sbar} {e' : Fin q' → ℂ → Sbar}

/-- The open band of a tubular band. -/
def openBand (A : ℝ × ℝ → Sbar) : Set Sbar :=
  A '' (univ ×ˢ Ioo (-1) 1)

/-- The circle of a band at the level `t`. -/
def circleAt (A : ℝ × ℝ → Sbar) (t : ℝ) : Set Sbar :=
  range fun s => A (s, t)

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
/-- The two boundary circles of a band. -/
theorem image_prod_pair (A : ℝ × ℝ → Sbar) :
    A '' (univ ×ˢ {-1, 1}) = circleAt A (-1) ∪ circleAt A 1 := by
  ext y
  constructor
  · rintro ⟨⟨s, t⟩, ⟨-, rfl | rfl⟩, rfl⟩
    exacts [Or.inl ⟨s, rfl⟩, Or.inr ⟨s, rfl⟩]
  · rintro (⟨s, rfl⟩ | ⟨s, rfl⟩)
    exacts [⟨(s, -1), ⟨trivial, Or.inl rfl⟩, rfl⟩, ⟨(s, 1), ⟨trivial, Or.inr rfl⟩, rfl⟩]

namespace IsDoubling

/-- A band is a local diffeomorphism on its strip. -/
theorem isLocalDiffeomorphAt [IsManifold (𝓡 2) ∞ Sbar] (hd : IsDoubling V k w A e) (i : Fin p)
    {x : ℝ × ℝ} (hx : |x.2| ≤ 1) : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (A i) x :=
  KCF.isLocalDiffeomorphAt_of_injective_mfderiv finrank_euclideanSpace_fin (hd.band_contMDiff i)
    (hd.band_mfderiv i x.1 x.2 hx)

theorem isOpen_openBand [IsManifold (𝓡 2) ∞ Sbar] (hd : IsDoubling V k w A e) (i : Fin p) :
    IsOpen (openBand (A i)) :=
  Manifold.isOpen_image_of_forall_isLocalDiffeomorphAt (isOpen_univ.prod isOpen_Ioo)
    fun _ hx => hd.isLocalDiffeomorphAt i (abs_le.2 ⟨hx.2.1.le, hx.2.2.le⟩)

/-- A band is periodic along every integer. -/
theorem band_add_int (hd : IsDoubling V k w A e) (i : Fin p) (s t : ℝ) (m : ℤ) :
    A i (s + m, t) = A i (s, t) := by
  have h : Function.Periodic (fun x => A i (x, t)) 1 := fun x => hd.band_periodic i x t
  simpa using h.int_mul m s

/-- A closed band is compact. -/
theorem isCompact_band (hd : IsDoubling V k w A e) (i : Fin p) {S : Set ℝ} (hS : IsCompact S) :
    IsCompact (A i '' (univ ×ˢ S)) := by
  have h : A i '' (univ ×ˢ S) = A i '' (Icc (0 : ℝ) 1 ×ˢ S) := by
    refine subset_antisymm ?_ (image_mono (prod_mono (subset_univ _) subset_rfl))
    rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    refine ⟨(Int.fract s, t), ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ht⟩, ?_⟩
    rw [← hd.band_add_int i (Int.fract s) t ⌊s⌋, Int.fract_add_floor]
  rw [h]
  exact (isCompact_Icc.prod hS).image (hd.band_contMDiff i).continuous

theorem closure_openBand [T2Space Sbar] (hd : IsDoubling V k w A e) (i : Fin p) :
    closure (openBand (A i)) = A i '' (univ ×ˢ Icc (-1) 1) := by
  refine subset_antisymm (closure_minimal (image_mono (prod_mono subset_rfl Ioo_subset_Icc_self))
    (hd.isCompact_band i isCompact_Icc).isClosed) ?_
  refine (image_mono ?_).trans (image_closure_subset_closure_image (hd.band_contMDiff i).continuous)
  rw [closure_prod_eq, closure_univ, closure_Ioo (by norm_num)]

theorem frontier_openBand [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] (hd : IsDoubling V k w A e)
    (i : Fin p) : frontier (openBand (A i)) = A i '' (univ ×ˢ {-1, 1}) := by
  rw [(hd.isOpen_openBand i).frontier_eq, hd.closure_openBand]
  ext y
  constructor
  · rintro ⟨⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩, hy⟩
    refine ⟨(s, t), ⟨trivial, ?_⟩, rfl⟩
    by_contra hne
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
    exact hy ⟨(s, t), ⟨trivial, lt_of_le_of_ne ht.1 (Ne.symm hne.1),
      lt_of_le_of_ne ht.2 hne.2⟩, rfl⟩
  · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    have ht' : t ∈ Icc (-1 : ℝ) 1 := by rcases ht with rfl | rfl <;> norm_num
    refine ⟨⟨(s, t), ⟨trivial, ht'⟩, rfl⟩, ?_⟩
    rintro ⟨⟨s', u⟩, ⟨-, hu⟩, hy⟩
    obtain ⟨rfl, -⟩ := hd.band_inj i s' u s t (abs_le.2 ⟨hu.1.le, hu.2.le⟩) (abs_le.2 ht') hy
    rcases ht with rfl | rfl
    · exact lt_irrefl _ hu.1
    · exact lt_irrefl _ hu.2

/-- **Beyond a boundary circle of a band** a small half-disc misses the doubled system. -/
theorem exists_side [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] (hd : IsDoubling V k w A e)
    (i : Fin p) {x : Sbar} (hx : x ∈ frontier (openBand (A i))) :
    ∃ N ∈ 𝓝 x, ∃ Y, IsPreconnected Y ∧ Disjoint Y (doubledSet A e) ∧
      N ⊆ closure (openBand (A i)) ∪ Y := by
  rw [hd.frontier_openBand] at hx
  obtain ⟨⟨s, τ⟩, ⟨-, hτ⟩, rfl⟩ := hx
  have hτ1 : |τ| ≤ 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hττ : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  obtain ⟨Φ, hΦs, hΦ⟩ := hd.isLocalDiffeomorphAt i (x := (s, τ)) hτ1
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 Φ.open_source _ hΦs
  set r := min r₀ (1 / 2)
  have hr : 0 < r := lt_min hr₀ (by norm_num)
  have hr2 : r ≤ 1 / 2 := min_le_right _ _
  have hτm : τ ∈ Icc (-1 : ℝ) 1 := abs_le.1 hτ1
  set K : Set Sbar := A i '' (Icc (s + r / 2) (s + 1 - r / 2) ×ˢ {τ}) ∪
    A i '' (univ ×ˢ {-τ}) ∪ ⋃ (a : Fin p ⊕ Fin q) (_ : a ≠ Sum.inl i), closedPiece A e a
  have hK : IsClosed K := by
    refine ((((isCompact_Icc.prod isCompact_singleton).image
      (hd.band_contMDiff i).continuous).isClosed).union
      (hd.isCompact_band i isCompact_singleton).isClosed).union
      (isClosed_iUnion_of_finite fun a => isClosed_iUnion_of_finite fun _ => ?_)
    cases a with
    | inl l => exact (hd.isCompact_band l isCompact_Icc).isClosed
    | inr j => exact isClosed_closure
  have hxK : A i (s, τ) ∉ K := by
    rintro ((⟨⟨s', t⟩, ⟨hs', rfl⟩, hy⟩ | ⟨⟨s', t⟩, ⟨-, rfl⟩, hy⟩) | hy)
    · obtain ⟨-, m, hm⟩ := hd.band_inj i s t s' t hτ1 hτ1 hy.symm
      have h1 : (0 : ℝ) < m := by linarith [hs'.1]
      have h2 : (m : ℝ) < 1 := by linarith [hs'.2]
      have h1' : 0 < m := by exact_mod_cast h1
      have h2' : m < 1 := by exact_mod_cast h2
      omega
    · obtain ⟨he, -⟩ := hd.band_inj i s' (-τ) s τ (by rwa [abs_neg]) hτ1 hy
      rcases hτ with rfl | rfl <;> norm_num at he
    · obtain ⟨a, ha, hy⟩ := mem_iUnion₂.1 hy
      exact disjoint_left.1 (hd.pairwise ha) hy ⟨(s, τ), ⟨trivial, hτm⟩, rfl⟩
  obtain ⟨r₁, hr₁, hballK⟩ := Metric.isOpen_iff.1
    (hK.isOpen_compl.preimage (hd.band_contMDiff i).continuous) (s, τ) hxK
  set ρ := min r₁ (r / 2)
  have hρ : 0 < ρ := lt_min hr₁ (half_pos hr)
  have hρr : ρ ≤ r / 2 := min_le_right _ _
  have hsrc : Metric.ball (s, τ) r ⊆ Φ.source :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball
  have hband : ∀ z ∈ Metric.ball (s, τ) ρ, τ * z.2 ≤ 1 → |z.2| ≤ 1 := by
    intro z hz hz1
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hz
    have := abs_lt.1 hz.2
    rw [abs_le]
    rcases hτ with rfl | rfl <;> constructor <;> linarith
  refine ⟨A i '' Metric.ball (s, τ) ρ, ?_,
    A i '' (Metric.ball (s, τ) ρ ∩ {z : ℝ × ℝ | 1 < τ * z.2}), ?_, ?_, ?_⟩
  · have h := Φ.toOpenPartialHomeomorph.image_mem_nhds hΦs (Metric.ball_mem_nhds _ hρ)
    have he : A i '' Metric.ball (s, τ) ρ = Φ '' Metric.ball (s, τ) ρ := image_congr fun z hz =>
      hΦ (hsrc (Metric.ball_subset_ball (hρr.trans (by linarith)) hz))
    rw [he, hΦ hΦs]
    exact h
  · refine (Convex.isPreconnected ?_).image _ (hd.band_contMDiff i).continuous.continuousOn
    refine (convex_ball _ _).inter (convex_halfSpace_gt ?_ _)
    exact ⟨fun a b => by simp [mul_add], fun c a => by simp [mul_left_comm]⟩
  · rw [disjoint_left]
    rintro _ ⟨z, ⟨hz, hz1⟩, rfl⟩ hD
    have hzK : A i z ∉ K := fun h =>
      hballK (Metric.ball_subset_ball (min_le_left _ _) hz) h
    rcases hD with hD | hD
    · obtain ⟨l, hD⟩ := mem_iUnion.1 hD
      obtain rfl | hli := eq_or_ne l i
      · obtain ⟨⟨s', t⟩, ⟨-, ht⟩, hy⟩ := hD
        by_cases htτ : t = τ
        · subst htτ
          set m : ℤ := ⌊s' - (s - r / 2)⌋
          set s'' := s' - m
          have hs1 : s - r / 2 ≤ s'' := by
            linarith [Int.floor_le (s' - (s - r / 2))]
          have hs2 : s'' < s - r / 2 + 1 := by
            linarith [Int.lt_floor_add_one (s' - (s - r / 2))]
          have hy' : A l (s'', t) = A l z := by
            rw [← hy, show (s' : ℝ) = s'' + m by simp [s''], hd.band_add_int]
          rcases lt_or_ge s'' (s + r / 2) with h | h
          · have hmem : ((s'', t) : ℝ × ℝ) ∈ Metric.ball (s, t) r := by
              rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff, sub_self,
                abs_zero, abs_lt]
              exact ⟨⟨by linarith, by linarith⟩, hr⟩
            have hzs := hsrc (Metric.ball_subset_ball (hρr.trans (by linarith)) hz)
            rw [hΦ (hsrc hmem), hΦ hzs] at hy'
            obtain rfl := Φ.injOn (hsrc hmem) hzs hy'
            have hz2 : 1 < t * t := hz1
            rw [hττ] at hz2
            exact lt_irrefl _ hz2
          · exact hzK (Or.inl (Or.inl ⟨(s'', t), ⟨⟨h, by linarith⟩, rfl⟩, hy'⟩))
        · have : t = -τ := by
            rcases ht with rfl | rfl <;> rcases hτ with rfl | rfl <;>
              first | exact absurd rfl htτ | norm_num
          exact hzK (Or.inl (Or.inr ⟨(s', t), ⟨trivial, this⟩, hy⟩))
      · exact hzK (Or.inr (mem_iUnion₂.2 ⟨Sum.inl l, by simpa using hli,
          image_mono (prod_mono subset_rfl (by
            rintro t (rfl | rfl) <;> norm_num)) hD⟩))
    · obtain ⟨j, hD⟩ := mem_iUnion.1 hD
      exact hzK (Or.inr (mem_iUnion₂.2 ⟨Sum.inr j, by simp, frontier_subset_closure hD⟩))
  · rintro _ ⟨z, hz, rfl⟩
    by_cases h1 : 1 < τ * z.2
    · exact Or.inr ⟨z, ⟨hz, h1⟩, rfl⟩
    · rw [hd.closure_openBand]
      exact Or.inl ⟨z, ⟨trivial, abs_le.1 (hband z hz (not_lt.1 h1))⟩, rfl⟩

/-- **The open bands and discs are pieces for the doubled system.** -/
theorem isPieces [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] (hd : IsDoubling V k w A e)
    (hwV : ∀ j, endPoint (w j) false ∈ V) :
    IsPieces V (doubledSet A e) (fun i => openBand (A i)) (fun j => range (e j)) where
  isOpen a := by
    cases a with
    | inl i => exact hd.isOpen_openBand i
    | inr j => exact (hd.disc_isOpenEmbedding j).isOpen_range
  isConnected a := by
    cases a with
    | inl i =>
      exact (isConnected_univ.prod (isConnected_Ioo (by norm_num))).image _
        (hd.band_contMDiff i).continuous.continuousOn
    | inr j => exact isConnected_range (hd.disc_isOpenEmbedding j).continuous
  pairwise a b hab := by
    refine (hd.pairwise hab).mono ?_ ?_
    · cases a with
      | inl i => exact (hd.closure_openBand i).subset
      | inr j => exact subset_rfl
    · cases b with
      | inl i => exact (hd.closure_openBand i).subset
      | inr j => exact subset_rfl
  iUnion_frontier := by
    rw [iUnion_sum, doubledSet]
    simp only [Sum.elim_inl, Sum.elim_inr, hd.frontier_openBand]
  disjoint_V i := by
    rw [hd.closure_openBand, disjoint_left]
    rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    exact hd.band_not_mem i s t (abs_le.2 ht)
  inter_V j := ⟨_, hd.disc_core j 0 (left_mem_Icc.2 zero_le_one), hwV j⟩
  side i _ hx := hd.exists_side i hx

/-- A band circle is preconnected. -/
theorem isPreconnected_circleAt (hd : IsDoubling V k w A e) (i : Fin p) (t : ℝ) :
    IsPreconnected (circleAt (A i) t) :=
  isPreconnected_range ((hd.band_contMDiff i).continuous.comp
    (continuous_id.prodMk continuous_const))

/-- A band circle is closed. -/
theorem isClosed_circleAt [T2Space Sbar] (hd : IsDoubling V k w A e) (i : Fin p) (t : ℝ) :
    IsClosed (circleAt (A i) t) := by
  have h : circleAt (A i) t = A i '' (univ ×ˢ {t}) := by
    ext y
    exact ⟨fun ⟨s, hs⟩ => ⟨(s, t), ⟨trivial, rfl⟩, hs⟩,
      fun ⟨⟨s, _⟩, ⟨_, ht⟩, hy⟩ => ⟨s, ht ▸ hy⟩⟩
  exact h ▸ (hd.isCompact_band i isCompact_singleton).isClosed

/-- The two boundary circles of a band are disjoint. -/
theorem disjoint_circleAt (hd : IsDoubling V k w A e) (i : Fin p) :
    Disjoint (circleAt (A i) (-1)) (circleAt (A i) 1) := by
  rw [disjoint_left]
  rintro _ ⟨s, rfl⟩ ⟨s', hy⟩
  have := (hd.band_inj i s' 1 s (-1) (by norm_num) (by norm_num) hy).1
  norm_num at this

/-- **Boundary circles of equal bands.**  A homeomorphism that carries one open band onto another
carries a boundary circle onto a boundary circle. -/
theorem exists_circle_eq [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] (hd : IsDoubling V k w A e)
    (hd' : IsDoubling V k' w' A' e') (g : Sbar ≃ₜ Sbar) {i : Fin p} {l : Fin p'}
    (he : g '' openBand (A i) = openBand (A' l)) :
    ∃ ε : ℝ, |ε| = 1 ∧ g '' circleAt (A i) 1 = circleAt (A' l) ε := by
  have hf : g '' circleAt (A i) (-1) ∪ g '' circleAt (A i) 1 =
      circleAt (A' l) (-1) ∪ circleAt (A' l) 1 := by
    rw [← image_union, ← image_prod_pair, ← image_prod_pair, ← hd.frontier_openBand i,
      ← hd'.frontier_openBand l, g.image_frontier, he]
  have hsub : ∀ t : ℝ, g '' circleAt (A i) t ⊆ circleAt (A' l) (-1) ∪ circleAt (A' l) 1 →
      g '' circleAt (A i) t ⊆ circleAt (A' l) (-1) ∨
        g '' circleAt (A i) t ⊆ circleAt (A' l) 1 := fun t h =>
    isPreconnected_iff_subset_of_disjoint_closed.1
      ((hd.isPreconnected_circleAt i t).image _ g.continuous.continuousOn) _ _
      (hd'.isClosed_circleAt l _) (hd'.isClosed_circleAt l _) h
      (by rw [(hd'.disjoint_circleAt l).inter_eq, inter_empty])
  have hne : ∀ t, (circleAt (A' l) t).Nonempty := fun t => range_nonempty _
  have hdis := hd'.disjoint_circleAt l
  rcases hsub 1 (hf ▸ subset_union_right) with h1 | h1 <;>
    rcases hsub (-1) (hf ▸ subset_union_left) with h2 | h2
  · obtain ⟨x, hx⟩ := hne 1
    exact absurd ((union_subset h2 h1) (hf.ge (Or.inr hx))) (disjoint_right.1 hdis hx)
  · refine ⟨-1, by norm_num, h1.antisymm fun x hx => ?_⟩
    exact (hf.ge (Or.inl hx)).resolve_left fun h => disjoint_left.1 hdis hx (h2 h)
  · refine ⟨1, by norm_num, h1.antisymm fun x hx => ?_⟩
    exact (hf.ge (Or.inr hx)).resolve_left fun h => disjoint_left.1 hdis (h2 h) hx
  · obtain ⟨x, hx⟩ := hne (-1)
    exact absurd ((union_subset h2 h1) (hf.ge (Or.inl hx))) (disjoint_left.1 hdis hx)

end IsDoubling

end Skein.RogerYang.ArcDetermined
