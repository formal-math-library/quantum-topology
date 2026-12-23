/-
The lane of a finger from a curve in `R₊` or `R₋` through an annulus.
-/
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.FingerPaths
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.HalfAnnulusPaths
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.RegionPaths
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.TubeBox

/-!
# The lane of a finger

When no bad curve meets the open annuli, the path from a bad curve in the part of sign `σ` to the
edge of an annulus goes on across both halves of that annulus.  The lane along it leaves the curve
on the side `-σ`, falls through the height `σ` of the annulus, through the suture and through the
height `-σ`, all at the speed `-σ`, and meets the walls nowhere else.

## Main results

* `Sutured.GoodSurface.exists_fingerLane`: the lane.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Sutured.GoodSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (S : DecomposingSurface γ)

/-- Near the axis point `p` the lane crosses the height `c` of some collar at the speed `s`, away
from the surface. -/
def CrossesAt {γ : SuturedManifold o} (S : DecomposingSurface γ) (L : EuclideanHalfSpace 3 → M)
    (p c s : ℝ) : Prop :=
  L (point 0 0 p) ∉ S.carrier ∧ ∃ (i : Fin γ.numAnnuli) (ζ : ℝ → Circle),
    ∀ᶠ y in 𝓝 (point 0 0 p), y.1 0 = 0 → L y = γ.collar i (ζ (y.1 1), c + s * (y.1 2 - p))

private theorem CrossesAt.congr {L L' : EuclideanHalfSpace 3 → M} {p c s : ℝ}
    (h : CrossesAt S L p c s) (he : L' =ᶠ[𝓝 (point 0 0 p)] L) : CrossesAt S L' p c s := by
  obtain ⟨hn, i, ζ, hζ⟩ := h
  refine ⟨he.self_of_nhds ▸ hn, i, ζ, ?_⟩
  filter_upwards [hζ, he] with y h1 h2 h0
  rw [h2, h1 h0]

/-- The product neighbourhood as a box, the fibres run at the speed `s = ±1`. -/
private theorem exists_seed (x : (𝓡∂ 2).boundary S.Surface) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃ (B : EuclideanHalfSpace 3 → M) (Q : ℝ × ℝ → S.Surface), IsBox B ∧ Q (0, 0) = x.1 ∧
      ∀ y, B y = S.tube (Q (y.1 0, y.1 1), s * y.1 2) := by
  obtain ⟨B, Q, hB, hQ, hBy⟩ := exists_tubeBox S x
  rcases hs with rfl | rfl
  · exact ⟨B, Q, hB, hQ, fun y => by rw [hBy, one_mul]⟩
  · refine ⟨B ∘ reflect, Q, hB.comp_reflect, hQ, fun y => ?_⟩
    rw [comp_apply, hBy, reflect_apply]
    simp [max_eq_left y.2]

/-- A path in the open half `(i, τ)` between two walls, started just past the first. -/
private theorem eventually_joinedIn_half {i : Fin γ.numAnnuli} {τ : ℤˣ} {z z' : Circle}
    {c c' s : ℝ} (hc : c ∈ ({-1, 0, 1} : Set ℝ)) (hs : s = 1 ∨ s = -1) (hcc : c ≠ c')
    (hside : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < ((τ : ℤ) : ℝ) * (c + s * t) ∧
      ((τ : ℤ) : ℝ) * (c + s * t) < 1 ↔ 0 < t)
    (hoff : γ.collar i (z, c) ∉ S.carrier)
    (hj : JoinedIn ((openHalf γ i τ \ S.carrier) ∪ {γ.collar i (z, c), γ.collar i (z', c')})
      (γ.collar i (z, c)) (γ.collar i (z', c'))) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), γ.collar i (z, c + s * t) ∈ openHalf γ i τ \ S.carrier ∧
      JoinedIn ((openHalf γ i τ \ S.carrier) ∪ {γ.collar i (z', c')})
        (γ.collar i (z, c + s * t)) (γ.collar i (z', c')) := by
  obtain ⟨m, hm, hma, hmb⟩ := exists_joinedIn_between
    (fun h => hcc (congrArg Prod.snd ((γ.collar_isEmbedding i).injective h))) hj
  obtain ⟨B, ξ, hB, hξ, hform⟩ := exists_wallBox (γ := γ) i z c
    (s := -s) (by rcases hs with rfl | rfl <;> simp)
  have hB0 : B (point 0 0 0) = γ.collar i (z, c) := by
    simpa [hξ] using hform (point 0 0 0) (by simp)
  have hax : ∀ b, B (point 0 0 b) = γ.collar i (z, c + -s * b) := fun b => by
    simpa [hξ] using hform (point 0 0 b) (by simp)
  have hwalls := eventually_mem_walls_iff S hc (s := -s)
    (by rcases hs with rfl | rfl <;> simp) hB hform (hB0 ▸ hoff)
  have hcont : Continuous fun q : ℝ × ℝ => B (point 0 q.1 q.2) :=
    hB.contMDiff.continuous.comp (continuous_point.comp
      (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
  have hnoff : ∀ᶠ q : ℝ × ℝ in 𝓝 0, B (point 0 q.1 q.2) ∉ S.carrier := by
    exact hcont.continuousAt.preimage_mem_nhds ((isClosed_carrier S).isOpen_compl.mem_nhds
      (x := B (point 0 (0 : ℝ × ℝ).1 (0 : ℝ × ℝ).2)) (by rw [mem_compl_iff]; exact hB0 ▸ hoff))
  have hnear : ∀ᶠ q : ℝ × ℝ in 𝓝 0,
      (B (point 0 q.1 q.2) ∈ openHalf γ i τ \ S.carrier ↔ q.2 < 0) := by
    have hneg : Tendsto (fun q : ℝ × ℝ => -q.2) (𝓝 0) (𝓝 0) :=
      (continuous_snd.neg).tendsto' _ _ (by simp)
    filter_upwards [hnoff, hneg.eventually hside] with q h1 h2
    have e : B (point 0 q.1 q.2) = γ.collar i (ξ q.1, c + s * -q.2) := by
      simpa using hform (point 0 q.1 q.2) (by simp)
    rw [e] at h1 ⊢
    rw [Set.mem_sdiff, and_iff_left h1, collar_mem_openHalf_iff, h2, neg_pos]
  have hb := eventually_joinedIn_box hB ((openHalf_sdiff_subset S i τ).trans sdiff_subset) hnear
    (hB0.symm ▸ hma) hm
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝[<] 0) := by
    simpa using tendsto_neg_nhdsGT (a := (0 : ℝ))
  filter_upwards [hneg.eventually hb] with t ht
  have e : B (point 0 0 (-t)) = γ.collar i (z, c + s * t) := by rw [hax]; ring_nf
  rw [e] at ht
  exact ⟨ht.mem.2, (ht.symm.mono subset_union_left).trans hmb⟩

/-- **The lane of a finger.** -/
theorem exists_fingerLane (hT : γ.tori = ∅) (σ : ℤˣ)
    (hfree : ∀ i, ∀ C ∈ badCurves S,
      Disjoint C (γ.collar i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}))
    (hR : HasReachingCurves S)
    (hne : ∃ C ∈ badCurves S, C ⊆ signedPart γ σ \ γ.annuli) :
    ∃ (x : (𝓡∂ 2).boundary S.Surface) (L : EuclideanHalfSpace 3 → M) (Q : ℝ × ℝ → S.Surface)
      (A p₁ p₂ p₃ T : ℝ), curve S x ∈ badCurves S ∧ curve S x ⊆ signedPart γ σ \ γ.annuli ∧
      A < 0 ∧ 0 < p₁ ∧ p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < T ∧ IsLaneOn L A T ∧ Q (0, 0) = x.1 ∧
      (∀ᶠ y in 𝓝 (point 0 0 0), L y = S.tube (Q (y.1 0, y.1 1), -((σ : ℤ) : ℝ) * y.1 2)) ∧
      CrossesAt S L p₁ (σ : ℤ) (-((σ : ℤ) : ℝ)) ∧ CrossesAt S L p₂ 0 (-((σ : ℤ) : ℝ)) ∧
      CrossesAt S L p₃ (-((σ : ℤ) : ℝ)) (-((σ : ℤ) : ℝ)) ∧
      ∀ v ∈ Icc A T, v ∉ ({0, p₁, p₂, p₃} : Set ℝ) → L (point 0 0 v) ∉ walls S := by
  obtain ⟨x, i, z, hbad, hxσ, hzoff, hpath⟩ := exists_path_to_edge S hR σ hne
  set a : ℝ := ((σ : ℤ) : ℝ) with ha
  have hs : -a = 1 ∨ -a = -1 := by rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [a]
  have haa : a * a = 1 := by rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [a]
  have habs : |a| = 1 := by rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [a]
  have hcσ : a ∈ ({-1, 0, 1} : Set ℝ) := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [a]
  have hcσ' : -a ∈ ({-1, 0, 1} : Set ℝ) := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [a]
  have hnegσ : (((-σ : ℤˣ) : ℤ) : ℝ) = -a := by simp [a]
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < 1 :=
    continuous_abs.continuousAt.eventually (gt_mem_nhds (show |(0 : ℝ)| < 1 by simp))
  -- the seed
  obtain ⟨B₀, Q, hB₀, hQ, hB₀y⟩ := exists_seed S x hs
  have hseed : ∀ v, B₀ (point 0 0 v) = S.tube (x.1, -a * v) := fun v => by simp [hB₀y, hQ]
  have hxC : S.tube (x.1, 0) ∈ signedPart γ σ \ γ.annuli := hxσ (mem_curve_self S x)
  have hseedev : ∀ᶠ v in 𝓝 (0 : ℝ), v ≠ 0 →
      B₀ (point 0 0 v) ∈ signedPart γ σ \ (γ.annuli ∪ S.carrier) := by
    have hc : Continuous fun v : ℝ => S.tube (x.1, -a * v) :=
      S.isDecomposingTube.1.continuous.comp (continuous_const.prodMk (by fun_prop))
    filter_upwards [hc.continuousAt.preimage_mem_nhds (isClosed_annuli.isOpen_compl.mem_nhds
      (x := S.tube (x.1, -a * 0)) (by simpa using hxC.2)), hsmall] with v hv hv1 hne
    rw [hseed]
    have ht : -a * v ∈ Icc (-1 : ℝ) 1 :=
      abs_le.1 (by rw [abs_mul, abs_neg, habs, one_mul]; exact hv1.le)
    refine ⟨?_, fun h => h.elim hv (tube_notMem_carrier S x.1 (mul_ne_zero ?_ hne))⟩
    · have hiff := S.isDecomposingTube.2.2.2.2.2.1 x.1 x.2 _ ht
      rcases Int.units_eq_one_or σ with rfl | rfl
      · simpa using hiff.1.2 (by simpa using hxC.1)
      · simpa using hiff.2.1.2 (by simpa using hxC.1)
    · rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [a]
  obtain ⟨e, he, heball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hseedev
  have he' : ∀ v, |v| ≤ e → v ≠ 0 →
      B₀ (point 0 0 v) ∈ signedPart γ σ \ (γ.annuli ∪ S.carrier) := fun v hv h =>
    heball (by rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero]) h
  -- first to the edge
  have hΩ₁ := part_sdiff_subset S σ
  obtain ⟨L₁, p₁, η₁, ζ₁, hp₁, hη₁, -, hL₁, heq₁, hw₁, hn₁, hline₁, honly₁⟩ :=
    exists_lane_step S (L := B₀) (A := 0) (p₀ := 0) le_rfl he
      (.of_embedding hB₀.isOpenEmbedding.injective hB₀.contMDiff hB₀.bijective hB₀.boundary _ _)
      (fun v hv h => by
        by_contra hv0
        have hv' : |v| ≤ e := by
          rw [abs_of_pos (not_le.1 hv0)]; linarith [hv.2]
        exact (hΩ₁ (he' v hv' (not_le.1 hv0).ne')).2 h)
      (z := z) hcσ hs hzoff hΩ₁
      (fun v hv h => by
        obtain rfl : v = 0 := le_antisymm hv.2 hv.1
        rw [hseed, mul_zero] at h
        rcases h with h | h
        · exact h.2 (Or.inr ⟨(x.1, 0), rfl, rfl⟩)
        · exact hzoff (h ▸ ⟨(x.1, 0), rfl, rfl⟩))
      (by
        filter_upwards [hsmall] with t ht w hw
        obtain ⟨h1, h2⟩ := abs_lt.1 ht
        simp only [Set.mem_sdiff, mem_union, hw, or_false, collar_mem_signedPart_iff,
          collar_mem_annuli_iff]
        rw [show a * (a + -a * t) = 1 - t by linear_combination (1 - t) * haa,
          show a + -a * t = a * (1 - t) by ring, abs_mul, habs, one_mul,
          abs_of_pos (show 0 < 1 - t by linarith)]
        constructor <;> intro h
        · linarith [not_le.1 h.2]
        · exact ⟨by linarith, by linarith⟩)
      (by
        filter_upwards [hpath, Ioo_mem_nhdsGT he] with v hv hv'
        rw [← hseed] at hv
        exact ⟨he' v (by rw [abs_of_pos hv'.1]; exact hv'.2.le) hv'.1.ne', hv⟩)
  have hseed₁ : L₁ =ᶠ[𝓝 (point 0 0 0)] B₀ := heq₁ 0 ⟨le_rfl, le_rfl⟩
  have hin₁ : ∀ v ∈ Icc 0 p₁, L₁ (point 0 0 v) ∈ signedPart γ σ := by
    intro v hv
    rcases eq_or_lt_of_le hv.1 with rfl | h0
    · rw [hseed₁.self_of_nhds, hseed, mul_zero]; exact hxC.1
    rcases eq_or_lt_of_le hv.2 with rfl | h1
    · rw [hline₁ v le_rfl (by linarith), sub_self, mul_zero, add_zero,
        collar_mem_signedPart_iff, haa]
    have hIoo : Ioo 0 p₁ ⊆ Icc 0 (p₁ + η₁) := fun u hu => ⟨hu.1.le, by linarith [hu.2]⟩
    refine subset_signedPart S hT σ
      (isPreconnected_Ioo.image _ (hL₁.continuousOn_axis.mono hIoo)) ?_ ?_ ⟨v, ⟨h0, h1⟩, rfl⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨hL₁.axis_mem_boundary (hIoo hu),
        fun hw => hu.2.ne (honly₁ u ⟨hu.1, (hIoo hu).2⟩ hw)⟩
    · obtain ⟨u, hu, hue, huv⟩ :=
        (((continuous_axisPoint.tendsto 0).eventually hseed₁).filter_mono
          (nhdsWithin_le_nhds (s := Ioi 0))).and (Ioo_mem_nhdsGT (lt_min he hp₁)) |>.exists
      refine ⟨_, ⟨u, ⟨hue, huv.trans_le (min_le_right _ _)⟩, rfl⟩, ?_⟩
      simp only [hu]
      exact (he' u (by rw [abs_of_pos hue]; exact (huv.trans_le (min_le_left _ _)).le) hue.ne').1
  -- across the first half
  obtain ⟨z₂, hz₂, hj₂⟩ := (exists_path_across_half (hfree i) σ (ζ₁ 0)).1 hn₁
  obtain ⟨L₂, p₂, η₂, ζ₂, hp₂, hη₂, -, hL₂, heq₂, hw₂, hn₂, hline₂, honly₂⟩ :=
    exists_lane_step S hp₁.le hη₁ hL₁
      (fun v hv h => by
        rcases le_or_gt v 0 with hv0 | hv0
        · linarith
        · exact (honly₁ v ⟨hv0, hv.2⟩ h).le)
      (z := z₂) (c := 0) (by simp) hs hz₂ (openHalf_sdiff_subset S i σ)
      (fun v hv h => by
        rcases h with ⟨⟨p, hp, hpe⟩, -⟩ | h
        · have := hin₁ v hv
          rw [← hpe, collar_mem_signedPart_iff] at this
          linarith [hp.2]
        · have := hin₁ v hv
          rw [h, collar_mem_signedPart_iff] at this
          simp only [mul_zero] at this
          linarith)
      (by
        filter_upwards [hsmall] with t ht w hw
        obtain ⟨h1, h2⟩ := abs_lt.1 ht
        rw [Set.mem_sdiff, and_iff_left hw, collar_mem_openHalf_iff]
        simp only
        rw [show a * (0 + -a * t) = -t by linear_combination (-t) * haa]
        constructor
        · intro h; linarith [h.1]
        · intro h; exact ⟨by linarith, by linarith⟩)
      (by
        have hj := eventually_joinedIn_half S (τ := σ) (s := -a) hcσ hs
          (fun h => by simp [h] at haa) (by
            filter_upwards [hsmall] with t ht
            obtain ⟨h1, h2⟩ := abs_lt.1 ht
            rw [← ha, show a * (a + -a * t) = 1 - t by linear_combination (1 - t) * haa]
            constructor
            · intro h; linarith [h.2]
            · intro h; exact ⟨by linarith, by linarith⟩) hn₁ hj₂
        have hsub : Tendsto (fun v => v - p₁) (𝓝[>] p₁) (𝓝[>] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (((continuous_sub_right p₁).tendsto' p₁ 0 (sub_self p₁)).mono_left nhdsWithin_le_nhds)
            (eventually_mem_nhdsWithin.mono fun v (hv : v ∈ Ioi _) => mem_Ioi.2 (sub_pos.2 hv))
        filter_upwards [hsub.eventually hj, Ioo_mem_nhdsGT (lt_add_of_pos_right p₁ hη₁)]
          with v hv hv'
        rwa [hline₁ v hv'.1.le hv'.2.le])
  have hin₂ : ∀ v ∈ Icc 0 p₂,
      L₂ (point 0 0 v) ∈ signedPart γ σ ∪ closedHalf γ i σ := by
    intro v hv
    rcases le_or_gt v p₁ with h1 | h1
    · rw [(heq₂ v ⟨hv.1, h1⟩).self_of_nhds]; exact Or.inl (hin₁ v ⟨hv.1, h1⟩)
    rcases eq_or_lt_of_le hv.2 with rfl | h2
    · rw [hline₂ v le_rfl (by linarith), sub_self, mul_zero, add_zero]
      exact Or.inr (collar_mem_closedHalf_iff.2 (by simp))
    have hIoo : Ioo p₁ p₂ ⊆ Icc 0 (p₂ + η₂) :=
      fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    refine Or.inr (subset_closedHalf S hT i σ
      (isPreconnected_Ioo.image _ (hL₂.continuousOn_axis.mono hIoo)) ?_ ?_ ⟨v, ⟨h1, h2⟩, rfl⟩)
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨hL₂.axis_mem_boundary (hIoo hu),
        fun hw => hu.2.ne (honly₂ u ⟨hu.1, (hIoo hu).2⟩ hw)⟩
    · obtain ⟨u, hu, hue, huv⟩ :=
        (((continuous_axisPoint.tendsto p₁).eventually (heq₂ p₁ ⟨hp₁.le, le_rfl⟩)).filter_mono
          (nhdsWithin_le_nhds (s := Ioi p₁))).and
            (Ioo_mem_nhdsGT (lt_min (lt_add_of_pos_right p₁ (lt_min hη₁ one_pos)) hp₂)) |>.exists
      refine ⟨_, ⟨u, ⟨hue, huv.trans_le (min_le_right _ _)⟩, rfl⟩, ?_⟩
      have hu' := huv.trans_le (min_le_left _ _)
      simp only []
      rw [hu, hline₁ u hue.le (by linarith [min_le_left η₁ 1]), collar_mem_closedHalf_iff]
      simp only
      rw [← ha, show a * (a + -a * (u - p₁)) = 1 - (u - p₁) by
        linear_combination (1 - (u - p₁)) * haa]
      constructor <;> linarith [min_le_right η₁ 1]
  -- across the second half
  obtain ⟨z₃, hz₃, hj₃⟩ := (exists_path_across_half (hfree i) (-σ) (ζ₂ 0)).2 hn₂
  rw [hnegσ] at hz₃
  obtain ⟨L₃, p₃, η₃, ζ₃, hp₃, hη₃, -, hL₃, heq₃, hw₃, hn₃, -, honly₃⟩ :=
    exists_lane_step S (hp₁.trans hp₂).le hη₂ hL₂
      (fun v hv h => by
        rcases le_or_gt v p₁ with hv1 | hv1
        · linarith
        · exact (honly₂ v ⟨hv1, hv.2⟩ h).le)
      (z := z₃) (c := -a) hcσ' hs hz₃ (openHalf_sdiff_subset S i (-σ))
      (fun v hv h => by
        rcases h with ⟨⟨p, hp, hpe⟩, -⟩ | h
        · obtain ⟨hp0, hp1⟩ := hp
          rw [hnegσ] at hp0 hp1
          rcases hin₂ v hv with h' | h'
          · rw [← hpe, collar_mem_signedPart_iff] at h'
            linarith
          · rw [← hpe, collar_mem_closedHalf_iff] at h'
            linarith [h'.1]
        · rcases hin₂ v hv with h' | h'
          · rw [h, collar_mem_signedPart_iff] at h'
            linarith [show a * -a = -1 by linarith [haa]]
          · rw [h, collar_mem_closedHalf_iff] at h'
            linarith [h'.1, show a * -a = -1 by linarith [haa]])
      (by
        filter_upwards [hsmall] with t ht w hw
        obtain ⟨h1, h2⟩ := abs_lt.1 ht
        rw [Set.mem_sdiff, and_iff_left hw, collar_mem_openHalf_iff, hnegσ]
        simp only
        rw [show -a * (-a + -a * t) = 1 + t by linear_combination (1 + t) * haa]
        constructor
        · intro h; linarith [h.2]
        · intro h; exact ⟨by linarith, by linarith⟩)
      (by
        have hj := eventually_joinedIn_half S (τ := -σ) (s := -a) (c := 0) (by simp) hs
          (fun h => by rw [hnegσ] at h; simp [neg_eq_zero.1 h.symm] at haa) (by
            filter_upwards [hsmall] with t ht
            obtain ⟨h1, h2⟩ := abs_lt.1 ht
            rw [hnegσ, show -a * (0 + -a * t) = t by linear_combination t * haa]
            exact ⟨fun h => h.1, fun h => ⟨h, h2⟩⟩) hn₂ hj₃
        rw [hnegσ] at hj
        have hsub : Tendsto (fun v => v - p₂) (𝓝[>] p₂) (𝓝[>] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (((continuous_sub_right p₂).tendsto' p₂ 0 (sub_self p₂)).mono_left nhdsWithin_le_nhds)
            (eventually_mem_nhdsWithin.mono fun v (hv : v ∈ Ioi _) => mem_Ioi.2 (sub_pos.2 hv))
        filter_upwards [hsub.eventually hj, Ioo_mem_nhdsGT (lt_add_of_pos_right p₂ hη₂)]
          with v hv hv'
        rwa [hline₂ v hv'.1.le hv'.2.le])
  have hseed₃ : L₃ =ᶠ[𝓝 (point 0 0 0)] B₀ :=
    (heq₃ 0 ⟨le_rfl, (hp₁.trans hp₂).le⟩).trans
      ((heq₂ 0 ⟨le_rfl, hp₁.le⟩).trans hseed₁)
  obtain ⟨A, hA, hLA, hleft⟩ := hL₃.exists_extend_left
    (((hp₁.trans hp₂).trans hp₃).le.trans (le_add_of_nonneg_right hη₃.le)) (K := walls S) (by
      filter_upwards [hseedev, (continuous_axisPoint.tendsto 0).eventually hseed₃]
        with v h1 h2 hw
      by_contra hv
      exact (hΩ₁ (h1 hv)).2 (h2 ▸ hw))
  refine ⟨x, L₃, Q, A, p₁, p₂, p₃, p₃ + η₃, hbad, hxσ, hA, hp₁, hp₂, hp₃,
    lt_add_of_pos_right _ hη₃, hLA, hQ, ?_, ?_, ?_, ?_, fun v hv hv' => ?_⟩
  · filter_upwards [hseed₃] with y hy
    rw [hy, hB₀y]
  · refine (CrossesAt.congr S (L := L₁) ⟨?_, i, ζ₁, hw₁⟩ (heq₂ p₁ ⟨hp₁.le, le_rfl⟩)).congr S
      (heq₃ p₁ ⟨hp₁.le, hp₂.le⟩)
    rw [hline₁ p₁ le_rfl (by linarith), sub_self, mul_zero, add_zero]; exact hn₁
  · refine CrossesAt.congr S (L := L₂) ⟨?_, i, ζ₂, hw₂⟩ (heq₃ p₂ ⟨(hp₁.trans hp₂).le, le_rfl⟩)
    rw [hline₂ p₂ le_rfl (by linarith), sub_self, mul_zero, add_zero]; exact hn₂
  · refine ⟨?_, i, ζ₃, hw₃⟩
    have := hw₃.self_of_nhds (by simp)
    simp at this
    rw [this]; exact hn₃
  · simp only [mem_insert_iff, mem_singleton_iff, not_or] at hv'
    obtain ⟨h0, h1, h2, h3⟩ := hv'
    rcases lt_trichotomy v 0 with h | h | h
    · exact hleft v ⟨hv.1, h⟩
    · exact absurd h h0
    rcases le_or_gt v p₂ with hle | hgt
    · rw [(heq₃ v ⟨h.le, hle⟩).self_of_nhds]
      rcases le_or_gt v p₁ with hle' | hgt'
      · rw [(heq₂ v ⟨h.le, hle'⟩).self_of_nhds]
        exact fun hw => h1 (honly₁ v ⟨h, by linarith⟩ hw)
      · exact fun hw => h2 (honly₂ v ⟨hgt', by linarith⟩ hw)
    · exact fun hw => h3 (honly₃ v ⟨hgt, hv.2⟩ hw)

end Sutured.GoodSurface
