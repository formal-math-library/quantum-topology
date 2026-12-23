/-
Crossing circles of a surface straightened by an isotopy.
-/
import Canon.Lemmas.Port.Manifold.Surface.IsotopicDiffeomorph
import Canon.Lemmas.Surface.CurveFlat
import Canon.Lemmas.Surface.GraphAtlas
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Crossing circles made straight

Finitely many embedded circles of a closed smooth surface, with no smoothness, meet only in
finitely many points, each with a chart in which their union is the two axes.  An isotopy of the
surface carries their union to a set which in smooth charts is the axes at the crossings, in the
coordinates of the given charts, and an axis elsewhere.

The circles are divided into edges at the crossings and at three more points each; the atlas
adapted to this graph is carried to the given one by a diffeomorphism isotopic to the identity.

## Main results

* `Surface.exists_smoothFamily_of_circles`: the adapted atlas.
* `Surface.exists_isotopy_straight`: the isotopy.
-/

open Set Metric Topology Filter Function
open scoped Manifold ContDiff unitInterval Real

noncomputable section

namespace Surface

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- The circle read over the unit interval. -/
private def turn (t : ℝ) : Circle :=
  Circle.exp (2 * π * t)

private theorem continuous_turn : Continuous turn :=
  Circle.exp.continuous.comp (by fun_prop)

private theorem turn_eq_iff {s t : ℝ} : turn s = turn t ↔ ∃ k : ℤ, t = s + k := by
  rw [turn, turn, Circle.exp_eq_exp]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨-m, mul_left_cancel₀ (a := 2 * π) (by positivity) ?_⟩
    push_cast
    linarith
  · rintro ⟨k, rfl⟩
    exact ⟨-k, by push_cast; ring⟩

private theorem injOn_turn {a b : ℝ} (h : b - a < 1) : InjOn turn (Icc a b) := by
  intro s hs t ht he
  obtain ⟨k, rfl⟩ := turn_eq_iff.1 he
  have h1 : (k : ℝ) < (1 : ℤ) := by push_cast; linarith [ht.2, hs.1]
  have h2 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [ht.1, hs.2]
  obtain rfl : k = 0 := by
    have h1' := Int.cast_lt.1 h1
    have h2' := Int.cast_lt.1 h2
    omega
  simp

private theorem exists_turn_eq (z : Circle) : ∃ t ∈ Ico (0 : ℝ) 1, turn t = z := by
  refine ⟨Int.fract (Complex.arg z / (2 * π)), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
  have h : turn (Complex.arg z / (2 * π)) = z := by
    rw [turn, mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0), Circle.exp_arg]
  rw [← h]
  exact turn_eq_iff.2 ⟨⌊Complex.arg z / (2 * π)⌋, by rw [h]; exact (Int.fract_add_floor _).symm⟩

/-- **The atlas of crossing circles.** -/
theorem exists_smoothFamily_of_circles [CompactSpace X] (hX : Port.HasPlaneCharts X) {ι : Type*}
    [Finite ι] {a : ι → Circle → X} (ha : ∀ i, IsEmbedding (a i)) {P : Set X} (hP : P.Finite)
    (hmeet : ∀ i k, i ≠ k → range (a i) ∩ range (a k) ⊆ P)
    (c : X → OpenPartialHomeomorph X ℂ)
    (hc : ∀ p ∈ P, p ∈ (c p).source ∧ c p p = 0 ∧
      ∀ z ∈ (c p).target, (c p).symm z ∈ (⋃ i, range (a i)) ↔ z.im = 0 ∨ z.re = 0) :
    ∃ 𝒜 : Set (OpenPartialHomeomorph X ℂ), Port.IsSmoothFamily 𝒜 ∧
      (∀ x, ∃ χ ∈ 𝒜, x ∈ χ.source) ∧
      (∀ p ∈ P, ∃ χ ∈ 𝒜, p ∈ χ.source ∧ χ.source ⊆ (c p).source ∧ EqOn χ (c p) χ.source) ∧
      ∀ q ∈ ⋃ i, range (a i), q ∉ P → ∃ χ ∈ 𝒜, q ∈ χ.source ∧
        ((∀ᶠ y in 𝓝 q, y ∈ (⋃ i, range (a i)) ↔ (χ y).im = 0) ∨
          ∀ᶠ y in 𝓝 q, y ∈ (⋃ i, range (a i)) ↔ (χ y).re = 0) := by
  classical
  set K : Set X := ⋃ i, range (a i) with hK
  set g : ι → ℝ → X := fun i t => a i (turn t) with hg
  have hgc : ∀ i, Continuous (g i) := fun i => (ha i).continuous.comp continuous_turn
  have hgK : ∀ i t, g i t ∈ K := fun i t => mem_iUnion.2 ⟨i, mem_range_self _⟩
  have hgi : ∀ i {u v : ℝ}, v - u < 1 → InjOn (g i) (Icc u v) := fun i u v h =>
    (ha i).injective.comp_injOn (injOn_turn h)
  have hKc : IsClosed K := isClosed_iUnion_of_finite fun i =>
    (isCompact_range (ha i).continuous).isClosed
  -- division points
  set Q : Set X := P ∪ ⋃ i, (fun s => g i s) '' ({0, 1 / 3, 2 / 3} : Set ℝ) with hQ
  have hQf : Q.Finite := hP.union (finite_iUnion fun i => (toFinite _).image _)
  -- the rest of the set near a division point that is not a crossing
  have hQc : ∀ q ∈ Q, ∃ e : OpenPartialHomeomorph X ℂ, q ∈ e.source ∧ e q = 0 ∧
      (∀ z ∈ e.target, e.symm z ∈ K ↔ z.im = 0 ∨ q ∈ P ∧ z.re = 0) ∧ (q ∈ P → e = c q) := by
    intro q hq
    by_cases hqP : q ∈ P
    · obtain ⟨h1, h2, h3⟩ := hc q hqP
      exact ⟨c q, h1, h2, fun z hz => (h3 z hz).trans (by simp [hqP]), fun _ => rfl⟩
    obtain ⟨i, s, -, rfl⟩ : ∃ i s, s ∈ ({0, 1 / 3, 2 / 3} : Set ℝ) ∧ g i s = q := by
      rcases hq with h | h
      · exact absurd h hqP
      · obtain ⟨i, s, hs, hsq⟩ := mem_iUnion.1 h
        exact ⟨i, s, hs, hsq⟩
    obtain ⟨e, hqe, he0, heK⟩ := IsSimpleClosedCurve.planarAt hX (β := range (a i))
      ⟨a i, ha i, rfl⟩ (p := g i s) (mem_range_self _)
    -- away from the other circles
    set O : Set X := (⋃ k ∈ {k | k ≠ i}, range (a k))ᶜ
    have hO : IsOpen O := ((toFinite _).isClosed_biUnion fun k _ =>
      (isCompact_range (ha k).continuous).isClosed).isOpen_compl
    have hqO : g i s ∈ O := fun h => by
      obtain ⟨k, hk, hkq⟩ := mem_iUnion₂.1 h
      exact hqP (hmeet k i hk ⟨hkq, mem_range_self _⟩)
    refine ⟨e.restrOpen O hO, ⟨hqe, hqO⟩, he0, fun z hz => ?_, fun h => absurd h hqP⟩
    obtain ⟨hzt, hzO⟩ : z ∈ e.target ∧ e.symm z ∈ O := hz
    simp only [hqP, false_and, or_false]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      obtain rfl : k = i := by
        by_contra hne
        exact hzO (mem_biUnion (x := k) hne hk)
      have : z ∈ e '' (range (a k) ∩ e.source) :=
        ⟨e.symm z, ⟨hk, e.map_target hzt⟩, e.right_inv hzt⟩
      rw [heK] at this
      exact this.1
    · obtain ⟨y, ⟨hy, hye⟩, hyz⟩ : z ∈ e '' (range (a i) ∩ e.source) := heK ▸ ⟨h, hzt⟩
      refine mem_iUnion.2 ⟨i, ?_⟩
      rw [show (e.restrOpen O hO).symm z = y by
        show e.symm z = y
        rw [← hyz, e.left_inv hye]]
      exact hy
  choose e hqe he0 heK heP using hQc
  -- parameters of the division points
  set T : ι → Set ℝ := fun i => {t ∈ Icc (0 : ℝ) 1 | g i t ∈ Q} with hT
  have h13 : ∀ i, ∀ s ∈ ({0, 1 / 3, 2 / 3} : Set ℝ), s ∈ T i := fun i s hs =>
    ⟨by rcases hs with rfl | rfl | rfl <;> norm_num, Or.inr (mem_iUnion.2 ⟨i, s, hs, rfl⟩)⟩
  have h1T : ∀ i, (1 : ℝ) ∈ T i := fun i => by
    refine ⟨right_mem_Icc.2 zero_le_one, ?_⟩
    have : turn 1 = turn 0 := turn_eq_iff.2 ⟨-1, by norm_num⟩
    show a i (turn 1) ∈ Q
    rw [this]
    exact (h13 i 0 (Or.inl rfl)).2
  have hTf : ∀ i, (T i).Finite := fun i => by
    have hpre : {t ∈ Ico (0 : ℝ) 1 | g i t ∈ Q}.Finite := by
      refine Finite.of_finite_image (f := g i) (hQf.subset ?_) fun s hs t ht he => ?_
      · rintro _ ⟨t, ht, rfl⟩
        exact ht.2
      obtain ⟨k, rfl⟩ := turn_eq_iff.1 ((ha i).injective he)
      obtain rfl : k = 0 := by
        have h1 : (k : ℝ) < (1 : ℤ) := by push_cast; linarith [ht.1.2, hs.1.1]
        have h2 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [ht.1.1, hs.1.2]
        have := Int.cast_lt.1 h1
        have := Int.cast_lt.1 h2
        omega
      simp
    refine (hpre.union (finite_singleton 1)).subset fun t ht => ?_
    rcases ht.1.2.eq_or_lt with h | h
    exacts [Or.inr h, Or.inl ⟨⟨ht.1.1, h⟩, ht.2⟩]
  -- the edges
  set J := Σ i : ι, {w : T i × T i // (w.1 : ℝ) < w.2 ∧ ∀ t ∈ T i, t ∉ Ioo (w.1 : ℝ) w.2}
  have : ∀ i, Finite (T i) := fun i => (hTf i).to_subtype
  have hfJ : Finite J := inferInstance
  set lo : J → ℝ := fun j => (j.2.1.1 : ℝ) with hlo
  set hi : J → ℝ := fun j => (j.2.1.2 : ℝ) with hhi
  have hlh : ∀ j, lo j < hi j ∧ 0 ≤ lo j ∧ hi j ≤ 1 ∧ hi j - lo j < 1 := fun j => by
    obtain ⟨hlt, hgap⟩ := j.2.2
    have h0 := j.2.1.1.2.1.1
    have h1 := j.2.1.2.2.1.2
    refine ⟨hlt, h0, h1, ?_⟩
    by_contra hlong
    refine hgap (1 / 3) (h13 _ _ (Or.inr (Or.inl rfl))) ⟨?_, ?_⟩ <;>
      simp only [hlo, hhi] at hlong <;> linarith
  set γ : J → ℝ → X := fun j t => g j.1 (lo j + (hi j - lo j) * t) with hγ
  have hmap : ∀ j, MapsTo (fun t => lo j + (hi j - lo j) * t) (Icc 0 1) (Icc (lo j) (hi j)) :=
    fun j t ht => ⟨by nlinarith [(hlh j).1, ht.1], by nlinarith [(hlh j).1, ht.2]⟩
  have hIoo : ∀ j, γ j '' Ioo 0 1 = g j.1 '' Ioo (lo j) (hi j) := fun j => by
    have h := image_affine_Ioo (sub_pos.2 (hlh j).1) (lo j) 0 1
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel] at h
    rw [← h, image_image]
    exact image_congr fun t _ => by rw [hγ, add_comm]
  have hoff : ∀ j, ∀ q ∈ Q, q ∉ γ j '' Ioo 0 1 := by
    intro j q hq hmem
    rw [hIoo] at hmem
    obtain ⟨t, ht, rfl⟩ := hmem
    exact j.2.2.2 t ⟨⟨(hlh j).2.1.trans ht.1.le, ht.2.le.trans (hlh j).2.2.1⟩, hq⟩ ht
  have hne1 : ∀ j, ∀ t ∈ Ioo (lo j) (hi j), t ∈ Ioo (0 : ℝ) 1 := fun j t ht =>
    ⟨(hlh j).2.1.trans_lt ht.1, ht.2.trans_le (hlh j).2.2.1⟩
  have hI1 : ∀ i, ∀ {s t : ℝ}, s ∈ Ioo (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → g i s = g i t → s = t := by
    intro i s t hs ht he
    obtain ⟨k, rfl⟩ := turn_eq_iff.1 ((ha i).injective he)
    obtain rfl : k = 0 := by
      have h1 : (k : ℝ) < (1 : ℤ) := by push_cast; linarith [ht.2, hs.1]
      have h2 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [ht.1, hs.2]
      have := Int.cast_lt.1 h1
      have := Int.cast_lt.1 h2
      omega
    simp
  have : Finite Q := hQf.to_subtype
  obtain ⟨𝒜, h1, h2, h3, h4⟩ := exists_smoothFamily_straight hX hKc (V := Q) (J := J)
    Subtype.val Subtype.val_injective (fun q => (q : X) ∈ P)
    (fun q => e q q.2) (fun q => hqe q q.2) (fun q => he0 q q.2) (fun q => heK q q.2) γ
    (fun j => ⟨g j.1 (lo j), j.2.1.1.2.2⟩) (fun j => ⟨g j.1 (hi j), j.2.1.2.2.2⟩)
    (fun j => ((hgc j.1).comp (by fun_prop)).continuousOn)
    (fun j s hs t ht h => by
      have := hgi j.1 (hlh j).2.2.2 (hmap j hs) (hmap j ht) h
      exact mul_left_cancel₀ (sub_pos.2 (hlh j).1).ne' (add_left_cancel this))
    (fun j t _ => hgK _ _) (fun j => by simp [hγ]) (fun j => by simp [hγ])
    (fun j => by
      -- the rest of the set is closed
      have e1 : K \ γ j '' Ioo 0 1 = (⋃ k ∈ {k | k ≠ j.1}, range (a k)) ∪
          g j.1 '' (Icc 0 (lo j) ∪ Icc (hi j) 1) := by
        ext y
        constructor
        · rintro ⟨hy, hn⟩
          obtain ⟨k, z, rfl⟩ := mem_iUnion.1 hy
          by_cases hk : k = j.1
          · subst hk
            obtain ⟨t, ht, rfl⟩ := exists_turn_eq z
            refine Or.inr ⟨t, ?_, rfl⟩
            rcases le_or_gt t (lo j) with h | h
            · exact Or.inl ⟨ht.1, h⟩
            rcases le_or_gt (hi j) t with h' | h'
            · exact Or.inr ⟨h', ht.2.le⟩
            · exact absurd (hIoo j ▸ ⟨t, ⟨h, h'⟩, rfl⟩) hn
          · exact Or.inl (mem_biUnion (x := k) hk (mem_range_self z))
        · rintro (hy | ⟨t, ht, rfl⟩)
          · obtain ⟨k, hk, hky⟩ := mem_iUnion₂.1 hy
            refine ⟨mem_iUnion.2 ⟨k, hky⟩, fun hn => ?_⟩
            rw [hIoo] at hn
            obtain ⟨t, ht, rfl⟩ := hn
            exact hoff j _ (Or.inl (hmeet k j.1 hk ⟨hky, mem_range_self _⟩))
              (hIoo j ▸ mem_image_of_mem _ ht)
          · refine ⟨hgK _ _, fun hn => ?_⟩
            rw [hIoo] at hn
            obtain ⟨s, hs, hst⟩ := hn
            have ht01 : t ∈ Icc (0 : ℝ) 1 := by
              obtain ⟨h1, h2, h3, -⟩ := hlh j
              rcases ht with h | h <;> constructor <;> linarith [h.1, h.2]
            have := hI1 j.1 (hne1 j s hs) ht01 hst
            rcases ht with h | h <;> linarith [h.1, h.2, hs.1, hs.2]
      rw [e1]
      exact ((toFinite _).isClosed_biUnion fun k _ =>
        (isCompact_range (ha k).continuous).isClosed).union
          ((isCompact_Icc.union isCompact_Icc).image (hgc j.1)).isClosed)
    (fun j j' hne => disjoint_left.2 fun y hy hy' => by
      rw [hIoo] at hy hy'
      obtain ⟨t, ht, rfl⟩ := hy
      obtain ⟨t', ht', he⟩ := hy'
      by_cases hij : j'.1 = j.1
      · obtain ⟨i, w⟩ := j
        obtain ⟨i', w'⟩ := j'
        obtain rfl : i' = i := hij
        obtain rfl : t' = t := hI1 i' (hne1 ⟨i', w'⟩ t' ht') (Ioo_subset_Icc_self (hne1 ⟨i', w⟩ t ht)) he
        refine hne (congrArg (Sigma.mk i') (Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))))
        · rcases lt_trichotomy (w.1.1 : ℝ) w'.1.1 with h | h | h
          · exact absurd ⟨h, ht'.1.trans ht.2⟩ (w.2.2 _ w'.1.1.2)
          · exact h
          · exact absurd ⟨h, ht.1.trans ht'.2⟩ (w'.2.2 _ w.1.1.2)
        · rcases lt_trichotomy (w.1.2 : ℝ) w'.1.2 with h | h | h
          · exact absurd ⟨ht'.1.trans ht.2, h⟩ (w'.2.2 _ w.1.2.2)
          · exact h
          · exact absurd ⟨ht.1.trans ht'.2, h⟩ (w.2.2 _ w'.1.2.2)
      · exact hoff j _ (Or.inl (hmeet _ _ hij ⟨⟨turn t', he⟩, mem_range_self _⟩))
          (hIoo j ▸ mem_image_of_mem _ ht))
    (fun j q => hoff j q q.2) (fun y hy => by
      obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hy
      obtain ⟨t, ht, rfl⟩ := exists_turn_eq z
      by_cases hQ' : g i t ∈ Q
      · exact Or.inl ⟨⟨_, hQ'⟩, rfl⟩
      obtain ⟨u, hu, humax⟩ := Set.exists_max_image (T i ∩ Iio t) id ((hTf i).inter_of_left _)
        ⟨0, h13 i 0 (Or.inl rfl), ht.1.lt_of_ne fun h => hQ' (h ▸ (h13 i 0 (Or.inl rfl)).2)⟩
      obtain ⟨v, hv, hvmin⟩ := Set.exists_min_image (T i ∩ Ioi t) id ((hTf i).inter_of_left _)
        ⟨1, h1T i, ht.2⟩
      refine Or.inr (mem_iUnion.2 ⟨⟨i, ⟨(⟨u, hu.1⟩, ⟨v, hv.1⟩), hu.2.trans hv.2, fun s hs hsI => ?_⟩⟩, ?_⟩)
      · rcases lt_trichotomy s t with h | h | h
        · linarith [humax s ⟨hs, h⟩, hsI.1, show id s = s from rfl, show id u = u from rfl]
        · exact hQ' (h ▸ hs.2)
        · linarith [hvmin s ⟨hs, h⟩, hsI.2, show id s = s from rfl, show id v = v from rfl]
      · rw [hIoo]
        exact mem_image_of_mem _ ⟨hu.2, hv.2⟩)
  refine ⟨𝒜, h1, h2, fun p hp => ?_, fun q hq hqP => ?_⟩
  · obtain ⟨χ, hχ, hm, hs, he⟩ := h3 ⟨p, Or.inl hp⟩
    have := heP p (Or.inl hp) hp
    simp only at hm hs he
    rw [this] at hs he
    exact ⟨χ, hχ, hm, hs, he⟩
  · by_cases hqQ : q ∈ Q
    · obtain ⟨χ, hχ, hm, hs, he⟩ := h3 ⟨q, hqQ⟩
      refine ⟨χ, hχ, hm, Or.inl ?_⟩
      filter_upwards [χ.open_source.mem_nhds hm] with y hy
      have := heK q hqQ _ ((e q hqQ).map_source (hs hy))
      rw [(e q hqQ).left_inv (hs hy)] at this
      rw [he hy, this]
      simp [hqP]
    · exact h4 q hq fun ⟨w, hw⟩ => hqQ (hw ▸ w.2)

/-- A chart of a smooth surface is smooth both ways. -/
private theorem exists_chart_partialDiffeomorph {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℝ, ℂ) ∞ Y] {e : OpenPartialHomeomorph Y ℂ}
    (he : e ∈ atlas ℂ Y) :
    ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Y ℂ ∞, φ.source = e.source ∧ ∀ y, φ y = e y :=
  ⟨{
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)
    contMDiffOn_invFun :=
      contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) },
    rfl, fun _ => rfl⟩

variable [CompactSpace X]

omit [CompactSpace X] in
/-- The charts of a second smooth structure are read by a diffeomorphism to the first one. -/
private theorem exists_diffeomorph_charts {S : Type*} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℝ, ℂ) ∞ X] (b : S ≃ₜ X) :
    ∃ T : I → S ≃ₜ X, Continuous (fun p : I × S => T p.1 p.2) ∧ (∀ x, T 0 x = b x) ∧
      ∀ e ∈ atlas ℂ S, ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X ℂ ∞,
        ∀ y, (y ∈ φ.source ↔ (T 1).symm y ∈ e.source) ∧ φ y = e ((T 1).symm y) := by
  obtain ⟨M, hM, hMb, hM0, -, hMd⟩ := Port.exists_motion_localDiffeomorphAt (J := 𝓘(ℝ, ℂ)) b
    (K := ∅) (C := univ) (U := univ) isClosed_empty (fun x hx => absurd hx (notMem_empty x))
    isCompact_univ
    (fun x _ => by
      obtain ⟨φ, hφ, -⟩ := exists_chart_partialDiffeomorph (chart_mem_atlas ℂ x)
      exact ⟨φ, hφ ▸ mem_chart_source ℂ x, subset_univ _⟩)
    (fun x _ => by
      obtain ⟨φ, hφ, -⟩ := exists_chart_partialDiffeomorph (chart_mem_atlas ℂ (b x))
      exact ⟨φ, hφ ▸ mem_chart_source ℂ (b x)⟩)
  have hf : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (b ∘ M 1) := fun x => hMd x (.inr (mem_univ x))
  set D := hf.diffeomorphOfBijective (b.bijective.comp (hMb 1))
  let W : I → S ≃ₜ X := fun s => Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (b.bijective.comp (hMb s)))
    (b.continuous.comp (hM.comp (continuous_const.prodMk continuous_id)))
  refine ⟨W, b.continuous.comp hM, fun x => congrArg b (hM0 x), fun e he => ?_⟩
  obtain ⟨φ, hφs, hφ⟩ := exists_chart_partialDiffeomorph he
  refine ⟨D.symm.toPartialDiffeomorph.trans φ, fun y => ?_⟩
  have hW : ∀ x, W 1 x = D x := fun x => rfl
  have hy : (W 1).symm y = D.symm y :=
    (W 1).injective (by rw [(W 1).apply_symm_apply, hW, D.apply_symm_apply])
  rw [hy, ← hφs]
  refine ⟨⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩, hφ _⟩

/-- A smooth family of charts covering a compact surface is carried to the charts of a given
smooth structure by a homeomorphism isotopic to the identity. -/
theorem exists_isotopy_charts [cX : ChartedSpace ℂ X] [mX : IsManifold 𝓘(ℝ, ℂ) ∞ X]
    {𝒜 : Set (OpenPartialHomeomorph X ℂ)} (h𝒜 : Port.IsSmoothFamily 𝒜)
    (hcov : ∀ x, ∃ χ ∈ 𝒜, x ∈ χ.source) :
    ∃ T : I → X ≃ₜ X, Continuous (fun p : I × X => T p.1 p.2) ∧ (∀ x, T 0 x = x) ∧
      ∀ χ ∈ 𝒜, ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X ℂ ∞,
        ∀ y, (y ∈ φ.source ↔ (T 1).symm y ∈ χ.source) ∧ φ y = χ ((T 1).symm y) := by
  choose χ hχ hxχ using hcov
  let cs : ChartedSpace ℂ X :=
    { atlas := 𝒜
      chartAt := χ
      mem_chart_source := hxχ
      chart_mem_atlas := hχ }
  have hM : @IsManifold ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) ∞ X _ cs := by
    refine @isManifold_of_contDiffOn ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) ∞ X _ cs ?_
    intro e e' he he' z hz
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
      preimage_id_eq, id_eq] at hz
    have hz1 : z ∈ e.target := hz.1
    have hreg := h𝒜 e' he' _ hz.2 e he (e.map_target hz1)
    simp only [OpenPartialHomeomorph.symm_symm] at hreg
    rw [e.right_inv hz1] at hreg
    exact hreg.contDiffAt.contDiffWithinAt
  exact @exists_diffeomorph_charts X _ _ X _ _ _ cs hM cX mX (Homeomorph.refl X)

/-- **Crossing circles are straightened by an isotopy.** -/
theorem exists_isotopy_straight [ChartedSpace ℂ X] [IsManifold 𝓘(ℝ, ℂ) ∞ X] {ι : Type*} [Finite ι]
    {a : ι → Circle → X} (ha : ∀ i, IsEmbedding (a i)) {P : Set X} (hP : P.Finite)
    (hmeet : ∀ i k, i ≠ k → range (a i) ∩ range (a k) ⊆ P)
    (c : X → OpenPartialHomeomorph X ℂ)
    (hc : ∀ p ∈ P, p ∈ (c p).source ∧ c p p = 0 ∧
      ∀ z ∈ (c p).target, (c p).symm z ∈ (⋃ i, range (a i)) ↔ z.im = 0 ∨ z.re = 0) :
    ∃ T : I → X ≃ₜ X, Continuous (fun p : I × X => T p.1 p.2) ∧ (∀ x, T 0 x = x) ∧
      (∀ p ∈ P, ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X ℂ ∞, T 1 p ∈ φ.source ∧
        ∀ y ∈ φ.source, (T 1).symm y ∈ (c p).source ∧ φ y = c p ((T 1).symm y)) ∧
      ∀ q ∈ ⋃ i, range (a i), q ∉ P → ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X ℂ ∞,
        T 1 q ∈ φ.source ∧
          ∀ᶠ y in 𝓝 (T 1 q), y ∈ T 1 '' (⋃ i, range (a i)) ↔ (φ y).im = 0 := by
  have hX : Port.HasPlaneCharts X := fun x => ⟨chartAt ℂ x, mem_chart_source ℂ x⟩
  obtain ⟨𝒜, h1, h2, h3, h4⟩ := exists_smoothFamily_of_circles hX ha hP hmeet c hc
  obtain ⟨T, hT, hT0, hφ⟩ := exists_isotopy_charts h1 h2
  refine ⟨T, hT, hT0, fun p hp => ?_, fun q hq hqP => ?_⟩
  · obtain ⟨χ, hχ, hm, hs, he⟩ := h3 p hp
    obtain ⟨φ, hφ'⟩ := hφ χ hχ
    refine ⟨φ, (hφ' _).1.2 (by rwa [(T 1).symm_apply_apply]), fun y hy => ?_⟩
    have hy' := (hφ' y).1.1 hy
    exact ⟨hs hy', by rw [(hφ' y).2, he hy']⟩
  · obtain ⟨χ, hχ, hm, hax⟩ := h4 q hq hqP
    obtain ⟨φ, hφ'⟩ := hφ χ hχ
    have hmem : T 1 q ∈ φ.source := (hφ' _).1.2 (by rwa [(T 1).symm_apply_apply])
    have himg : ∀ y, y ∈ T 1 '' (⋃ i, range (a i)) ↔ (T 1).symm y ∈ ⋃ i, range (a i) := fun y =>
      ⟨fun ⟨w, hw, e⟩ => by rwa [← e, (T 1).symm_apply_apply],
        fun h => ⟨_, h, (T 1).apply_symm_apply y⟩⟩
    have hback : Tendsto (T 1).symm (𝓝 (T 1 q)) (𝓝 q) := by
      simpa using (T 1).symm.continuous.tendsto (T 1 q)
    rcases hax with h | h
    · refine ⟨φ, hmem, ?_⟩
      filter_upwards [hback.eventually h] with y hy
      rw [himg, hy, (hφ' y).2]
    · let L : ℂ ≃L[ℝ] ℂ :=
        ContinuousLinearEquiv.smulLeft (Units.mk0 Complex.I Complex.I_ne_zero)
      refine ⟨φ.trans L.toDiffeomorph.toPartialDiffeomorph, ⟨hmem, mem_univ _⟩, ?_⟩
      filter_upwards [hback.eventually h] with y hy
      rw [himg, hy]
      show _ ↔ (Complex.I • φ y).im = 0
      rw [(hφ' y).2, smul_eq_mul, Complex.I_mul_im]

end Surface

end
