/-
Leaves near the special points and along their prongs.
-/
import Canon.Lemmas.Surface.FlatCover.Anchor.Outer
import Canon.Lemmas.Surface.FlatCover.Anchor.Rectangle
import Canon.Lemmas.Surface.FlatCover.Sweep

/-!
# Leaves near a special point

A complete leaf misses a small star of every special point, so the special point is, by its
germs, on one side of the leaf.  A special point is central for a deck transformation when it is
on no outer side.  The leaves through the points just beside a horizontal prong, at any distance
along it, are those through the half discs next to it.

* `Surface.FlatCover.GermsIn`, `Surface.FlatCover.Central`: the two notions.
* `Surface.FlatCover.eventually_notMem_leaf`, `exists_germsIn`.
* `Surface.FlatCover.mem_outer_of_central`: branches of a central point point outwards.
* `Surface.FlatCover.exists_prong_strip`: the leaves beside a prong.
-/

open Complex Filter Topology Set Metric

namespace Surface

/-- The half disc without its centre is connected. -/
theorem isPreconnected_halfDisc (s : ℝ) : IsPreconnected (halfDisc s) := by
  rcases le_or_gt s 0 with hs | hs
  · rw [show halfDisc s = ∅ from eq_empty_of_forall_notMem fun z hz =>
      absurd hz.2.2 (not_lt.2 (hs.trans (norm_nonneg z)))]
    exact isPreconnected_empty
  have h1 : halfDisc s = quarterDisc s ∪ (fun z => z * I) '' quarterDisc s := by
    ext z
    refine ⟨fun hz => ?_, ?_⟩
    · rcases le_total 0 z.re with h | h
      · exact Or.inl ⟨h, hz.1, hz.2.1, hz.2.2⟩
      · exact Or.inr ⟨z / I, ⟨by simpa using hz.1, by simpa using h,
          div_ne_zero hz.2.1 I_ne_zero, by simpa using hz.2.2⟩, div_mul_cancel₀ _ I_ne_zero⟩
    · rintro (hz | ⟨v, hv, rfl⟩)
      · exact ⟨hz.2.1, hz.2.2.1, hz.2.2.2⟩
      · exact ⟨by simpa using hv.1, mul_ne_zero hv.2.2.1 I_ne_zero, by simpa using hv.2.2.2⟩
  rw [h1]
  refine IsPreconnected.union ((s / 2 : ℝ) * I)
    (ofReal_mul_I_mem_quarterDisc (half_pos hs) (half_lt_self hs))
    ⟨((s / 2 : ℝ) : ℂ), ofReal_mem_quarterDisc ⟨half_pos hs, half_lt_self hs⟩, rfl⟩
    (convex_quarterDisc s).isPreconnected
    ((convex_quarterDisc s).isPreconnected.image _ (by fun_prop))

namespace FlatCover

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {γ : G}
  {D : FlatCover G X} {l : ℝ → X} {q : D.Special} {j : ℤ} {U V : Set X}

/-- The germs of all quarters at the special point lie in the set. -/
def GermsIn (D : FlatCover G X) (q : D.Special) (U : Set X) : Prop :=
  ∀ j, ∀ᶠ w in 𝓝[halfDisc D.radius] 0, D.halfMap q j w ∈ U

/-- The special point lies on no outer side. -/
def Central (D : FlatCover G X) (γ : G) (q : D.Special) : Prop :=
  ∀ l, D.IsHSeg l univ → ¬ D.GermsIn q (outer γ (range l))

/-- The real points approach the centre inside the half disc, from both directions. -/
theorem tendsto_ofReal_halfDisc (σ : ℤˣ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℝ => ((σ : ℤ) : ℂ) * t) (𝓝[>] 0) (𝓝[halfDisc r] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht
  rcases Int.units_eq_one_or σ with rfl | rfl <;>
    exact ⟨by simp, by simpa using ht.1.ne', by simpa [abs_of_pos ht.1] using ht.2⟩

/-- The vertical axis approaches the centre inside the half disc. -/
theorem tendsto_axis_halfDisc {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℝ => (t : ℂ) * I) (𝓝[>] 0) (𝓝[halfDisc r] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht
  exact ⟨by simpa using ht.1.le, by simp [ht.1.ne'], by simpa [abs_of_pos ht.1] using ht.2⟩

/-- Points at height `c` of a half disc. -/
theorem add_mul_I_mem_halfDisc {r u c : ℝ} (hc : 0 < c) (h : |u| + c < r) :
    (u : ℂ) + c * I ∈ halfDisc r := by
  refine ⟨by simp [hc.le], fun h => ?_, (norm_le_abs_re_add_abs_im _).trans_lt ?_⟩
  · have := congrArg Complex.im h
    simp at this
    linarith
  · simpa [abs_of_pos hc] using h

/-- The vertical axis of a half disc is a vertical segment. -/
theorem isVSeg_axis (q : D.Special) (j : ℤ) :
    D.IsVSeg (fun t : ℝ => D.halfMap q j ((t : ℂ) * I)) (Ioo 0 D.radius) := by
  simpa using isVSeg_comp (D.isNatural_halfMap q j) 1 0 (s := Ioo 0 D.radius) fun t ht =>
    show _ ∈ halfDisc D.radius from
      ⟨by simpa using ht.1.le, by simp [ht.1.ne'], by simpa [abs_of_pos ht.1] using ht.2⟩

variable [T2Space X]

/-- A complete leaf through a half disc crosses its axis at the same height. -/
theorem IsHSeg.cross_axis (hl : D.IsHSeg l univ) {w : ℂ} (hw : w ∈ halfDisc (D.radius / 2))
    (he : D.halfMap q j w ∈ range l) :
    0 < w.im ∧ D.halfMap q j ((w.im : ℂ) * I) ∈ range l := by
  have hw' : w ∈ halfDisc D.radius :=
    ⟨hw.1, hw.2.1, hw.2.2.trans (half_lt_self D.radius_pos)⟩
  obtain ⟨t, ht⟩ := he
  have him := hl.im_pos_of_halfMap hw' ht
  have hh : D.IsHSeg (fun u => D.halfMap q j ((u : ℂ) + (w.im : ℂ) * I)) (uIcc w.re 0) :=
    isHSeg_line (D.isNatural_halfMap q j) _ fun u hu => add_mul_I_mem_halfDisc him (by
      have h0 := abs_sub_left_of_mem_uIcc (show u ∈ uIcc 0 w.re from uIcc_comm w.re 0 ▸ hu)
      have h1 : |u| ≤ |w.re| := by simpa only [sub_zero] using h0
      have h2 := (abs_re_le_norm w).trans_lt hw.2.2
      have h3 := (le_abs_self w.im).trans_lt ((abs_im_le_norm w).trans_lt hw.2.2)
      linarith)
  have := hl.image_subset_range hh isPreconnected_uIcc left_mem_uIcc
    ⟨t, by simp only [re_add_im]; exact ht⟩ (mem_image_of_mem _ right_mem_uIcc)
  exact ⟨him, by simpa using this⟩

/-- A leaf through the axis of a half disc, with the parameter of the half disc. -/
theorem IsHSeg.exists_normal_branch (hl : D.IsHSeg l univ) {c : ℝ}
    (hc : c ∈ Ioo 0 (D.radius / 2)) (he : D.halfMap q j ((c : ℂ) * I) ∈ range l) :
    ∃ l', D.IsHSeg l' univ ∧ range l' = range l ∧
      ∀ u, |u| < D.radius / 2 → l' u = D.halfMap q j ((u : ℂ) + (c : ℂ) * I) := by
  obtain ⟨t, ht⟩ := he
  have hr : (0 : ℝ) < D.radius / 2 := half_pos D.radius_pos
  have hh : D.IsHSeg (fun u => D.halfMap q j ((u : ℂ) + (c : ℂ) * I))
      (Ioo (-(D.radius / 2)) (D.radius / 2)) :=
    isHSeg_line (D.isNatural_halfMap q j) _ fun u hu =>
      add_mul_I_mem_halfDisc hc.1 (by linarith [abs_lt.2 hu, hc.2])
  obtain ⟨σ, hσ⟩ := hl.exists_reparam hh isPreconnected_Ioo (t₀ := 0) ⟨by linarith, hr⟩
    (u₀ := t) (by simpa using ht.symm)
  have hl' : D.IsHSeg (fun u => l (((σ : ℤ) : ℝ) * u + t)) univ :=
    hl.comp_affine σ t (mapsTo_univ _ _)
  refine ⟨_, hl', hl'.range_eq hl ⟨_, mem_range_self 0, mem_range_self _⟩, fun u hu => ?_⟩
  simpa using (hσ (abs_lt.1 hu)).symm

variable [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]

/-- **A complete leaf misses a small star.** -/
theorem eventually_notMem_leaf (P : D.IsIrreducible) (hl : D.IsHSeg l univ) (q : D.Special)
    (j : ℤ) : ∀ᶠ w in 𝓝[halfDisc D.radius] 0, D.halfMap q j w ∉ range l := by
  have hr := D.radius_pos
  obtain ⟨η, hη, hηr, huniq⟩ : ∃ η > 0, η ≤ D.radius / 2 ∧
      ∀ c ∈ Ioo 0 η, D.halfMap q j ((c : ℂ) * I) ∉ range l := by
    by_cases h : ∃ c ∈ Ioo 0 (D.radius / 2), D.halfMap q j ((c : ℂ) * I) ∈ range l
    · obtain ⟨c₀, hc₀, t₀, ht₀⟩ := h
      refine ⟨c₀, hc₀.1, hc₀.2.le, fun c hc ⟨t, ht⟩ => hc.2.ne ?_⟩
      exact (meet_unique P ordConnected_univ ordConnected_Ioo hl (isVSeg_axis q j) (mem_univ t)
        (mem_univ t₀) ⟨hc.1, by linarith [hc.2, hc₀.2]⟩ ⟨hc₀.1, by linarith [hc₀.2]⟩ ht ht₀).2
    · exact ⟨D.radius / 2, half_pos hr, le_rfl, fun c hc hm => h ⟨c, hc, hm⟩⟩
  filter_upwards [inter_mem_nhdsWithin _ (ball_mem_nhds (0 : ℂ) hη)] with w ⟨hw, hwb⟩ hmem
  rw [mem_ball_zero_iff] at hwb
  obtain ⟨him, hc⟩ := hl.cross_axis ⟨hw.1, hw.2.1, hwb.trans_le hηr⟩ hmem
  exact huniq _ ⟨him, ((le_abs_self _).trans (abs_im_le_norm w)).trans_lt hwb⟩ hc

/-- **The germs are on one side.** -/
theorem exists_germsIn (P : D.IsIrreducible) (hl : D.IsHSeg l univ)
    (h : IsSidePair (range l) U V) (q : D.Special) : D.GermsIn q U ∨ D.GermsIn q V := by
  have hr := D.radius_pos
  have one : ∀ j, (∀ᶠ w in 𝓝[halfDisc D.radius] 0, D.halfMap q j w ∈ U) ∨
      ∀ᶠ w in 𝓝[halfDisc D.radius] 0, D.halfMap q j w ∈ V := fun j => by
    obtain ⟨η, hη, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (eventually_notMem_leaf P hl q j)
    set η' := min η D.radius
    have hmem : ∀ w ∈ halfDisc η', w ∈ halfDisc D.radius := fun w hw =>
      ⟨hw.1, hw.2.1, hw.2.2.trans_le (min_le_right _ _)⟩
    have hnhds : halfDisc η' ∈ 𝓝[halfDisc D.radius] 0 :=
      mem_of_superset (inter_mem_nhdsWithin _ (ball_mem_nhds (0 : ℂ) (lt_min hη hr)))
        fun w hw => ⟨hw.1.1, hw.1.2.1, by simpa [η'] using hw.2⟩
    rcases h.subset_or_subset ((isPreconnected_halfDisc η').image (D.halfMap q j)
      ((D.isNatural_halfMap q j).continuousOn.mono hmem))
      (Set.disjoint_left.2 (forall_mem_image.2 fun w hw =>
        hsub ⟨mem_ball_zero_iff.2 (hw.2.2.trans_le (min_le_left _ _)), hmem w hw⟩)) with g | g
    · exact Or.inl (mem_of_superset hnhds fun w hw => g (mem_image_of_mem _ hw))
    · exact Or.inr (mem_of_superset hnhds fun w hw => g (mem_image_of_mem _ hw))
  -- adjacent half discs share a prong
  have step : ∀ {A B : Set X}, Disjoint A B → ∀ j,
      ¬ ((∀ᶠ w in 𝓝[halfDisc D.radius] 0, D.halfMap q j w ∈ A) ∧
        ∀ᶠ w in 𝓝[halfDisc D.radius] 0, D.halfMap q (j + 1) w ∈ B) := fun {A B} hd j hAB => by
    obtain ⟨t, ⟨hA, hB⟩, ht⟩ := ((((tendsto_ofReal_halfDisc (-1) hr).eventually hAB.1).and
      ((tendsto_ofReal_halfDisc 1 hr).eventually hAB.2)).and (Ioo_mem_nhdsGT hr)).exists
    refine Set.disjoint_left.1 hd hA ?_
    have e : D.halfMap q j (-(t : ℂ)) = D.halfMap q (j + 1) t := by
      rw [D.halfMap_neg_ofReal q j ht.1 ht.2, D.halfMap_ofReal q (j + 1) ht.1.le]
      ring_nf
    simpa [e] using hB
  have key : ∀ {A B : Set X}, IsSidePair (range l) A B →
      (∀ j, (∀ᶠ w in 𝓝[halfDisc D.radius] 0, D.halfMap q j w ∈ A) ∨
        ∀ᶠ w in 𝓝[halfDisc D.radius] 0, D.halfMap q j w ∈ B) →
      (∀ᶠ w in 𝓝[halfDisc D.radius] 0, D.halfMap q 0 w ∈ A) → D.GermsIn q A := by
    intro A B hAB hone h0 j
    induction j using Int.induction_on with
    | zero => exact h0
    | succ i ih =>
      exact (hone _).resolve_right fun hB => step hAB.disjoint _ ⟨ih, hB⟩
    | pred i ih =>
      refine (hone _).resolve_right fun hB => step hAB.disjoint.symm _ ⟨hB, ?_⟩
      simpa using ih
  exact (one 0).imp (fun g => key h one g) fun g => key h.symm (fun j => (one j).symm) g

variable [ContinuousConstSMul G X] (hno : ∀ l, D.IsHSeg l univ → ¬ Separates γ (range l))
include hno

/-- **The branches of a central point point outwards.** -/
theorem mem_outer_of_central (P : D.IsIrreducible) (hγ : ¬ IsOfFinOrder γ) (hq : D.Central γ q)
    (hl : D.IsHSeg l univ) {c u : ℝ} (hc : 0 < c) (hcu : c < u) (hu : u < D.radius)
    (he : D.halfMap q j ((c : ℂ) * I) ∈ range l) :
    D.halfMap q j ((u : ℂ) * I) ∈ outer γ (range l) := by
  obtain ⟨I', h', -⟩ := exists_outer P hl hγ (hno l hl)
  have hI := (exists_germsIn P hl h' q).resolve_right (hq l hl)
  obtain ⟨h, hup, hdown⟩ := leaf_sides P hl ordConnected_Ioo (isVSeg_axis q j) (t := c)
    (t₁ := c / 2) (t₂ := u) ⟨half_pos hc, by linarith⟩ ⟨hc.trans hcu, hu⟩ (half_lt_self hc) hcu he
  obtain ⟨t, htI, ht⟩ := (((tendsto_axis_halfDisc D.radius_pos).eventually (hI j)).and (Ioo_mem_nhdsGT hc)).exists
  have hV : connectedComponentIn (range l)ᶜ (D.halfMap q j ((c / 2 : ℝ) * Complex.I)) = I' := by
    rw [connectedComponentIn_eq (hdown t ⟨ht.1, ht.2.trans (hcu.trans hu)⟩ ht.2),
      h'.connectedComponentIn_eq htI]
  have hmem := hup u ⟨hc.trans hcu, hu⟩ hcu
  exact (h'.union_eq.symm.subset (h.notMem_of_mem_left hmem)).resolve_left fun g =>
    Set.disjoint_left.1 h.disjoint hmem (hV.symm ▸ g)

omit hno [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [ContinuousConstSMul G X] in
/-- **The leaves beside a prong.** Near the point at distance `T` on a horizontal prong, the
complete leaves are those through the axes of the two half discs next to the prong. -/
theorem exists_prong_strip {p : ℝ → X} (hp : D.IsHSeg p (Ioi 0))
    (hpq : ∀ t ∈ Ioo 0 D.radius, p t = D.quarter q (2 * j) t) {T : ℝ} (hT : 0 < T) :
    ∃ δ > 0, ∃ G₀ : ℂ → X, δ ≤ D.radius / 2 ∧ IsNatural D.charts G₀ (ball (T : ℂ) δ) ∧
      G₀ T = p T ∧ (∀ z ∈ ball (T : ℂ) δ, z.im = 0 → ∀ l, D.IsHSeg l univ → G₀ z ∉ range l) ∧
      (∀ z ∈ ball (T : ℂ) δ, 0 < z.im → ∀ l, D.IsHSeg l univ →
        (G₀ z ∈ range l → D.halfMap q j ((z.im : ℂ) * I) ∈ range l) ∧
        ((∀ u, |u| < D.radius / 2 → l u = D.halfMap q j ((u : ℂ) + (z.im : ℂ) * I)) →
          l z.re = G₀ z)) ∧
      ∀ z ∈ ball (T : ℂ) δ, z.im < 0 → ∀ l, D.IsHSeg l univ →
        (G₀ z ∈ range l → D.halfMap q (j - 1) (((-z.im : ℝ) : ℂ) * I) ∈ range l) ∧
        ((∀ u, |u| < D.radius / 2 →
            l u = D.halfMap q (j - 1) ((u : ℂ) + ((-z.im : ℝ) : ℂ) * I)) →
          l (-z.re) = G₀ z) := by
  have hr := D.radius_pos
  set a := min (D.radius / 16) (T / 2) with hadef
  have ha : 0 < a := lt_min (by linarith) (half_pos hT)
  have har : 16 * a ≤ D.radius := by linarith [min_le_left (D.radius / 16) (T / 2)]
  have haT : a < T := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hT)
  obtain ⟨δ₀, hδ₀, G₀, hG₀, hGp⟩ :=
    (hp.mono (s' := Icc a T) fun t ht => ha.trans_le ht.1).exists_strip haT.le
  set η := min δ₀ a with hηdef
  have hη : 0 < η := lt_min hδ₀ ha
  set R := {z : ℂ | z.re ∈ Ioo (a - δ₀) (T + δ₀) ∧ |z.im| < δ₀}
  -- near the start the strip is the two half discs
  have hagree : ∀ σ : ℤˣ, ∀ k : ℤ, (σ = 1 ∧ k = j ∨ σ = -1 ∧ k = j - 1) →
      ∀ x y : ℝ, |x - a| < η → 0 ≤ y → y < η →
        G₀ ((x : ℂ) + ((((σ : ℤ) : ℝ) * y : ℝ) : ℂ) * I) =
          D.halfMap q k ((((σ : ℤ) : ℝ) * x : ℝ) + (y : ℂ) * I) := by
    intro σ k hσk x y hx hy hy'
    have hσ2 : ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
    set S := (fun z : ℂ => ((σ : ℤ) : ℝ) * z.re) ⁻¹' Ioo (a - η) (a + η) ∩
      Complex.im ⁻¹' Ico 0 η
    have hS : Convex ℝ S := by
      refine Convex.inter (fun z hz z' hz' c d hc hd hcd => ?_)
        ((convex_Ico 0 η).linear_preimage imLm)
      have := convex_Ioo (a - η) (a + η) hz hz' hc hd hcd
      simp only [mem_preimage, smul_eq_mul, add_re, smul_re] at this ⊢
      convert this using 1
      ring
    have hS1 : ∀ z ∈ S, ((σ : ℤ) : ℂ) * z ∈ R := fun z hz => by
      obtain ⟨h1, h2⟩ := hz
      have h2' : |z.im| < η := by rw [abs_of_nonneg h2.1]; exact h2.2
      refine ⟨?_, ?_⟩
      · rw [mul_re]
        simp only [intCast_re, intCast_im, zero_mul, sub_zero]
        constructor <;> linarith [h1.1, h1.2, min_le_left δ₀ a]
      · rw [mul_im]
        simp only [intCast_re, intCast_im, zero_mul, add_zero, abs_mul]
        rcases Int.units_eq_one_or σ with rfl | rfl <;> simp <;> linarith [min_le_left δ₀ a]
    have hS2 : S ⊆ halfDisc D.radius := fun z hz => by
      obtain ⟨h1, h2⟩ := hz
      have habs : |z.re| < 2 * a := by
        have : |z.re| = |((σ : ℤ) : ℝ) * z.re| := by
          rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
        rw [this, abs_lt]
        constructor <;> linarith [h1.1, h1.2, min_le_right δ₀ a]
      refine ⟨h2.1, fun h => ?_, (norm_le_abs_re_add_abs_im _).trans_lt ?_⟩
      · simp only [h, mem_preimage, zero_re, mul_zero, mem_Ioo] at h1
        linarith [h1.1, min_le_right δ₀ a]
      · rw [abs_of_nonneg h2.1]
        linarith [h2.2, min_le_right δ₀ a]
    have hz₀ : ((((σ : ℤ) : ℝ) * a : ℝ) : ℂ) ∈ S := by
      refine ⟨?_, by simp [hη]⟩
      simp only [mem_preimage, ofReal_re, ← mul_assoc, hσ2, one_mul]
      exact ⟨by linarith, by linarith⟩
    have hnat : IsNatural D.charts (fun z => G₀ (((σ : ℤ) : ℂ) * z)) S := by
      simpa using hG₀.comp_affine σ 0 (U := S) fun z hz => by simpa using hS1 z hz
    suffices heq : EqOn (fun z => G₀ (((σ : ℤ) : ℂ) * z)) (D.halfMap q k) S by
      have hmem : ((((σ : ℤ) : ℝ) * x : ℝ) : ℂ) + (y : ℂ) * I ∈ S := by
        refine ⟨?_, by simpa using And.intro hy hy'⟩
        simp only [mem_preimage, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
          mul_one, sub_zero, add_zero, ← mul_assoc, hσ2, one_mul]
        rw [abs_lt] at hx
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [← heq hmem]
      simp only
      congr 1
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [add_comm]
    refine D.eqOn_of_eventuallyEq hnat ((D.isNatural_halfMap q k).mono hS2)
      hS.isPreconnected hz₀ (D.eventuallyEq_of_frequently hnat ((D.isNatural_halfMap q k).mono hS2)
        hz₀ ?_)
    have hten : Tendsto (fun t : ℝ => ((((σ : ℤ) : ℝ) * (a + t) : ℝ) : ℂ)) (𝓝[>] 0)
        (𝓝[S \ {((((σ : ℤ) : ℝ) * a : ℝ) : ℂ)}] ((((σ : ℤ) : ℝ) * a : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [Ioo_mem_nhdsGT hη] with t ht
      refine ⟨⟨?_, by simp [hη]⟩, fun h => ht.1.ne' ?_⟩
      · simp only [mem_preimage, ofReal_re, ← mul_assoc, hσ2, one_mul]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · rcases Int.units_eq_one_or σ with rfl | rfl <;> simpa using h
    refine hten.frequently ?_
    refine Eventually.frequently ?_
    filter_upwards [Ioo_mem_nhdsGT hη, Ioo_mem_nhdsGT (sub_pos.2 haT)] with t ht ht'
    have hlt : a + t < D.radius := by linarith [ht.2, min_le_right δ₀ a]
    have hpt : G₀ ((a + t : ℝ) : ℂ) = D.quarter q (2 * j) ((a + t : ℝ) : ℂ) :=
      (hGp _ ⟨by linarith [ht.1], by linarith [ht'.2]⟩).trans
        (hpq _ ⟨by linarith [ht.1], hlt⟩)
    rcases hσk with ⟨rfl, hk⟩ | ⟨rfl, hk⟩ <;> rw [hk]
    · simpa [← ofReal_add, D.halfMap_ofReal q j (show 0 ≤ a + t by linarith [ht.1])] using hpt
    · have := D.halfMap_neg_ofReal q (j - 1) (show 0 < a + t by linarith [ht.1]) hlt
      rw [show 2 * (j - 1) + 2 = 2 * j by ring, ← hpt] at this
      simpa using this.symm
  set δ := min η (T - a) with hδdef
  have hδ : 0 < δ := lt_min hη (sub_pos.2 haT)
  have hδη : δ ≤ η := min_le_left _ _
  have hη' : η ≤ δ₀ := min_le_left _ _
  have hball : ∀ z ∈ ball (T : ℂ) δ, |z.re - T| < δ ∧ |z.im| < δ := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz
    constructor
    · simpa using (abs_re_le_norm _).trans_lt hz
    · simpa using (abs_im_le_norm _).trans_lt hz
  have hTR : ∀ z ∈ ball (T : ℂ) δ, z ∈ R := fun z hz => by
    obtain ⟨h1, h2⟩ := hball z hz
    rw [abs_lt] at h1
    exact ⟨⟨by linarith [min_le_right η (T - a)], by linarith⟩, by linarith⟩
  -- the horizontal line at the height of a point of the ball
  set J := Ioo (a - δ₀) (T + δ₀)
  have hline : ∀ z ∈ ball (T : ℂ) δ, D.IsHSeg (fun u : ℝ => G₀ ((u : ℂ) + (z.im : ℂ) * I)) J ∧
      z.re ∈ J ∧ a ∈ J := fun z hz => by
    refine ⟨isHSeg_line hG₀ _ fun u hu => ?_, (hTR z hz).1, by linarith, by linarith⟩
    exact ⟨by simpa [J] using hu, by simpa using (hTR z hz).2⟩
  have hback : ∀ z ∈ ball (T : ℂ) δ, ∀ l, D.IsHSeg l univ → G₀ z ∈ range l →
      G₀ ((a : ℂ) + (z.im : ℂ) * I) ∈ range l := fun z hz l hl he => by
    obtain ⟨h1, h2, h3⟩ := hline z hz
    exact hl.image_subset_range h1 isPreconnected_Ioo h2 (by simpa [re_add_im] using he)
      (mem_image_of_mem _ h3)
  refine ⟨δ, hδ, G₀, by linarith [min_le_right δ₀ a], hG₀.mono hTR,
    hGp T ⟨haT.le, le_rfl⟩, fun z hz h0 l hl he => ?_, fun z hz hpos l hl => ⟨fun he => ?_,
      fun hn => ?_⟩, fun z hz hneg l hl => ⟨fun he => ?_, fun hn => ?_⟩⟩
  · have h := hback z hz l hl he
    have e := hagree 1 j (Or.inl ⟨rfl, rfl⟩) a 0 (by simpa using hη) le_rfl hη
    simp only [Units.val_one, Int.cast_one, one_mul, h0, ofReal_zero, zero_mul, add_zero] at h e
    rw [e] at h
    exact lt_irrefl 0 (by simpa using (hl.cross_axis
      (w := (a : ℂ)) ⟨by simp, by simpa using ha.ne', by simp [abs_of_pos ha]; linarith⟩ h).1)
  · have h := hback z hz l hl he
    have e := hagree 1 j (Or.inl ⟨rfl, rfl⟩) a z.im (by simpa using hη) hpos.le
      ((le_abs_self _).trans_lt ((hball z hz).2.trans_le hδη))
    simp only [Units.val_one, Int.cast_one, one_mul] at e
    rw [e] at h
    simpa using (hl.cross_axis (add_mul_I_mem_halfDisc hpos (by
      rw [abs_of_pos ha]
      linarith [(le_abs_self z.im).trans_lt (hball z hz).2, min_le_right δ₀ a])) h).2
  · obtain ⟨h1, h2, h3⟩ := hline z hz
    have := (hl.mono (subset_univ J)).eqOn h1 isPreconnected_Ioo h3 ?_ h2
    · simpa [re_add_im] using this
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hη)] with u hu
    rw [mem_ball, Real.dist_eq] at hu
    have e := hagree 1 j (Or.inl ⟨rfl, rfl⟩) u z.im hu hpos.le
      ((le_abs_self _).trans_lt ((hball z hz).2.trans_le hδη))
    simp only [Units.val_one, Int.cast_one, one_mul] at e
    refine (hn u ?_).trans e.symm
    rw [abs_lt] at hu ⊢
    constructor <;> linarith [min_le_right δ₀ a]
  · have h := hback z hz l hl he
    have e := hagree (-1) (j - 1) (Or.inr ⟨rfl, rfl⟩) a (-z.im) (by simpa using hη)
      (by linarith) ((neg_le_abs _).trans_lt ((hball z hz).2.trans_le hδη))
    have e' : G₀ ((a : ℂ) + (z.im : ℂ) * I) =
        D.halfMap q (j - 1) (((-a : ℝ) : ℂ) + ((-z.im : ℝ) : ℂ) * I) := by
      simpa using e
    rw [e'] at h
    simpa using (hl.cross_axis (add_mul_I_mem_halfDisc (neg_pos.2 hneg) (by
      rw [abs_neg, abs_of_pos ha]
      linarith [(neg_le_abs z.im).trans_lt (hball z hz).2, min_le_right δ₀ a])) h).2
  · obtain ⟨h1, h2, h3⟩ := hline z hz
    have := ((hl.comp_const_sub 0 (mapsTo_univ _ _)).mono (subset_univ J)).eqOn h1
      isPreconnected_Ioo h3 ?_ h2
    · simpa [re_add_im] using this
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hη)] with u hu
    rw [mem_ball, Real.dist_eq] at hu
    have e := hagree (-1) (j - 1) (Or.inr ⟨rfl, rfl⟩) u (-z.im) hu (by linarith)
      ((neg_le_abs _).trans_lt ((hball z hz).2.trans_le hδη))
    have e' : G₀ ((u : ℂ) + (z.im : ℂ) * I) =
        D.halfMap q (j - 1) (((-u : ℝ) : ℂ) + ((-z.im : ℝ) : ℂ) * I) := by
      simpa using e
    refine Eq.trans (congrArg l (zero_sub u)) ((hn (-u) ?_).trans e'.symm)
    rw [abs_neg]
    rw [abs_lt] at hu ⊢
    constructor <;> linarith [min_le_right δ₀ a]

omit hno [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [ContinuousConstSMul G X] in
/-- A regular point has a neighbourhood missed by the axes of the half discs near the centre. -/
theorem exists_nhds_notMem_axis {y : X} (hy : ∀ q, D.point q ≠ some y) (q : D.Special) (j : ℤ) :
    ∃ O ∈ 𝓝 y, ∀ᶠ d : ℝ in 𝓝[>] 0, D.halfMap q j ((d : ℂ) * I) ∉ O := by
  cases hq : D.point q with
  | none =>
    obtain ⟨e, he, hye⟩ := D.exists_chart y hy
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (e.open_target.mem_nhds (e.map_source hye))
    have hsub : closedBall (e y) (ε / 2) ⊆ e.target :=
      (closedBall_subset_ball (half_lt_self hε)).trans hball
    obtain ⟨s, hs, hout⟩ := D.eventually_notMem_compact q hq _
      ((isCompact_closedBall (e y) (ε / 2)).image_of_continuousOn (e.continuousOn_symm.mono hsub))
    refine ⟨e.symm '' ball (e y) (ε / 2), ?_, ?_⟩
    · exact (e.isOpen_image_symm_of_subset_target isOpen_ball
        (ball_subset_closedBall.trans hsub)).mem_nhds ⟨e y, mem_ball_self (half_pos hε),
          e.left_inv hye⟩
    · filter_upwards [Ioo_mem_nhdsGT (lt_min hs D.radius_pos)] with d hd hmem
      refine hout (2 * j) _ (ofReal_mul_I_mem_quarterDisc hd.1 (hd.2.trans_le (min_le_left _ _))) ?_
      rw [halfMap, if_pos (by simp)] at hmem
      exact image_mono ball_subset_closedBall hmem
  | some x =>
    obtain ⟨A, B, hA, hB, hyA, hxB, hd⟩ := t2_separation (fun e : y = x => hy q (e ▸ hq))
    refine ⟨A, hA.mem_nhds hyA, ?_⟩
    filter_upwards [((tendsto_halfMap hq).comp (tendsto_axis_halfDisc D.radius_pos)).eventually (hB.mem_nhds hxB)] with d hdB hdA
    exact Set.disjoint_left.1 hd hdA hdB

end FlatCover

end Surface
