/-
Short leaf segments of a flat cover lie in finitely many translates of one region.
-/
import Canon.Lemmas.Surface.FlatCover.Continuation
import Canon.Lemmas.Surface.FlatCover.Entire
import Canon.Lemmas.Surface.FlatCover.HalfDisc
import Canon.Lemmas.Surface.FlatCover.Segments
import Canon.Lemmas.Surface.FlatCover.Star

/-!
# Short segments and deck transformations

Finitely many half stars and a compact set away from the small stars make a region some translate
of which contains both ends of each short horizontal segment.  Only finitely many deck
transformations carry such a region to a set meeting it, although it is not compact at the cusps:
a quarter is carried to a given quarter by one deck transformation at most.

* `Surface.FlatCover.exists_stepSet`: a region for both foliations, with the finite set.
-/

open Complex Filter Topology Set Metric

namespace Surface

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] [MulAction G X]

namespace FlatCover

variable {D : FlatCover G X}

/-- The points of the given quarters up to radius `R` and the points of `K` outside the stars of
radius `s`. -/
def stepRegion (D : FlatCover G X) (P : Set (D.Special × ℤ)) (K : Set X) (s R : ℝ) : Set X :=
  (⋃ p ∈ P, D.quarter p.1 p.2 '' quarterDisc R) ∪ {x ∈ K | D.OutsideStars s x}

/-- A point of a quarter has positive real coordinate in it or in the next one. -/
theorem exists_re_pos_succ (q : D.Special) (k : ℤ) {z : ℂ} (hz : z ∈ quarterDisc D.radius) :
    ∃ (i : ℤ) (w : ℂ), (i = 0 ∨ i = 1) ∧ w ∈ quarterDisc D.radius ∧ 0 < w.re ∧
      D.quarter q (k + i) w = D.quarter q k z := by
  rcases hz.1.eq_or_lt with h | h
  · have e : z = (z.im : ℂ) * I := Complex.ext (by simp [← h]) (by simp)
    have him : 0 < z.im := hz.2.1.lt_of_ne fun h' =>
      hz.2.2.1 (Complex.ext (by simp [← h]) (by simp [← h']))
    have hlt : z.im < D.radius :=
      ((le_abs_self _).trans (abs_im_le_norm z)).trans_lt hz.2.2.2
    exact ⟨1, z.im, .inr rfl, ⟨by simpa using him.le, by simp, by simp [him.ne'],
      by simpa [abs_of_pos him] using hlt⟩, by simpa using him,
      by rw [← D.quarter_glue q k z.im him hlt, ← e]⟩
  · exact ⟨0, z, .inl rfl, hz, h, by rw [add_zero]⟩

/-- A positive real number below the radius is in the quarter disc. -/
private theorem radius_half_mem (D : FlatCover G X) :
    ((D.radius / 2 : ℝ) : ℂ) ∈ quarterDisc D.radius ∧ 0 < ((D.radius / 2 : ℝ) : ℂ).re := by
  have := D.radius_pos
  refine ⟨⟨by simp; linarith, by simp, ofReal_ne_zero.2 (by linarith), ?_⟩, by simp; linarith⟩
  rw [norm_real, Real.norm_of_nonneg (by linarith)]
  linarith

/-- A deck transformation carrying a point of one quarter into another carries the first one
onto the second, up to one step. -/
theorem finite_smul_quarter (D : FlatCover G X) (a b : D.Special × ℤ) :
    {δ : G | ∃ z ∈ quarterDisc D.radius, ∃ z' ∈ quarterDisc D.radius,
      δ • D.quarter a.1 a.2 z = D.quarter b.1 b.2 z'}.Finite := by
  obtain ⟨hc, hcre⟩ := radius_half_mem D
  set c : ℂ := ((D.radius / 2 : ℝ) : ℂ)
  have hsub : ∀ d : ℤ, {δ : G | δ • D.quarter a.1 a.2 c = D.quarter b.1 (b.2 + d) c}.Finite :=
    fun d => Set.Subsingleton.finite fun δ hδ δ' hδ' => by
      have h : δ • D.quarter a.1 a.2 c = δ' • D.quarter a.1 a.2 c := hδ.trans hδ'.symm
      exact (inv_mul_eq_one.1 (D.eq_one_of_smul_eq
        (show (δ'⁻¹ * δ) • D.quarter a.1 a.2 c = D.quarter a.1 a.2 c by
          rw [mul_smul, h, inv_smul_smul]))).symm
  refine (((finite_Icc (-1 : ℤ) 1)).biUnion fun d _ => hsub d).subset ?_
  rintro δ ⟨z, hz, z', hz', e⟩
  obtain ⟨i, w, hi, hw, hwre, ew⟩ := exists_re_pos_succ a.1 a.2 hz
  obtain ⟨i', w', hi', hw', hwre', ew'⟩ := exists_re_pos_succ b.1 b.2 hz'
  obtain ⟨q, s, -, -, hq⟩ := D.smul_quarter δ a.1
  have e' : D.quarter q (a.2 + i + s) w = D.quarter b.1 (b.2 + i') w' := by
    rw [← hq _ w hw, ew, e, ew']
  obtain ⟨rfl, -, hdvd⟩ := D.quarter_injective q b.1 _ _ w w' hw hw' hwre hwre' e'
  refine mem_biUnion (x := i' - i) ⟨by omega, by omega⟩ ?_
  show δ • D.quarter a.1 a.2 c = _
  rw [hq _ c hc, quarter_eq_of_dvd (k := a.2 + s) (k' := b.2 + (i' - i)) b.1 (by
    have : b.2 + (i' - i) - (a.2 + s) = b.2 + i' - (a.2 + i + s) := by ring
    rw [this]
    exact hdvd)]

/-- A quarter is continuous. -/
theorem continuousOn_quarter (q : D.Special) (k : ℤ) :
    ContinuousOn (D.quarter q k) (quarterDisc D.radius) := by
  have := (D.quarter_natural q k).continuousOn.comp (f := fun z : ℂ => I ^ k * z)
    (by fun_prop) fun z hz => mem_image_of_mem _ hz
  exact this.congr fun z _ => by simp [mul_div_cancel_left₀ _ (zpow_ne_zero k I_ne_zero)]

/-- Only finitely many deck transformations carry a point of a region into the region. -/
theorem finite_smul_stepRegion [T2Space X] {P : Set (D.Special × ℤ)} (hP : P.Finite) {K : Set X}
    (hK : IsCompact K) {s R : ℝ} (hs : 0 < s) (hsr : s ≤ D.radius) (hR : R < D.radius) :
    {δ : G | ∃ x ∈ D.stepRegion P K s R, δ • x ∈ D.stepRegion P K s R}.Finite := by
  set A : Set ℂ := {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ s ≤ ‖z‖} ∩ closedBall 0 R
  have hAc : IsCompact A := (isCompact_closedBall _ _).inter_left
    ((isClosed_le continuous_const continuous_re).inter
      ((isClosed_le continuous_const continuous_im).inter
        (isClosed_le continuous_const continuous_norm)))
  have hAq : A ⊆ quarterDisc D.radius := fun z hz => ⟨hz.1.1, hz.1.2.1,
    norm_pos_iff.1 (hs.trans_le hz.1.2.2), (mem_closedBall_zero_iff.1 hz.2).trans_lt hR⟩
  set K' := K ∪ ⋃ p ∈ P, D.quarter p.1 p.2 '' A
  have hK' : IsCompact K' := hK.union (hP.isCompact_biUnion fun p _ =>
    hAc.image_of_continuousOn ((continuousOn_quarter p.1 p.2).mono hAq))
  have key : ∀ y ∈ D.stepRegion P K s R, D.OutsideStars s y → y ∈ K' := by
    rintro y (hy | hy) hout
    · obtain ⟨p, hp, z, hz, rfl⟩ := mem_iUnion₂.1 hy
      refine .inr (mem_biUnion hp ⟨z, ⟨⟨hz.1, hz.2.1, ?_⟩,
        mem_closedBall_zero_iff.2 hz.2.2.2.le⟩, rfl⟩)
      by_contra h
      exact hout.2 p.1 p.2 z ⟨hz.1, hz.2.1, hz.2.2.1, not_le.1 h⟩ rfl
    · exact .inl hy.1
  refine ((D.finite_smul_inter K' hK').union
    (hP.biUnion fun a _ => hP.biUnion fun b _ => D.finite_smul_quarter a b)).subset ?_
  rintro δ ⟨x, hx, hδx⟩
  rcases hx with hx' | hx'
  · rcases hδx with hδx' | hδx'
    · obtain ⟨a, ha, z, hz, rfl⟩ := mem_iUnion₂.1 hx'
      obtain ⟨b, hb, z', hz', e⟩ := mem_iUnion₂.1 hδx'
      exact .inr (mem_biUnion ha (mem_biUnion hb ⟨z, quarterDisc_mono hR.le hz, z',
        quarterDisc_mono hR.le hz', e.symm⟩))
    · exact .inl ⟨δ • x, ⟨x, key x (.inl hx') (by simpa using hδx'.2.smul hsr δ⁻¹), rfl⟩,
        .inl hδx'.1⟩
  · exact .inl ⟨δ • x, ⟨x, .inl hx'.1, rfl⟩, key _ hδx (hx'.2.smul hsr δ)⟩

/-- A horizontal segment which starts in a half star near its centre stays in that half disc for
a short time. -/
theorem IsHSeg.exists_halfMap [T2Space X] {g : ℝ → X} {a : ℝ} (hg : D.IsHSeg g (Icc 0 a))
    {t₀ : ℝ} (ht : t₀ ∈ Icc 0 a) {q : D.Special} {k : ℤ} {z : ℂ} {s : ℝ} (hs : s ≤ D.radius)
    (hz : z ∈ quarterDisc s) (e : D.quarter q k z = g t₀) {R : ℝ} (hR : s + a ≤ R)
    (hRr : R ≤ D.radius) :
    ∃ j, ∀ u ∈ Icc 0 a, ∃ w ∈ halfDisc R, D.halfMap q j w = g u := by
  obtain ⟨j, w₀, hw, e₀⟩ := D.exists_halfMap_eq q k hs hz
  refine ⟨j, ?_⟩
  obtain ⟨σ, hσ⟩ := exists_eqOn_comp_affine (D.isNatural_halfMap q j) hg
    (show w₀ ∈ halfDisc D.radius from ⟨hw.1, hw.2.1, hw.2.2.trans_le hs⟩)
    (mem_image_of_mem ofReal ht) (by simp [e₀, e])
  set A : ℝ → ℂ := fun u => ((σ : ℤ) : ℂ) * ((u : ℂ) - t₀) + w₀
  have hAn : ∀ u ∈ Icc 0 a, ‖A u‖ < R := fun u hu => by
    refine ((norm_add_le _ _).trans_lt ?_).trans_le hR
    rw [norm_mul, ← ofReal_sub, norm_real, Complex.norm_intCast, ← Int.cast_abs,
      Int.isUnit_iff_abs_eq.1 σ.isUnit, Int.cast_one, one_mul, Real.norm_eq_abs]
    have : |u - t₀| ≤ a := abs_sub_le_iff.2 ⟨by linarith [hu.2, ht.1], by linarith [hu.1, ht.2]⟩
    linarith [hw.2.2]
  have hAi : ∀ u, (A u).im = w₀.im := fun u => by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [A]
  have heq : ∀ S : Set ℝ, S ⊆ Icc 0 a → IsPreconnected S → t₀ ∈ S → (∀ u ∈ S, A u ≠ 0) →
      ∀ u ∈ S, g u = D.halfMap q j (A u) := fun S hS hSc hS0 hne u hu => by
    simpa [A] using hσ (ofReal '' S) (image_mono hS) (hSc.image _ continuous_ofReal.continuousOn)
      (mem_image_of_mem _ hS0) (forall_mem_image.2 fun v hv =>
        ⟨(hAi v).symm ▸ hw.1, hne v hv, (hAn v (hS hv)).trans_le hRr⟩)
      (mem_image_of_mem _ hu)
  suffices hne : ∀ u ∈ Icc 0 a, A u ≠ 0 from fun u hu => ⟨A u,
    ⟨(hAi u).symm ▸ hw.1, hne u hu, hAn u hu⟩,
    (heq _ subset_rfl isPreconnected_Icc ht hne u hu).symm⟩
  intro u₁ hu₁ h0
  have hA : ∀ u, A u = ((σ : ℤ) : ℂ) * ((u : ℂ) - u₁) := fun u => by
    have h0' : ((σ : ℤ) : ℂ) * ((u₁ : ℂ) - t₀) + w₀ = 0 := h0
    show ((σ : ℤ) : ℂ) * ((u : ℂ) - t₀) + w₀ = _
    linear_combination h0'
  have hAne : ∀ u, u ≠ u₁ → A u ≠ 0 := fun u hu => by
    rw [hA]
    exact mul_ne_zero (Int.cast_ne_zero.2 σ.ne_zero) (sub_ne_zero.2 (ofReal_injective.ne hu))
  have hprong : ∀ τ : ℤˣ, ∃ k', ∀ᶠ t : ℝ in 𝓝[>] 0,
      D.halfMap q j (((τ : ℤ) : ℂ) * t) = D.quarter q k' t := fun τ => by
    rcases Int.units_eq_one_or τ with rfl | rfl
    · refine ⟨2 * j, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [D.halfMap_ofReal q j ht.le]
    · refine ⟨2 * j + 2, ?_⟩
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds D.radius_pos)] with t (ht : 0 < t) (htr : t < _)
      simpa using D.halfMap_neg_ofReal q j ht htr
  have hne0 : u₁ ≠ t₀ := fun e => by
    refine hw.2.1 ?_
    have h0' : ((σ : ℤ) : ℂ) * ((u₁ : ℂ) - t₀) + w₀ = 0 := h0
    rw [e] at h0'
    simpa using h0'
  rcases hne0.lt_or_gt with hlt | hlt
  · obtain ⟨k', hk'⟩ := hprong σ
    have hsub : Icc u₁ t₀ ⊆ Icc 0 a := Icc_subset_Icc hu₁.1 ht.2
    refine ((hg.mono hsub).comp_const_sub (t₀ + u₁) (s' := Icc u₁ t₀)
      fun v hv => ⟨by linarith [hv.2], by linarith [hv.1]⟩).not_germ hlt q k' ?_
    filter_upwards [hk', self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.2 hlt))] with t htk (ht0 : 0 < t)
        (htl : t < t₀ - u₁)
    show g (t₀ + u₁ - (t₀ - t)) = _
    rw [show t₀ + u₁ - (t₀ - t) = u₁ + t by ring, ← htk, heq (Ioc u₁ t₀)
      (Ioc_subset_Icc_self.trans hsub) isPreconnected_Ioc ⟨hlt, le_rfl⟩
      (fun v hv => hAne v hv.1.ne') _ ⟨by linarith, by linarith⟩, hA]
    congr 1
    push_cast
    ring
  · obtain ⟨k', hk'⟩ := hprong (-σ)
    have hsub : Icc t₀ u₁ ⊆ Icc 0 a := Icc_subset_Icc ht.1 hu₁.2
    refine (hg.mono hsub).not_germ hlt q k' ?_
    filter_upwards [hk', self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.2 hlt))] with t htk (ht0 : 0 < t)
        (htl : t < u₁ - t₀)
    rw [← htk, heq (Ico t₀ u₁) (Ico_subset_Icc_self.trans hsub) isPreconnected_Ico ⟨le_rfl, hlt⟩
      (fun v hv => hAne v hv.2.ne) _ ⟨by linarith, by linarith⟩, hA]
    congr 1
    push_cast
    ring

/-- Both ends of a short horizontal segment lie in one translate of a region. -/
theorem exists_horizontal_region [T2Space X] [ContinuousConstSMul G X] (D : FlatCover G X) :
    ∃ (P : Set (D.Special × ℤ)) (K : Set X) (η : ℝ), P.Finite ∧ IsCompact K ∧ 0 < η ∧
      ∀ g a, 0 ≤ a → a ≤ η → D.IsHSeg g (Icc 0 a) →
        ∃ γ : G, γ • g 0 ∈ D.stepRegion P K (D.radius / 8) (D.radius / 2) ∧
          γ • g a ∈ D.stepRegion P K (D.radius / 8) (D.radius / 2) := by
  have hr := D.radius_pos
  obtain ⟨F, hF, hFq⟩ := D.exists_finite_quarters
  obtain ⟨T, e, r, hT, hcov⟩ := D.exists_finite_cover (s := D.radius / 8) (η := D.radius / 8)
    (by linarith) (by linarith) (by linarith)
  obtain ⟨η, hη0, hηr, hη⟩ : ∃ η, 0 < η ∧ η ≤ D.radius / 8 ∧ ∀ p ∈ T, η ≤ r p := by
    have : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ p ∈ T, η ≤ r p := (Filter.eventually_all_finset T).2 fun p hp =>
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (hT p hp).2.2.1)
    obtain ⟨η, ⟨h1, h2⟩, h3⟩ := (((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
      (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by linarith : (0 : ℝ) < D.radius / 8)))).and
        this).exists
    exact ⟨η, h1, h2, h3⟩
  refine ⟨F ∪ (fun p => (p.1, p.2 + 1)) '' F,
    ⋃ p ∈ T, (e p).symm '' closedBall (e p p) (2 * r p), η, hF.union (hF.image _),
    T.finite_toSet.isCompact_biUnion fun p hp => (isCompact_closedBall _ _).image_of_continuousOn
      ((e p).continuousOn_symm.mono ((closedBall_subset_ball
        (by linarith [(hT p hp).2.2.1])).trans (hT p hp).2.2.2.2)), hη0, fun g a ha haη hg => ?_⟩
  by_cases hstar : ∃ t₀ ∈ Icc 0 a, ¬ D.OutsideStars (D.radius / 8) (g t₀)
  · obtain ⟨t₀, ht₀, hin⟩ := hstar
    obtain ⟨q, k, z, hz, hzq⟩ : ∃ q k, ∃ z ∈ quarterDisc (D.radius / 8),
        D.quarter q k z = g t₀ := by
      by_contra! h
      exact hin ⟨hg.point_ne ht₀, h⟩
    obtain ⟨j, hj⟩ := hg.exists_halfMap ht₀ (by linarith) hz hzq
      (R := D.radius / 2) (by linarith) (by linarith)
    obtain ⟨γ, p, hp, hγ⟩ := hFq q (2 * j)
    obtain ⟨q', s, -, -, hq⟩ := D.smul_quarter γ q
    obtain ⟨hc, hcre⟩ := radius_half_mem D
    obtain ⟨hq', -, hdvd⟩ := D.quarter_injective q' p.1 (2 * j + s) p.2 _ _ hc hc hcre hcre
      (by rw [← hq _ _ hc, hγ _ hc])
    refine ⟨γ, ?_⟩
    suffices h : ∀ u ∈ Icc 0 a, γ • g u ∈
        ⋃ p' ∈ F ∪ (fun p => (p.1, p.2 + 1)) '' F, D.quarter p'.1 p'.2 '' quarterDisc (D.radius / 2)
      from ⟨.inl (h 0 ⟨le_rfl, ha⟩), .inl (h a ⟨ha, le_rfl⟩)⟩
    intro u hu
    obtain ⟨w, ⟨him, hw0, hwn⟩, hwu⟩ := hj u hu
    rw [← hwu]
    rcases le_total 0 w.re with hre | hre
    · refine mem_biUnion (Or.inl hp) ⟨w, ⟨hre, him, hw0, hwn⟩, ?_⟩
      rw [halfMap, if_pos hre, hγ w ⟨hre, him, hw0, by linarith⟩]
    · have hwI : w / I ∈ quarterDisc (D.radius / 2) :=
        ⟨by simpa using him, by simpa using hre, div_ne_zero hw0 I_ne_zero, by simpa using hwn⟩
      refine mem_biUnion (Or.inr (mem_image_of_mem _ hp)) ⟨w / I, hwI, ?_⟩
      rw [D.halfMap_of_re_nonpos ⟨him, hw0, by linarith⟩ hre,
        hq _ _ (quarterDisc_mono (by linarith) hwI), hq']
      exact congrFun (quarter_eq_of_dvd p.1 (by
        rw [show p.2 + 1 - (2 * j + 1 + s) = p.2 - (2 * j + s) by ring]
        exact hq' ▸ hdvd)) _
  · push Not at hstar
    obtain ⟨p, hp, γ, hγs, hγb⟩ := hcov (g 0) (hstar 0 ⟨le_rfl, ha⟩)
    obtain ⟨hec, -, hrp, -, htarget⟩ := hT p hp
    have hh : D.IsHSeg (fun u => γ • g u) (Icc 0 a) := hg.smul γ
    obtain ⟨σ, hσ⟩ := exists_eqOn_comp_affine (D.isNatural_symm hec) hh
      ((e p).map_source hγs) (mem_image_of_mem ofReal ⟨le_rfl, ha⟩)
      (by simp [(e p).left_inv hγs])
    refine ⟨γ, ?_⟩
    have hb : ∀ u ∈ Icc 0 a,
        ((σ : ℤ) : ℂ) * ((u : ℂ) - (0 : ℝ)) + e p (γ • g 0) ∈ closedBall (e p p) (2 * r p) :=
      fun u hu => by
        rw [mem_closedBall_iff_norm, add_sub_assoc]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, ← ofReal_sub, norm_real, Complex.norm_intCast, ← Int.cast_abs,
          Int.isUnit_iff_abs_eq.1 σ.isUnit, Int.cast_one, one_mul, sub_zero,
          Real.norm_of_nonneg hu.1]
        have := (mem_ball_iff_norm.1 hγb).le
        linarith [hu.2, hη p hp]
    suffices h : ∀ u ∈ Icc 0 a, γ • g u ∈ D.stepRegion (F ∪ (fun p => (p.1, p.2 + 1)) '' F)
        (⋃ p ∈ T, (e p).symm '' closedBall (e p p) (2 * r p)) (D.radius / 8) (D.radius / 2)
      from ⟨h 0 ⟨le_rfl, ha⟩, h a ⟨ha, le_rfl⟩⟩
    intro u hu
    refine .inr ⟨mem_biUnion hp ⟨_, hb u hu, ?_⟩, (hstar u hu).smul (by linarith) γ⟩
    have := hσ (ofReal '' Icc 0 a) subset_rfl
      (isPreconnected_Icc.image _ continuous_ofReal.continuousOn)
      (mem_image_of_mem _ ⟨le_rfl, ha⟩)
      (forall_mem_image.2 fun v hv => htarget
        (closedBall_subset_ball (by linarith) (hb v hv)))
      (mem_image_of_mem ofReal hu)
    simpa using this.symm

/-- **Short steps.** There are a set and a finite set of deck transformations with translates of
the first covering the regular points, such that the translations which bring the two ends of a
short horizontal or vertical segment into the set differ by a member of the second. -/
theorem exists_stepSet [T2Space X] [ContinuousConstSMul G X] (D : FlatCover G X) :
    ∃ (U : Set X) (F : Set G) (η : ℝ), F.Finite ∧ 0 < η ∧
      (∀ x, (∀ q, D.point q ≠ some x) → ∃ α : G, α • x ∈ U) ∧
      ∀ (g : ℝ → X) (a : ℝ), 0 ≤ a → a ≤ η →
        D.IsHSeg g (Icc 0 a) ∨ D.rotate.IsHSeg g (Icc 0 a) →
          ∀ α β : G, α • g 0 ∈ U → β • g a ∈ U → α * β⁻¹ ∈ F := by
  obtain ⟨P, K, η, hP, hK, hη, hstep⟩ := D.exists_horizontal_region
  obtain ⟨P', K', η', hP', hK', hη', hstep'⟩ := D.rotate.exists_horizontal_region
  let shift : D.Special × ℤ → D.Special × ℤ := fun p => (p.1, p.2 - 1)
  let Q : Set (D.Special × ℤ) := P ∪ shift '' P'
  let U := D.stepRegion Q (K ∪ K') (D.radius / 8) (D.radius / 2)
  have hr := D.radius_pos
  set F₀ : Set G := {δ : G | ∃ x ∈ U, δ • x ∈ U}
  have hF₀ : F₀.Finite := finite_smul_stepRegion (hP.union (hP'.image _)) (hK.union hK')
    (by linarith) (by linarith) (by linarith)
  have hmono : ∀ x, x ∈ D.stepRegion P K (D.radius / 8) (D.radius / 2) → x ∈ U := by
    rintro x (hx | hx)
    · exact .inl (biUnion_subset_biUnion_left subset_union_left hx)
    · exact .inr ⟨.inl hx.1, hx.2⟩
  have hmono' : ∀ x, x ∈ D.rotate.stepRegion P' K' (D.radius / 8) (D.radius / 2) → x ∈ U := by
    rintro x (hx | hx)
    · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hx
      exact .inl (mem_biUnion (x := shift p) (Or.inr (mem_image_of_mem shift hp)) hxp)
    · exact .inr ⟨.inr hx.1, outsideStars_rotate.1 hx.2⟩
  have hends : ∀ (g : ℝ → X) (a : ℝ), 0 ≤ a → a ≤ min η η' →
      D.IsHSeg g (Icc 0 a) ∨ D.rotate.IsHSeg g (Icc 0 a) →
        ∃ γ : G, γ • g 0 ∈ U ∧ γ • g a ∈ U := fun g a ha haη hg => by
    rcases hg with hg | hg
    · obtain ⟨γ, h0, h1⟩ := hstep g a ha (haη.trans (min_le_left _ _)) hg
      exact ⟨γ, hmono _ h0, hmono _ h1⟩
    · obtain ⟨γ, h0, h1⟩ := hstep' g a ha (haη.trans (min_le_right _ _)) hg
      exact ⟨γ, hmono' _ h0, hmono' _ h1⟩
  refine ⟨U, (fun p : G × G => p.1 * p.2) '' (F₀ ×ˢ F₀), min η η', (hF₀.prod hF₀).image _,
    lt_min hη hη', fun x hx => ?_, fun g a ha haη hg α β hα hβ => ?_⟩
  · obtain ⟨e, he, hxe⟩ := D.exists_chart x hx
    have hseg : D.IsHSeg (fun u => e.symm (((1 : ℤˣ) : ℤ) * (u : ℂ) + e x)) (Icc 0 0) :=
      isHSeg_comp (D.isNatural_symm he) 1 (e x) fun u hu => by
        obtain rfl : u = 0 := le_antisymm hu.2 hu.1
        simpa using e.map_source hxe
    obtain ⟨γ, hγ, -⟩ := hends _ 0 le_rfl (lt_min hη hη').le (.inl hseg)
    refine ⟨γ, ?_⟩
    simpa [e.left_inv hxe] using hγ
  · obtain ⟨γ, h0, h1⟩ := hends g a ha haη hg
    refine ⟨(α * γ⁻¹, γ * β⁻¹), ⟨⟨_, h0, ?_⟩, _, hβ, ?_⟩, by group⟩
    · rwa [mul_smul, inv_smul_smul]
    · rwa [mul_smul, inv_smul_smul]

end FlatCover

end Surface
