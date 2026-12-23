/-
A deck transformation without separated horizontal leaves fixes a special point.
-/
import Canon.Lemmas.Surface.FlatCover.Anchor.Classes

/-!
# No separated horizontal leaf

Let no horizontal leaf be separated by the deck transformation.  Some special point is central,
since otherwise all leaves would be joined, a leaf and its translate included.  Two branches of
different central points are not joined: their small leaves would coincide, run one distance
from one axis to the other and converge to a regular point of a prong.  As all leaves are joined
to branches of one central point, this point is fixed.

* `Surface.FlatCover.false_of_common_leaves`: two axes share no small leaves.
* `Surface.FlatCover.eq_of_joined`: joined branches belong to one central point.
* `Surface.FlatCover.Central.eq`: there is one central point at most.
* `Surface.FlatCover.exists_fixes_of_not_separates`: the fixed special point.
-/

open Complex Filter Topology Set Metric

namespace Surface.FlatCover

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {γ : G}
  {D : FlatCover G X} {q q' : D.Special} {j i : ℤ} {la lb M : ℝ → X} {a b : ℝ}

/-- The transformation moves the half discs of a special point as it moves the quarters. -/
theorem smul_halfMap {s t : ℤ} (hs : s = t + t)
    (h : ∀ k, ∀ z ∈ quarterDisc D.radius, γ • D.quarter q k z = D.quarter q' (k + s) z) (j : ℤ)
    {w : ℂ} (hw : w ∈ halfDisc D.radius) :
    γ • D.halfMap q j w = D.halfMap q' (j + t) w := by
  obtain ⟨him, hw0, hn⟩ := hw
  rcases le_or_gt 0 w.re with hre | hre
  · rw [halfMap, halfMap, if_pos hre, if_pos hre, h _ w ⟨hre, him, hw0, hn⟩, hs]
    ring_nf
  · have hm : w / I ∈ quarterDisc D.radius :=
      ⟨by simpa using him, by simpa using hre.le, div_ne_zero hw0 I_ne_zero, by simpa using hn⟩
    rw [halfMap, halfMap, if_neg hre.not_ge, if_neg hre.not_ge, h _ _ hm, hs]
    ring_nf

/-- A central point is moved to a central point. -/
theorem Central.smul [ContinuousConstSMul G X] (hq : D.Central γ q) {s : ℤ} (hs : Even s)
    (h : ∀ k, ∀ z ∈ quarterDisc D.radius, γ • D.quarter q k z = D.quarter q' (k + s) z) :
    D.Central γ q' := by
  obtain ⟨t, ht⟩ := hs
  intro l hl hg
  refine hq (fun u => γ⁻¹ • l u) (hl.smul _) fun j => ?_
  have hrange : (γ • ·) '' range (fun u => γ⁻¹ • l u) = range l := by
    rw [← range_comp]
    simp [Function.comp_def]
  filter_upwards [hg (j + t), self_mem_nhdsWithin] with w hw hwd
  rw [← smul_halfMap ht h j hwd] at hw
  refine ⟨fun hm => hw.1 (hrange ▸ mem_image_of_mem _ hm), fun hb => hw.2 ?_⟩
  simpa [hrange] using hb.conj γ

variable [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
  [ContinuousConstSMul G X]

omit [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [ContinuousConstSMul G X] in
/-- Every special point has a branch. -/
theorem exists_branch (q : D.Special) :
    ∃ b ∈ Ioo 0 (D.radius / 2), ∃ l, D.IsHSeg l univ ∧
      D.halfMap q 0 ((b : ℂ) * I) ∈ range l := by
  have hr := D.radius_pos
  obtain ⟨b, hb, l, hl, he⟩ := (D.isVSeg_axis q 0).exists_complete (half_pos hr)
    (fun t ht => ⟨ht.1, by linarith [ht.2]⟩)
  exact ⟨b, hb, l, hl, 0, he⟩

omit [ContinuousConstSMul G X] in
/-- **Two axes share no small leaves.** If arbitrarily low points of two axes of half discs lie on
one leaf, some low points of the two axes coincide. -/
theorem false_of_common_leaves (P : D.IsIrreducible)
    (hdist : ∀ c ∈ Ioo 0 (D.radius / 2), ∀ d ∈ Ioo 0 (D.radius / 2),
      D.halfMap q j ((c : ℂ) * I) ≠ D.halfMap q' i ((d : ℂ) * I))
    (hcommon : ∀ η > 0, ∃ c ∈ Ioo 0 η, ∃ d ∈ Ioo 0 η, c < D.radius / 2 ∧ d < D.radius / 2 ∧
      ∃ lc, D.IsHSeg lc univ ∧ D.halfMap q j ((c : ℂ) * I) ∈ range lc ∧
        D.halfMap q' i ((d : ℂ) * I) ∈ range lc) : False := by
  have hr := D.radius_pos
  have hcommon' : ∀ η > 0, ∃ c ∈ Ioo 0 η, ∃ d ∈ Ioo 0 η, c < D.radius / 2 ∧ d < D.radius / 2 ∧
      ∃ lc, D.IsHSeg lc univ ∧ (∀ u, |u| < D.radius / 2 →
        lc u = D.halfMap q j ((u : ℂ) + (c : ℂ) * I)) ∧
        ∃ x, x ≠ 0 ∧ lc x = D.halfMap q' i ((d : ℂ) * I) := fun η hη => by
    obtain ⟨c, hc, d, hd, hcr, hdr, lc, hlc, hec, hed⟩ := hcommon η hη
    obtain ⟨l', hl', hrange, hnorm⟩ := hlc.exists_normal_branch ⟨hc.1, hcr⟩ hec
    obtain ⟨x, hx⟩ := hrange.symm ▸ hed
    refine ⟨c, hc, d, hd, hcr, hdr, l', hl', hnorm, x, fun h0 =>
      hdist c ⟨hc.1, hcr⟩ d ⟨hd.1, hdr⟩ ?_, hx⟩
    subst h0
    simpa [hnorm 0 (by simpa using half_pos hr)] using hx
  obtain ⟨c₀, hc₀, d₀, hd₀, hc₀r, hd₀r, l₀, hl₀, hn₀, x₀, hx₀, hlx₀⟩ := hcommon' 1 one_pos
  have hT : 0 < |x₀| := abs_pos.2 hx₀
  obtain ⟨p₁, hp₁, hpq₁⟩ := exists_prong P.noSaddle q j
  obtain ⟨p₂, hp₂, hpq₂⟩ := exists_prong P.noSaddle q (j + 1)
  obtain ⟨δ₁, hδ₁, G₁, -, hG₁, hT₁, -, habove, -⟩ := exists_prong_strip hp₁ hpq₁ hT
  obtain ⟨δ₂, hδ₂, G₂, -, hG₂, hT₂, -, -, hbelow⟩ := exists_prong_strip hp₂ hpq₂ hT
  obtain ⟨O₁, hO₁, hd₁⟩ := exists_nhds_notMem_axis (hp₁.point_ne (show |x₀| ∈ Ioi 0 from hT)) q' i
  obtain ⟨O₂, hO₂, hd₂⟩ := exists_nhds_notMem_axis (hp₂.point_ne (show |x₀| ∈ Ioi 0 from hT)) q' i
  -- small heights in the two strips stay near the prongs
  have hclose : ∀ {G' : ℂ → X} {δ : ℝ} {O : Set X}, 0 < δ →
      IsNatural D.charts G' (ball ((|x₀| : ℝ) : ℂ) δ) → O ∈ 𝓝 (G' (|x₀| : ℝ)) → ∀ σ : ℤˣ,
        ∀ᶠ c : ℝ in 𝓝[>] 0, ((|x₀| : ℝ) : ℂ) + ((σ : ℤ) : ℂ) * c * I ∈ ball ((|x₀| : ℝ) : ℂ) δ ∧
          G' (((|x₀| : ℝ) : ℂ) + ((σ : ℤ) : ℂ) * c * I) ∈ O := fun {G' δ O} hδ hG hO σ => by
    have ht : Tendsto (fun c : ℝ => ((|x₀| : ℝ) : ℂ) + ((σ : ℤ) : ℂ) * c * I) (𝓝[>] 0)
        (𝓝 ((|x₀| : ℝ) : ℂ)) :=
      (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    exact (ht.eventually (ball_mem_nhds _ hδ)).and (ht.eventually
      ((hG.continuousOn.continuousAt (ball_mem_nhds _ hδ)).preimage_mem_nhds hO))
  obtain ⟨η, hη, hηsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (((hclose hδ₁ hG₁ (hT₁ ▸ hO₁) 1).and (hclose hδ₂ hG₂ (hT₂ ▸ hO₂) (-1))).and (hd₁.and hd₂))
  obtain ⟨c, hc, d, hd, hcr, hdr, lc, hlc, hn, x, hx, hlx⟩ :=
    hcommon' (min η (min c₀ d₀)) (lt_min hη (lt_min hc₀.1 hd₀.1))
  have hcc : c < c₀ := hc.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hdd : d < d₀ := hd.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hxT : |x| = |x₀| := abs_eq_abs_of_quadrilateral P hl₀ hlc (b := c₀) (b' := c)
    ((D.isVSeg_axis q j).mono (ordConnected_Ioo.uIcc_subset ⟨hc₀.1, by linarith⟩
      ⟨hc.1, by linarith⟩))
    ((D.isVSeg_axis q' i).mono (ordConnected_Ioo.uIcc_subset (x := d₀) (y := d)
      ⟨hd₀.1, by linarith⟩ ⟨hd.1, by linarith⟩)) hcc.ne' hdd.ne'
    (by simpa using hn₀ 0 (by simpa using half_pos hr))
    (by simpa using hn 0 (by simpa using half_pos hr)) hlx₀ hlx hx₀ hx
  obtain ⟨⟨⟨hb₁, hmem₁⟩, hb₂, hmem₂⟩, -, -⟩ := hηsub ⟨hc.1, hc.2.trans_le (min_le_left _ _)⟩
  obtain ⟨-, hout₁, hout₂⟩ := hηsub ⟨hd.1, hd.2.trans_le (min_le_left _ _)⟩
  simp only [Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg, neg_mul]
    at hb₁ hmem₁ hb₂ hmem₂
  rcases abs_choice x with e | e <;> rw [hxT] at e
  · have := (habove _ hb₁ (by simpa using hc.1) lc hlc).2 (by simpa using hn)
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      add_zero] at this
    rw [← this, e, hlx] at hmem₁
    exact hout₁ hmem₁
  · have := (hbelow _ hb₂ (by simpa using hc.1) lc hlc).2 (by simpa using hn)
    simp only [add_re, ofReal_re, neg_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_zero, neg_zero, add_zero] at this
    rw [← this, e, neg_neg, hlx] at hmem₂
    exact hout₂ hmem₂

variable (hno : ∀ l, D.IsHSeg l univ → ¬ Separates γ (range l))
include hno

/-- A leaf with a larger outer side than a branch of a central point has a smaller one than all
small branches there. -/
theorem exists_branch_superset (P : D.IsIrreducible) (hγ : ¬ IsOfFinOrder γ)
    (hq : D.Central γ q) (hla : D.IsHSeg la univ) (ha : a ∈ Ioo 0 (D.radius / 2))
    (he : D.halfMap q j ((a : ℂ) * I) ∈ range la) (hM : D.IsHSeg M univ)
    (hsub : outer γ (range la) ⊆ outer γ (range M)) {η : ℝ} (hη : 0 < η) :
    ∃ c ∈ Ioo 0 η, c < D.radius / 2 ∧ ∃ lc, D.IsHSeg lc univ ∧
      D.halfMap q j ((c : ℂ) * I) ∈ range lc ∧ outer γ (range M) ⊆ outer γ (range lc) := by
  obtain ⟨I', h', -⟩ := exists_outer P hM hγ (hno M hM)
  have hI := (exists_germsIn P hM h' q).resolve_right (hq M hM)
  obtain ⟨u, huI, hu⟩ := (((tendsto_axis_halfDisc D.radius_pos).eventually (hI j)).and
    (Ioo_mem_nhdsGT (lt_min hη ha.1))).exists
  have hua : u < a := hu.2.trans_le (min_le_right _ _)
  have hur : u < D.radius := by linarith [ha.2, D.radius_pos]
  obtain ⟨c, hc, lc, hlc, hec⟩ := (D.isVSeg_axis q j).exists_complete hu.1
    (fun t ht => ⟨ht.1, ht.2.trans hur⟩)
  refine ⟨c, ⟨hc.1, hc.2.trans (hu.2.trans_le (min_le_left _ _))⟩, by linarith [hc.2, ha.2],
    lc, hlc, ⟨0, hec⟩, ?_⟩
  have hsa : outer γ (range la) ⊆ outer γ (range lc) := outer_subset_of_mem hno P hlc hla hγ he
    (mem_outer_of_central hno P hγ hq hlc hc.1 (hc.2.trans hua) (by linarith [ha.2, D.radius_pos])
      ⟨0, hec⟩)
  obtain ⟨z, hz⟩ := outer_nonempty hno P hla hγ
  refine (outer_nested hno P hM hlc hγ ⟨z, hsub hz, hsa hz⟩).resolve_right fun g => ?_
  exact Set.disjoint_left.1 h'.disjoint huI
    (g (mem_outer_of_central hno P hγ hq hlc hc.1 hc.2 hur ⟨0, hec⟩))

/-- **Joined branches have small leaves in common.** -/
theorem exists_common_leaf (P : D.IsIrreducible) (hγ : ¬ IsOfFinOrder γ) (hq : D.Central γ q)
    (hq' : D.Central γ q') (hla : D.IsHSeg la univ) (ha : a ∈ Ioo 0 (D.radius / 2))
    (hea : D.halfMap q j ((a : ℂ) * I) ∈ range la) (hlb : D.IsHSeg lb univ)
    (hb : b ∈ Ioo 0 (D.radius / 2)) (heb : D.halfMap q' i ((b : ℂ) * I) ∈ range lb)
    (hJ : D.Joined γ la lb) {η : ℝ} (hη : 0 < η) :
    ∃ c ∈ Ioo 0 η, ∃ d ∈ Ioo 0 η, c < D.radius / 2 ∧ d < D.radius / 2 ∧
      ∃ lc, D.IsHSeg lc univ ∧ D.halfMap q j ((c : ℂ) * I) ∈ range lc ∧
        D.halfMap q' i ((d : ℂ) * I) ∈ range lc := by
  have hbr : b < D.radius := by linarith [hb.2, D.radius_pos]
  obtain ⟨d₀, hd₀, ld, hld, hed⟩ := (D.isVSeg_axis q' i).exists_complete (lt_min hη hb.1)
    (fun t ht => ⟨ht.1, (ht.2.trans_le (min_le_right _ _)).trans hbr⟩)
  have hd₀b : d₀ < b := hd₀.2.trans_le (min_le_right _ _)
  have hJ' : D.Joined γ la ld := hJ.trans hno P hlb hγ (joined_of_subset hld
    (outer_subset_of_mem hno P hld hlb hγ heb
      (mem_outer_of_central hno P hγ hq' hld hd₀.1 hd₀b hbr ⟨0, hed⟩)))
  obtain ⟨M', hM', hsub⟩ := hJ'
  obtain ⟨c, hc, hcr, lc, hlc, hec, hMc⟩ := exists_branch_superset hno P hγ hq hla ha hea hM'
    (subset_union_left.trans hsub) hη
  refine ⟨c, hc, ?_⟩
  obtain ⟨I', h', -⟩ := exists_outer P hlc hγ (hno lc hlc)
  have hI := (exists_germsIn P hlc h' q').resolve_right (hq' lc hlc)
  obtain ⟨u, huI, hu⟩ := (((tendsto_axis_halfDisc D.radius_pos).eventually (hI i)).and
    (Ioo_mem_nhdsGT hd₀.1)).exists
  suffices hmeet : ∃ d ∈ Icc u d₀, D.halfMap q' i ((d : ℂ) * I) ∈ range lc by
    obtain ⟨d, hd, hmem⟩ := hmeet
    exact ⟨d, ⟨hu.1.trans_le hd.1, hd.2.trans_lt (hd₀.2.trans_le (min_le_left _ _))⟩, hcr,
      hd.2.trans_lt (hd₀b.trans hb.2), lc, hlc, hec, hmem⟩
  by_contra! hmiss
  have hA : D.halfMap q' i ((d₀ : ℂ) * I) ∈ I' := h'.subset_of_mem
    (isPreconnected_Icc.image _ ((D.isVSeg_axis q' i).continuousOn.mono fun t ht =>
      ⟨hu.1.trans_le ht.1, ht.2.trans_lt (hd₀b.trans hbr)⟩))
    (Set.disjoint_left.2 (forall_mem_image.2 hmiss)) (mem_image_of_mem _ ⟨le_rfl, hu.2.le⟩) huI
    (mem_image_of_mem _ ⟨hu.2.le, le_rfl⟩)
  obtain ⟨Id, hd', -⟩ := exists_outer P hld hγ (hno ld hld)
  exact Set.disjoint_left.1 (h'.disjoint.symm.closure_left h'.isOpen_left)
    (closure_mono ((subset_union_right.trans hsub).trans hMc)
      (hd'.subset_closure_right ⟨0, hed⟩)) hA

/-- **Joined branches belong to one central point.** -/
theorem eq_of_joined (P : D.IsIrreducible) (hγ : ¬ IsOfFinOrder γ) (hq : D.Central γ q)
    (hq' : D.Central γ q') (hla : D.IsHSeg la univ) (ha : a ∈ Ioo 0 (D.radius / 2))
    (hea : D.halfMap q j ((a : ℂ) * I) ∈ range la) (hlb : D.IsHSeg lb univ)
    (hb : b ∈ Ioo 0 (D.radius / 2)) (heb : D.halfMap q' i ((b : ℂ) * I) ∈ range lb)
    (hJ : D.Joined γ la lb) : q = q' := by
  by_contra hne
  refine false_of_common_leaves (q := q) (j := j) (q' := q') (i := i) P (fun c hc d hd e => hne ?_)
    fun η hη => exists_common_leaf hno P hγ hq hq' hla ha hea hlb hb heb hJ hη
  rw [halfMap, halfMap, if_pos (by simp), if_pos (by simp)] at e
  exact (quarter_eq_quarter (ofReal_mul_I_mem_quarterDisc hc.1 (by linarith [hc.2, D.radius_pos]))
    (ofReal_mul_I_mem_quarterDisc hd.1 (by linarith [hd.2, D.radius_pos])) e).1

/-- **There is at most one central point.** -/
theorem Central.eq (P : D.IsIrreducible) (hγ : ¬ IsOfFinOrder γ) (hq : D.Central γ q)
    (hq' : D.Central γ q') : q = q' := by
  obtain ⟨b, hb, lb, hlb, heb⟩ := exists_branch q
  obtain ⟨b', hb', lb', hlb', heb'⟩ := exists_branch q'
  obtain ⟨j, a, ha, la, hla, hea, hJ⟩ : ∃ j : ℤ, ∃ a ∈ Ioo 0 (D.radius / 2), ∃ la,
      D.IsHSeg la univ ∧ D.halfMap q j ((a : ℂ) * I) ∈ range la ∧ D.Joined γ la lb' := by
    refine forall_of_joined hno P hγ (C := fun l => ∃ j : ℤ, ∃ a ∈ Ioo 0 (D.radius / 2), ∃ la,
      D.IsHSeg la univ ∧ D.halfMap q j ((a : ℂ) * I) ∈ range la ∧ D.Joined γ la l) ?_ ?_ hlb
      ⟨0, b, hb, lb, hlb, heb, joined_of_subset hlb Subset.rfl⟩ hlb'
    · exact fun l l' hl _ h ⟨j, a, ha, la, hla, hea, hJ⟩ =>
        ⟨j, a, ha, la, hla, hea, hJ.trans hno P hl hγ h⟩
    · rintro q₁ hq₁ l l' hl hl' ⟨i, c, hc, hec⟩ ⟨i', c', hc', hec'⟩ ⟨j, a, ha, la, hla, hea, hJ⟩
      obtain rfl := eq_of_joined hno P hγ hq hq₁ hla ha hea hl hc hec hJ
      exact ⟨i', c', hc', l', hl', hec', joined_of_subset hl' Subset.rfl⟩
  exact eq_of_joined hno P hγ hq hq' hla ha hea hlb' hb' heb' hJ

/-- **No separated leaf: a special point is fixed.** -/
theorem exists_fixes_of_not_separates (P : D.IsIrreducible) (hγ : ¬ IsOfFinOrder γ) :
    ∃ q, D.Fixes γ q := by
  obtain ⟨q, hq⟩ : ∃ q, D.Central γ q := by
    by_contra! hnone
    obtain ⟨l₀, hl₀⟩ : ∃ l, D.IsHSeg l univ := by
      by_cases h : ∃ x, ∀ q, D.point q ≠ some x
      · obtain ⟨x, hx⟩ := h
        obtain ⟨l, hl, -⟩ := exists_leaf_mem hx univ_mem
        exact ⟨l, hl⟩
      · simp only [not_exists, not_forall, not_not] at h
        have : Nonempty X := PathConnectedSpace.nonempty
        obtain ⟨q, -⟩ := h (Classical.arbitrary X)
        obtain ⟨-, -, l, hl, -⟩ := exists_branch q
        exact ⟨l, hl⟩
    refine not_joined_smul hno P hl₀ hγ (forall_of_joined hno P hγ
      (C := fun l => D.Joined γ l₀ l) (fun l l' hl _ h h' => h'.trans hno P hl hγ h)
      (fun q hq => absurd hq (hnone q)) hl₀ (joined_of_subset hl₀ Subset.rfl) (hl₀.smul γ))
  obtain ⟨q', s, hs, -, hsq⟩ := D.smul_quarter γ q
  obtain rfl := hq.eq hno P hγ (hq.smul hs hsq)
  exact ⟨q, s, hsq⟩

end Surface.FlatCover
