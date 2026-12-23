import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageGaps
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.TraceCorners

/-!
# Some stage is plain

With normal traces the partners of the two ends of a gap either bound a gap on one other side of
the triangle, or lie on the two other sides. The second happens on each side of a triangle for at
most one stage, and each vertex lies in at most one stage less the next. So in a long chain some
stage is plain.

## Main results

* `Canon.Chartwise.IsStageChain.ncard_corner`: equal counts before partners at a corner;
* `Canon.Chartwise.exists_forall_exists_isPlainStage`: long meshed chains have a plain stage.
-/

open Set Geometry
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q a b x y : E}

/-- A point of a segment in its coordinate. -/
theorem exists_lineMap_eq (ha : a ∈ segment ℝ p q) :
    ∃ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap p q t = a := by
  rwa [segment_eq_image_lineMap] at ha

/-- Being before a point, in coordinates. -/
theorem lineMap_mem_segment_iff (hpq : p ≠ q) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    AffineMap.lineMap p q u ∈ segment ℝ p (AffineMap.lineMap p q v) ↔ u ≤ v := by
  rw [segment_lineMap_zero p q hv, (AffineMap.lineMap_injective ℝ hpq).mem_set_image, mem_Icc,
    and_iff_right hu]

/-- Of two points of a segment one is between the start and the other. -/
theorem mem_segment_or_mem_segment (hpq : p ≠ q) (ha : a ∈ segment ℝ p q)
    (hb : b ∈ segment ℝ p q) : a ∈ segment ℝ p b ∨ b ∈ segment ℝ p a := by
  obtain ⟨s, hs, rfl⟩ := exists_lineMap_eq ha
  obtain ⟨t, ht, rfl⟩ := exists_lineMap_eq hb
  rw [lineMap_mem_segment_iff hpq hs.1 ht.1, lineMap_mem_segment_iff hpq ht.1 hs.1]
  exact le_total s t

/-- Seen from the other end the order is reversed. -/
theorem mem_segment_reverse (hpq : p ≠ q) (ha : a ∈ segment ℝ p q) (hb : b ∈ segment ℝ p q)
    (hab : a ∈ segment ℝ p b) : b ∈ segment ℝ q a := by
  obtain ⟨s, hs, rfl⟩ := exists_lineMap_eq ha
  obtain ⟨t, ht, rfl⟩ := exists_lineMap_eq hb
  rw [lineMap_mem_segment_iff hpq hs.1 ht.1] at hab
  rw [← AffineMap.lineMap_apply_one_sub q p t, ← AffineMap.lineMap_apply_one_sub q p s,
    lineMap_mem_segment_iff hpq.symm (sub_nonneg.2 ht.2) (sub_nonneg.2 hs.2)]
  linarith

variable [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {O : Set M} {K : SimplicialComplex ℝ E} {φ : E → M}
  {h : ℕ → M → ℝ} {g : ℕ → M → Circle} {n j k : ℕ} [DecidableEq E]

/-- Partners on the two sides at a vertex have as many points of each edge before them. -/
theorem IsStageChain.ncard_corner (hc : IsStageChain O h g n)
    (hm : IsMeshed K φ h n) (hN : HasNormalTraces K (fun i => h i ∘ φ) n) {i k : ℕ}
    (hi : i ∈ Finset.Icc 1 n) (hk : k ∈ Finset.Icc 1 n) {p q r a a' : E}
    (hs : {p, q, r} ∈ K.faces) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (ha : a ∈ segment ℝ p q)
    (ha' : a' ∈ segment ℝ p r) (haa : ArePartners (fun i => h i ∘ φ) i {p, q, r} a a') :
    {z ∈ segment ℝ p a | h k (φ z) = 0}.ncard = {z ∈ segment ℝ p a' | h k (φ z) = 0}.ncard := by
  have hperm : ({p, r, q} : Finset E) = {p, q, r} := by
    rw [Finset.pair_comm r q]
  have key : ∀ {q r a a' : E}, ({p, q, r} : Finset _) ∈ K.faces → p ≠ q →
      p ≠ r → q ≠ r → a ∈ segment ℝ p q → a' ∈ segment ℝ p r →
      ArePartners (fun i => h i ∘ φ) i {p, q, r} a a' → ∀ z ∈ {z ∈ segment ℝ p a | h k (φ z) = 0},
      ∃ z' ∈ {z ∈ segment ℝ p a' | h k (φ z) = 0},
        ArePartners (fun i => h i ∘ φ) k {p, q, r} z z' := by
    intro q r a a' hs hpq hpr hqr ha ha' haa z hz
    have hzq : z ∈ segment ℝ p q :=
      (convex_segment p q).segment_subset (left_mem_segment ℝ p q) ha hz.1
    rcases eq_or_ne z a with rfl | hne
    · obtain rfl : i = k := by
        by_contra hik
        rcases Ne.lt_or_gt hik with hlt | hlt
        · exact (hc.disjoint_edge hlt (Finset.mem_Icc.1 hk).2).le_bot ⟨haa.eq_zero.1, hz.2⟩
        · exact (hc.disjoint_edge hlt (Finset.mem_Icc.1 hi).2).le_bot ⟨hz.2, haa.eq_zero.1⟩
      exact ⟨a', ⟨right_mem_segment ℝ p a', haa.eq_zero.2⟩, haa⟩
    · obtain ⟨z', hz', -⟩ := hc.existsUnique_partner hm hk hs
        (Finset.card_eq_three.2 ⟨p, q, r, hpq, hpr, hqr, rfl⟩) (by simp) (by simp) hpq ⟨hz.2, hzq⟩
      exact ⟨z', ⟨(hc.partner_between hm hN hk hi hs hpq hpr hqr ha hz.1 hne hz' haa
        ha').2.1, hz'.eq_zero.2⟩, hz'⟩
  have hsum' : {p, r, q} ∈ K.faces := hperm.symm ▸ hs
  choose f hf using key hs hpq hpr hqr ha ha' haa
  have hmem : ∀ z' ∈ {z ∈ segment ℝ p a' | h k (φ z) = 0}, z' ∈ segment ℝ p r := fun z' hz' =>
    (convex_segment p r).segment_subset (left_mem_segment ℝ p r) ha' hz'.1
  refine Set.ncard_congr f (fun z hz => (hf z hz).1) (fun z w hz hw he => ?_) fun z' hz' => ?_
  · have := hc.existsUnique_partner hm hk hsum'
      (Finset.card_eq_three.2 ⟨p, r, q, hpr, hpq, hqr.symm, rfl⟩) (by simp) (by simp) hpr
      ⟨(hf z hz).1.2, hmem _ (hf z hz).1⟩
    exact this.unique (hperm.symm ▸ (hf z hz).2.symm) (he ▸ hperm.symm ▸ (hf w hw).2.symm)
  · obtain ⟨z, hz, hzz⟩ :=
      key hsum' hpr hpq hqr.symm ha' ha (hperm.symm ▸ haa.symm) z' hz'
    have hzq : z ∈ segment ℝ p q :=
      (convex_segment p q).segment_subset (left_mem_segment ℝ p q) ha hz.1
    exact ⟨z, hz, (hc.existsUnique_partner hm hk hs
      (Finset.card_eq_three.2 ⟨p, q, r, hpq, hpr, hqr, rfl⟩) (by simp) (by simp) hpq
      ⟨hz.2, hzq⟩).unique
      (hf z hz).2 (hperm ▸ hzz.symm)⟩

/-- A triangle, a side of it and a gap of the stage `j` on it whose partners are on the two other
sides. -/
def IsSwitch (K : SimplicialComplex ℝ E) (h : ℕ → E → ℝ) (j : ℕ)
    (s : Finset E) (p q : E) : Prop :=
  p ≠ q ∧ ∃ r a b i k a' b', p ≠ r ∧ q ≠ r ∧ s = {p, q, r} ∧ IsStageGap K h j a b ∧
    (i = j ∨ i = j + 1) ∧ (k = j ∨ k = j + 1) ∧ a ∈ segment ℝ p q ∧ b ∈ segment ℝ p q ∧
    a ∈ segment ℝ p b ∧ ArePartners h i s a a' ∧ ArePartners h k s b b' ∧
    a' ∈ segment ℝ p r ∧ b' ∈ segment ℝ q r

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- A vertex is in at most one stage less the next. -/
theorem IsStageChain.not_vertex_mem (hc : IsStageChain O h g n) (hm : IsMeshed K φ h n)
    {v : E} (hv : {v} ∈ K.faces) (hj : j < n) (hk : k < n) (hjk : j < k)
    (hjv : h (j + 1) (φ v) ≤ 0) (hkv : 0 ≤ h k (φ v)) : False :=
  (hm.isTransverseTo (j + 1) (Finset.mem_Icc.2 ⟨by omega, hj⟩)).apply_vertex_ne_zero hv
    (le_antisymm hjv (hc.subset_of_le (Nat.succ_le_of_lt hjk) hk.le hkv))

/-- A gap whose ends have partners of which the later is on the side at `p` leads to a gap on
that side. -/
theorem IsStageChain.gap_of_corner (hc : IsStageChain O h g n)
    (hm : IsMeshed K φ h n) (hN : HasNormalTraces K (fun i => h i ∘ φ) n) (hj₀ : 1 ≤ j)
    (hj : j < n) {p q r : E} (hs : {p, q, r} ∈ K.faces) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) {i k : ℕ} {a' b' : E}
    (hg : IsStageGap K (fun i => h i ∘ φ) j a b) (ha : a ∈ segment ℝ p q) (hb : b ∈ segment ℝ p q)
    (hab : a ∈ segment ℝ p b) (hi : i = j ∨ i = j + 1) (hk : k = j ∨ k = j + 1)
    (haa : ArePartners (fun i => h i ∘ φ) i {p, q, r} a a')
    (hbb : ArePartners (fun i => h i ∘ φ) k {p, q, r} b b')
    (hb' : b' ∈ segment ℝ p r) : IsStageGap K (fun i => h i ∘ φ) j a' b' := by
  have hI : ∀ {m : ℕ}, (m = j ∨ m = j + 1) → m ∈ Finset.Icc 1 n := fun hm' =>
    Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hperm : ({p, r, q} : Finset E) = {p, q, r} := by
    rw [Finset.pair_comm r q]
  have hsum : ∀ {u v : E}, u ∈ ({p, q, r} : Finset _) →
      v ∈ ({p, q, r} : Finset _) → {u, v} ∈ K.faces := fun {u v} hu hv =>
    K.isRelLowerSet_faces.mem_of_le hs (Finset.insert_subset hu (Finset.singleton_subset_iff.2 hv))
      (by simp)
  have hpqf : {p, q} ∈ K.faces := hsum (by simp) (by simp)
  have hprf : {p, r} ∈ K.faces := hsum (by simp) (by simp)
  obtain ⟨ha'r, ha'b', hne'⟩ :=
    hc.partner_between hm hN (hI hi) (hI hk) hs hpq hpr hqr hb hab hg.2.1 haa hbb hb'
  have hsum' : {p, r, q} ∈ K.faces := hperm.symm ▸ hs
  obtain ⟨ta, hta, rfl⟩ := exists_lineMap_eq ha
  obtain ⟨tb, htb, rfl⟩ := exists_lineMap_eq hb
  obtain ⟨sa, hsa, rfl⟩ := exists_lineMap_eq ha'r
  obtain ⟨sb, hsb, rfl⟩ := exists_lineMap_eq hb'
  rw [lineMap_mem_segment_iff hpq hta.1 htb.1] at hab
  rw [lineMap_mem_segment_iff hpr hsa.1 hsb.1] at ha'b'
  have hab₁ : ta < tb := hab.lt_of_ne fun e => hg.2.1 (by rw [e])
  have hab₂ : sa < sb := ha'b'.lt_of_ne fun e => hne' (by rw [e])
  have hgfree : ∀ m, (m = j ∨ m = j + 1) → ∀ w ∈ Ioo ta tb,
      h m (φ (AffineMap.lineMap p q w)) ≠ 0 := fun m hm' w hw =>
    hg.apply_ne_zero hc hj (Finset.mem_Icc.1 (hI hm')).2
      (openSegment_lineMap p q hab₁ ▸ mem_image_of_mem _ hw)
  -- no zero of the two functions lies between the partners
  have hfree : ∀ m, (m = j ∨ m = j + 1) → ∀ u ∈ Ioo sa sb,
      h m (φ (AffineMap.lineMap p r u)) ≠ 0 := by
    intro m hm' u hu h0
    have hu0 : 0 ≤ u := hsa.1.trans hu.1.le
    have hur : AffineMap.lineMap p r u ∈ segment ℝ p r :=
      segment_eq_image_lineMap ℝ p r ▸ mem_image_of_mem _ ⟨hu0, hu.2.le.trans hsb.2⟩
    obtain ⟨c', hcc', -⟩ :=
      hc.existsUnique_partner hm (hI hm') hsum'
        (Finset.card_eq_three.2 ⟨p, r, q, hpr, hpq, hqr.symm, rfl⟩) (by simp) (by simp) hpr
        ⟨h0, hur⟩
    obtain ⟨hc'q, hc'b, hne₁⟩ := hc.partner_between hm hN (hI hm') (hI hk) hsum' hpr hpq
      hqr.symm hb' ((lineMap_mem_segment_iff hpr hu0 hsb.1).2 hu.2.le)
      (fun e => hu.2.ne (AffineMap.lineMap_injective ℝ hpr e)) hcc'
      (hperm.symm ▸ hbb.symm) (segment_eq_image_lineMap ℝ p q ▸ mem_image_of_mem _ htb)
    obtain ⟨w, hw, rfl⟩ := exists_lineMap_eq hc'q
    obtain ⟨-, hac, hne₂⟩ := hc.partner_between hm hN (hI hi) (hI hm') hsum' hpr hpq
      hqr.symm hur ((lineMap_mem_segment_iff hpr hsa.1 hu0).2 hu.1.le)
      (fun e => hu.1.ne (AffineMap.lineMap_injective ℝ hpr e)) (hperm.symm ▸ haa.symm) hcc' hc'q
    rw [lineMap_mem_segment_iff hpq hw.1 htb.1] at hc'b
    rw [lineMap_mem_segment_iff hpq hta.1 hw.1] at hac
    exact hgfree m hm' w ⟨hac.lt_of_ne fun e => hne₂ (by rw [e]),
      hc'b.lt_of_ne fun e => hne₁ (by rw [e])⟩ hcc'.eq_zero.2
  refine ⟨⟨p, r, hpr, hprf, segment_eq_image_lineMap ℝ p r ▸ mem_image_of_mem _ hsa,
    segment_eq_image_lineMap ℝ p r ▸ mem_image_of_mem _ hsb⟩, hne', ?_, ?_, fun x hx => ?_⟩
  · rcases hi with rfl | rfl
    exacts [.inl haa.eq_zero.2, .inr haa.eq_zero.2]
  · rcases hk with rfl | rfl
    exacts [.inl hbb.eq_zero.2, .inr hbb.eq_zero.2]
  rw [openSegment_lineMap p r hab₂] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨w, hw⟩ : (Ioo ta tb).Nonempty := nonempty_Ioo.2 hab₁
  -- cutting the zeros before a point between two neighbours
  have hcut : ∀ (m : ℕ) {e : E}, p ≠ e → ∀ {t₀ t₁ t : ℝ}, 0 ≤ t₀ →
      t ∈ Ioo t₀ t₁ → (∀ v ∈ Ioo t₀ t₁, h m (φ (AffineMap.lineMap p e v)) ≠ 0) →
      {z ∈ segment ℝ p (AffineMap.lineMap p e t) | h m (φ z) = 0} =
        {z ∈ segment ℝ p (AffineMap.lineMap p e t₀) | h m (φ z) = 0} := by
    intro m e hpe t₀ t₁ t ht₀ ht hzero
    ext z
    simp only [segment_lineMap_zero p e ht₀, segment_lineMap_zero p e (ht₀.trans ht.1.le),
      mem_ofPred_eq]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hz⟩
      exact ⟨mem_image_of_mem _ ⟨hv.1, not_lt.1 fun hlt => hzero v ⟨hlt, hv.2.trans_lt ht.2⟩ hz⟩,
        hz⟩
    · rintro ⟨⟨v, hv, rfl⟩, hz⟩
      exact ⟨mem_image_of_mem _ ⟨hv.1, hv.2.trans ht.1.le⟩, hz⟩
  have hsigns : ∀ m, (m = j ∨ m = j + 1) → (0 < h m (φ (AffineMap.lineMap p r u)) ↔
      0 < h m (φ (AffineMap.lineMap p q w))) := by
    intro m hm'
    have hT : IsTransverseTo K (h m ∘ φ) := hm.isTransverseTo m (hI hm')
    have hd := hm.isSmoothNear hc (Finset.mem_Icc.1 (hI hm')).2
    have e1 := hT.pos_iff_even hd hpq hpqf (segment_eq_image_lineMap ℝ p q ▸ mem_image_of_mem _
      ⟨hta.1.trans hw.1.le, hw.2.le.trans htb.2⟩) (hgfree m hm' w hw)
    have e2 := hT.pos_iff_even hd hpr hprf (segment_eq_image_lineMap ℝ p r ▸ mem_image_of_mem _
      ⟨hsa.1.trans hu.1.le, hu.2.le.trans hsb.2⟩) (hfree m hm' u hu)
    simp only [Function.comp_apply] at e1 e2
    rw [hcut m hpq hta.1 hw (hgfree m hm'),
      hc.ncard_corner hm hN (hI hi) (hI hm') hs hpq hpr hqr ha ha'r haa] at e1
    rw [hcut m hpr hsa.1 hu (hfree m hm'), ← e1] at e2
    by_cases hp0 : 0 < h m (φ p) <;> simp only [hp0, iff_true, iff_false, not_iff_not] at e2 <;>
      exact e2
  obtain ⟨hy₁, hy₂⟩ := hg.2.2.2.2 _ (openSegment_lineMap p q hab₁ ▸ mem_image_of_mem _ hw)
  exact ⟨(hsigns j (.inl rfl)).2 hy₁, (hfree (j + 1) (.inr rfl) u hu).lt_or_gt.resolve_right
    fun hpos => ((hsigns (j + 1) (.inr rfl)).1 hpos).not_gt hy₂⟩

/-- A switch on a side of a triangle belongs to one stage. -/
theorem IsSwitch.not_lt_stage (hc : IsStageChain O h g n) (hm : IsMeshed K φ h n)
    (hN : HasNormalTraces K (fun i => h i ∘ φ) n) {s : Finset E}
    (hs : s ∈ K.faces) {p q : E} (hj₀ : 1 ≤ j) (hjk : j < k) (hk : k < n)
    (hsj : IsSwitch K (fun i => h i ∘ φ) j s p q)
    (hsk : IsSwitch K (fun i => h i ∘ φ) k s p q) : False := by
  obtain ⟨hpq, r, a, b, i₁, k₁, a', b', hpr, hqr, rfl, hg, hi₁, hk₁, ha, hb, hab, haa, hbb, ha',
    hb'⟩ := hsj
  obtain ⟨-, r', c, d, i₂, k₂, c', d', hpr', hqr', heq, hg', hi₂, hk₂, hc₁, hd, hcd, hcc, hdd,
    hc', hd'⟩ := hsk
  obtain rfl : r = r' := by
    have h1 : r ∈ ({p, q, r'} : Finset E) := heq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with h1 | h1 | h1
    exacts [absurd h1.symm hpr, absurd h1.symm hqr, h1]
  have hI₁ : ∀ {m : ℕ}, (m = j ∨ m = j + 1) → m ∈ Finset.Icc 1 n := fun hm' =>
    Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hI₂ : ∀ {m : ℕ}, (m = k ∨ m = k + 1) → m ∈ Finset.Icc 1 n := fun hm' =>
    Finset.mem_Icc.2 ⟨by omega, by omega⟩
  -- no point with a partner on the side at `p` is after one with a partner on the other side
  have hkey : ∀ {m m' : ℕ}, m ∈ Finset.Icc 1 n → m' ∈ Finset.Icc 1 n →
      ∀ {x y x' y' : E}, x ∈ segment ℝ p q → y ∈ segment ℝ p q →
      ArePartners (fun i => h i ∘ φ) m {p, q, r} x x' →
      ArePartners (fun i => h i ∘ φ) m' {p, q, r} y y' → x' ∈ segment ℝ p r →
      y' ∈ segment ℝ q r → y ∉ segment ℝ p x := by
    intro m m' hm₁ hm₂ x y x' y' hx hy hxx hyy hx' hy' hyx
    obtain ⟨z, hzz, huniq⟩ := hc.existsUnique_partner hm hm₂ hs
      (Finset.card_eq_three.2 ⟨p, q, r, hpq, hpr, hqr, rfl⟩) (by simp) (by simp) hpq
      ⟨hyy.eq_zero.1, hy⟩
    rcases eq_or_ne y x with rfl | hne
    · obtain rfl : m = m' := by
        by_contra hne'
        rcases Ne.lt_or_gt hne' with hlt | hlt
        · exact (hc.disjoint_edge hlt (Finset.mem_Icc.1 hm₂).2).le_bot
            ⟨hxx.eq_zero.1, hyy.eq_zero.1⟩
        · exact (hc.disjoint_edge hlt (Finset.mem_Icc.1 hm₁).2).le_bot
            ⟨hyy.eq_zero.1, hxx.eq_zero.1⟩
      obtain rfl := (huniq x' hxx).trans (huniq y' hyy).symm
      rcases hm.partner_mem_side hN hm₁ hs hpq hpr hqr hx hxx with ⟨-, h'⟩ | ⟨-, h'⟩
      exacts [h' hy', h' hx']
    · have hyr := (hc.partner_between hm hN hm₂ hm₁ hs hpq hpr hqr hx hyx hne hyy hxx hx').1
      rcases hm.partner_mem_side hN hm₂ hs hpq hpr hqr hy hyy with ⟨-, h'⟩ | ⟨-, h'⟩
      exacts [h' hy', h' hyr]
  have had := hkey (hI₁ hi₁) (hI₂ hk₂) ha hd haa hdd ha' hd'
  have hcb := hkey (hI₂ hi₂) (hI₁ hk₁) hc₁ hb hcc hbb hc' hb'
  obtain ⟨ta, hta, rfl⟩ := exists_lineMap_eq ha
  obtain ⟨tb, htb, rfl⟩ := exists_lineMap_eq hb
  obtain ⟨tc, htc, rfl⟩ := exists_lineMap_eq hc₁
  obtain ⟨td, htd, rfl⟩ := exists_lineMap_eq hd
  rw [lineMap_mem_segment_iff hpq hta.1 htb.1] at hab
  rw [lineMap_mem_segment_iff hpq htc.1 htd.1] at hcd
  rw [lineMap_mem_segment_iff hpq htd.1 hta.1, not_le] at had
  rw [lineMap_mem_segment_iff hpq htb.1 htc.1, not_le] at hcb
  have hab₁ : ta < tb := hab.lt_of_ne fun e => hg.2.1 (by rw [e])
  have hcd₁ : tc < td := hcd.lt_of_ne fun e => hg'.2.1 (by rw [e])
  obtain ⟨u, hu₁, hu₂⟩ := exists_between
    (show max ta tc < min tb td from max_lt (lt_min hab₁ had) (lt_min hcb hcd₁))
  obtain ⟨-, hneg⟩ := hg.2.2.2.2 (AffineMap.lineMap p q u) (openSegment_lineMap p q hab₁ ▸
    mem_image_of_mem _ ⟨(le_max_left _ _).trans_lt hu₁, hu₂.trans_le (min_le_left _ _)⟩)
  obtain ⟨hpos, -⟩ := hg'.2.2.2.2 (AffineMap.lineMap p q u) (openSegment_lineMap p q hcd₁ ▸
    mem_image_of_mem _ ⟨(le_max_right _ _).trans_lt hu₁, hu₂.trans_le (min_le_right _ _)⟩)
  exact (show 0 ≤ h (j + 1) (φ (AffineMap.lineMap p q u)) from
    hc.subset_of_le (Nat.succ_le_of_lt hjk) hk.le hpos.le).not_gt hneg

/-- The stage is plain when it holds no vertex and has no switch. -/
theorem IsStageChain.isPlainStage (hc : IsStageChain O h g n)
    (hm : IsMeshed K φ h n) (hN : HasNormalTraces K (fun i => h i ∘ φ) n) (hj₀ : 1 ≤ j)
    (hj : j < n) (hv : ∀ v, {v} ∈ K.faces → ¬ (0 ≤ h j (φ v) ∧ h (j + 1) (φ v) ≤ 0))
    (hsw : ∀ s ∈ K.faces, ∀ p q, ¬ IsSwitch K (fun i => h i ∘ φ) j s p q) :
    IsPlainStage K (fun i => h i ∘ φ) j := by
  refine ⟨hv, fun s hs hs3 a b hg i k a' b' hi hk haa hbb => ?_⟩
  obtain ⟨p, q, hpq, hpqf, ha, hb⟩ := hg.1
  have hI : ∀ {m : ℕ}, (m = j ∨ m = j + 1) → m ∈ Finset.Icc 1 n := fun hm' =>
    Finset.mem_Icc.2 ⟨by omega, by omega⟩
  -- the edge of the gap is a side of the triangle
  have hsub : ({p, q} : Finset E) ⊆ s := by
    obtain ⟨u, hu, v, hv', huv, hauv⟩ := haa.2.2.1
    rw [(hm.isTransverseTo i (hI hi)).pair_eq hpqf hpq (K.isRelLowerSet_faces.mem_of_le hs
      (Finset.insert_subset hu (Finset.singleton_subset_iff.2 hv')) (by simp)) huv ha hauv
      haa.eq_zero.1]
    exact Finset.insert_subset hu (Finset.singleton_subset_iff.2 hv')
  obtain ⟨r, hr⟩ : ∃ r, s \ {p, q} = {r} := Finset.card_eq_one.1 (by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hpq, hs3])
  have hrs : r ∈ s ∧ r ≠ p ∧ r ≠ q := by
    have := hr ▸ Finset.mem_singleton_self r
    simpa using this
  obtain rfl : s = {p, q, r} := by
    rw [← Finset.sdiff_union_of_subset hsub, hr]
    ext z
    simp [or_comm]
  -- put the gap in order from `p`
  wlog hab : a ∈ segment ℝ p b generalizing a b i k a' b'
  · exact (this b a hg.symm k i b' a' hk hi hb ha hbb haa
      ((mem_segment_or_mem_segment hpq ha hb).resolve_left hab)).symm
  obtain ⟨hpr, hqr⟩ : p ≠ r ∧ q ≠ r := ⟨hrs.2.1.symm, hrs.2.2.symm⟩
  rcases hm.partner_mem_side hN (hI hk) hs hpq hpr hqr hb hbb with ⟨hb', -⟩ | ⟨hb', -⟩
  · exact hc.gap_of_corner hm hN hj₀ hj hs hpq hpr hqr hg ha hb hab hi hk haa hbb hb'
  rcases hm.partner_mem_side hN (hI hi) hs hpq hpr hqr ha haa with ⟨ha', -⟩ | ⟨ha', -⟩
  · exact absurd ⟨hpq, r, a, b, i, k, a', b', hpr, hqr, rfl, hg, hi, hk, ha, hb, hab, haa, hbb,
      ha', hb'⟩ (hsw _ hs p q)
  · have he : ({q, p, r} : Finset E) = {p, q, r} :=
      Finset.insert_comm q p {r}
    refine (hc.gap_of_corner hm hN hj₀ hj (he.symm ▸ hs) hpq.symm hqr hpr hg.symm ?_ ?_
      (mem_segment_reverse hpq ha hb hab) hk hi (he.symm ▸ hbb) (he.symm ▸ haa) ha').symm
    · rwa [segment_symm]
    · rwa [segment_symm]

/-- In a chain with more stages than a bound given by the mesh some stage is plain. -/
theorem exists_forall_exists_isPlainStage (hK : K.faces.Finite) :
    ∃ B : ℕ, ∀ (h : ℕ → M → ℝ) (g : ℕ → M → Circle)
      (n : ℕ), B < n → IsStageChain O h g n → IsMeshed K φ h n →
      HasNormalTraces K (fun i => h i ∘ φ) n →
      ∃ j, 1 ≤ j ∧ j < n ∧ IsPlainStage K (fun i => h i ∘ φ) j := by
  classical
  set V := {v : E | {v} ∈ K.faces}
  have hV : V.Finite := hK.preimage Finset.singleton_injective.injOn
  set T := Sum.inl '' V ∪ Sum.inr '' (K.faces ×ˢ (V ×ˢ V))
  have hT : T.Finite := (hV.image _).union ((hK.prod (hV.prod hV)).image _)
  refine ⟨T.ncard + 1, fun h g n hn hc hm hN => by_contra fun hno => ?_⟩
  have hcode : ∀ j ∈ Finset.Ico 1 n, ∃ t ∈ T, Sum.elim
      (fun v => 0 ≤ h j (φ v) ∧ h (j + 1) (φ v) ≤ 0)
      (fun x => IsSwitch K (fun i => h i ∘ φ) j x.1 x.2.1 x.2.2) t := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    by_contra hnone
    simp only [not_exists, not_and] at hno hnone
    refine hno j hj.1 hj.2 (hc.isPlainStage hm hN hj.1 hj.2 (fun v hv hv' =>
      hnone (.inl v) (.inl (mem_image_of_mem _ hv)) hv') fun s hs p q hsw => ?_)
    obtain ⟨-, r, -, -, -, -, -, -, -, -, hseq, -⟩ := id hsw
    have hmem : ∀ z ∈ s, z ∈ V := fun z hz =>
      K.isRelLowerSet_faces.mem_of_le hs (Finset.singleton_subset_iff.2 hz) (by simp)
    exact hnone (.inr (s, p, q)) (.inr (mem_image_of_mem _
      ⟨hs, hmem p (hseq ▸ by simp), hmem q (hseq ▸ by simp)⟩)) hsw
  choose! code hcodeT hcode using hcode
  have hinj : Set.InjOn code (Finset.Ico 1 n : Finset ℕ) := by
    have aux : ∀ j ∈ Finset.Ico 1 n, ∀ k ∈ Finset.Ico 1 n, code j = code k → ¬ j < k := by
      intro j hj k hk he hlt
      have h1 := hcode j hj
      have h2 := hcode k hk
      rw [← he] at h2
      rw [Finset.mem_Ico] at hj hk
      rcases hcodeT j (Finset.mem_Ico.2 hj) with ⟨v, hv, hjv⟩ | ⟨⟨s, p, q⟩, hx, hjx⟩
      · rw [← hjv] at h1 h2
        exact hc.not_vertex_mem hm hv hj.2 hk.2 hlt h1.2 h2.1
      · rw [← hjx] at h1 h2
        exact IsSwitch.not_lt_stage hc hm hN hx.1 hj.1 hlt hk.2 h1 h2
    exact fun j hj k hk he => le_antisymm (not_lt.1 (aux k hk j hj he.symm))
      (not_lt.1 (aux j hj k hk he))
  have hle := Set.ncard_le_ncard_of_injOn code (fun j hj => hcodeT j hj) hinj hT
  rw [Set.ncard_coe_finset, Nat.card_Ico] at hle
  omega

end Canon.Chartwise
