import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.BandedCaps
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Curve

/-!
# Leaves of a banded map

A banded map is normal: it climbs in the bands about the filled sutures, and a leaf off these
either is an annulus between two circles of one band, or touches the rim off the bands from both
signs, or is a whole part of the edge, whose sides point away from one of its sutures if it caps to
a disc or an annulus.

## Main results

* `Canon.Sutured.Piece.IsBanded.isNormal`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
  {P : Piece N} {δ : ℝ} {e : N × ℝ → N} {φ : N → ℂ} {o : N → ℝ} {s : Bool}
  {L : Set N} {x y : N}

omit [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
/-- The component of a suture point in the band is the band over its suture. -/
private theorem IsBandChart.component_band (h : P.IsBandChart δ e) (hδ : 0 ≤ δ)
    (hx : x ∈ P.sutures) :
    connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ δ} x =
      e '' connectedComponentIn P.sutures x ×ˢ Icc (-δ) δ := by
  have h0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ⟩
  have hxB : x ∈ {z ∈ P.edge | |P.sign z| ≤ δ} := ⟨hx.1, by rw [hx.2, abs_zero]; exact hδ⟩
  refine Subset.antisymm (fun z hz => ?_) ?_
  · have : Nonempty (N × ℝ) := ⟨(x, 0)⟩
    set D := P.sutures ×ˢ Icc (-δ) δ
    set g := invFunOn e D
    set B := connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ δ} x
    have hB : B ⊆ e '' D := fun v hv => h.bijOn.surjOn (connectedComponentIn_subset _ _ hv)
    have hg : ContinuousOn g B := (continuousOn_invFunOn
      (P.isCompact_sutures.prod isCompact_Icc) h.continuousOn h.bijOn.injOn).mono hB
    have hgx : g x = (x, 0) := by
      conv_lhs => rw [← h.zero x hx]
      exact h.bijOn.injOn.leftInvOn_invFunOn (mk_mem_prod hx h0)
    have hsub := (isPreconnected_connectedComponentIn.image _
      (continuous_fst.comp_continuousOn hg)).subset_connectedComponentIn (x := x) (F := P.sutures)
      ⟨x, mem_connectedComponentIn hxB, congrArg Prod.fst hgx⟩
      (by rintro _ ⟨v, hv, rfl⟩; exact (invFunOn_mem (hB hv)).1)
    exact ⟨g z, ⟨hsub ⟨z, hz, rfl⟩, (invFunOn_mem (hB hz)).2⟩, invFunOn_eq (hB hz)⟩
  · refine (h.isPreconnected_image (connectedComponentIn_subset _ _) subset_rfl
      isPreconnected_connectedComponentIn isPreconnected_Icc).subset_connectedComponentIn
      ⟨(x, 0), ⟨mem_connectedComponentIn hx, h0⟩, h.zero x hx⟩ ?_
    rintro _ ⟨⟨v, u⟩, ⟨hv, hu⟩, rfl⟩
    have hvs := connectedComponentIn_subset _ _ hv
    refine ⟨h.mem_edge hvs hu, ?_⟩
    rw [h.sign v hvs u hu]
    exact abs_le.2 hu

omit [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
/-- The band about the filled sutures is the band over these. -/
private theorem IsBandChart.filledBand_eq (h : P.IsBandChart δ e) (hδ : 0 ≤ δ) :
    P.filledBand δ = e '' P.filled ×ˢ Icc (-δ) δ := by
  ext z
  constructor
  · rintro ⟨w, hw, hz⟩
    rw [h.component_band hδ (P.filled_subset hw)] at hz
    obtain ⟨⟨v, u⟩, ⟨hv, hu⟩, rfl⟩ := hz
    exact ⟨(v, u), ⟨P.filled_components w hw hv, hu⟩, rfl⟩
  · rintro ⟨⟨v, u⟩, ⟨hv, hu⟩, rfl⟩
    refine ⟨v, hv, ?_⟩
    rw [h.component_band hδ (P.filled_subset hv)]
    exact ⟨(v, u), ⟨mem_connectedComponentIn (P.filled_subset hv), hu⟩, rfl⟩

omit [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
/-- A point of the band is in the band about the filled sutures when its suture is filled. -/
private theorem IsBandChart.mem_filledBand_iff (h : P.IsBandChart δ e) (hδ : 0 ≤ δ)
    (hy : y ∈ P.sutures) {t : ℝ} (ht : t ∈ Icc (-δ) δ) :
    e (y, t) ∈ P.filledBand δ ↔ y ∈ P.filled := by
  rw [h.filledBand_eq hδ]
  refine ⟨?_, fun hf => ⟨(y, t), ⟨hf, ht⟩, rfl⟩⟩
  rintro ⟨⟨v, u⟩, ⟨hv, hu⟩, hve⟩
  have := h.bijOn.injOn (mk_mem_prod (P.filled_subset hv) hu) (mk_mem_prod hy ht) hve
  have hvy : v = y := (Prod.ext_iff.1 this).1
  exact hvy ▸ hv

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- A point of a suture is filled when the suture is. -/
private theorem mem_filled_of_component {v : N} (hy : y ∈ P.sutures)
    (hv : v ∈ connectedComponentIn P.sutures y) (hf : v ∈ P.filled) : y ∈ P.filled := by
  have hyv : y ∈ connectedComponentIn P.sutures v :=
    connectedComponentIn_eq hv ▸ mem_connectedComponentIn hy
  exact P.filled_components v hf hyv

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- A sheet misses each filled suture. -/
private theorem IsSheet.ne_one_of_component (hφ : P.IsSheet φ) (hx : x ∈ P.filled) :
    ∀ y ∈ connectedComponentIn P.sutures x, φ y ≠ 1 := fun _ hy =>
  hφ.ne_one_of_filled _ (P.filled_components x hx hy)

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- On the band of a missed suture the angle is not at one where it is an integer turn. -/
private theorem exp_ne_one {u : ℝ} (hu : ∃ n : ℤ, u = n) : Circle.exp (π + 2 * π * u) ≠ 1 := by
  obtain ⟨n, rfl⟩ := hu
  intro h
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h
  have h1 : ((1 + 2 * n - 2 * m : ℤ) : ℝ) = 0 := by
    push_cast
    have : π * (1 + 2 * (n : ℝ) - 2 * m) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left Real.pi_ne_zero
  have := Int.cast_eq_zero.1 h1
  omega

/-- The rim off the band about the filled sutures. -/
private def outerRim (P : Piece N) (φ : N → ℂ) (δ : ℝ) : Set N := P.rim φ \ P.filledBand δ

omit [SigmaCompactSpace N] in
/-- The rim in the band about the filled sutures is closed, as is the rest of it. -/
private theorem IsBanded.isClosed_outerRim (h : P.IsBanded δ o e φ) (hφ : P.IsSheet φ) :
    IsClosed (P.outerRim φ δ) ∧ IsClosed (P.rim φ \ P.outerRim φ δ) := by
  have hδ := h.pos
  have hR : IsClosed (P.rim φ) := hφ.isCompact_rim.isClosed
  have hsub : P.filled ×ˢ Icc (-δ) δ ⊆ P.sutures ×ˢ Icc (-δ) δ :=
    prod_mono P.filled_subset subset_rfl
  have hB : IsClosed (P.filledBand δ) := by
    rw [h.chart.filledBand_eq hδ.le]
    exact (((P.isCompact_sutures.of_isClosed_subset P.isClosed_filled P.filled_subset).prod
      isCompact_Icc).image_of_continuousOn (h.chart.continuousOn.mono hsub)).isClosed
  refine ⟨isClosed_of_closure_subset fun z hz => ?_, ?_⟩
  · have hzR : z ∈ P.rim φ := hR.closure_subset_iff.2 sdiff_subset hz
    refine ⟨hzR, fun hzB => ?_⟩
    rw [h.chart.filledBand_eq hδ.le] at hzB
    obtain ⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩ := hzB
    have hws := P.filled_subset hw
    obtain ⟨U, -, -, -, -, -, hint, hUe⟩ := h.band w hws
    have htδ : |t| < δ := by
      by_contra! hle
      have h1 := h.apply_of_missed hws (hφ.ne_one_of_component hw) hUe
        (mem_connectedComponentIn hws) ht
      rw [hzR.2] at h1
      exact exp_ne_one (hint t ht (by linarith)) (Subtype.ext h1.symm)
    obtain ⟨O, hO, hzO, hOsub⟩ := mem_nhdsWithin.1
      (h.chart.image_mem_nhdsWithin_edge hws htδ (univ_mem (f := 𝓝 t)))
    obtain ⟨v, hvO, hvC⟩ := mem_closure_iff.1 hz O hO hzO
    obtain ⟨⟨q, u⟩, ⟨hq, -, hu⟩, rfl⟩ := hOsub ⟨hvO, hvC.1.1⟩
    exact hvC.2 ((h.chart.mem_filledBand_iff hδ.le (connectedComponentIn_subset _ _ hq) hu).2
      (P.filled_components w hw hq))
  · rw [show P.rim φ \ P.outerRim φ δ = P.rim φ ∩ P.filledBand δ from sdiff_sdiff_right_self]
    exact hR.inter hB

/-- A leaf off the band about the filled sutures. -/
private structure IsOuterLeaf (P : Piece N) (φ : N → ℂ) (δ : ℝ) (s : Bool) (L : Set N) : Prop where
  eq_component : ∀ y ∈ L, L = connectedComponentIn (P.part s \ P.outerRim φ δ) y
  nonempty : L.Nonempty
  disjoint : Disjoint (closure L) (P.sutures \ P.filled)
  meets : (closure L ∩ P.outerRim φ δ).Nonempty

omit [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] [T2Space N] in
private theorem IsOuterLeaf.subset (hL : IsOuterLeaf P φ δ s L) :
    L ⊆ P.part s \ P.outerRim φ δ := fun y hy => by
  rw [hL.eq_component y hy] at hy
  exact connectedComponentIn_subset _ _ hy

omit [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] [T2Space N] in
private theorem IsOuterLeaf.isPreconnected (hL : IsOuterLeaf P φ δ s L) : IsPreconnected L := by
  obtain ⟨y, hy⟩ := hL.nonempty
  rw [hL.eq_component y hy]
  exact isPreconnected_connectedComponentIn

omit [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- A connected part of the same sign off the outer rim that meets a leaf lies in it. -/
private theorem IsOuterLeaf.subset_of_inter (hL : IsOuterLeaf P φ δ s L) {H : Set N}
    (hH : IsPreconnected H) (hsub : H ⊆ P.part s \ P.outerRim φ δ) (hy : y ∈ H) (hyL : y ∈ L) :
    H ⊆ L := by
  rw [hL.eq_component y hyL]
  exact hH.subset_connectedComponentIn hy hsub

/-- The closure of a leaf lies in the part and adds only points of the outer rim; the leaf is
open in the part. -/
private theorem IsOuterLeaf.facts (hL : IsOuterLeaf P φ δ s L)
    (hC : IsClosed (P.outerRim φ δ)) :
    closure L ⊆ P.part s ∧ (∀ z ∈ closure L, z ∉ P.outerRim φ δ → z ∈ L) ∧
      ∀ z ∈ L, L ∈ 𝓝[P.part s] z := by
  set C := P.outerRim φ δ
  obtain ⟨hA, hl⟩ : IsCompact (P.part s) ∧ LocallyPathConnectedSpace (P.part s) := by
    cases s
    exacts [⟨P.isCompact_rMinus,
      (P.isTopologicalManifoldWithBoundary_rMinus).1.locallyPathConnectedSpace⟩,
      ⟨P.isCompact_rPlus,
      (P.isTopologicalManifoldWithBoundary_rPlus).1.locallyPathConnectedSpace⟩]
  have hcA : closure L ⊆ P.part s :=
    hA.isClosed.closure_subset_iff.2 (hL.subset.trans sdiff_subset)
  refine ⟨hcA, fun z hz hzC => ?_, fun z hz => ?_⟩
  · obtain ⟨y, hy⟩ := hL.nonempty
    exact hL.subset_of_inter (hL.isPreconnected.subset_closure (subset_insert z L)
      (insert_subset hz subset_closure)) (insert_subset ⟨hcA hz, hzC⟩ hL.subset)
      (mem_insert_of_mem z hy) hy (mem_insert z L)
  · have : LocallyConnectedSpace ↥(P.part s \ C) := by
      have hi : IsOpenEmbedding (Set.inclusion (sdiff_subset : P.part s \ C ⊆ P.part s)) :=
        ⟨IsEmbedding.inclusion _, by
          rw [range_inclusion]
          convert hC.isOpen_compl.preimage (continuous_subtype_val (p := (· ∈ P.part s))) using 1
          ext z
          exact ⟨fun h => h.2, fun h => ⟨z.2, h⟩⟩⟩
      exact hi.locallyConnectedSpace
    obtain ⟨O, hO, hzO, hsub⟩ := mem_nhdsWithin.1
      (connectedComponentIn_mem_nhdsWithin (mem_connectedComponentIn (hL.subset hz)))
    rw [← hL.eq_component z hz] at hsub
    exact mem_nhdsWithin.2 ⟨O ∩ Cᶜ, hO.inter hC.isOpen_compl, ⟨hzO, (hL.subset hz).2⟩,
      fun u hu => hsub ⟨hu.1.1, hu.2, hu.1.2⟩⟩

/-- The side of a part. -/
private def sideIcc (s : Bool) (r : ℝ) : Set ℝ := cond s (Icc 0 r) (Icc (-r) 0)

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
private theorem mem_sideIcc {r t : ℝ} :
    t ∈ sideIcc s r ↔ 0 ≤ sideSign s * t ∧ |t| ≤ r := by
  cases s <;> simp only [sideIcc, cond, sideSign, mem_Icc]
  · refine ⟨fun h => ⟨by linarith [h.2], by rw [abs_of_nonpos h.2]; linarith [h.1]⟩,
      fun h => ⟨by linarith [(abs_le.1 h.2).1], by linarith [h.1]⟩⟩
  · refine ⟨fun h => ⟨by linarith [h.1], by rw [abs_of_nonneg h.1]; exact h.2⟩,
      fun h => ⟨by linarith [h.1], (abs_le.1 h.2).2⟩⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
private theorem isPreconnected_sideIcc (r : ℝ) : IsPreconnected (sideIcc s r) := by
  cases s <;> exact isPreconnected_Icc

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
private theorem sideIcc_subset {r : ℝ} (hr : r ≤ δ) : sideIcc s r ⊆ Icc (-δ) δ := fun _ ht =>
  abs_le.1 ((mem_sideIcc.1 ht).2.trans hr)

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
private theorem IsBandChart.image_subset_part (h : P.IsBandChart δ e) {C : Set N}
    (hC : C ⊆ P.sutures) {J : Set ℝ} (hJ : J ⊆ sideIcc s δ) : e '' C ×ˢ J ⊆ P.part s := by
  rintro _ ⟨⟨v, u⟩, ⟨hv, hu⟩, rfl⟩
  refine mem_part_iff.2 ⟨h.mem_edge (hC hv) (sideIcc_subset le_rfl (hJ hu)), ?_⟩
  rw [h.sign v (hC hv) u (sideIcc_subset le_rfl (hJ hu))]
  exact (mem_sideIcc.1 (hJ hu)).1

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
private theorem IsBandChart.exists_eq_part (h : P.IsBandChart δ e) (hy : y ∈ P.part s)
    (hs : |P.sign y| ≤ δ) :
    ∃ w ∈ P.sutures, y = e (w, P.sign y) ∧ P.sign y ∈ sideIcc s δ := by
  obtain ⟨w, hw, he⟩ := h.exists_eq (part_subset_edge s hy) hs
  exact ⟨w, hw, he, mem_sideIcc.2 ⟨(mem_part_iff.1 hy).2, hs⟩⟩

omit [SigmaCompactSpace N] in
/-- A leaf stays away from the bands of crossed sutures. -/
private theorem IsOuterLeaf.notMem_of_crossed (hL : IsOuterLeaf P φ δ s L)
    (h : P.IsBanded δ o e φ) (hφ : P.IsSheet φ) (hy : y ∈ P.sutures)
    (hc : ∃ z ∈ connectedComponentIn P.sutures y, φ z = 1) {t : ℝ} (ht : t ∈ sideIcc s δ) :
    e (y, t) ∉ L ∧ (|t| < δ → e (y, t) ∉ closure L) := by
  have hδ := h.pos
  have hyf : y ∉ P.filled := fun hf => let ⟨z, hz, hz1⟩ := hc
    hφ.ne_one_of_component hf z hz hz1
  have hyC := mem_connectedComponentIn hy
  have key : ∀ v ∈ connectedComponentIn P.sutures y, ∀ u ∈ sideIcc s δ, e (v, u) ∉ L := by
    intro v hv u hu hvL
    have hvs := connectedComponentIn_subset _ _ hv
    have hvf : v ∉ P.filled := fun hf => hyf (mem_filled_of_component hy hv hf)
    obtain ⟨a, b, hab⟩ : ∃ a b, Icc a b = sideIcc s δ := by
      cases s
      exacts [⟨-δ, 0, rfl⟩, ⟨0, δ, rfl⟩]
    have h0 : (0 : ℝ) ∈ Icc a b := hab ▸ mem_sideIcc.2 ⟨by simp, by simp [hδ.le]⟩
    have hI : Icc a b ⊆ Icc (-δ) δ := hab ▸ sideIcc_subset le_rfl
    obtain ⟨Q, hQ, hvQ, hQs, hQv, hQt⟩ := h.exists_level hφ hy hc hv
      (hI (left_mem_Icc.2 (h0.1.trans h0.2))).1 (hI (right_mem_Icc.2 (h0.1.trans h0.2))).2
      (hab.symm ▸ hu)
    have hne : φ (e (v, u)) ≠ 1 := fun h1 => (hL.subset hvL).2
      ⟨⟨h.chart.mem_edge hvs (sideIcc_subset le_rfl hu), h1⟩, fun hB => hvf
        ((h.chart.mem_filledBand_iff hδ.le hvs (sideIcc_subset le_rfl hu)).1 hB)⟩
    have hQA : Q ⊆ P.part s \ P.outerRim φ δ := fun q hq =>
      ⟨h.chart.image_subset_part (connectedComponentIn_subset _ _) hab.subset (hQs hq),
        fun hqC => hne ((hQv q hq).symm.trans hqC.1.2)⟩
    obtain ⟨q, hq, hq0⟩ := hQt 0 h0
    have hqL := hL.subset_of_inter hQ hQA hvQ hvL hq
    obtain ⟨⟨r, u'⟩, ⟨hr, hu'⟩, rfl⟩ := hQs hq
    have hrs := connectedComponentIn_subset _ _ hr
    rw [h.chart.sign r hrs u' (hI hu')] at hq0
    subst hq0
    rw [h.chart.zero r hrs] at hqL
    exact disjoint_left.1 hL.disjoint (subset_closure hqL) ⟨hrs, fun hf => hyf
      (mem_filled_of_component hy hr hf)⟩
  refine ⟨key y hyC t ht, fun htδ hcl => ?_⟩
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [h.chart.zero y hy] at hcl
    exact disjoint_left.1 hL.disjoint hcl ⟨hy, hyf⟩
  have hpos : 0 < sideSign s * t := (mem_sideIcc.1 ht).1.lt_of_ne' (mul_ne_zero
    (by cases s <;> simp [sideSign]) ht0)
  obtain ⟨O, hO, hyO, hOs⟩ := mem_nhdsWithin.1 (h.chart.image_mem_nhdsWithin_edge hy htδ
    ((isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds
      (show (0 : ℝ) < sideSign s * t from hpos)))
  obtain ⟨v, hvO, hvL⟩ := mem_closure_iff.1 hcl O hO hyO
  obtain ⟨⟨q, u⟩, ⟨hq, hu, huI⟩, rfl⟩ := hOs ⟨hvO, part_subset_edge s (hL.subset hvL).1⟩
  exact key q hq u (mem_sideIcc.2 ⟨le_of_lt hu, abs_le.2 huI⟩) hvL

/-- The outer rim in the closure of a leaf is off the bands or close to the sutures. -/
private theorem IsOuterLeaf.le_abs_sign (hL : IsOuterLeaf P φ δ s L) (h : P.IsBanded δ o e φ)
    (hφ : P.IsSheet φ) (hy : y ∈ closure L) (hyC : y ∈ P.outerRim φ δ)
    (hys : δ / 4 ≤ |P.sign y|) : δ ≤ |P.sign y| := by
  by_contra! hlt
  obtain ⟨w, hw, hye, ht⟩ := h.chart.exists_eq_part
    ((hL.facts (h.isClosed_outerRim hφ).1).1 hy) hlt.le
  by_cases hc : ∃ z ∈ connectedComponentIn P.sutures w, φ z = 1
  · exact (hL.notMem_of_crossed h hφ hw hc ht).2 hlt (hye ▸ hy)
  · push Not at hc
    obtain ⟨U, -, -, -, -, -, hint, hUe⟩ := h.band w hw
    have h1 := h.apply_of_missed hw hc hUe (mem_connectedComponentIn hw)
      (sideIcc_subset le_rfl ht)
    rw [← hye, hyC.1.2] at h1
    exact exp_ne_one (hint _ (sideIcc_subset le_rfl ht) hys) (Subtype.ext h1.symm)

omit [SigmaCompactSpace N] in
/-- A leaf inside the bands is an annulus between two circles of one band, of both signs. -/
private theorem IsOuterLeaf.of_inside (hL : IsOuterLeaf P φ δ s L) (h : P.IsBanded δ o e φ)
    (hφ : P.IsSheet φ) (hin : ∀ y ∈ L, |P.sign y| < δ / 4) :
    eulerCharacteristic (closure L) = 0 ∧ P.filled ∩ closure L = ∅ ∧
      (∃ a ∈ P.outerRim φ δ ∩ closure L, ∃ᶠ y in 𝓝[L] a, 0 < (φ y).im) ∧
      ∃ b ∈ P.outerRim φ δ ∩ closure L, ∃ᶠ y in 𝓝[L] b, (φ y).im < 0 := by
  have hδ := h.pos
  obtain ⟨p, hpL⟩ := hL.nonempty
  obtain ⟨w, hw, hpe, ht₀⟩ := h.chart.exists_eq_part (hL.subset hpL).1 (by linarith [hin p hpL])
  set t₀ := P.sign p
  set C := connectedComponentIn P.sutures w
  have hwC : w ∈ C := mem_connectedComponentIn hw
  have hCs : C ⊆ P.sutures := connectedComponentIn_subset _ _
  have hm : ∀ z ∈ C, φ z ≠ 1 := by
    by_contra hc
    push Not at hc
    exact (hL.notMem_of_crossed h hφ hw hc ht₀).1 (hpe ▸ hpL)
  have hband : L ⊆ e '' C ×ˢ Icc (-δ) δ := by
    rw [← h.chart.component_band hδ.le hw]
    have hpB : p ∈ connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ δ} w := by
      rw [h.chart.component_band hδ.le hw]
      exact ⟨(w, t₀), ⟨hwC, sideIcc_subset le_rfl ht₀⟩, hpe.symm⟩
    rw [connectedComponentIn_eq hpB]
    exact hL.isPreconnected.subset_connectedComponentIn hpL fun v hv =>
      ⟨part_subset_edge s (hL.subset hv).1, by linarith [hin v hv]⟩
  have hband' : closure L ⊆ e '' C ×ˢ Icc (-δ) δ :=
    (h.chart.isCompact_image hCs subset_rfl (P.isCompact_sutures.of_isClosed_subset
      (isClosed_of_closure_subset (isPreconnected_connectedComponentIn.closure
        |>.subset_connectedComponentIn (subset_closure hwC)
          (P.isCompact_sutures.isClosed.closure_subset_iff.2 hCs))) hCs)
      isCompact_Icc).isClosed.closure_subset_iff.2 hband
  have hwf : w ∉ P.filled := fun hf => by
    obtain ⟨v, hv, hvC⟩ := hL.meets
    obtain ⟨⟨q, u⟩, ⟨hq, hu⟩, rfl⟩ := hband' hv
    exact hvC.2 ((h.chart.mem_filledBand_iff hδ.le (hCs hq) hu).2 (P.filled_components w hf hq))
  have hCf : ∀ q ∈ C, q ∉ P.filled := fun q hq hf => hwf (mem_filled_of_component hw hq hf)
  obtain ⟨U, hU, hUm, hU0, -, -, hint, hUe⟩ := h.band w hw
  set H : Set ℝ := {u | u ∈ Icc (-δ) δ ∧ Circle.exp (π + 2 * π * U u) = 1}
  have hH : IsClosed H := by
    have hg : ContinuousOn (fun u => Circle.exp (π + 2 * π * U u)) (Icc (-δ) δ) :=
      Circle.exp.continuous.comp_continuousOn
        (continuousOn_const.add (continuousOn_const.mul hU))
    exact hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hHiff : ∀ q ∈ C, ∀ u ∈ Icc (-δ) δ, e (q, u) ∈ P.outerRim φ δ ↔ u ∈ H := fun q hq u hu => by
    have hval := h.apply_of_missed hw hm hUe hq hu
    refine ⟨fun hC => ⟨hu, Subtype.ext (hval.symm.trans hC.1.2)⟩, fun hu' =>
      ⟨⟨h.chart.mem_edge (hCs hq) hu, by rw [hval, hu'.2, Circle.coe_one]⟩, fun hB =>
        hCf q hq ((h.chart.mem_filledBand_iff hδ.le (hCs hq) hu).1 hB)⟩⟩
  -- the leaf holds the band over the intervals about its point that miss the rim
  have hjoin : ∀ J, IsPreconnected J → t₀ ∈ J → J ⊆ sideIcc s δ → Disjoint J H →
      e '' C ×ˢ J ⊆ L := fun J hJ ht hJs hJH => by
    refine hL.subset_of_inter (h.chart.isPreconnected_image hCs
      (hJs.trans (sideIcc_subset le_rfl)) isPreconnected_connectedComponentIn hJ)
      (fun v hv => ⟨h.chart.image_subset_part hCs hJs hv, ?_⟩) ⟨(w, t₀), ⟨hwC, ht⟩, rfl⟩
      (hpe ▸ hpL)
    obtain ⟨⟨q, u⟩, ⟨hq, hu⟩, rfl⟩ := hv
    exact fun hC => disjoint_left.1 hJH hu
      ((hHiff q hq u (sideIcc_subset le_rfl (hJs hu))).1 hC)
  obtain ⟨a, b, hab⟩ : ∃ a b, Icc a b = sideIcc s (δ / 4) := by
    cases s
    exacts [⟨-(δ / 4), 0, rfl⟩, ⟨0, δ / 4, rfl⟩]
  have hab' : Icc a b ⊆ sideIcc s δ := hab.subset.trans fun u hu =>
    mem_sideIcc.2 ⟨(mem_sideIcc.1 hu).1, by linarith [(mem_sideIcc.1 hu).2]⟩
  have hIδ : Icc a b ⊆ Icc (-δ) δ := hab'.trans (sideIcc_subset le_rfl)
  have hta : t₀ ∈ Icc a b := hab.symm ▸ mem_sideIcc.2 ⟨(mem_sideIcc.1 ht₀).1, (hin p hpL).le⟩
  have ha' : a ∈ Icc a b := left_mem_Icc.2 (hta.1.trans hta.2)
  have hb' : b ∈ Icc a b := right_mem_Icc.2 (hta.1.trans hta.2)
  have hend : ∀ u, u = a ∨ u = b → u = 0 ∨ |u| = δ / 4 := fun u hu => by
    cases s <;> rw [sideIcc, cond] at hab <;>
      obtain ⟨rfl, rfl⟩ := (Icc_eq_Icc_iff (hta.1.trans hta.2)).1 hab <;>
      rcases hu with rfl | rfl <;> simp [abs_of_nonneg (show (0 : ℝ) ≤ δ / 4 by linarith)]
  have hbad : ∀ u, u = a ∨ u = b → u ∈ Icc a b → Disjoint (uIcc u t₀) H → False := by
    intro u hu huI hd
    have hsubJ : uIcc u t₀ ⊆ sideIcc s δ := (uIcc_subset_Icc huI hta).trans hab'
    have hmem : e (w, u) ∈ L :=
      hjoin _ isPreconnected_uIcc right_mem_uIcc hsubJ hd ⟨(w, u), ⟨hwC, left_mem_uIcc⟩, rfl⟩
    rcases hend u hu with h0 | h0
    · rw [h0, h.chart.zero w hw] at hmem
      exact disjoint_left.1 hL.disjoint (subset_closure hmem) ⟨hw, hwf⟩
    · have := hin _ hmem
      rw [h.chart.sign w hw u (hIδ huI), h0] at this
      exact this.false
  -- the nearest circles on both sides
  have hlo : (H ∩ Icc a t₀).Nonempty := by
    by_contra hne
    refine hbad a (Or.inl rfl) ha' ?_
    rw [uIcc_of_le hta.1]
    exact (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hne)).symm
  have hhi : (H ∩ Icc t₀ b).Nonempty := by
    by_contra hne
    refine hbad b (Or.inr rfl) hb' ?_
    rw [uIcc_of_ge hta.2]
    exact (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hne)).symm
  obtain ⟨r₁, ⟨hr₁H, hr₁⟩, hr₁max⟩ := (isCompact_Icc.inter_left hH).exists_isGreatest hlo
  obtain ⟨r₂, ⟨hr₂H, hr₂⟩, hr₂min⟩ := (isCompact_Icc.inter_left hH).exists_isLeast hhi
  have hpH : t₀ ∉ H := fun hH' => (hL.subset hpL).2
    (hpe ▸ (hHiff w hwC t₀ (sideIcc_subset le_rfl ht₀)).2 hH')
  have h1 : r₁ < t₀ := hr₁.2.lt_of_ne fun he => hpH (he ▸ hr₁H)
  have h2 : t₀ < r₂ := hr₂.1.lt_of_ne fun he => hpH (he.symm ▸ hr₂H)
  have hJ : Icc r₁ r₂ ⊆ Icc a b := Icc_subset_Icc hr₁.1 hr₂.2
  have hJH : Disjoint (Ioo r₁ r₂) H := disjoint_left.2 fun u hu huH => by
    rcases le_total u t₀ with hle | hle
    · exact hu.1.not_ge (hr₁max ⟨huH, hr₁.1.trans hu.1.le, hle⟩)
    · exact hu.2.not_ge (hr₂min ⟨huH, hle, hu.2.le.trans hr₂.2⟩)
  have hM : e '' C ×ˢ Ioo r₁ r₂ ⊆ L :=
    hjoin _ isPreconnected_Ioo ⟨h1, h2⟩ (Ioo_subset_Icc_self.trans (hJ.trans hab')) hJH
  have hLM : L ⊆ e '' C ×ˢ Ioo r₁ r₂ := by
    intro v hv
    have hord := (hL.isPreconnected.image P.sign P.continuous_sign.continuousOn).ordConnected
    have hnot : ∀ r ∈ H, r ∉ P.sign '' L := fun r hr ⟨v', hv', hve⟩ => by
      obtain ⟨⟨q, u⟩, ⟨hq, hu⟩, rfl⟩ := hband hv'
      rw [h.chart.sign q (hCs hq) u hu] at hve
      exact (hL.subset hv').2 ((hHiff q hq u hu).2 (hve.symm ▸ hr))
    obtain ⟨⟨q, u⟩, ⟨hq, hu⟩, rfl⟩ := hband hv
    refine ⟨(q, u), ⟨hq, ?_, ?_⟩, rfl⟩ <;> by_contra! hle
    · exact hnot r₁ hr₁H (hord.out (mem_image_of_mem _ hv) (mem_image_of_mem _ hpL)
        ⟨by rw [h.chart.sign q (hCs hq) u hu]; exact hle, h1.le⟩)
    · exact hnot r₂ hr₂H (hord.out (mem_image_of_mem _ hpL) (mem_image_of_mem _ hv)
        ⟨h2.le, by rw [h.chart.sign q (hCs hq) u hu]; exact hle⟩)
  have hLeq : L = e '' C ×ˢ Ioo r₁ r₂ := hLM.antisymm hM
  have hJδ : Icc r₁ r₂ ⊆ Icc (-δ) δ := hJ.trans hIδ
  have hCc : IsCompact C :=
    P.isCompact_sutures.of_isClosed_subset (isClosed_of_closure_subset
      ((isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn
        (subset_closure hwC) (P.isCompact_sutures.isClosed.closure_subset_iff.2 hCs))) hCs
  have hcl : closure L = e '' C ×ˢ Icc r₁ r₂ := by
    refine (((h.chart.isCompact_image hCs hJδ hCc isCompact_Icc).isClosed.closure_subset_iff).2
      (hLeq.subset.trans (image_mono (prod_mono subset_rfl Ioo_subset_Icc_self)))).antisymm ?_
    rw [hLeq]
    rintro _ ⟨v, hv, rfl⟩
    refine (h.chart.continuousOn v ⟨hCs hv.1, hJδ hv.2⟩ |>.mono
      (prod_mono hCs (Ioo_subset_Icc_self.trans hJδ))).mem_closure_image ?_
    rw [closure_prod_eq, closure_Ioo (h1.trans h2).ne]
    exact ⟨subset_closure hv.1, hv.2⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨k⟩ := P.nonempty_homeomorph_circle_of_mem_sutures hw
    obtain ⟨k'⟩ := exists_homeomorph_image (hCc.prod isCompact_Icc)
      (h.chart.continuousOn.mono (prod_mono hCs hJδ))
      (h.chart.bijOn.injOn.mono (prod_mono hCs hJδ))
    have := (convex_Icc r₁ r₂).contractibleSpace (nonempty_Icc.2 (h1.trans h2).le)
    rw [hcl]
    exact ((hasEulerChar_circle.prod_contractible.of_homeomorph
      ((k.symm.prodCongr (Homeomorph.refl _)).trans (Homeomorph.Set.prod _ _).symm)).of_homeomorph
        k').eulerCharacteristic_eq
  · refine eq_empty_of_forall_notMem fun v ⟨hvf, hv⟩ => ?_
    rw [hcl] at hv
    obtain ⟨⟨q, u⟩, ⟨hq, hu⟩, rfl⟩ := hv
    have h0 := (P.filled_subset hvf).2
    rw [h.chart.sign q (hCs hq) u (hJδ hu)] at h0
    rw [h0, h.chart.zero q (hCs hq)] at hvf
    exact hCf q hq hvf
  · -- the two signs
    have hside : ∀ r, r = r₁ ∨ r = r₂ → ∀ σ : ℝ, (r = r₁ → σ = 1) → (r = r₂ → σ = -1) →
        e (w, r) ∈ P.outerRim φ δ ∩ closure L ∧ ∃ᶠ v in 𝓝[L] e (w, r), 0 < σ * (φ v).im := by
      intro r hr σ hσ₁ hσ₂
      have hrH : r ∈ H := by rcases hr with rfl | rfl <;> assumption
      have hrJ : r ∈ Icc r₁ r₂ := by
        rcases hr with rfl | rfl
        exacts [left_mem_Icc.2 (h1.trans h2).le, right_mem_Icc.2 (h1.trans h2).le]
      refine ⟨⟨(hHiff w hwC r (hJδ hrJ)).2 hrH, hcl ▸ ⟨(w, r), ⟨hwC, hrJ⟩, rfl⟩⟩, ?_⟩
      have hpath : Tendsto (fun u => e (w, u)) (𝓝[Ioo r₁ r₂] r) (𝓝[L] e (w, r)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · exact ((h.chart.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
            fun u hu => ⟨hw, hu⟩) r (hJδ hrJ)).mono (Ioo_subset_Icc_self.trans hJδ)
        · exact eventually_nhdsWithin_of_forall fun u hu => hM ⟨(w, u), ⟨hwC, hu⟩, rfl⟩
      have : (𝓝[Ioo r₁ r₂] r).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (h1.trans h2).ne]
        exact hrJ
      refine hpath.frequently (Eventually.frequently ?_)
      obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 hrH.2
      filter_upwards [self_mem_nhdsWithin, ((hU r (hJδ hrJ)).mono
        (Ioo_subset_Icc_self.trans hJδ)).eventually (Metric.ball_mem_nhds (U r) one_half_pos)]
        with u hu hnear
      have huI : u ∈ Icc (-δ) δ := hJδ (Ioo_subset_Icc_self hu)
      rw [h.apply_of_missed hw hm hUe hwC huI, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      set d := U u - U r
      have hd : |d| < 1 / 2 := hnear
      have hd0 : d ≠ 0 := fun h0 => disjoint_left.1 hJH hu ⟨huI, by
        rw [sub_eq_zero.1 h0]; exact hrH.2⟩
      rw [show π + 2 * π * U u = 2 * π * d + n * (2 * π) by simp only [d]; linarith,
        Real.sin_add_int_mul_two_pi]
      obtain ⟨hd1, hd2⟩ := abs_lt.1 hd
      have hπ := Real.pi_pos
      rcases hr with rfl | rfl
      · have hpos : 0 < d := (sub_nonneg.2 (hUm (hJδ hrJ) huI hu.1.le)).lt_of_ne hd0.symm
        rw [hσ₁ rfl, one_mul]
        exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
      · have hneg : d < 0 := (sub_nonpos.2 (hUm huI (hJδ hrJ) hu.2.le)).lt_of_ne hd0
        rw [hσ₂ rfl, neg_one_mul, neg_pos]
        exact Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith)
    refine ⟨⟨e (w, r₁), ?_⟩, e (w, r₂), ?_⟩
    · obtain ⟨hm1, hf1⟩ := hside r₁ (Or.inl rfl) 1 (fun _ => rfl)
        fun he => absurd he (h1.trans h2).ne
      exact ⟨hm1, by simpa using hf1⟩
    · obtain ⟨hm1, hf1⟩ := hside r₂ (Or.inr rfl) (-1) (fun he => absurd he.symm (h1.trans h2).ne)
        fun _ => rfl
      exact ⟨hm1, by simpa using hf1⟩

/-- A leaf with border off the bands touches the outer rim from both signs. -/
private theorem IsOuterLeaf.exists_signs (hL : IsOuterLeaf P φ δ s L) (h : P.IsBanded δ o e φ)
    (hφ : P.IsSheet φ)
    (hne : (closure (L ∩ {y | y ∈ P.edge ∧ δ / 4 ≤ |P.sign y|}) \ L).Nonempty) :
    (∃ a ∈ P.outerRim φ δ ∩ closure L, ∃ᶠ y in 𝓝[L] a, 0 < (φ y).im) ∧
      ∃ b ∈ P.outerRim φ δ ∩ closure L, ∃ᶠ y in 𝓝[L] b, (φ y).im < 0 := by
  have hδ := h.pos
  obtain ⟨hC, hCo⟩ := h.isClosed_outerRim hφ
  obtain ⟨hcA, hLout, hLn⟩ := hL.facts hC
  set X := {y | y ∈ P.edge ∧ δ / 4 ≤ |P.sign y|}
  set W := L ∩ X
  have hXc : IsClosed X := P.isCompact_edge.isClosed.inter
    (isClosed_le continuous_const P.continuous_sign.abs)
  suffices key : ∀ a : ℝ, a = 1 ∨ a = -1 →
      ∃ v ∈ P.outerRim φ δ ∩ closure L, ∃ᶠ y in 𝓝[L] v, 0 < a * (φ y).im by
    refine ⟨by simpa using key 1 (Or.inl rfl), ?_⟩
    obtain ⟨b, hb, hfreq⟩ := key (-1) (Or.inr rfl)
    exact ⟨b, hb, hfreq.mono fun y hy => by linarith⟩
  intro a ha
  have ha0 : a ≠ 0 := by rcases ha with rfl | rfl <;> norm_num
  by_contra hnone
  push Not at hnone
  have hfr : ∀ v ∈ closure W \ W, v ∈ P.outerRim φ δ ∩ closure L ∧ v ∈ X := fun v hv => by
    have hvX := hXc.closure_subset_iff.2 inter_subset_right hv.1
    have hvL := closure_mono inter_subset_left hv.1
    exact ⟨⟨by_contra fun hn => hv.2 ⟨hLout v hvL hn, hvX⟩, hvL⟩, hvX⟩
  refine h.cleared W inter_subset_right (-a) (fun v hv => ?_) ?_
    (fun v hv => by
      obtain ⟨⟨hvC, hvL⟩, hvX⟩ := hfr v hv
      linarith [hL.le_abs_sign h hφ hvL hvC hvX.2]) fun v hv => ?_
  · have hA : P.part s ∈ 𝓝[X] v := by
      have hne0 : sideSign s * P.sign v ≠ 0 := mul_ne_zero (by cases s <;> simp [sideSign])
        fun h0 => by
          have := hv.2.2
          rw [h0, abs_zero] at this
          linarith
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const
        (continuous_const.mul P.continuous_sign)).mem_nhds
          ((mem_part_iff.1 (hL.subset hv.1).1).2.lt_of_ne' hne0))] with u hu hu'
      exact mem_part_iff.2 ⟨hu.1, le_of_lt hu'⟩
    exact inter_mem (nhdsWithin_le_of_mem hA (hLn v hv.1)) self_mem_nhdsWithin
  · obtain ⟨v, hv, hvL⟩ := hne
    exact ⟨v, hv, fun h' => hvL h'.1⟩
  · obtain ⟨⟨hvC, hvL⟩, hvX⟩ := hfr v hv
    have hvd := hL.le_abs_sign h hφ hvL hvC hvX.2
    have hv0 : 0 < sideSign s * P.sign v := (mem_part_iff.1 (hcA hvL)).2.lt_of_ne' (mul_ne_zero
      (by cases s <;> simp [sideSign]) fun h0 => by rw [h0, abs_zero] at hvd; linarith)
    have hO : (P.rim φ \ P.outerRim φ δ)ᶜ ∩ {u | 0 < sideSign s * P.sign u} ∈ 𝓝 v :=
      (hCo.isOpen_compl.inter (isOpen_lt continuous_const
        (continuous_const.mul P.continuous_sign))).mem_nhds ⟨fun h' => h'.2 hvC, hv0⟩
    obtain ⟨W₀, hW₀, hvW, hWO, hreal, hhalf⟩ := hφ.exists_halves hvC.1 hO
    have him0 : ∀ u ∈ W₀, u ∈ P.edge → (φ u).im = 0 → u ∈ P.outerRim φ δ := fun u hu huE hu0 =>
      by_contra fun hn => (hWO hu).1 ⟨⟨huE, hreal u hu huE hu0⟩, hn⟩
    have hH : ∀ b : ℝ, b ≠ 0 →
        {u | u ∈ W₀ ∧ u ∈ P.edge ∧ 0 < b * (φ u).im} ⊆ L ∨
          Disjoint {u | u ∈ W₀ ∧ u ∈ P.edge ∧ 0 < b * (φ u).im} L := fun b hb => by
      by_cases hmeet : ∃ u, u ∈ {u | u ∈ W₀ ∧ u ∈ P.edge ∧ 0 < b * (φ u).im} ∧ u ∈ L
      · obtain ⟨u, hu, huL⟩ := hmeet
        refine Or.inl (hL.subset_of_inter (hhalf b hb).1 (fun u' hu' => ⟨mem_part_iff.2
          ⟨hu'.2.1, le_of_lt (hWO hu'.1).2⟩, fun hC' => ?_⟩) hu huL)
        have h1 := hu'.2.2
        rw [hC'.1.2, Complex.one_im, mul_zero] at h1
        exact h1.false
      · exact Or.inr (disjoint_left.2 fun u hu huL => hmeet ⟨u, hu, huL⟩)
    -- the side of sign `a` is outside
    have hpos : Disjoint {u | u ∈ W₀ ∧ u ∈ P.edge ∧ 0 < a * (φ u).im} L := by
      refine (hH a ha0).resolve_left fun hsub => ?_
      have hcl := (hhalf a ha0).2 v hvW (part_subset_edge s (hcA hvL))
        (by rw [hvC.1.2, Complex.one_im, mul_zero])
      have : (𝓝[{u | u ∈ W₀ ∧ u ∈ P.edge ∧ 0 < a * (φ u).im}] v).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.1 hcl
      refine absurd (hnone v ⟨hvC, hvL⟩) ?_
      exact fun hev => (((eventually_mem_nhdsWithin.mono fun u hu => hu.2.2).and
        (hev.filter_mono (nhdsWithin_mono _ hsub))).exists).elim fun u hu => hu.1.not_ge hu.2
    have hneg : {u | u ∈ W₀ ∧ u ∈ P.edge ∧ 0 < -a * (φ u).im} ⊆ L := by
      refine (hH (-a) (neg_ne_zero.2 ha0)).resolve_right fun hd => ?_
      obtain ⟨u, huW, huL⟩ := mem_closure_iff.1 hvL W₀ hW₀ hvW
      have huE := part_subset_edge s (hL.subset huL).1
      rcases lt_trichotomy (a * (φ u).im) 0 with hlt | heq | hgt
      · exact disjoint_left.1 hd ⟨huW, huE, by linarith⟩ huL
      · exact (hL.subset huL).2 (him0 u huW huE ((mul_eq_zero.1 heq).resolve_left ha0))
      · exact disjoint_left.1 hpos ⟨huW, huE, hgt⟩ huL
    refine ⟨hvC.1.2, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hW₀.mem_nhds hvW)]
      with u huX huW
    refine ⟨fun hu => ?_, fun hu => ⟨hneg ⟨huW, huX.1, hu⟩, huX⟩⟩
    rcases lt_trichotomy (a * (φ u).im) 0 with hlt | heq | hgt
    · linarith
    · exact absurd (him0 u huW huX.1 ((mul_eq_zero.1 heq).resolve_left ha0)) (hL.subset hu.1).2
    · exact absurd hu.1 (disjoint_left.1 hpos ⟨huW, huX.1, hgt⟩)

/-- A leaf without border off the bands is a part less collars of its sutures, and caps to no disc
or annulus. -/
private theorem IsOuterLeaf.of_whole (hN : IsOrientableManifold 3 N)
    (hL : IsOuterLeaf P φ δ s L) (h : P.IsBanded δ o e φ) (hφ : P.IsSheet φ)
    (hoa : P.SidesAway o)
    (hX : (L ∩ {y | y ∈ P.edge ∧ δ / 4 ≤ |P.sign y|}).Nonempty)
    (hfr : closure (L ∩ {y | y ∈ P.edge ∧ δ / 4 ≤ |P.sign y|}) \ L = ∅) :
    eulerCharacteristic (closure L) +
      (connectedComponentIn P.filled '' (P.filled ∩ closure L)).ncard < 0 := by
  have hδ := h.pos
  have hδ1 := h.le_one
  obtain ⟨hC, -⟩ := h.isClosed_outerRim hφ
  obtain ⟨hcA, hLout, hLn⟩ := hL.facts hC
  set σ := sideSign s
  have hσσ : σ * σ = 1 := by cases s <;> simp [σ, sideSign]
  have hσ0 : σ ≠ 0 := fun h0 => by rw [h0, zero_mul] at hσσ; exact zero_ne_one hσσ
  set X := {y | y ∈ P.edge ∧ δ / 4 ≤ |P.sign y|}
  set W := L ∩ X
  set q := σ * (δ / 4)
  have hqS : q ∈ sideIcc s δ := mem_sideIcc.2 ⟨by rw [← mul_assoc, hσσ, one_mul]; linarith, by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < δ / 4 by linarith)]
    cases s <;> simp [σ, sideSign] <;> linarith⟩
  have hqI := sideIcc_subset le_rfl hqS
  have hqabs : |q| = δ / 4 := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < δ / 4 by linarith)]
    cases s <;> simp [σ, sideSign]
  have h0S : (0 : ℝ) ∈ sideIcc s δ := mem_sideIcc.2 ⟨by simp, by simp [hδ.le]⟩
  have hqX : ∀ w ∈ P.sutures, e (w, q) ∈ X := fun w hw => ⟨h.chart.mem_edge hw hqI, by
    rw [h.chart.sign w hw q hqI, hqabs]⟩
  have hWc : IsClosed W := isClosed_of_closure_subset fun v hv => ⟨by_contra fun hn =>
    hfr.subset ⟨hv, hn⟩, (P.isCompact_edge.isClosed.inter (isClosed_le continuous_const
      P.continuous_sign.abs)).closure_subset_iff.2 inter_subset_right hv⟩
  obtain ⟨z₀, hz₀⟩ := hX
  have hz₀A := (hL.subset hz₀.1).1
  set K := connectedComponentIn (P.part s) z₀
  have hKA : K ⊆ P.part s := connectedComponentIn_subset _ _
  have hLK : closure L ⊆ K :=
    hL.isPreconnected.closure.subset_connectedComponentIn (subset_closure hz₀.1) hcA
  -- the part is the leaf and collars
  set T := W ∪ e '' (P.sutures ∩ (fun w => e (w, q)) ⁻¹' W) ×ˢ sideIcc s (δ / 4)
  have hq : ContinuousOn (fun w => e (w, q)) P.sutures :=
    h.chart.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun w hw => ⟨hw, hqI⟩
  have hsd : sideIcc s (δ / 4) ⊆ sideIcc s δ := fun u hu =>
    mem_sideIcc.2 ⟨(mem_sideIcc.1 hu).1, by linarith [(mem_sideIcc.1 hu).2]⟩
  have hKT : K ⊆ T := by
    have : PreconnectedSpace K := Subtype.preconnectedSpace isPreconnected_connectedComponentIn
    have hTc : IsClosed T := by
      refine hWc.union (IsCompact.isClosed ?_)
      refine ((P.isCompact_sutures.of_isClosed_subset
        (hq.preimage_isClosed_of_isClosed P.isCompact_sutures.isClosed hWc) inter_subset_left).prod
          (show IsCompact (sideIcc s (δ / 4)) by cases s <;> exact isCompact_Icc)
            ).image_of_continuousOn (h.chart.continuousOn.mono
              (prod_mono inter_subset_left (hsd.trans (sideIcc_subset le_rfl))))
    have hWn : ∀ v ∈ W, ∀ᶠ u in 𝓝[P.part s] v, δ / 4 ≤ |P.sign u| → u ∈ W := fun v hv => by
      filter_upwards [hLn v hv.1, self_mem_nhdsWithin] with u hu huA hus
      exact ⟨hu, part_subset_edge s huA, hus⟩
    have hop : IsOpen (Subtype.val ⁻¹' T : Set K) := isOpen_iff_mem_nhds.2 fun v hv => by
      have htend : Tendsto (Subtype.val : K → N) (𝓝 v) (𝓝[P.part s] v.1) :=
        tendsto_nhdsWithin_iff.2
          ⟨continuous_subtype_val.tendsto v, Eventually.of_forall fun u => hKA u.2⟩
      refine mem_of_superset (htend.eventually
        (show ∀ᶠ u in 𝓝[P.part s] v.1, u ∈ T from ?_)) fun u hu => hu
      by_cases hlt : δ / 4 < |P.sign v.1|
      · have hvW : v.1 ∈ W := by
          rcases hv with hvW | ⟨⟨w, u⟩, ⟨hw, hu⟩, hwu⟩
          · exact hvW
          · rw [← hwu, h.chart.sign w hw.1 u (sideIcc_subset le_rfl (hsd hu))] at hlt
            exact absurd (mem_sideIcc.1 hu).2 (not_le.2 hlt)
        filter_upwards [hWn v.1 hvW, mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const
          P.continuous_sign.abs).mem_nhds hlt)] with u hu hus
        exact Or.inl (hu (le_of_lt hus))
      · push Not at hlt
        obtain ⟨w, hw, hve, ht⟩ := h.chart.exists_eq_part (hKA v.2) (by linarith)
        have hwW : e (w, q) ∈ W := by
          rcases hv with hvW | ⟨⟨w', u⟩, ⟨hw', hu⟩, hwu⟩
          · have h4 : |P.sign v.1| = δ / 4 := le_antisymm hlt hvW.2.2
            have hpq : P.sign v.1 = q := by
              have hnn := (mem_sideIcc.1 ht).1
              cases s <;> simp [σ, q, sideSign] at hnn ⊢
              · rw [abs_of_nonpos hnn] at h4; linarith
              · rw [abs_of_nonneg hnn] at h4; linarith
            rw [← hpq, ← hve]
            exact hvW
          · have := h.chart.bijOn.injOn (mk_mem_prod hw'.1 (sideIcc_subset le_rfl (hsd hu)))
              (mk_mem_prod hw (sideIcc_subset le_rfl ht)) (hwu.trans hve)
            obtain ⟨rfl, -⟩ := Prod.ext_iff.1 this
            exact hw'.2
        -- nearby sutures have their point in the leaf as well
        have hev : ∀ᶠ w' in 𝓝[P.sutures] w, e (w', q) ∈ W := by
          have hlim : Tendsto (fun w' => e (w', q)) (𝓝[P.sutures] w) (𝓝[P.part s] e (w, q)) :=
            tendsto_nhdsWithin_iff.2 ⟨hq w hw, eventually_nhdsWithin_of_forall fun w' hw' =>
              h.chart.image_subset_part subset_rfl subset_rfl ⟨(w', q), ⟨hw', hqS⟩, rfl⟩⟩
          filter_upwards [hlim.eventually (hWn _ hwW), self_mem_nhdsWithin] with w' hw' hws
          exact hw' (hqX w' hws).2
        obtain ⟨O, hO, hwO, hOW⟩ := mem_nhdsWithin.1 hev
        have : Nonempty (N × ℝ) := ⟨(w, 0)⟩
        set D := P.sutures ×ˢ Icc (-δ) δ
        have hg : ContinuousOn (fun u => (invFunOn e D u).1) (e '' D) :=
          continuous_fst.comp_continuousOn (continuousOn_invFunOn
            (P.isCompact_sutures.prod isCompact_Icc) h.chart.continuousOn h.chart.bijOn.injOn)
        have hgv : (invFunOn e D v.1).1 = w := by
          rw [hve, h.chart.bijOn.injOn.leftInvOn_invFunOn
            (mk_mem_prod hw (sideIcc_subset le_rfl ht))]
        have hfst : ∀ᶠ u in 𝓝[e '' D] v.1, (invFunOn e D u).1 ∈ O :=
          (hg v.1 ⟨(w, P.sign v.1), ⟨hw, sideIcc_subset le_rfl ht⟩, hve.symm⟩).eventually
            (show O ∈ 𝓝 (invFunOn e D v.1).1 from hO.mem_nhds (hgv.symm ▸ hwO))
        have hWv : ∀ᶠ u in 𝓝[P.part s] v.1, δ / 4 ≤ |P.sign u| → u ∈ W := by
          by_cases hvW : v.1 ∈ W
          · exact hWn v.1 hvW
          · filter_upwards [mem_nhdsWithin_of_mem_nhds (hWc.isOpen_compl.mem_nhds hvW),
              mem_nhdsWithin_of_mem_nhds ((isOpen_lt P.continuous_sign.abs
                continuous_const).mem_nhds
                (show |P.sign v.1| < δ / 4 from hlt.lt_of_ne fun he => hvW (by
                  have hpq : P.sign v.1 = q := by
                    have hnn := (mem_sideIcc.1 ht).1
                    cases s <;> simp [σ, q, sideSign] at hnn ⊢
                    · rw [abs_of_nonpos hnn] at he; linarith
                    · rw [abs_of_nonneg hnn] at he; linarith
                  rw [hve, hpq]
                  exact hwW)))] with u _ hu hu'
            exact absurd hu' (not_le.2 hu)
        filter_upwards [hWv, mem_nhdsWithin_iff_eventually.1 hfst |> mem_nhdsWithin_of_mem_nhds,
          mem_nhdsWithin_of_mem_nhds ((isOpen_lt P.continuous_sign.abs continuous_const).mem_nhds
            (show |P.sign v.1| < δ by linarith)), self_mem_nhdsWithin] with u hu hu2 hus huA
        by_cases hlu : δ / 4 ≤ |P.sign u|
        · exact Or.inl (hu hlu)
        · obtain ⟨w', hw', hue, hut⟩ := h.chart.exists_eq_part huA (le_of_lt hus)
          have h' := hu2 ⟨(w', P.sign u), ⟨hw', sideIcc_subset le_rfl hut⟩, hue.symm⟩
          rw [hue, h.chart.bijOn.injOn.leftInvOn_invFunOn
            (mk_mem_prod hw' (sideIcc_subset le_rfl hut))] at h'
          refine Or.inr ⟨(w', P.sign u), ⟨⟨hw', hOW ⟨h', hw'⟩⟩,
            mem_sideIcc.2 ⟨(mem_sideIcc.1 hut).1, (not_le.1 hlu).le⟩⟩, hue.symm⟩
    intro v hv
    exact (IsClopen.eq_univ ⟨hTc.preimage continuous_subtype_val, hop⟩
      ⟨⟨z₀, mem_connectedComponentIn hz₀A⟩, Or.inl hz₀⟩).ge (mem_univ (⟨v, hv⟩ : K))
  have hsutK : ∀ w ∈ P.sutures, w ∈ K → e (w, q) ∈ W := fun w hw hwK => by
    rcases hKT hwK with hwW | ⟨⟨w', u⟩, ⟨hw', hu⟩, hwu⟩
    · have := hwW.2.2
      rw [hw.2, abs_zero] at this
      linarith
    · have := h.chart.bijOn.injOn (mk_mem_prod hw'.1 (sideIcc_subset le_rfl (hsd hu)))
        (mk_mem_prod hw (sideIcc_subset le_rfl h0S)) (hwu.trans (h.chart.zero w hw).symm)
      obtain ⟨rfl, -⟩ := Prod.ext_iff.1 this
      exact hw'.2
  have hmiss : ∀ w ∈ P.sutures, w ∈ K → ∀ z ∈ connectedComponentIn P.sutures w, φ z ≠ 1 := by
    intro w hw hwK
    by_contra hc
    push Not at hc
    exact (hL.notMem_of_crossed h hφ hw hc hqS).1 (hsutK w hw hwK).1
  have hbandK : ∀ v ∈ K, |P.sign v| ≤ δ / 4 → ∃ w ∈ P.sutures, w ∈ K ∧
      v = e (w, P.sign v) ∧ P.sign v ∈ sideIcc s (δ / 4) := by
    intro v hv hs'
    obtain ⟨w, hw, hve, hmem⟩ := h.chart.exists_eq_part (hKA hv) (by linarith)
    refine ⟨w, hw, ?_, hve, mem_sideIcc.2 ⟨(mem_sideIcc.1 hmem).1, hs'⟩⟩
    rw [show K = connectedComponentIn (P.part s) v from connectedComponentIn_eq hv]
    exact (h.chart.isPreconnected_image (singleton_subset_iff.2 hw) (sideIcc_subset le_rfl)
      isPreconnected_singleton (isPreconnected_sideIcc δ)).subset_connectedComponentIn
      ⟨(w, P.sign v), ⟨rfl, hmem⟩, hve.symm⟩
      (h.chart.image_subset_part (singleton_subset_iff.2 hw) subset_rfl)
      ⟨(w, 0), ⟨rfl, h0S⟩, h.chart.zero w hw⟩
  -- the height of the collar of each suture
  let G : N → Set ℝ := fun w => {u | u ∈ Icc 0 (δ / 4) ∧
    ∀ w' ∈ connectedComponentIn P.sutures w, e (w', σ * u) ∈ P.outerRim φ δ}
  let r : N → ℝ := fun w => sSup (insert 0 (G w))
  have hGI : ∀ w, insert 0 (G w) ⊆ Icc 0 (δ / 4) := fun w =>
    insert_subset ⟨le_rfl, by linarith⟩ fun u hu => hu.1
  have hrI : ∀ w, r w ∈ Icc 0 (δ / 4) := fun w =>
    ⟨le_csSup (bddAbove_Icc.mono (hGI w)) (mem_insert _ _),
      csSup_le (insert_nonempty _ _) fun u hu => (hGI w hu).2⟩
  have hσu : ∀ u ∈ Icc 0 (δ / 4), σ * u ∈ sideIcc s (δ / 4) := fun u hu => mem_sideIcc.2
    ⟨by rw [← mul_assoc, hσσ, one_mul]; exact hu.1, by
      rw [abs_mul, abs_of_nonneg hu.1]
      cases s <;> simp [σ, sideSign] <;> exact hu.2⟩
  have hu_of : ∀ t ∈ sideIcc s (δ / 4), σ * t ∈ Icc 0 (δ / 4) ∧ σ * (σ * t) = t := fun t ht => by
    refine ⟨⟨(mem_sideIcc.1 ht).1, le_trans ?_ (mem_sideIcc.1 ht).2⟩,
      by rw [← mul_assoc, hσσ, one_mul]⟩
    cases s
    · simp [σ, sideSign, neg_le_abs]
    · simp [σ, sideSign, le_abs_self]
  -- on a missed suture the outer rim depends on the height alone
  have hindep : ∀ w ∈ P.sutures, w ∈ K → ∀ u ∈ Icc 0 (δ / 4),
      e (w, σ * u) ∈ P.outerRim φ δ → u ∈ G w := by
    intro w hw hwK u hu hC'
    refine ⟨hu, fun w' hw' => ?_⟩
    have huI := sideIcc_subset le_rfl (hsd (hσu u hu))
    have hws := connectedComponentIn_subset _ _ hw'
    obtain ⟨U, -, -, -, -, -, -, hUe⟩ := h.band w hw
    refine ⟨⟨h.chart.mem_edge hws huI, ?_⟩, fun hB => hC'.2 ?_⟩
    · rw [h.apply_of_missed hw (hmiss w hw hwK) hUe hw' huI,
        ← h.apply_of_missed hw (hmiss w hw hwK) hUe (mem_connectedComponentIn hw) huI]
      exact hC'.1.2
    · have hf := (h.chart.mem_filledBand_iff hδ.le hws huI).1 hB
      exact (h.chart.mem_filledBand_iff hδ.le hw huI).2 (mem_filled_of_component hw hw' hf)
  have hGc : ∀ w ∈ P.sutures, r w ∈ insert 0 (G w) := fun w hw => by
    have hcl : IsClosed (insert 0 (G w)) := by
      rw [insert_eq]
      refine isClosed_singleton.union ?_
      rw [show G w = Icc 0 (δ / 4) ∩ ⋂ w' ∈ connectedComponentIn P.sutures w,
          (Icc 0 (δ / 4) ∩ (fun u => e (w', σ * u)) ⁻¹' P.outerRim φ δ) from Set.ext fun u =>
        ⟨fun hu => ⟨hu.1, mem_iInter₂.2 fun w' hw' => ⟨hu.1, hu.2 w' hw'⟩⟩,
          fun hu => ⟨hu.1, fun w' hw' => (mem_iInter₂.1 hu.2 w' hw').2⟩⟩]
      exact isClosed_Icc.inter (isClosed_biInter fun w' hw' =>
        (h.chart.continuousOn.comp (continuousOn_const.prodMk (continuousOn_const.mul
          continuousOn_id)) fun u hu => ⟨connectedComponentIn_subset _ _ hw',
            sideIcc_subset le_rfl (hsd (hσu u hu))⟩).preimage_isClosed_of_isClosed isClosed_Icc hC)
    exact hcl.csSup_mem (insert_nonempty _ _) (bddAbove_Icc.mono (hGI w))
  -- above its height the collar is in the leaf, below outside its closure
  have habove : ∀ w ∈ P.sutures, w ∈ K → ∀ u ∈ Icc 0 (δ / 4),
      (r w < u ∨ u = r w ∧ r w ∉ G w) → e (w, σ * u) ∈ L := by
    intro w hw hwK u hu hru
    have hle : r w ≤ u := hru.elim le_of_lt fun h' => h'.1.ge
    have hJ : (σ * ·) '' Icc u (δ / 4) ⊆ sideIcc s δ := by
      rintro _ ⟨v, hv, rfl⟩
      exact hsd (hσu v ⟨hu.1.trans hv.1, hv.2⟩)
    refine hL.subset_of_inter (h.chart.isPreconnected_image (singleton_subset_iff.2 hw)
      (hJ.trans (sideIcc_subset le_rfl)) isPreconnected_singleton
      (isPreconnected_Icc.image _ (continuous_const.mul continuous_id).continuousOn))
      (fun v hv => ⟨h.chart.image_subset_part (singleton_subset_iff.2 hw) hJ hv, ?_⟩)
      ⟨(w, q), ⟨rfl, ⟨δ / 4, ⟨hu.2, le_rfl⟩, rfl⟩⟩, rfl⟩ (hsutK w hw hwK).1
      ⟨(w, σ * u), ⟨rfl, ⟨u, ⟨le_rfl, hu.2⟩, rfl⟩⟩, rfl⟩
    obtain ⟨⟨w', t⟩, ⟨rfl : w' = w, ⟨v, hv, rfl⟩⟩, rfl⟩ := hv
    intro hC'
    have hvG := hindep w' hw hwK v ⟨hu.1.trans hv.1, hv.2⟩ hC'
    have hvr : v ≤ r w' := le_csSup (bddAbove_Icc.mono (hGI w')) (mem_insert_of_mem _ hvG)
    rcases hru with h' | ⟨h', h''⟩
    · linarith [hv.1]
    · exact h'' (by rwa [show r w' = v by linarith [hv.1]])
  have hbelow : ∀ w ∈ P.sutures, ∀ u, 0 ≤ u → u < r w → e (w, σ * u) ∉ closure L := by
    intro w hw u hu hur hcl
    have hr0 : 0 < r w := hu.trans_lt hur
    have hrG : r w ∈ G w := (hGc w hw).resolve_left hr0.ne'
    set C := connectedComponentIn P.sutures w
    have hCs : C ⊆ P.sutures := connectedComponentIn_subset _ _
    set M := e '' C ×ˢ (sideIcc s δ ∩ {t | |t| < r w})
    -- the band below the circle is open in the part, and the leaf does not meet its border
    have hMn : ∀ v ∈ M, M ∈ 𝓝[P.part s] v := by
      rintro _ ⟨⟨c, t⟩, ⟨hc, ht, htr⟩, rfl⟩
      have hmem := h.chart.image_mem_nhdsWithin_edge (hCs hc) (t := t)
        (by linarith [show |t| < r w from htr, (hrI w).2])
        ((isOpen_lt continuous_abs continuous_const).mem_nhds (show |t| < r w from htr))
      rw [← connectedComponentIn_eq hc] at hmem
      filter_upwards [nhdsWithin_mono _ (part_subset_edge s) hmem, self_mem_nhdsWithin]
        with v hv hvA
      obtain ⟨⟨c', t'⟩, ⟨hc', ht', htI⟩, rfl⟩ := hv
      refine ⟨(c', t'), ⟨hc', mem_sideIcc.2 ⟨?_, abs_le.2 htI⟩, ht'⟩, rfl⟩
      have := (mem_part_iff.1 hvA).2
      rwa [h.chart.sign c' (hCs hc') t' htI] at this
    have hMc : ∀ v ∈ closure M, v ∈ M ∨ v ∈ P.outerRim φ δ := by
      intro v hv
      have hsub' : closure M ⊆ e '' C ×ˢ (sideIcc s δ ∩ {t | |t| ≤ r w}) := by
        refine (IsCompact.isClosed (h.chart.isCompact_image hCs
          (inter_subset_left.trans (sideIcc_subset le_rfl))
          (P.isCompact_sutures.of_isClosed_subset (isClosed_of_closure_subset
            ((isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn
              (subset_closure (mem_connectedComponentIn hw))
              (P.isCompact_sutures.isClosed.closure_subset_iff.2 hCs))) hCs)
          ((show IsCompact (sideIcc s δ) by cases s <;> exact isCompact_Icc).inter_right
            (isClosed_le continuous_abs continuous_const)))).closure_subset_iff.2 ?_
        exact image_mono (prod_mono subset_rfl
          (inter_subset_inter_right _ fun t (ht : |t| < r w) => (le_of_lt ht : |t| ≤ r w)))
      obtain ⟨⟨c, t⟩, ⟨hc, ht, htr⟩, rfl⟩ := hsub' hv
      rcases (show |t| ≤ r w from htr).eq_or_lt with heq | hlt
      · refine Or.inr ?_
        have htq : t = σ * r w := by
          have hnn := (mem_sideIcc.1 ht).1
          rw [← heq]
          cases s <;> simp [σ, sideSign] at hnn ⊢
          · rw [abs_of_nonpos hnn]; ring
          · rw [abs_of_nonneg hnn]
        rw [htq]
        exact hrG.2 c hc
      · exact Or.inl ⟨(c, t), ⟨hc, ht, hlt⟩, rfl⟩
    have hmemM : e (w, σ * u) ∈ M := by
      refine ⟨(w, σ * u), ⟨mem_connectedComponentIn hw, hsd (hσu u ⟨hu, ?_⟩), ?_⟩, rfl⟩
      · linarith [(hrI w).2]
      · show |σ * u| < r w
        rw [abs_mul, abs_of_nonneg hu]
        cases s <;> simp [σ, sideSign] <;> exact hur
    obtain ⟨O, hO, hmemO, hOM⟩ := mem_nhdsWithin.1 (hMn _ hmemM)
    obtain ⟨v, hvO, hvL⟩ := mem_closure_iff.1 hcl O hO hmemO
    have hvM : v ∈ M := hOM ⟨hvO, (hL.subset hvL).1⟩
    -- so the leaf would lie in it
    have : PreconnectedSpace L := Subtype.preconnectedSpace hL.isPreconnected
    have hcl' : IsClosed (Subtype.val ⁻¹' M : Set L) := by
      rw [show (Subtype.val ⁻¹' M : Set L) = Subtype.val ⁻¹' closure M from Set.ext fun p =>
        ⟨fun hp => subset_closure hp, fun hp => (hMc p.1 hp).resolve_right (hL.subset p.2).2⟩]
      exact isClosed_closure.preimage continuous_subtype_val
    have hop' : IsOpen (Subtype.val ⁻¹' M : Set L) := isOpen_iff_mem_nhds.2 fun p hp =>
      (tendsto_nhdsWithin_iff.2 ⟨continuous_subtype_val.tendsto p,
        Eventually.of_forall fun p' : L => (hL.subset p'.2).1⟩).eventually (hMn p.1 hp)
    obtain ⟨⟨c, t⟩, ⟨hc, ht, htr⟩, hce⟩ := (IsClopen.eq_univ ⟨hcl', hop'⟩ ⟨⟨v, hvL⟩, hvM⟩).ge
      (mem_univ (⟨z₀, hz₀.1⟩ : L))
    have hbig := hz₀.2.2
    rw [← show e (c, t) = z₀ from hce, h.chart.sign c (hCs hc) t (sideIcc_subset le_rfl ht)]
      at hbig
    linarith [show |t| < r w from htr, (hrI w).2]
  -- the suture of a circle in the closure is not filled
  obtain ⟨w₀, hw₀, hw₀K, hw₀f⟩ : ∃ w ∈ P.sutures, w ∈ K ∧ w ∉ P.filled := by
    obtain ⟨v, hv, hvC⟩ := hL.meets
    by_cases hs' : δ / 4 < |P.sign v|
    · have hvW : v ∈ closure W := by
        rw [mem_closure_iff_nhds]
        intro O hO
        obtain ⟨u, ⟨huO, hu⟩, huL⟩ := mem_closure_iff_nhds.1 hv _
          (inter_mem hO ((isOpen_lt continuous_const P.continuous_sign.abs).mem_nhds hs'))
        exact ⟨u, huO, huL, part_subset_edge s (hL.subset huL).1, le_of_lt hu⟩
      exact absurd (hWc.closure_eq.subset hvW).1 fun hvL => (hL.subset hvL).2 hvC
    · obtain ⟨w, hw, hwK, hve, hmem⟩ := hbandK v (hLK hv) (not_lt.1 hs')
      exact ⟨w, hw, hwK, fun hf => hvC.2 (hve ▸ (h.chart.mem_filledBand_iff hδ.le hw
        (sideIcc_subset le_rfl (hsd hmem))).2 hf)⟩
  have hr0 : ∀ w ∈ P.filled, r w = 0 := fun w hw => by
    refine (hGc w (P.filled_subset hw)).resolve_right fun hG => ?_
    have hws := P.filled_subset hw
    exact (hG.2 w (mem_connectedComponentIn hws)).2 ((h.chart.mem_filledBand_iff hδ.le hws
      (sideIcc_subset le_rfl (hsd (hσu _ hG.1)))).2 hw)
  have hrcomp : ∀ w ∈ P.sutures, ∀ w' ∈ connectedComponentIn P.sutures w, r w' = r w := by
    intro w _ w' hw'
    show sSup (insert 0 (G w')) = sSup (insert 0 (G w))
    rw [show G w' = G w by simp only [G, connectedComponentIn_eq hw']]
  -- the height as a function
  obtain ⟨m, g, hm, hg, hgs, hgr, hg0⟩ := P.exists_openBand
  classical
  let τ : N → ℝ := fun v => if hv : ∃ p, (g p).1 = v then r hv.choose.1.1 else 0
  have hτg : ∀ p, τ (g p).1 = r p.1.1 := fun p => by
    have hex : ∃ p', (g p').1 = (g p).1 := ⟨p, rfl⟩
    simp only [τ, dif_pos hex]
    rw [hg.injective (Subtype.ext hex.choose_spec)]
  have hτI : ∀ v, τ v ∈ Icc 0 (δ / 4) := fun v => by
    by_cases hv : ∃ p, (g p).1 = v
    · obtain ⟨p, rfl⟩ := hv
      rw [hτg]
      exact hrI _
    · simp only [τ, dif_neg hv]
      exact ⟨le_rfl, by linarith⟩
  have hm0 : 0 < m := by linarith
  have := P.hasArcs_sutures.locallyConnectedSpace
  have hτloc : ∀ v ∈ P.edge, |P.sign v| ≤ 1 → ∀ᶠ u in 𝓝[P.edge] v, τ u = τ v := by
    intro v hv hv1
    obtain ⟨p, hp⟩ := hgr ⟨v, hv⟩ (hv1.trans_lt hm)
    obtain rfl : (g p).1 = v := congrArg Subtype.val hp
    obtain ⟨O, hO, hOg⟩ := isOpen_induced_iff.1 (hg.isOpenMap _
      ((isOpen_connectedComponent (x := p.1)).prod isOpen_univ))
    refine mem_nhdsWithin.2 ⟨O, hO, hOg.ge ⟨p, ⟨mem_connectedComponent, trivial⟩, rfl⟩,
      fun u hu => ?_⟩
    obtain ⟨p', ⟨hp', -⟩, hpu⟩ := hOg.le (show (⟨u, hu.2⟩ : P.edge) ∈ Subtype.val ⁻¹' O from hu.1)
    obtain rfl : (g p').1 = u := congrArg Subtype.val hpu
    show τ (g p').1 = τ (g p).1
    rw [hτg, hτg]
    refine hrcomp _ p.1.2 _ ?_
    rw [connectedComponentIn_eq_image p.1.2]
    exact ⟨p'.1, hp', rfl⟩
  -- along the fibres of the band it is the height of the suture
  have hτe : ∀ w ∈ P.sutures, ∀ t ∈ Icc (-δ) δ, τ (e (w, t)) = r w := by
    intro w hw t ht
    have hlc : ∀ u ∈ Icc (-δ) δ, ∀ᶠ u' in 𝓝[Icc (-δ) δ] u, τ (e (w, u')) = τ (e (w, u)) :=
      fun u hu => by
        have htend : Tendsto (fun u' => e (w, u')) (𝓝[Icc (-δ) δ] u) (𝓝[P.edge] e (w, u)) :=
          tendsto_nhdsWithin_iff.2 ⟨(h.chart.continuousOn.comp
            (continuousOn_const.prodMk continuousOn_id) fun u' hu' => ⟨hw, hu'⟩) u hu,
            eventually_nhdsWithin_of_forall fun u' hu' => h.chart.mem_edge hw hu'⟩
        exact htend.eventually (hτloc _ (h.chart.mem_edge hw hu)
          (by rw [h.chart.sign w hw u hu]; exact (abs_le.2 hu).trans hδ1))
    have : PreconnectedSpace (Icc (-δ) δ) := Subtype.preconnectedSpace isPreconnected_Icc
    have hconst : IsLocallyConstant fun u : Icc (-δ) δ => τ (e (w, u.1)) :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun u =>
        (tendsto_nhdsWithin_iff.2 ⟨continuous_subtype_val.tendsto u,
          Eventually.of_forall fun u' : Icc (-δ) δ => u'.2⟩).eventually (hlc u.1 u.2)
    rw [hconst.apply_eq_of_preconnectedSpace ⟨t, ht⟩ ⟨0, by simp [hδ.le]⟩]
    show τ (e (w, 0)) = r w
    rw [h.chart.zero w hw]
    exact (congrArg τ (hg0 ⟨w, hw⟩).symm).trans (hτg (⟨w, hw⟩, ⟨0, by norm_num⟩))
  have hset : closure L = {v | v ∈ K ∧ τ v ≤ |P.sign v|} := by
    ext v
    refine ⟨fun hv => ⟨hLK hv, not_lt.1 fun hlt => ?_⟩, fun hv => ?_⟩
    · obtain ⟨w, hw, -, hve, hmem⟩ := hbandK v (hLK hv) (hlt.le.trans (hτI v).2)
      rw [hve, hτe w hw _ (sideIcc_subset le_rfl (hsd hmem))] at hlt
      obtain ⟨hu, hσσt⟩ := hu_of _ hmem
      refine hbelow w hw (σ * P.sign v) hu.1 ?_ (by rw [hσσt, ← hve]; exact hv)
      rw [h.chart.sign w hw _ (sideIcc_subset le_rfl (hsd hmem))] at hlt
      refine lt_of_le_of_lt ?_ hlt
      exact (le_abs_self _).trans (by rw [abs_mul]; cases s <;> simp [σ, sideSign])
    · by_cases hsX : δ / 4 ≤ |P.sign v|
      · rcases hKT hv.1 with hvW | ⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩
        · exact subset_closure hvW.1
        · have h4 : |t| = δ / 4 := le_antisymm (mem_sideIcc.1 ht).2 (by
            rwa [h.chart.sign w hw.1 t (sideIcc_subset le_rfl (hsd ht))] at hsX)
          have htq : t = q := by
            have hnn := (mem_sideIcc.1 ht).1
            cases s <;> simp [σ, q, sideSign] at hnn ⊢
            · rw [abs_of_nonpos hnn] at h4; linarith
            · rw [abs_of_nonneg hnn] at h4; linarith
          rw [htq]
          exact subset_closure hw.2.1
      · obtain ⟨w, hw, hwK, hve, hmem⟩ := hbandK v hv.1 (not_le.1 hsX).le
        obtain ⟨hu, hσσt⟩ := hu_of _ hmem
        have hle : r w ≤ σ * P.sign v := by
          have h1 := hv.2
          rw [hve, hτe w hw _ (sideIcc_subset le_rfl (hsd hmem)), h.chart.sign w hw _
            (sideIcc_subset le_rfl (hsd hmem))] at h1
          refine h1.trans (le_of_eq ?_)
          rw [← abs_of_nonneg hu.1, abs_mul]
          cases s <;> simp [σ, sideSign]
        rw [hve, ← hσσt]
        rcases hle.eq_or_lt with heq | hlt'
        · rw [← heq]
          have hc : ContinuousWithinAt (fun u => e (w, σ * u)) (Icc 0 (δ / 4)) (r w) :=
            (h.chart.continuousOn.comp (continuousOn_const.prodMk
              (continuousOn_const.mul continuousOn_id)) fun u hu' => ⟨hw,
                sideIcc_subset le_rfl (hsd (hσu u hu'))⟩) (r w) (hrI w)
          have hlt4 : r w < δ / 4 := by
            rw [heq]
            refine lt_of_le_of_lt ?_ (not_le.1 hsX)
            exact (le_abs_self _).trans (by rw [abs_mul]; cases s <;> simp [σ, sideSign])
          have hmemcl := (hc.mono (show Ioc (r w) (δ / 4) ⊆ Icc 0 (δ / 4) from
            fun u hu' => ⟨(hrI w).1.trans hu'.1.le, hu'.2⟩)).mem_closure_image
            (by rw [closure_Ioc hlt4.ne]; exact left_mem_Icc.2 hlt4.le)
          refine closure_mono ?_ hmemcl
          rintro _ ⟨u, hu', rfl⟩
          exact habove w hw hwK u ⟨(hrI w).1.trans hu'.1.le, hu'.2⟩ (Or.inl hu'.1)
        · exact subset_closure (habove w hw hwK _ hu (Or.inl hlt'))
  have hfilled : P.filled ∩ closure L = P.filled ∩ K := by
    refine Subset.antisymm (inter_subset_inter_right _ hLK) fun w hw => ⟨hw.1, subset_closure ?_⟩
    have hws := P.filled_subset hw.1
    have hmem := habove w hws hw.2 0 ⟨le_rfl, by linarith⟩ (Or.inr ⟨(hr0 w hw.1).symm, fun hG =>
      (hG.2 w (mem_connectedComponentIn hws)).2 ((h.chart.mem_filledBand_iff hδ.le hws
        (sideIcc_subset le_rfl (hsd (hσu _ hG.1)))).2 hw.1)⟩)
    rwa [mul_zero, h.chart.zero w hws] at hmem
  rw [hset, eulerCharacteristic_raised hN (part_eq s) hz₀A
    (fun v => ⟨(hτI v).1, (hτI v).2.trans (by linarith)⟩) hτloc, ← hset, hfilled]
  by_contra! hge
  obtain ⟨w, ⟨hwK, hws, hwf⟩, how⟩ := hoa s z₀ hz₀A ⟨w₀, hw₀K, hw₀, hw₀f⟩ hge
  -- its band on this part has a circle, so the side points to this part
  have hpos : 0 < r w := by
    refine (hrI w).1.lt_of_ne fun h0 => ?_
    by_cases hG : r w ∈ G w
    · have hmem0 := hG.2 w (mem_connectedComponentIn hws)
      rw [← h0, mul_zero, h.chart.zero w hws] at hmem0
      exact hmiss w hws hwK w (mem_connectedComponentIn hws) hmem0.1.2
    · have := habove w hws hwK 0 ⟨le_rfl, by linarith⟩ (Or.inr ⟨h0, hG⟩)
      rw [mul_zero, h.chart.zero w hws] at this
      exact disjoint_left.1 hL.disjoint (subset_closure this) ⟨hws, hwf⟩
  have hrG : r w ∈ G w := (hGc w hws).resolve_left hpos.ne'
  obtain ⟨U, -, -, -, ho0, ho1, -, hUe⟩ := h.band w hws
  have hrI' := sideIcc_subset le_rfl (hsd (hσu _ (hrI w)))
  have hval := h.apply_of_missed hws (hmiss w hws hwK) hUe (mem_connectedComponentIn hws) hrI'
  rw [(hrG.2 w (mem_connectedComponentIn hws)).1.2] at hval
  have hU0 : ∀ n : ℤ, U (σ * r w) ≠ n := fun n hn => exp_ne_one ⟨n, hn⟩ (Subtype.ext hval.symm)
  cases s
  · simp only [σ, sideSign, neg_one_mul] at hrI' hU0
    simp only [Bool.false_eq_true, if_false] at how
    exact hU0 0 (by rw [ho0 how _ ⟨hrI'.1, by linarith⟩, Int.cast_zero])
  · simp only [σ, sideSign, one_mul] at hrI' hU0
    simp only [if_true] at how
    exact hU0 0 (by rw [ho1 how _ ⟨hpos.le, hrI'.2⟩, Int.cast_zero])

/-- A banded map is normal. -/
theorem IsBanded.isNormal (h : P.IsBanded δ o e φ) (hN : IsOrientableManifold 3 N)
    (hφ : P.IsSheet φ) (ho : P.IsSideChoice δ o) (hoa : P.SidesAway o) : P.IsNormal φ := by
  have hδ := h.pos
  have hneg : -δ ∈ Icc (-δ) δ := ⟨le_rfl, by linarith⟩
  have hposI : δ ∈ Icc (-δ) δ := ⟨by linarith, le_rfl⟩
  refine ⟨δ, hδ, h.le_one, ⟨fun x hx => ?_, fun x hx =>
    h.mem_filledBand_of_isParallelToFilled hN hφ ho hoa hx⟩, ?_⟩
  · have hxs := P.filled_subset hx
    obtain ⟨U, hU, hUm, -, -, -, hint, hUe⟩ := h.band x hxs
    refine ⟨fun t => π + 2 * π * U t, fun a ha b hb hab => ?_,
      continuousOn_const.add (continuousOn_const.mul hU), ?_, ?_, fun y hy => ?_⟩
    · have := hUm ha hb hab
      have := Real.pi_pos
      show π + 2 * π * U a ≤ π + 2 * π * U b
      nlinarith
    · exact exp_ne_one (hint _ hneg (by rw [abs_neg, abs_of_pos hδ]; linarith))
    · exact exp_ne_one (hint _ hposI (by rw [abs_of_pos hδ]; linarith))
    · rw [h.chart.component_band hδ.le hxs] at hy
      obtain ⟨⟨q, u⟩, ⟨hq, hu⟩, rfl⟩ := hy
      rw [h.chart.sign q (connectedComponentIn_subset _ _ hq) u hu]
      exact h.apply_of_missed hxs (hφ.ne_one_of_component hx) hUe hq hu
  intro C L z hLz hd hmeet
  obtain ⟨s, hz, rfl⟩ : ∃ s, z ∈ P.part s \ P.outerRim φ δ ∧
      L = connectedComponentIn (P.part s \ P.outerRim φ δ) z := by
    rcases hLz with ⟨hz, hL⟩ | ⟨hz, hL⟩
    exacts [⟨true, hz, hL⟩, ⟨false, hz, hL⟩]
  set L := connectedComponentIn (P.part s \ P.outerRim φ δ) z
  have hL : IsOuterLeaf P φ δ s L :=
    ⟨fun y hy => connectedComponentIn_eq hy, ⟨z, mem_connectedComponentIn hz⟩, hd, hmeet⟩
  by_cases hin : ∀ y ∈ L, |P.sign y| < δ / 4
  · obtain ⟨h1, h2, h3⟩ := hL.of_inside h hφ hin
    refine Or.inr ⟨?_, h3⟩
    rw [h1, h2, image_empty, ncard_empty, Nat.cast_zero, add_zero]
  push Not at hin
  obtain ⟨y, hy, hys⟩ := hin
  rcases eq_empty_or_nonempty (closure (L ∩ {y | y ∈ P.edge ∧ δ / 4 ≤ |P.sign y|}) \ L)
    with hfr | hfr
  · exact Or.inl (hL.of_whole hN h hφ hoa
      ⟨y, hy, part_subset_edge s (hL.subset hy).1, hys⟩ hfr)
  · obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := hL.exists_signs h hφ hfr
    obtain ⟨hC, hCo⟩ := h.isClosed_outerRim hφ
    have hle := hφ.eulerCharacteristic_leaf_le hN (C := P.outerRim φ δ) sdiff_subset hC hCo
      (part_eq s) hz hd ha hb ha' hb'
    rcases hle.lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, ⟨a, ha, ha'⟩, b, hb, hb'⟩

end Canon.Sutured.Piece

end
