import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.Region
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.AnnulusRim
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.AnnulusTurn
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.GoodSheetSwap

/-!
# A product annulus with a band rim

A product annulus that is minus one about the filled sutures has a band rim if no circle is
parallel to a filled suture. If one is, the annulus or its conjugate is coherent there, and with
the parts of the edge exchanged if needed the circle is in `R₊`; turned along the strip to the
suture it becomes a level in the band. So unless both circles are parallel some product annulus
has a normal rim and a band rim.

## Main results

* `Canon.Sutured.Piece.HasBandRim.neg`
* `Canon.Sutured.IsProductAnnulus.exists_normal_bandRim`
-/

noncomputable section

open Set Metric Function Filter Topology Real
open scoped Manifold ContDiff Real unitInterval

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ}

omit [IsManifold (𝓡 3) ∞ N] in
private theorem conj_eq_one_iff {z : ℂ} : starRingEnd ℂ z = 1 ↔ z = 1 := by
  rw [← map_one (starRingEnd ℂ), (starRingEnd ℂ).injective.eq_iff, map_one]

omit [IsManifold (𝓡 3) ∞ N] in
private theorem sheet_conj : P.sheet (starRingEnd ℂ ∘ φ) = P.sheet φ :=
  Set.ext fun _ => and_congr_right fun _ => conj_eq_one_iff

omit [IsManifold (𝓡 3) ∞ N] in
private theorem rim_conj' : P.rim (starRingEnd ℂ ∘ φ) = P.rim φ :=
  Set.ext fun _ => and_congr_right fun _ => conj_eq_one_iff

omit [IsManifold (𝓡 3) ∞ N] in
private theorem IsNullSheet.conj (h : IsNullSheet P (starRingEnd ℂ ∘ φ)) : IsNullSheet P φ := by
  obtain ⟨θ, hθ, he⟩ := h
  refine ⟨fun x => -θ x, hθ.neg, fun x hx => ?_⟩
  have h := congrArg (starRingEnd ℂ) (he x hx)
  simp only [comp_apply, Complex.conj_conj, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, mul_neg] at h
  rw [← h, Complex.ofReal_neg, neg_mul]

namespace Piece

omit [IsManifold (𝓡 3) ∞ N] in
/-- Exchanging the parts of the edge twice changes nothing. -/
theorem neg_neg_eq : P.neg.neg = P := by
  cases P
  simp [neg]

omit [IsManifold (𝓡 3) ∞ N] in
/-- Exchanging the parts of the edge and conjugating keeps the parallel circles. -/
theorem isParallelToFilled_neg {x : N} :
    P.neg.IsParallelToFilled (starRingEnd ℂ ∘ φ) x ↔ P.IsParallelToFilled φ x := by
  simp only [IsParallelToFilled, show P.neg.rim (starRingEnd ℂ ∘ φ) =
    P.rim (starRingEnd ℂ ∘ φ) from rfl, rim_conj']
  simp only [neg, neg_ne_zero]
  rfl

omit [IsManifold (𝓡 3) ∞ N] in
/-- Exchanging the parts of the edge and conjugating keeps a normal rim. -/
theorem HasNormalRim.neg (h : P.HasNormalRim φ) : P.neg.HasNormalRim (starRingEnd ℂ ∘ φ) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun x hx => ?_⟩
  · rwa [show P.neg.rim (starRingEnd ℂ ∘ φ) = P.rim φ from rim_conj']
  · rwa [show P.neg.rim (starRingEnd ℂ ∘ φ) = P.rim φ from rim_conj', sutures_neg]
  obtain ⟨c, hc, hci, hcE, hc0, hc1, hcs, him⟩ := h3 x (isParallelToFilled_neg.1 hx)
  refine ⟨c, hc, hci, hcE, ?_, hc1, fun θ s hs => neg_ne_zero.2 (hcs θ s hs),
    fun θ => (him θ).mono fun s hs => ?_⟩
  · rwa [show P.neg.rim (starRingEnd ℂ ∘ φ) = P.rim φ from rim_conj']
  · show -P.sign (c (θ, s)) * (starRingEnd ℂ (φ (c (θ, s)))).im < 0
    rw [Complex.conj_im, neg_mul_neg]
    exact hs

omit [IsManifold (𝓡 3) ∞ N] in
/-- Exchanging the parts of the edge and conjugating keeps a band rim. -/
theorem HasBandRim.neg (h : P.HasBandRim φ) : P.neg.HasBandRim (starRingEnd ℂ ∘ φ) := by
  obtain ⟨δ, hδ, hδ1, hb, hp⟩ := h
  have hset : {z ∈ P.neg.edge | |P.neg.sign z| ≤ δ} = {z ∈ P.edge | |P.sign z| ≤ δ} :=
    Set.ext fun z => and_congr_right fun _ => by
      rw [show P.neg.sign z = -P.sign z from rfl, abs_neg]
  refine ⟨δ, hδ, hδ1, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨θ, hm, hc, ha, hb', he⟩ := hb x hx
    have hI : ∀ {s : ℝ}, s ∈ Icc (-δ) δ → -s ∈ Icc (-δ) δ := fun hs =>
      ⟨neg_le_neg hs.2, by linarith [hs.1]⟩
    refine ⟨fun s => -θ (-s), fun a ha b hb hab => neg_le_neg (hm (hI hb) (hI ha) (neg_le_neg hab)),
      (hc.comp continuous_neg.continuousOn fun _ => hI).neg, ?_, ?_, fun y hy => ?_⟩
    · show Circle.exp (-θ (- -δ)) ≠ 1
      rwa [neg_neg, Circle.exp_neg, ne_eq, inv_eq_one]
    · show Circle.exp (-θ (-δ)) ≠ 1
      rwa [Circle.exp_neg, ne_eq, inv_eq_one]
    · rw [hset] at hy
      show starRingEnd ℂ (φ y) = _
      rw [he y hy]
      show _ = ((Circle.exp (-θ (- -P.sign y)) : Circle) : ℂ)
      rw [neg_neg, Circle.exp_neg, Circle.coe_inv_eq_conj]
  · obtain ⟨y, hy, hx'⟩ := hp x (isParallelToFilled_neg.1 hx)
    exact ⟨y, hy, by rwa [hset]⟩

end Piece

omit [IsManifold (𝓡 3) ∞ N] in
private theorem IsProductAnnulus.neg [T2Space N] [SigmaCompactSpace N]
    (h : IsProductAnnulus P φ) : IsProductAnnulus P.neg (starRingEnd ℂ ∘ φ) := by
  obtain ⟨hφ, hc, hne, hA, hd, hp, hm, hess⟩ := h
  have hrim : P.neg.rim (starRingEnd ℂ ∘ φ) = P.rim φ := rim_conj'
  have hsh : P.neg.sheet (starRingEnd ℂ ∘ φ) = P.sheet φ := sheet_conj
  refine ⟨hφ.neg, hsh.symm ▸ hc, fun h => hne (IsNullSheet.conj h), hsh.symm ▸ hA, ?_, ?_, ?_,
    ?_⟩ <;> rw [hrim]
  · rwa [Piece.sutures_neg]
  · rwa [Piece.rPlus_neg]
  · obtain ⟨x, hx, hx'⟩ := hp
    exact ⟨x, hx, hx'.1, neg_nonpos.2 hx'.2⟩
  · exact hess

omit [IsManifold (𝓡 3) ∞ N] in
private theorem IsProductAnnulus.conj [T2Space N] [SigmaCompactSpace N]
    (h : IsProductAnnulus P φ) : IsProductAnnulus P (starRingEnd ℂ ∘ φ) := by
  obtain ⟨hφ, hc, hne, hA, hd, hp, hm, hess⟩ := h
  have h' := hφ.neg
  refine ⟨⟨h'.contMDiff, h'.norm_eq_one, h'.regular, h'.transverse, fun x hx hs h1 => ?_,
    h'.ne_one_of_filled⟩, (sheet_conj (P := P) (φ := φ)).symm ▸ hc,
    fun h => hne (IsNullSheet.conj h),
    (sheet_conj (P := P) (φ := φ)).symm ▸ hA, ?_, ?_, ?_, ?_⟩
  · exact absurd ⟨hx, hs⟩ (disjoint_left.1 hd (show x ∈ P.rim φ from ⟨hx, conj_eq_one_iff.1 h1⟩))
  all_goals rw [rim_conj']
  exacts [hd, hp, hm, hess]

variable [T2Space N] [SigmaCompactSpace N]

omit [SigmaCompactSpace N] in
/-- The map off the sutures with no parallel circle has a band rim. -/
private theorem hasBandRim_of_flat (hflat : ∀ x ∈ P.filled, ∀ᶠ y in 𝓝 x, φ y = -1)
    (hno : ∀ x, ¬ P.IsParallelToFilled φ x) : P.HasBandRim φ := by
  obtain ⟨δ, U, hδ, hδ1, -, hKU, hUb, -⟩ := P.exists_filledBand_off
    (K := (interior {y | φ y = -1})ᶜ) isOpen_interior.isClosed_compl
    (disjoint_left.2 fun y hy hyF => hy (mem_interior_iff_mem_nhds.2 (hflat y hyF)))
  have hne : Circle.exp π ≠ 1 := fun h => by
    have := congrArg Subtype.val h
    norm_num [Circle.coe_exp] at this
  refine ⟨δ, hδ, hδ1, fun x hx => ⟨fun _ => π, monotoneOn_const, continuousOn_const, hne, hne,
    fun y hy => ?_⟩, fun x hx => absurd hx (hno x)⟩
  have hy' : y ∈ interior {y | φ y = -1} := not_not.1 fun hc =>
    disjoint_left.1 hUb (hKU hc) ⟨x, hx, hy⟩
  rw [show φ y = -1 from interior_subset (s := {y | φ y = -1}) hy', Circle.coe_exp,
    Complex.exp_pi_mul_I]

/-- A coherent strip to the suture from a parallel circle in `R₊`. -/
private theorem exists_rimStrip (hφ : IsProductAnnulus P φ) (hN : P.HasNormalRim φ) {x : N}
    (hx : P.IsParallelToFilled φ x) (hpos : 0 < P.sign x) :
    ∃ c, P.IsRimStrip φ c ∧ c '' (univ ×ˢ {0}) = connectedComponentIn (P.rim φ) x := by
  obtain ⟨hs, -, -, hA, hd, hp, hm, -⟩ := hφ
  obtain ⟨e, -, -, hrim, hsign, hcomp⟩ := hs.exists_annulus_ends hA hd hp hm
  obtain ⟨c, hc, hci, hcE, hc0, hc1, hcs, him⟩ := hN.2.2 x hx
  obtain ⟨a, rfl⟩ : ∃ a, e (a, 0) = x := by
    rcases hrim.le hx.1 with h | ⟨a, rfl⟩
    · exact h
    · exact absurd hpos (hsign a).2.not_gt
  have hC : c '' (univ ×ˢ {0}) = range fun v => e (v, 0) := hc0.trans (hcomp a).1
  have hmem0 : ∀ θ : Circle, (θ, (0 : ℝ)) ∈ univ ×ˢ Icc (0 : ℝ) 1 := fun θ =>
    ⟨trivial, le_rfl, zero_le_one⟩
  have h0 : ∀ θ, φ (c (θ, 0)) = 1 ∧ 0 < P.sign (c (θ, 0)) := fun θ => by
    obtain ⟨v, hv⟩ := hC.le
      (mem_image_of_mem c (show (θ, (0 : ℝ)) ∈ univ ×ˢ {0} from ⟨trivial, rfl⟩))
    change e (v, 0) = c (θ, 0) at hv
    exact ⟨hv ▸ (hrim.ge (Or.inl (mem_range_self v))).2, hv ▸ (hsign v).1⟩
  have hsp : ∀ θ, ∀ s ∈ Ico (0 : ℝ) 1, 0 < P.sign (c (θ, s)) := fun θ s hs' => by
    by_contra! hle
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' hs'.1 (P.continuous_sign.comp_continuousOn
      (hc.comp (Continuous.prodMk_right θ).continuousOn fun t (ht : t ∈ Icc 0 s) =>
        ⟨trivial, ht.1, ht.2.trans hs'.2.le⟩)) ⟨hle, (h0 θ).2.le⟩
    exact hcs θ t ⟨ht.1, ht.2.trans_lt hs'.2⟩ ht0
  have hne : ∀ θ, ∀ s ∈ Ioo (0 : ℝ) 1, φ (c (θ, s)) ≠ 1 := fun θ s hs' h1 => by
    have hmem : (θ, s) ∈ univ ×ˢ Icc (0 : ℝ) 1 := ⟨trivial, hs'.1.le, hs'.2.le⟩
    rcases hrim.le ⟨hcE hmem, h1⟩ with hv | ⟨v, hv⟩
    · obtain ⟨⟨θ', t⟩, ⟨-, rfl : t = 0⟩, he⟩ := hC.ge hv
      exact hs'.1.ne (Prod.ext_iff.1 (hci (hmem0 θ') hmem he)).2
    · change e (v, 1) = c (θ, s) at hv
      exact (hv ▸ (hsign v).2).not_gt (hsp θ s ⟨hs'.1.le, hs'.2⟩)
  refine ⟨c, ⟨hc, hci, hcE, fun θ => (h0 θ).1, hc1, hsp, hne, ?_⟩, hc0⟩
  -- near the circle the imaginary part has one sign
  have hre : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] 0, ∀ θ, 0 < (φ (c (θ, s))).re := by
    have hO : IsOpen {y | 0 < (φ y).re} :=
      isOpen_lt continuous_const (Complex.continuous_re.comp hs.contMDiff.continuous)
    obtain ⟨V, hV, hVe⟩ := continuousOn_iff'.1 hc _ hO
    obtain ⟨A, B, -, hB, hUA, h0B, hVB⟩ := generalized_tube_lemma isCompact_univ
      (isCompact_singleton (x := (0 : ℝ))) hV (fun p hp => ((hVe.le ⟨show 0 < (φ (c p)).re by
        rw [show p = (p.1, (0 : ℝ)) from Prod.ext rfl hp.2, (h0 p.1).1]; simp,
        ⟨trivial, by rw [show p.2 = 0 from hp.2]; exact ⟨le_rfl, zero_le_one⟩⟩⟩).1))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hB.mem_nhds (h0B rfl)), self_mem_nhdsWithin]
      with s hs' hsI θ
    exact (hVe.ge ⟨hVB (show (θ, s) ∈ A ×ˢ B from ⟨hUA trivial, hs'⟩), trivial, hsI⟩).1
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hre)
  set η := min r 1
  have hη : 0 < η := lt_min hr one_pos
  have hI : ∀ s ∈ Ioo 0 η, s ∈ Ioo (0 : ℝ) 1 := fun s h => ⟨h.1, h.2.trans_le (min_le_right _ _)⟩
  have hnz : ∀ θ, ∀ s ∈ Ioo 0 η, (φ (c (θ, s))).im ≠ 0 := fun θ s h hz =>
    hne θ s (hI s h) (hs.eq_one_of_im_eq_zero
      (Piece.edge_subset_side (hcE ⟨trivial, Ioo_subset_Icc_self (hI s h)⟩)) hz
      (hr' (by rw [Real.dist_eq, sub_zero, abs_of_pos h.1]; exact h.2.trans_le (min_le_left _ _))
        (Ioo_subset_Icc_self (hI s h)) θ).le)
  obtain ⟨s₀, hs₀, hneg⟩ : ∃ s₀ ∈ Ioo 0 η, (φ (c (1, s₀))).im < 0 := by
    obtain ⟨s₀, h1, h2⟩ := ((him 1).and (Ioo_mem_nhdsGT hη)).exists
    exact ⟨s₀, h2, neg_of_mul_neg_right h1 (hsp 1 s₀ ⟨h2.1.le, (hI s₀ h2).2⟩).le⟩
  refine ⟨η, hη, fun θ s h => ?_⟩
  by_contra! hge
  have : PreconnectedSpace Circle := inferInstance
  have hcont : ContinuousOn (fun p => (φ (c p)).im) (univ ×ˢ Ioo 0 η) :=
    (Complex.continuous_im.comp hs.contMDiff.continuous).comp_continuousOn
      (hc.mono (prod_mono_right fun t ht => Ioo_subset_Icc_self (hI t ht)))
  obtain ⟨p, hp, hp0⟩ := (isPreconnected_univ.prod isPreconnected_Ioo).intermediate_value
    (show ((1 : Circle), s₀) ∈ univ ×ˢ Ioo 0 η from ⟨trivial, hs₀⟩)
    (show (θ, s) ∈ univ ×ˢ Ioo 0 η from ⟨trivial, h⟩) hcont ⟨hneg.le, hge⟩
  exact hnz p.1 p.2 hp.2 hp0

/-- A parallel circle in `R₊` of a coherent annulus is turned into a band. -/
private theorem exists_turned [NormalSpace N] (hφ : IsProductAnnulus P φ) (hN : P.HasNormalRim φ)
    (hflat : ∀ x ∈ P.filled, ∀ᶠ y in 𝓝 x, φ y = -1)
    (hns : ¬ ∀ x ∈ P.rim φ, P.IsParallelToFilled φ x) {x : N}
    (hx : P.IsParallelToFilled φ x) (hpos : 0 < P.sign x) :
    ∃ φ', P.HasNormalRim φ' ∧ P.HasBandRim φ' ∧ IsProductAnnulus P φ' := by
  obtain ⟨c, hS, hcC⟩ := exists_rimStrip hφ hN hx hpos
  obtain ⟨hs, hconn, hnull, hA, hd, hp, hm, hess⟩ := hφ
  obtain ⟨e, he, her, hrim, hsign, hcomp⟩ := hs.exists_annulus_ends hA hd hp hm
  obtain ⟨a, rfl⟩ : ∃ a, e (a, 0) = x := by
    rcases hrim.le hx.1 with h | ⟨b, rfl⟩
    · exact h
    · exact absurd hpos (hsign b).2.not_gt
  rw [(hcomp a).1] at hcC
  set S := c '' (univ ×ˢ Icc (0 : ℝ) 1)
  have hSsign : ∀ y ∈ S, 0 ≤ P.sign y := fun y hy => by
    rcases Piece.IsRimStrip.mem_cases hy with h | ⟨θ, rfl⟩ | ⟨θ, rfl⟩
    exacts [(hS.sign_pos_of_mem h).le, (hS.sign_pos θ 0 ⟨le_rfl, one_pos⟩).le,
      (hS.sign_one θ).ge]
  have hrest : P.rim φ \ S = range fun v => e (v, 1) := by
    refine Subset.antisymm (fun y hy => (hrim.le hy.1).resolve_left fun h => hy.2 ?_) ?_
    · exact image_mono (prod_mono_right (singleton_subset_iff.2 (left_mem_Icc.2 zero_le_one)))
        (hcC.ge h)
    · rintro _ ⟨v, rfl⟩
      exact ⟨hrim.ge (Or.inr ⟨v, rfl⟩), fun h => (hsign v).2.not_ge (hSsign _ h)⟩
  have hrestpar : ∀ v, ¬ P.IsParallelToFilled φ (e (v, 1)) := fun v hv => hns fun y hy => by
    rcases hrim.le hy with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · obtain ⟨-, c', h1, h2, h3, h4, h5, h6⟩ := hx
      exact ⟨hy, c', h1, h2, h3, by rw [(hcomp u).1, h4, (hcomp a).1], h5, h6⟩
    · obtain ⟨-, c', h1, h2, h3, h4, h5, h6⟩ := hv
      exact ⟨hy, c', h1, h2, h3, by rw [(hcomp u).2, h4, (hcomp v).2], h5, h6⟩
  obtain ⟨ψ, Φ, η, hC⟩ := hs.exists_collarTurn
  obtain ⟨d, ⟨⟨w, H, hW⟩, q, hq, hqi, hqim, hq0, hq1⟩, hdη⟩ :=
    (((hS.exists_turnWeight hs hflat).and hS.eventually_exists_squeeze).and
      (Ioo_mem_nhdsGT hC.pos)).exists
  set φ' := P.bandTurn ψ Φ η H
  set N₀ := {y ∈ S | P.sign y = d}
  have hN₀E : N₀ ⊆ P.edge := fun y hy => hS.mapsTo.image_subset hy.1
  have hrim' : P.rim φ' = (range fun v => e (v, 1)) ∪ N₀ := by
    rw [hW.rim_bandTurn hC, hrest, inter_eq_left.2 hN₀E]
  have hs' := hW.isSheet_bandTurn hC hs hdη.2
  obtain ⟨J⟩ := hW.nonempty_homeomorph_bandTurn hC hs hS
    (by rw [hrest]; exact (isCompact_range (he.continuous.comp
      (Continuous.prodMk_left 1))).isClosed) hq hqi hqim hq0
  have hA' : Nonempty (P.sheet φ' ≃ₜ Circle × Icc (0 : ℝ) 1) := ⟨J.symm.trans hA.some⟩
  have hconn' : IsConnected (P.sheet φ') := by
    have := isConnected_iff_connectedSpace.1 hconn
    exact isConnected_iff_connectedSpace.2 (J.surjective.connectedSpace J.continuous)
  have hnull' : ¬ IsNullSheet P φ' := fun h =>
    hnull (h.of_class (hC.exists_class_bandTurn hW.contMDiff.continuous))
  have hsignN : ∀ y ∈ N₀, 0 < P.sign y := fun y hy => hy.2.symm ▸ hW.pos
  have hd' : Disjoint (P.rim φ') P.sutures := by
    rw [hrim', disjoint_left]
    rintro y (⟨v, rfl⟩ | hy) hy'
    exacts [(hsign v).2.ne hy'.2, (hsignN y hy).ne' hy'.2]
  obtain ⟨g, hg, hgi, hgE, hg0, hg1, hgs, hgim⟩ := hW.exists_annulus
  have hN₀c : IsPreconnected N₀ := by
    have : PreconnectedSpace Circle := inferInstance
    rw [show N₀ = g '' (univ ×ˢ {0}) from hg0.symm]
    exact (isPreconnected_univ.prod isPreconnected_singleton).image g (hg.mono
      (prod_mono_right (singleton_subset_iff.2 (left_mem_Icc.2 zero_le_one))))
  have hone : ∀ {y z : N}, z ∈ connectedComponentIn (P.rim φ') y → 0 < P.sign z →
      y ∈ P.rim φ' → 0 < P.sign y := fun {y z} hz hz0 hy => by
    by_contra! hle
    obtain ⟨v, hv, hv0⟩ := isPreconnected_connectedComponentIn.intermediate_value
      (mem_connectedComponentIn hy) hz P.continuous_sign.continuousOn ⟨hle, hz0.le⟩
    have hvr := connectedComponentIn_subset _ _ hv
    exact disjoint_left.1 hd' hvr ⟨hvr.1, hv0⟩
  have hcompN : ∀ y ∈ N₀, connectedComponentIn (P.rim φ') y = N₀ := fun y hy => by
    refine Subset.antisymm (fun z hz => ?_)
      (hN₀c.subset_connectedComponentIn hy (hrim'.symm ▸ subset_union_right))
    rcases hrim'.le (connectedComponentIn_subset _ _ hz) with ⟨v, rfl⟩ | h
    · exact absurd (hone (z := y) (connectedComponentIn_eq hz ▸ mem_connectedComponentIn
        (hrim'.ge (Or.inr hy))) (hsignN y hy) (hrim'.ge (Or.inl ⟨v, rfl⟩))) (hsign v).2.not_gt
    · exact h
  have hcompR : ∀ v, connectedComponentIn (P.rim φ') (e (v, 1)) =
      connectedComponentIn (P.rim φ) (e (v, 1)) := fun v => by
    rw [(hcomp v).2]
    have hmem : e (v, 1) ∈ P.rim φ' := hrim'.ge (Or.inl ⟨v, rfl⟩)
    refine Subset.antisymm (fun z hz => ?_) ((isPreconnected_range (he.continuous.comp
      (Continuous.prodMk_left 1))).subset_connectedComponentIn (mem_range_self v)
        (hrim'.symm ▸ subset_union_left))
    rcases hrim'.le (connectedComponentIn_subset _ _ hz) with h | h
    · exact h
    · exact absurd (hone hz (hsignN z h) hmem) (hsign v).2.not_gt
  obtain ⟨y₀, hy₀⟩ : N₀.Nonempty :=
    ⟨_, hg0.le (mem_image_of_mem g
      (show ((1 : Circle), (0 : ℝ)) ∈ univ ×ˢ {0} from ⟨trivial, rfl⟩))⟩
  have hannulus : IsProductAnnulus P φ' := by
    refine ⟨hs', hconn', hnull', hA', hd', ⟨y₀, hrim'.ge (Or.inr hy₀), hN₀E hy₀,
      (hsignN y₀ hy₀).le⟩, ⟨e (1, 1), hrim'.ge (Or.inl ⟨1, rfl⟩),
      (hrim.ge (Or.inr ⟨1, rfl⟩)).1, (hsign 1).2.le⟩, fun y hy => ?_⟩
    rintro ⟨f, hf, hfS, hfi, hfy⟩
    rcases hrim'.le hy with ⟨v, rfl⟩ | hyN
    · rw [hcompR v] at hfy
      exact hess _ (hrim.ge (Or.inr ⟨v, rfl⟩)) ⟨f, hf, hfS, hfi, hfy⟩
    rw [hcompN y hyN] at hfy
    -- a disc of the new circle continues along the strip to the old one
    have hmemI : ∀ u : I, (u : ℝ) ∈ Icc (0 : ℝ) 1 := fun u => u.2
    let E : Circle × I → N := fun p => q (c (p.1, p.2))
    have hE : Continuous E := hq.comp_continuous (hS.continuousOn.comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
        fun p => ⟨trivial, hmemI p.2⟩) fun p => mem_image_of_mem c ⟨trivial, hmemI p.2⟩
    have hEi : Injective E := fun p p' h => by
      have h1 := hS.injOn ⟨trivial, hmemI p.2⟩ ⟨trivial, hmemI p'.2⟩
        (hqi (mem_image_of_mem c ⟨trivial, hmemI p.2⟩) (mem_image_of_mem c ⟨trivial, hmemI p'.2⟩) h)
      exact Prod.ext (Prod.ext_iff.1 h1).1 (Subtype.ext (Prod.ext_iff.1 h1).2)
    have hEend : N₀ = range fun u => E (u, 1) := by
      refine Subset.antisymm (fun z hz => ?_) ?_
      · obtain ⟨y, hy, rfl⟩ := hqim.ge (show z ∈ {y ∈ S | d ≤ P.sign y} from ⟨hz.1, hz.2.ge⟩)
        obtain ⟨⟨b, t⟩, ⟨-, rfl : t = 1⟩, rfl⟩ := (hq1 y hy).1 hz.2
        exact ⟨b, rfl⟩
      · rintro _ ⟨u, rfl⟩
        have hu : c (u, 1) ∈ S := mem_image_of_mem c ⟨trivial, hmemI 1⟩
        exact ⟨(hqim.le (mem_image_of_mem q hu)).1, (hq1 _ hu).2 ⟨(u, 1), ⟨trivial, rfl⟩, rfl⟩⟩
    obtain ⟨f', hf', hfi', hsub, hfS'⟩ :=
      Piece.exists_disc_other_end hE hEi hf hfi 1 0 (hfy.trans hEend)
    refine hess _ hx.1 ⟨f', hf', fun z hz => ?_, hfi', ?_⟩
    · rcases hsub (mem_image_of_mem f' hz) with ⟨u, hu, huz⟩ | ⟨p, hp⟩
      · exact huz ▸ hfS hu
      · rw [← hp]
        exact Piece.edge_subset_side (hS.mapsTo.image_subset
          (hqim.le (mem_image_of_mem q (mem_image_of_mem c ⟨trivial, hmemI p.2⟩))).1)
    · rw [hfS', (hcomp a).1, ← hcC]
      ext z
      constructor
      · rintro ⟨u, rfl⟩
        exact ⟨(u, 0), ⟨trivial, rfl⟩, (hq0 u).symm⟩
      · rintro ⟨⟨u, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩
        exact ⟨u, hq0 u⟩
  have hns' : ¬ ∀ y ∈ P.rim φ', P.IsParallelToFilled φ' y := fun h => by
    obtain ⟨-, c', h1, h2, h3, h4, h5, h6⟩ := h (e (1, 1)) (hrim'.ge (Or.inl ⟨1, rfl⟩))
    exact hrestpar 1 ⟨hrim.ge (Or.inr ⟨1, rfl⟩), c', h1, h2, h3, hcompR 1 ▸ h4, h5, h6⟩
  have hpar : ∀ y, P.IsParallelToFilled φ' y → y ∈ N₀ := fun y hy => by
    rcases hrim'.le hy.1 with ⟨v, rfl⟩ | h
    · obtain ⟨-, c', h1, h2, h3, h4, h5, h6⟩ := hy
      exact absurd ⟨hrim.ge (Or.inr ⟨v, rfl⟩), c', h1, h2, h3, hcompR v ▸ h4, h5, h6⟩ (hrestpar v)
    · exact h
  have hcoh : P.HasCoherentRim φ' := fun y hy => by
    have hyN := hpar y hy
    refine ⟨g, hg, hgi, hgE, by rw [hcompN y hyN]; exact hg0, hg1,
      fun θ s hs => (hgs θ s hs).ne', fun θ => ?_⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    refine mul_neg_of_pos_of_neg (hgs θ s ⟨hs.1.le, hs.2⟩) ?_
    show (P.bandTurn ψ Φ η H _).im < 0
    rw [hC.bandTurn_edge (hgE ⟨trivial, hs.1.le, hs.2.le⟩)]
    exact hgim θ s hs
  refine ⟨φ', ?_, ⟨w, by linarith [hW.two_mul_le, hW.pos], hW.le_one, fun y hy => ?_,
    fun y hy => hW.level_mem_filledBand y (hpar y hy).1 (hpar y hy).2⟩, hannulus⟩
  · rcases hannulus.hasNormalRim hns' with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · exact ⟨h1, h2, hcoh⟩
    · rw [Piece.rim_conj] at h1 h2
      exact ⟨h1, h2, hcoh⟩
  have hne : Circle.exp π ≠ 1 := fun h => by
    have := congrArg Subtype.val h
    norm_num [Circle.coe_exp] at this
  have hd0 := hW.pos
  rcases hW.band y hy with h | h
  · refine ⟨fun s => π + 2 * π * smoothTransition (s / (2 * d)), fun s _ t _ hst => by
      have := smoothTransition.monotone (div_le_div_of_nonneg_right hst (by linarith : 0 ≤ 2 * d))
      nlinarith [Real.pi_pos], (continuous_const.add (continuous_const.mul
        (smoothTransition.continuous.comp (continuous_id.div_const _)))).continuousOn, ?_, ?_,
      fun z hz => ?_⟩
    · show Circle.exp (π + 2 * π * smoothTransition (-w / (2 * d))) ≠ 1
      rwa [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (by linarith [hW.two_mul_le]) (by linarith)), mul_zero, add_zero]
    · show Circle.exp (π + 2 * π * smoothTransition (w / (2 * d))) ≠ 1
      rwa [smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 hW.two_mul_le), mul_one,
        Circle.exp_add, Circle.exp_two_pi, mul_one]
    · obtain ⟨h1, h2⟩ := h z hz
      show P.bandTurn ψ Φ η H z =
        ((Circle.exp (π + 2 * π * smoothTransition (P.sign z / (2 * d))) : Circle) : ℂ)
      rw [hC.bandTurn_edge (connectedComponentIn_subset _ _ hz).1, Piece.weightTurn, h1, h2,
        one_mul, Circle.exp_add, Circle.coe_mul]
      simp [Circle.coe_exp]
  · refine ⟨fun _ => π, monotoneOn_const, continuousOn_const, hne, hne, fun z hz => ?_⟩
    obtain ⟨h1, h2⟩ := h z hz
    show P.bandTurn ψ Φ η H z = ((Circle.exp π : Circle) : ℂ)
    rw [hC.bandTurn_edge (connectedComponentIn_subset _ _ hz).1, Piece.weightTurn, h1, h2]
    simp [Circle.coe_exp]

/-- If some product annulus is minus one about the filled sutures and not both its circles are
parallel to them, some product annulus has a normal rim and a band rim. -/
theorem IsProductAnnulus.exists_normal_bandRim [NormalSpace N] (hφ : IsProductAnnulus P φ)
    (hflat : ∀ x ∈ P.filled, ∀ᶠ y in 𝓝 x, φ y = -1)
    (hns : ¬ ∀ x ∈ P.rim φ, P.IsParallelToFilled φ x) :
    ∃ φ', IsProductSheet P φ' ∧ P.HasBandRim φ' ∧ IsProductAnnulus P φ' := by
  suffices ∃ φ', P.HasNormalRim φ' ∧ P.HasBandRim φ' ∧ IsProductAnnulus P φ' by
    obtain ⟨φ', h1, h2, h3⟩ := this
    exact ⟨φ', ⟨h1, Or.inl h3⟩, h2, h3⟩
  by_cases hex : ∃ x, P.IsParallelToFilled φ x
  swap
  · push Not at hex
    refine ⟨φ, ?_, hasBandRim_of_flat hflat hex, hφ⟩
    have hcoh : P.HasCoherentRim φ := fun x hx => absurd hx (hex x)
    rcases hφ.hasNormalRim hns with h | ⟨h1, h2, -⟩
    · exact h
    · rw [Piece.rim_conj] at h1 h2
      exact ⟨h1, h2, hcoh⟩
  obtain ⟨ψ, hN, hψ, hflat', hns', x, hx⟩ : ∃ ψ, P.HasNormalRim ψ ∧ IsProductAnnulus P ψ ∧
      (∀ x ∈ P.filled, ∀ᶠ y in 𝓝 x, ψ y = -1) ∧
      (¬ ∀ x ∈ P.rim ψ, P.IsParallelToFilled ψ x) ∧ ∃ x, P.IsParallelToFilled ψ x := by
    rcases hφ.hasNormalRim hns with h | h
    · exact ⟨φ, h, hφ, hflat, hns, hex⟩
    · have hiff : ∀ x, P.IsParallelToFilled (starRingEnd ℂ ∘ φ) x ↔ P.IsParallelToFilled φ x :=
        fun x => by simp only [Piece.IsParallelToFilled, rim_conj']
      obtain ⟨x, hx⟩ := hex
      exact ⟨_, h, hφ.conj, fun x hx => (hflat x hx).mono fun y hy => by simp [hy],
        fun h' => hns fun x hx => (hiff x).1 (h' x ((rim_conj' (P := P) (φ := φ)).symm ▸ hx)),
        x, (hiff x).2 hx⟩
  have hxd : P.sign x ≠ 0 := fun h0 => disjoint_left.1 hψ.2.2.2.2.1 hx.1 ⟨hx.1.1, h0⟩
  rcases hxd.lt_or_gt with hlt | hgt
  · obtain ⟨φ', h1, h2, h3⟩ := exists_turned hψ.neg hN.neg
      (fun x hx => (hflat' x hx).mono fun y hy => by simp [hy])
      (fun h => hns' fun y hy => Piece.isParallelToFilled_neg.1
        (h y (show y ∈ P.rim (starRingEnd ℂ ∘ ψ) from (rim_conj' (P := P) (φ := ψ)).symm ▸ hy)))
      (Piece.isParallelToFilled_neg.2 hx) (show 0 < -P.sign x by linarith)
    have h1' := h1.neg
    have h2' := h2.neg
    have h3' := h3.neg
    rw [Piece.neg_neg_eq] at h1' h2' h3'
    exact ⟨_, h1', h2', h3'⟩
  · exact exists_turned hψ hN hflat' hns' hx hgt

end Canon.Sutured

end
