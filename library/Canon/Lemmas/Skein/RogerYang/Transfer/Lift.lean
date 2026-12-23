/-
Every link is isotopic to a tangle over the surface with discs removed.
-/
import Canon.Lemmas.Analysis.SmoothClamp
import Canon.Lemmas.Skein.RogerYang.Transfer.Push
import Canon.Lemmas.Skein.RogerYang.Transfer.Spread
import Canon.Lemmas.Skein.RogerYang.Transfer.Stretch
import Canon.Lemmas.Skein.RogerYang.Transfer.Up
import Canon.Lemmas.Skein.Wall.Basic

/-!
# Links as tangles over the body

Every generalized framed link is isotopic to a boundary tangle over the surface with discs
removed: straighten its ends, turn them away from the discs, and stretch the surface radially
until the link avoids the discs.  The ends keep their punctures.

## Main results

* `Skein.RogerYang.Holes.exists_tangle_of_mapsTo`: a link in the body is a tangle.
* `Skein.RogerYang.Holes.exists_push_eq`: every link is isotopic to a tangle over the body.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold Metric

noncomputable section

namespace Skein.RogerYang.Holes

open Straighten

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar} (H : Holes V)
  {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- A periodic map which sends the strip `|t| ≤ 1` into an open set sends a wider strip into it. -/
theorem exists_narrow {f : ℝ × ℝ → Sbar} (hf : Continuous f)
    (hper : ∀ s t, f (s + 1, t) = f (s, t)) {O : Set Sbar} (hO : IsOpen O)
    (h : ∀ s t, |t| ≤ 1 → f (s, t) ∈ O) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, |t| ≤ 1 → φ =ᶠ[𝓝 t] id) ∧
      ∀ s t, f (s, φ t) ∈ O := by
  have hK : Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ⊆ f ⁻¹' O := fun p hp =>
    h p.1 p.2 (abs_le.2 hp.2)
  obtain ⟨η, hη, hsub⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_cthickening_subset_open (hO.preimage hf) hK
  obtain ⟨φ, hφ, -, hid, hb⟩ := SmoothReparam.exists_clamp (a := 1 + η / 2) (b := 1 + η)
    (by linarith) (by linarith)
  refine ⟨φ, hφ, fun t ht => ?_, fun s t => ?_⟩
  · filter_upwards [(continuous_abs.tendsto t).eventually
      (Iio_mem_nhds (show |t| < 1 + η / 2 by linarith))] with y hy
    exact hid y (le_of_lt hy)
  · have hp : Function.Periodic (fun s => f (s, φ t)) 1 := fun s => hper s _
    have e := hp.sub_int_mul_eq ⌊s⌋ (x := s)
    rw [mul_one] at e
    rw [← e]
    refine hsub (mem_cthickening_of_dist_le _ (Int.fract s, max (-1) (min 1 (φ t))) η _
      ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
        ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩ ?_)
    rw [Int.fract, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
    obtain ⟨h1, h2⟩ := abs_lt.1 (hb t)
    rcases le_total (φ t) (-1) with h4 | h4
    · rw [min_eq_right (by linarith), max_eq_left h4]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · rcases le_total 1 (φ t) with h3 | h3
      · rw [min_eq_left h3, max_eq_right (by norm_num)]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      · rw [min_eq_right h3, max_eq_right h4, sub_self, abs_zero]
        exact hη.le

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- A point strictly outside every disc is in the interior of the body. -/
theorem mem_interior_body {x : Sbar}
    (hx : ∀ v, x ∈ (H.chart v).source → H.radius v < ‖H.chart v x - H.center v‖) :
    x ∈ interior H.body := by
  by_contra hi
  have hb : x ∈ H.body := fun hmem => by
    obtain ⟨v, hv, hd⟩ := mem_iUnion.1 hmem
    rw [mem_preimage, mem_ball, dist_eq_norm] at hd
    exact (hx v hv).not_gt hd
  obtain ⟨v, hv, he⟩ := H.exists_of_notMem_interior hb hi
  exact (hx v hv).ne' he

/-- A map into the thickened body is smooth when it is so as a map into the surface. -/
theorem contMDiffWithinAt_incl_comp {x : ℝ × ℝ} {s : Set (ℝ × ℝ)} {f : ℝ × ℝ → H.body × ℝ}
    (hf : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (H.incl ∘ f) s x) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ f s x :=
  (SubdomainChart.contMDiffWithinAt_of_comp_val H.exists_subdomainChart hf.fst).prodMk hf.snd

/-- A link of the surface lying in the body, inside except at the punctures, is a tangle. -/
theorem exists_tangle_of_mapsTo (h : IsLinkParam V c a)
    (hint : ∀ q ∈ bandSystemSet c a, q.1 ∉ V → q.1 ∈ interior H.body) :
    ∃ (c' : Fin n → ℝ × ℝ → H.body × ℝ) (a' : Fin m → ℝ × ℝ → H.body × ℝ)
      (_ : IsTangleParam (𝓡∂ 2) H.marks c' a'),
      bandSystemSet (fun i => H.incl ∘ c' i) (fun j => H.incl ∘ a' j) = bandSystemSet c a ∧
      ∀ j, EqOn (H.incl ∘ a' j) (a j) bandRect := by
  obtain ⟨hc, hcV, hsm, hinj, hemb, hmem, hvert, hmono, hdisj⟩ := h
  -- the annuli, narrowed into the interior
  have hband : ∀ i, ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, |t| ≤ 1 → φ =ᶠ[𝓝 t] id) ∧
      ∀ s t, (c i (s, φ t)).1 ∈ interior H.body := fun i =>
    exists_narrow (continuous_fst.comp (hc.1 i).continuous)
      (fun s t => congrArg Prod.fst (hc.2.1 i s t)) isOpen_interior fun s t ht =>
      hint _ (Or.inl ⟨i, s, t, ht, rfl⟩) (hcV _ ⟨i, s, t, ht, rfl⟩)
  choose φ hφ hφ1 hφi using hband
  let c' : Fin n → ℝ × ℝ → H.body × ℝ := fun i p =>
    (⟨_, interior_subset (hφi i p.1 p.2)⟩, (c i (p.1, φ i p.2)).2)
  have hcc : ∀ i s t, |t| ≤ 1 → H.incl (c' i (s, t)) = c i (s, t) := fun i s t ht => by
    show c i (s, φ i t) = c i (s, t)
    rw [(hφ1 i t ht).eq_of_nhds]
    rfl
  -- the arcs
  have hbody : ∀ j, ∀ p ∈ bandRect, (a j p).1 ∈ H.body := fun j p hp => by
    by_cases hV : (a j p).1 ∈ V
    · exact H.subset_body hV
    · exact interior_subset (hint _ (Or.inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ hp⟩)) hV)
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, by norm_num⟩
  classical
  let a' : Fin m → ℝ × ℝ → H.body × ℝ := fun j p =>
    if hp : p ∈ bandRect then (⟨_, hbody j p hp⟩, (a j p).2) else (⟨_, hbody j _ h00⟩, 0)
  have haa : ∀ j, EqOn (H.incl ∘ a' j) (a j) bandRect := fun j p hp => by
    simp only [Function.comp_apply, a', dif_pos hp]
    rfl
  have hcset : ∀ i p, |p.2| ≤ 1 → c' i p ∈ bandSet c' := fun i p hp => ⟨i, p.1, p.2, hp, rfl⟩
  have hincl : ∀ q ∈ bandSystemSet c' a', H.incl q ∈ bandSystemSet c a := by
    rintro q (⟨i, s, t, ht, rfl⟩ | hq)
    · exact Or.inl ⟨i, s, t, ht, (hcc i s t ht).symm⟩
    · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hq
      exact Or.inr (mem_iUnion.2 ⟨j, p, hp, (haa j hp).symm⟩)
  have hbd : ∀ q : H.body × ℝ, H.incl q ∈ bandSystemSet c a →
      (q ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (H.body × ℝ) ↔ (H.incl q).1 ∈ V) := fun q hq => by
    rw [TangleStack.mem_boundary_prod_real_iff]
    refine ⟨fun hb => by_contra fun hV => ?_, fun hV => H.marks_subset_boundary hV⟩
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint q.1).1
      (SubdomainChart.isInteriorPoint_of_mem_interior H.exists_subdomainChart (hint _ hq hV)) hb
  have hcd : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (c' i) := fun i p =>
    H.contMDiffWithinAt_incl_comp ((hc.1 i).comp
      (contDiff_fst.prodMk ((hφ i).comp contDiff_snd)).contMDiff p)
  have had : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (a' j) bandRect := fun j p hp =>
    H.contMDiffWithinAt_incl_comp (((hsm j).congr (haa j)) p hp)
  have hbc : bandSet c = H.incl '' bandSet c' := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨i, s, t, ht, rfl⟩
      exact ⟨_, hcset i (s, t) ht, hcc i s t ht⟩
    · rintro _ ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩
      exact ⟨i, s, t, ht, (hcc i s t ht).symm⟩
  have hba : arcBandSet a = H.incl '' arcBandSet a' := by
    rw [← TangleStack.arcBandSet_comp]
    exact iUnion_congr fun j => ((haa j).image_eq).symm
  refine ⟨c', a', ⟨⟨⟨hcd, fun i s t => ?_, fun i s t ht => ?_, fun i i' s t s' t' ht ht' e => ?_,
    fun i s t ht => ?_⟩, had, fun j p hp => ?_, fun j j' p hp p' hp' e => ?_, fun j p hp => ?_,
    ?_⟩, fun j t ht s hs => ?_, fun j t ht => ?_, fun p hp q hq hpb hqb hco he => ?_⟩, ?_, haa⟩
  · refine H.injective_incl ?_
    show c i (s + 1, φ i t) = c i (s, φ i t)
    exact hc.2.1 i s _
  · have e : H.incl ∘ c' i =ᶠ[𝓝 (s, t)] c i := by
      filter_upwards [continuousAt_snd.eventually (hφ1 i t ht)] with p hp
      show c i (p.1, φ i p.2) = c i p
      rw [hp]
      rfl
    have h1 := hc.2.2.1 i s t ht
    rw [← e.mfderiv_eq, mfderiv_comp (s, t) (H.contMDiff_incl.mdifferentiable (by simp) _)
      ((hcd i).mdifferentiable (by simp) _)] at h1
    exact fun x y hxy => h1 (congrArg (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      H.incl (c' i (s, t))) hxy)
  · exact hc.2.2.2.1 i i' s t s' t' ht ht'
      ((hcc i s t ht).symm.trans ((congrArg H.incl e).trans (hcc i' s' t' ht')))
  · refine ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint _ |>.2 fun hb => ?_
    have hq : H.incl (c' i (s, t)) ∈ bandSystemSet c a := Or.inl ⟨i, s, t, ht, (hcc i s t ht).symm⟩
    exact hcV _ ⟨i, s, t, ht, (hcc i s t ht).symm⟩ ((hbd _ hq).1 hb)
  · have h1 := hinj j p hp
    rw [← mfderivWithin_congr_of_mem (fun q hq => haa j hq) hp,
      mfderiv_comp_mfderivWithin p (H.contMDiff_incl.mdifferentiable (by simp) _)
        ((had j p hp).mdifferentiableWithinAt (by simp))
        (TangleStack.uniqueMDiffOn_bandRect p hp)] at h1
    exact fun x y hxy => h1 (congrArg (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      H.incl (a' j p)) hxy)
  · exact hemb j j' p hp p' hp' ((haa j hp).symm.trans ((congrArg H.incl e).trans (haa j' hp')))
  · rw [hbd _ (hincl _ (Or.inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ hp⟩))),
      show (H.incl (a' j p)).1 = (a j p).1 from congrArg Prod.fst (haa j hp)]
    exact hmem j p hp
  · rw [disjoint_left]
    intro q hq hq'
    exact disjoint_left.1 hdisj (hbc ▸ mem_image_of_mem _ hq) (hba ▸ mem_image_of_mem _ hq')
  · have ht' : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    have h0 : ∀ r ∈ Icc (-1 : ℝ) 1, ((a' j (t, r)).1 : Sbar) = (a j (t, r)).1 := fun r hr =>
      congrArg Prod.fst (haa j (show (t, r) ∈ bandRect from ⟨ht', hr⟩))
    refine ⟨show ((a' j (t, s)).1 : Sbar) ∈ V from ?_, Subtype.ext ?_⟩
    · rw [h0 s hs]
      exact (hmem j (t, s) ⟨ht', hs⟩).2 (by rcases ht with rfl | rfl <;> simp)
    · rw [h0 s hs, h0 0 (by norm_num)]
      exact hvert j t ht s hs
  · have ht' : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    exact (hmono j t ht).congr fun r hr =>
      (congrArg Prod.snd (haa j (show (t, r) ∈ bandRect from ⟨ht', hr⟩))).symm
  · refine Prod.ext ?_ he
    have hfin : H.marks.Finite := H.finite.preimage Subtype.val_injective.injOn
    have hm : ∀ r ∈ bandSystemSet c' a', r ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (H.body × ℝ) →
        r.1 ∈ H.marks := fun r hr hrb => (hbd r (hincl r hr)).1 hrb
    have : Finite H.marks := hfin.to_subtype
    rw [connectedComponentIn_eq_image (hm p hp hpb), connectedComponentIn_eq_image (hm q hq hqb),
      connectedComponent_eq_singleton, connectedComponent_eq_singleton] at hco
    simpa using hco
  · rw [TangleStack.bandSystemSet_comp, bandSystemSet, image_union, ← hbc, ← hba]
    rfl

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- Near the punctures a link with upward ends is upward. -/
theorem exists_clearance (h : IsLinkParam V c a)
    (hup : ∀ k e, ∃ δ, H.IsUp a k e δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ q ∈ bandSystemSet c a, q.1 ∉ V →
      ∀ v, q.1 ∈ (H.chart v).source → ε ≤ ‖H.chart v q.1 / (H.radius v : ℂ)‖ ∨
        ∃ t : ℝ, 0 < t ∧ H.chart v q.1 = (t : ℂ) * Complex.I := by
  choose δ hδ hh w hst using hup
  have : Finite V := H.finite.to_subtype
  let P : Fin m → Set (ℝ × ℝ) := fun k =>
    bandRect ∩ {p | δ k false ≤ p.1 ∧ p.1 ≤ 1 - δ k true}
  have hP : ∀ k, IsCompact (P k) := fun k =>
    ((isCompact_Icc.prod isCompact_Icc : IsCompact bandRect)).inter_right
      ((isClosed_le continuous_const continuous_fst).inter
        (isClosed_le continuous_fst continuous_const))
  let K : Set Sbar := Prod.fst '' (bandSet c ∪ ⋃ k, a k '' P k)
  have hK : IsCompact K := ((bandSet_eq_iUnion c ▸ isCompact_iUnion fun i =>
    h.1.isCompact_band i).union (isCompact_iUnion fun k => (hP k).image_of_continuousOn
      ((h.2.2.1 k).continuousOn.mono inter_subset_left))).image continuous_fst
  have hKV : ∀ x ∈ K, x ∉ V := by
    rintro _ ⟨q, hq, rfl⟩ hV
    rcases hq with hq | hq
    · exact h.2.1 q hq hV
    · obtain ⟨k, p, ⟨hp, hp0, hp1⟩, rfl⟩ := mem_iUnion.1 hq
      rcases ((h.isArcParam k).mem_iff p hp).1 hV with e | e
      · linarith [(hst k false).1.1]
      · linarith [(hst k true).1.1]
  have hev : ∀ v : V, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ (H.chart v).source,
      ‖H.chart v x / (H.radius v : ℂ)‖ < ε → x ∉ K := fun v => by
    have hv := H.isEndChart v
    have h0 : ∀ᶠ z in 𝓝 (0 : ℂ), (H.chart v).symm z ∉ K := by
      have hc := (H.chart v).continuousAt_symm (hv.map_self ▸ (H.chart v).map_source hv.mem_source)
      refine hc.tendsto.eventually (hK.isClosed.isOpen_compl.mem_nhds ?_)
      rw [← hv.map_self, (H.chart v).left_inv hv.mem_source]
      exact fun hx => hKV _ hx v.2
    obtain ⟨d, hd, hd'⟩ := Metric.eventually_nhds_iff.1 h0
    filter_upwards [Ioc_mem_nhdsGT (div_pos hd (H.radius_pos v))] with ε hε x hx hlt
    rw [← (H.chart v).left_inv hx]
    refine hd' ?_
    rw [dist_zero_right]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (H.radius_pos v).le] at hlt
    exact (div_lt_div_iff_of_pos_right (H.radius_pos v)).1 (hlt.trans_le hε.2)
  obtain ⟨ε, hε, hεv⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsGT zero_lt_one) (eventually_all.2 hev)).exists
  refine ⟨ε, hε.1, hε.2, fun q hq hqV v hv => or_iff_not_imp_left.2 fun hlt => ?_⟩
  have hqK := hεv v q.1 hv (not_le.1 hlt)
  rcases hq with hq | hq
  · exact absurd ⟨q, Or.inl hq, rfl⟩ hqK
  obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 hq
  obtain ⟨e, he⟩ : ∃ e, (endFlip e p).1 < δ k e := by
    by_contra hne
    push Not at hne
    refine hqK ⟨_, Or.inr (mem_iUnion.2 ⟨k, p, ⟨hp, by simpa [endFlip] using hne false, ?_⟩, rfl⟩),
      rfl⟩
    have := hne true
    simp only [endFlip] at this
    linarith
  have hpe := mapsTo_endFlip e hp
  obtain ⟨hmem, heq⟩ := (hst k e).2.2.2 (endFlip e p) ⟨⟨hpe.1.1, he.le⟩, hpe.2⟩
  simp only [Function.comp_apply, endFlip_endFlip] at heq
  have hvm := h.endPoint_mem k e
  rw [H.chartFun_of_mem hvm] at heq hmem
  have e1 : (a k p).1 = (H.chart ⟨_, hvm⟩).symm (straightFst Complex.I (endFlip e p)) :=
    congrArg Prod.fst heq
  obtain rfl : v = ⟨_, hvm⟩ := not_not.1 fun hne =>
    disjoint_left.1 (H.disjoint hne) hv (e1 ▸ (H.chart _).map_target hmem)
  refine ⟨(endFlip e p).1, lt_of_le_of_ne hpe.1.1 fun h0 => hqV ?_, ?_⟩
  · rw [e1, straightFst, ← h0, zero_smul]
    rw [← (H.isEndChart ⟨_, hvm⟩).map_self,
      (H.chart ⟨_, hvm⟩).left_inv (H.isEndChart ⟨_, hvm⟩).mem_source]
    exact hvm
  · rw [e1, (H.chart ⟨_, hvm⟩).right_inv hmem]
    rfl

/-- **Every link is isotopic to a tangle over the body**, with the same punctures at its ends. -/
theorem exists_push_eq (h : IsLinkParam V c a) :
    ∃ (c' : Fin n → ℝ × ℝ → H.body × ℝ) (a' : Fin m → ℝ × ℝ → H.body × ℝ)
      (h' : IsTangleParam (𝓡∂ 2) H.marks c' a'),
      LinkClass.mk (H.push (StatedTangle.ofParam h' fun _ _ => ())) = LinkClass.mk (linkOf h) ∧
      ∀ j e, ((a' j (endFlip e (0, 0))).1 : Sbar) = endPoint (a j) e := by
  obtain ⟨a₁, h₁, hmk₁, hpt₁, hup⟩ := H.exists_forall_isUp h
  obtain ⟨ε, hε, hε1, hclear⟩ := H.exists_clearance h₁ hup
  obtain ⟨Θ, hΘ, hray, hout⟩ := exists_stretch hε hε1
  have h0 : ∀ t, Θ t 0 = 0 := fun t => by
    obtain ⟨k, -, e⟩ := hray t 0
    rw [e, mul_zero]
  have h₂ := H.isLinkParam_spread hΘ h0 h₁ 1
  have hint : ∀ q ∈ bandSystemSet (fun i => Prod.map (H.spread Θ 1) id ∘ c i)
      (fun j => Prod.map (H.spread Θ 1) id ∘ a₁ j), q.1 ∉ V → q.1 ∈ interior H.body := by
    rw [TangleStack.bandSystemSet_comp]
    rintro _ ⟨q, hq, rfl⟩ hqV
    refine H.mem_interior_body fun v hv => ?_
    have hqV' : q.1 ∉ V := fun hh => hqV ((H.spread_mem_iff hΘ h0 1 _).2 hh)
    have hx : q.1 ∈ (H.chart v).source := by
      by_cases hex : ∃ w, q.1 ∈ (H.chart w).source
      · obtain ⟨w, hw⟩ := hex
        obtain rfl : w = v := not_not.1 fun hne =>
          disjoint_left.1 (H.disjoint hne) (H.spread_mem_source hΘ hw 1).1 hv
        exact hw
      · have := H.spread_of_notMem (Θ := Θ) (not_exists.1 hex) 1
        exact this ▸ hv
    show H.radius v < ‖H.chart v (H.spread Θ 1 q.1) - H.center v‖
    rw [(H.spread_mem_source hΘ hx 1).2, center, sub_neg_eq_add]
    have hr := H.radius_pos v
    rcases hclear q hq hqV' v hx with hbig | ⟨t, ht, ht'⟩
    · have h2 := hout _ hbig
      have h3 := norm_sub_le ((H.radius v : ℂ) * Θ 1 (H.chart v q.1 / (H.radius v : ℂ)) +
        (H.radius v : ℂ) * Complex.I) ((H.radius v : ℂ) * Complex.I)
      simp only [add_sub_cancel_right, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg hr.le] at h3
      nlinarith
    · obtain ⟨k, hk, hkz⟩ := hray 1 (H.chart v q.1 / (H.radius v : ℂ))
      have e : (H.radius v : ℂ) * ((k : ℂ) * ((t : ℂ) * Complex.I / (H.radius v : ℂ))) +
          (H.radius v : ℂ) * Complex.I = ((k * t + H.radius v : ℝ) : ℂ) * Complex.I := by
        have : (H.radius v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
        field_simp
        push_cast
        ring
      rw [hkz, ht', e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith [mul_pos hk ht]
  obtain ⟨c', a', h', heq, haa⟩ := H.exists_tangle_of_mapsTo h₂ hint
  refine ⟨c', a', h', ?_, fun j e => ?_⟩
  · refine Eq.trans ?_ hmk₁
    refine (Quot.sound (H.spread_isotopicB hΘ h0 h₁ rfl ?_)).symm
    show H.incl '' bandSystemSet c' a' = _
    rw [← TangleStack.bandSystemSet_comp, heq, TangleStack.bandSystemSet_comp]
  · have hp : endFlip e (0, 0) ∈ bandRect :=
      mapsTo_endFlip e (zero_mk_mem_endRect zero_le_one (by norm_num))
    rw [show ((a' j (endFlip e (0, 0))).1 : Sbar) = _ from congrArg Prod.fst (haa j hp), ← hpt₁ j e]
    exact H.spread_of_mem_set h0 (h₁.endPoint_mem j e) 1

end Skein.RogerYang.Holes
