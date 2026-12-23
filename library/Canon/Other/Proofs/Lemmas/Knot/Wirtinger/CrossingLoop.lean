import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.LabelHom
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.Meridian

/-!
# Loops through a box below a crossing

A loop that passes below one strand of a crossing, within a box below both, is the meridian of
that strand or its inverse. Going round the box shows that the meridians obey the Wirtinger
relation, and the loops of the box are products of these meridians and their inverses.

## Main results

* `Canon.LinkDiagram.Visits.isWirtingerLabelling_meridian`
* `Canon.LinkDiagram.Visits.CrossBox.edgeLoop_mem`
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace Canon.LinkDiagram.Visits

variable {D : LinkDiagram} {L : Link} {V : D.Visits L} {x₀ : ↥L.complement}
  (hx₀ : x₀ ∈ L.upperRegion) {g : Fin D.numCrossings × Fin 4 → FundamentalGroup ↥L.complement x₀}

namespace CrossBox

variable {c : Fin D.numCrossings} (C : V.CrossBox c)

/-- Two points in the same quarter are joined in the box among those seen from above. -/
lemma joinedIn {p p' : ↥L.complement} (hp : p ∈ C.carrier) (hp' : p' ∈ C.carrier)
    (ho : 0 < C.overCoord p * C.overCoord p') (hu : 0 < C.underCoord p * C.underCoord p') :
    JoinedIn (C.carrier ∩ L.upperRegion) p p' := by
  obtain ⟨γ, hγ⟩ := C.joined p hp p' hp'
  refine ⟨γ, fun τ => ⟨(hγ τ).1, (C.mem_upperRegion_iff (hγ τ).1).2 ⟨?_, ?_⟩⟩⟩
  · rw [(hγ τ).2.1]; exact lineMap_ne_zero_of_mul_pos ho τ
  · rw [(hγ τ).2.2]; exact lineMap_ne_zero_of_mul_pos hu τ

/-- A loop below one strand of a crossing is its meridian or the inverse of that. -/
private lemma edgeLoop_across {i : Fin L.numComponents} {t ε : ℝ} {p : ↥L.complement}
    (hp : p ∈ C.carrier) (honly : L.OnlyUnder i t p.1) {f h : ↥L.complement → ℝ}
    (hε : ε = 1 ∨ ε = -1) (hf : ContinuousOn f C.carrier) (hh : ContinuousOn h C.carrier)
    (hne : ∀ r ∈ C.carrier, r ∈ L.upperRegion → f r ≠ 0) (hp0 : h p ≠ 0)
    (hpush : ∀ᶠ v in 𝓝 (0 : ℝ), ∀ hX : L.push i t v p.1 ∈ L.complement,
      (⟨_, hX⟩ : ↥L.complement) ∈ C.carrier → v ≠ 0 → 0 < v * ε * f ⟨_, hX⟩)
    (hjoin : ∀ x ∈ C.carrier, ∀ y ∈ C.carrier, 0 < f x * f y → 0 < h x * h y →
      JoinedIn (C.carrier ∩ L.upperRegion) x y)
    {a b : ↥L.complement} (ha : f a < 0) (hb : 0 < f b) (ha' : 0 < h p * h a)
    (hb' : 0 < h p * h b) {γ : FundamentalGroup ↥L.complement x₀}
    (hγ : IsEdgeLoop L.upperRegion C.carrier a b γ) :
    γ = if 0 < ε then L.meridian hx₀ V.generic i t else (L.meridian hx₀ V.generic i t)⁻¹ := by
  have hR := L.isSimplyConnected_upperRegion
  have hPR := L.isPathConnected_upperRegion
  have hPC := C.isSimplyConnected.isPathConnected
  have hnear : ∀ᶠ x in 𝓝 p, x ∈ C.carrier ∧ 0 < h p * h x :=
    (show ∀ᶠ x in 𝓝 p, x ∈ C.carrier from C.isOpen.mem_nhds hp).and
      (((hh.continuousAt (C.isOpen.mem_nhds hp)).const_mul (h p)).eventually
        (eventually_gt_nhds (mul_self_pos.2 hp0)))
  obtain ⟨S, hpS, hSsub, hSp, hSs⟩ := Link.exists_simpleBox V.generic honly hnear
  have hside := S.eventually_side_mul_pos V.generic hpS hSs (ε₀ := ε) (C.isOpen.mem_nhds hp) hf hne
    (by rw [hSp]; exact hpush)
  obtain ⟨W, hWmem, hW⟩ := (eventually_nhdsWithin_iff.1 hside).exists_mem
  obtain ⟨u, hu, hlr⟩ := S.exists_left_right hpS hSs hWmem
  obtain ⟨hr, ⟨hrS, hrW⟩, hsr⟩ := hlr (-u) (by simp [abs_of_pos hu]) (by linarith)
  obtain ⟨hl, ⟨hlS, hlW⟩, hsl⟩ := hlr u (by simp [abs_of_pos hu]) hu.ne'
  set r : ↥L.complement := ⟨_, hr⟩
  set l : ↥L.complement := ⟨_, hl⟩
  have hsr' : S.side r < 0 := by nlinarith
  have hsl' : 0 < S.side l := by nlinarith
  have hrR := (S.mem_upperRegion_iff hrS).2 hsr'.ne
  have hlR := (S.mem_upperRegion_iff hlS).2 hsl'.ne'
  obtain ⟨hrC, hhr⟩ := hSsub hrS
  obtain ⟨hlC, hhl⟩ := hSsub hlS
  obtain ⟨μ, hμ⟩ := IsEdgeLoop.exists_of_simplyConnected hPR
    S.isSimplyConnected.isPathConnected hx₀ ⟨hrS, hrR⟩ ⟨hlS, hlR⟩
  have hμe : L.meridian hx₀ V.generic i t = μ := by
    rw [Link.meridian_eq' hx₀ V.generic S hpS honly]
    exact (S.isMeridianLoop_meridian hx₀).unique ⟨r, l, hsr', hsl', hμ⟩
  have hμC : IsEdgeLoop L.upperRegion C.carrier r l μ := hμ.mono fun x hx => (hSsub hx).1
  have hfr := hW r hrW hrR
  have hfl := hW l hlW hlR
  have same : ∀ {x y : ↥L.complement}, x ∈ C.carrier → y ∈ C.carrier → 0 < f x * f y →
      0 < h p * h x → 0 < h p * h y → JoinedIn (C.carrier ∩ L.upperRegion) x y :=
    fun hx hy hxy hx' hy' => hjoin _ hx _ hy hxy
      (by nlinarith [mul_pos hx' hy', mul_self_nonneg (h p)])
  rw [hμe]
  rcases hε with rfl | rfl
  · rw [if_pos one_pos]
    obtain ⟨δ, hδ⟩ := IsEdgeLoop.exists_of_simplyConnected hPR hPC hx₀ hγ.left_mem ⟨hrC, hrR⟩
    obtain ⟨η, hη⟩ := IsEdgeLoop.exists_of_simplyConnected hPR hPC hx₀ ⟨hlC, hlR⟩ hγ.right_mem
    have := ((hδ.mul hR hμC).mul hR hη).unique hR C.isSimplyConnected hγ
    rw [hδ.eq_one hR C.isSimplyConnected (same hγ.left_mem.1 hrC (by nlinarith) ha' hhr),
      hη.eq_one hR C.isSimplyConnected (same hlC hγ.right_mem.1 (by nlinarith) hhl hb'),
      mul_one, one_mul] at this
    exact this.symm
  · rw [if_neg (by norm_num)]
    obtain ⟨δ, hδ⟩ := IsEdgeLoop.exists_of_simplyConnected hPR hPC hx₀ hγ.left_mem ⟨hlC, hlR⟩
    obtain ⟨ν, hν⟩ := IsEdgeLoop.exists_of_simplyConnected hPR hPC hx₀
      (⟨hlC, hlR⟩ : l ∈ C.carrier ∩ _)
      (⟨hrC, hrR⟩ : r ∈ C.carrier ∩ _)
    obtain ⟨η, hη⟩ := IsEdgeLoop.exists_of_simplyConnected hPR hPC hx₀ ⟨hrC, hrR⟩ hγ.right_mem
    have hνμ : μ * ν = 1 :=
      (hν.mul hR hμC).unique hR C.isSimplyConnected (.refl hPR hx₀ ⟨hlC, hlR⟩)
    have := ((hδ.mul hR hν).mul hR hη).unique hR C.isSimplyConnected hγ
    rw [hδ.eq_one hR C.isSimplyConnected (same hγ.left_mem.1 hlC (by nlinarith) ha' hhl),
      hη.eq_one hR C.isSimplyConnected (same hrC hγ.right_mem.1 (by nlinarith) hhr hb'),
      mul_one, one_mul] at this
    rw [← this]
    exact eq_inv_of_mul_eq_one_right hνμ

variable (hg : V.HasEndValues (L.meridian hx₀ V.generic) g)

include hg in
/-- The loop below the upper strand in the direction of the lower one. -/
lemma edgeLoop_over {a b : ↥L.complement} {γ : FundamentalGroup ↥L.complement x₀}
    (ha : C.underCoord a < 0) (hb : 0 < C.underCoord b) (hab : 0 < C.overCoord a * C.overCoord b)
    (hγ : IsEdgeLoop L.upperRegion C.carrier a b γ) :
    γ = if D.isPositive c then g (c, 1) else (g (c, 1))⁻¹ := by
  obtain ⟨o, ho, ho2⟩ := C.exists_point
  obtain ⟨p, hp, hps, hpw⟩ := ho2 (if 0 < C.overCoord a then o / 2 else -(o / 2)) 0
    (by split_ifs <;> simp only [abs_neg, abs_of_pos (half_pos ho)] <;> linarith)
    (by simpa using ho)
  have hsign : 0 < C.overCoord p * C.overCoord a := by
    rw [hps]
    split_ifs with h
    · positivity
    · have : C.overCoord a < 0 := lt_of_le_of_ne (not_lt.1 h) fun h0 => by simp [h0] at hab
      nlinarith
  have hs0 : C.overCoord p ≠ 0 := left_ne_zero_of_mul hsign.ne'
  rw [edgeLoop_across hx₀ C hp (C.onlyUnder_over hp hpw hs0) (ε := D.realSign c)
    (f := C.underCoord) (h := C.overCoord) (by simp only [realSign]; split_ifs <;> simp)
    C.continuousOn_underCoord C.continuousOn_overCoord
    (fun r hr hR => ((C.mem_upperRegion_iff hr).1 hR).2) hs0 ?_
    (fun x hx y hy h1 h2 => C.joinedIn hx hy h2 h1) ha hb hsign
    (by nlinarith [mul_pos hsign hab, mul_self_nonneg (C.overCoord a)]) hγ,
    C.arc_over (V.isArcFunction_meridian hx₀) hg hp hpw]
  · by_cases hc : D.isPositive c = true <;> simp [realSign, hc]
  · filter_upwards [C.push_over p hp hpw] with v hv hX hC hv0
    linarith [hv hX hC hv0]

include hg in
/-- The loop below the lower strand in the direction of the upper one. -/
lemma edgeLoop_under {a b : ↥L.complement} {γ : FundamentalGroup ↥L.complement x₀}
    (ha : C.overCoord a < 0) (hb : 0 < C.overCoord b) (hab : 0 < C.underCoord a * C.underCoord b)
    (hγ : IsEdgeLoop L.upperRegion C.carrier a b γ) :
    γ = if D.isPositive c then (if 0 < C.underCoord a then g (c, 2) else g (c, 0))⁻¹
      else if 0 < C.underCoord a then g (c, 2) else g (c, 0) := by
  obtain ⟨o, ho, ho2⟩ := C.exists_point
  obtain ⟨p, hp, hps, hpw⟩ := ho2 0 (if 0 < C.underCoord a then o / 2 else -(o / 2))
    (by simpa using ho)
    (by split_ifs <;> simp only [abs_neg, abs_of_pos (half_pos ho)] <;> linarith)
  have hsign : 0 < C.underCoord p * C.underCoord a := by
    rw [hpw]
    split_ifs with h
    · positivity
    · have : C.underCoord a < 0 := lt_of_le_of_ne (not_lt.1 h) fun h0 => by simp [h0] at hab
      nlinarith
  have hw0 : C.underCoord p ≠ 0 := left_ne_zero_of_mul hsign.ne'
  rw [edgeLoop_across hx₀ C hp (C.onlyUnder_under hp hps hw0) (ε := -D.realSign c)
    (f := C.overCoord) (h := C.underCoord) (by simp only [realSign]; split_ifs <;> simp)
    C.continuousOn_overCoord C.continuousOn_underCoord
    (fun r hr hR => ((C.mem_upperRegion_iff hr).1 hR).1) hw0 ?_
    (fun x hx y hy h1 h2 => C.joinedIn hx hy h1 h2) ha hb hsign
    (by nlinarith [mul_pos hsign hab, mul_self_nonneg (C.underCoord a)]) hγ,
    C.arc_under (V.isArcFunction_meridian hx₀) hg hp hps hw0]
  · have hiff : (0 < C.underCoord p ↔ 0 < C.underCoord a) := pos_iff_pos_of_mul_pos hsign
    simp only [hiff]
    by_cases hc : D.isPositive c = true <;> simp [realSign, hc]
  · filter_upwards [C.push_under p hp hps] with v hv hX hC hv0
    linarith [hv hX hC hv0]

/-- One point in each quarter. -/
private lemma exists_quarters : ∃ q : Bool → Bool → ↥L.complement, ∀ s w,
    q s w ∈ C.carrier ∩ L.upperRegion ∧ (0 < C.overCoord (q s w) ↔ s = true) ∧
      (0 < C.underCoord (q s w) ↔ w = true) := by
  obtain ⟨o, ho, ho2⟩ := C.exists_point
  choose q hq hqs hqw using fun s w : Bool => ho2 (if s then o / 2 else -(o / 2))
    (if w then o / 2 else -(o / 2))
    (by cases s <;> simp [abs_of_pos (half_pos ho)] <;> linarith)
    (by cases w <;> simp [abs_of_pos (half_pos ho)] <;> linarith)
  refine ⟨q, fun s w => ⟨⟨hq s w, (C.mem_upperRegion_iff (hq s w)).2 ?_⟩, ?_, ?_⟩⟩ <;>
    simp only [hqs, hqw] <;> cases s <;> cases w <;> simp [ho] <;> linarith

include C hx₀ hg in
/-- The lower arcs at a crossing are conjugate as in the Wirtinger relation. -/
lemma lower_eq : g (c, 2) = if D.isPositive c then g (c, 1) * g (c, 0) * (g (c, 1))⁻¹
    else (g (c, 1))⁻¹ * g (c, 0) * g (c, 1) := by
  obtain ⟨q, hq⟩ := C.exists_quarters
  have hs : ∀ s w, C.overCoord (q s w) ≠ 0 ∧ C.underCoord (q s w) ≠ 0 := fun s w =>
    (C.mem_upperRegion_iff (hq s w).1.1).1 (hq s w).1.2
  have neg : ∀ {x : ℝ} {b : Bool}, x ≠ 0 → (0 < x ↔ b = true) → b = false → x < 0 :=
    fun hx h hb => lt_of_le_of_ne (not_lt.1 fun h' => by simpa [hb] using h.1 h') hx
  have hR := L.isSimplyConnected_upperRegion
  have ex := fun s w s' w' => IsEdgeLoop.exists_of_simplyConnected L.isPathConnected_upperRegion
    C.isSimplyConnected.isPathConnected hx₀ (hq s w).1 (hq s' w').1
  obtain ⟨γab, hab⟩ := ex false false false true
  obtain ⟨γbd, hbd⟩ := ex false true true true
  obtain ⟨γac, hac⟩ := ex false false true false
  obtain ⟨γcd, hcd⟩ := ex true false true true
  have sF : ∀ w, C.overCoord (q false w) < 0 := fun w => neg (hs _ w).1 (hq _ w).2.1 rfl
  have sT : ∀ w, 0 < C.overCoord (q true w) := fun w => (hq _ w).2.1.2 rfl
  have wF : ∀ s, C.underCoord (q s false) < 0 := fun s => neg (hs s _).2 (hq s _).2.2 rfl
  have wT : ∀ s, 0 < C.underCoord (q s true) := fun s => (hq s _).2.2.2 rfl
  have h := (hab.mul hR hbd).unique hR C.isSimplyConnected (hac.mul hR hcd)
  rw [C.edgeLoop_over hx₀ hg (wF _) (wT _) (mul_pos_of_neg_of_neg (sF _) (sF _)) hab,
    C.edgeLoop_over hx₀ hg (wF _) (wT _) (mul_pos (sT _) (sT _)) hcd,
    C.edgeLoop_under hx₀ hg (sF _) (sT _) (mul_pos (wT _) (wT _)) hbd,
    C.edgeLoop_under hx₀ hg (sF _) (sT _) (mul_pos_of_neg_of_neg (wF _) (wF _)) hac,
    if_pos (wT _), if_neg (wF _).not_gt] at h
  cases hp : D.isPositive c <;> simp only [hp, Bool.false_eq_true, if_true, if_false] at h ⊢
  · rw [← mul_left_inj (g (c, 1))⁻¹, h]; group
  · calc g (c, 2) = g (c, 1) * ((g (c, 2))⁻¹ * g (c, 1))⁻¹ := by group
      _ = g (c, 1) * g (c, 0) * (g (c, 1))⁻¹ := by rw [h]; group

include hg in
/-- The loops of a box below a crossing lie in any subgroup that contains the meridians there. -/
lemma edgeLoop_mem {H : Subgroup (FundamentalGroup ↥L.complement x₀)}
    (hH : ∀ s, g (c, s) ∈ H) {a b : ↥L.complement} {γ : FundamentalGroup ↥L.complement x₀}
    (hγ : IsEdgeLoop L.upperRegion C.carrier a b γ) : γ ∈ H := by
  obtain ⟨q, hq⟩ := C.exists_quarters
  have hR := L.isSimplyConnected_upperRegion
  have hPR := L.isPathConnected_upperRegion
  have hPC := C.isSimplyConnected.isPathConnected
  have hs : ∀ {x}, x ∈ C.carrier ∩ L.upperRegion → C.overCoord x ≠ 0 ∧ C.underCoord x ≠ 0 :=
    fun hx => (C.mem_upperRegion_iff hx.1).1 hx.2
  have sgn : ∀ {x : ℝ}, x ≠ 0 → ¬0 < x → x < 0 := fun hx h => lt_of_le_of_ne (not_lt.1 h) hx
  obtain ⟨hA, hAs, hAw⟩ := hq false false
  obtain ⟨hB, hBs, hBw⟩ := hq false true
  have hAs' := sgn (hs hA).1 (by simp [hAs])
  have hAw' := sgn (hs hA).2 (by simp [hAw])
  have hBs' := sgn (hs hB).1 (by simp [hBs])
  have hBw' := hBw.2 rfl
  -- every loop from the corner lies in the subgroup
  have key : ∀ x ∈ C.carrier ∩ L.upperRegion, ∀ δ : FundamentalGroup ↥L.complement x₀,
      IsEdgeLoop L.upperRegion C.carrier (q false false) x δ → δ ∈ H := by
    intro x hx δ hδ
    have hover : ∀ {p p'} {e : FundamentalGroup ↥L.complement x₀}, C.underCoord p < 0 →
        0 < C.underCoord p' → 0 < C.overCoord p * C.overCoord p' →
        IsEdgeLoop L.upperRegion C.carrier p p' e → e ∈ H := fun h1 h2 h3 he => by
      rw [C.edgeLoop_over hx₀ hg h1 h2 h3 he]
      split_ifs
      exacts [hH 1, H.inv_mem (hH 1)]
    have hunder : ∀ {p p'} {e : FundamentalGroup ↥L.complement x₀}, C.overCoord p < 0 →
        0 < C.overCoord p' → 0 < C.underCoord p * C.underCoord p' →
        IsEdgeLoop L.upperRegion C.carrier p p' e → e ∈ H := fun h1 h2 h3 he => by
      rw [C.edgeLoop_under hx₀ hg h1 h2 h3 he]
      split_ifs
      exacts [H.inv_mem (hH 2), H.inv_mem (hH 0), hH 2, hH 0]
    by_cases hxs : 0 < C.overCoord x <;> by_cases hxw : 0 < C.underCoord x
    · obtain ⟨e, he⟩ := IsEdgeLoop.exists_of_simplyConnected hPR hPC hx₀ hA hB
      obtain ⟨e', he'⟩ := IsEdgeLoop.exists_of_simplyConnected hPR hPC hx₀ hB hx
      rw [hδ.unique hR C.isSimplyConnected (he.mul hR he')]
      exact H.mul_mem (hunder hBs' hxs (mul_pos hBw' hxw) he')
        (hover hAw' hBw' (mul_pos_of_neg_of_neg hAs' hBs') he)
    · exact hunder hAs' hxs (mul_pos_of_neg_of_neg hAw' (sgn (hs hx).2 hxw)) hδ
    · exact hover hAw' hxw (mul_pos_of_neg_of_neg hAs' (sgn (hs hx).1 hxs)) hδ
    · rw [hδ.eq_one hR C.isSimplyConnected (C.joinedIn hA.1 hx.1
        (mul_pos_of_neg_of_neg hAs' (sgn (hs hx).1 hxs))
        (mul_pos_of_neg_of_neg hAw' (sgn (hs hx).2 hxw)))]
      exact H.one_mem
  obtain ⟨δ, hδ⟩ := IsEdgeLoop.exists_of_simplyConnected hPR hPC hx₀ hA hγ.left_mem
  have h2 := key b hγ.right_mem _ (hδ.mul hR hγ)
  have h1 := key a hγ.left_mem δ hδ
  have := H.mul_mem h2 (H.inv_mem h1)
  rwa [mul_assoc, mul_inv_cancel, mul_one] at this

end CrossBox

variable (V)

/-- The meridians at the ends of the edges obey the Wirtinger relations. -/
theorem isWirtingerLabelling_meridian (hg : V.HasEndValues (L.meridian hx₀ V.generic) g) :
    D.IsWirtingerLabelling g where
  edge x := hg.edge_eq (V.isArcFunction_meridian hx₀) x
  upper c := hg.upper c
  lower c := by
    set z := L.curve (V.comp (c, false)) (V.time (c, false)) 2
    obtain ⟨Z, hZ⟩ := L.exists_forall_curve_lt
    obtain ⟨B, hB⟩ := L.isCompact_image.bddBelow_image
      (f := fun p : EuclideanSpace ℝ (Fin 3) => p 2) (by fun_prop)
    set q := planeHeightHomeomorph (L.shadow (V.comp (c, false)) (V.time (c, false)), B - 1)
    obtain ⟨e1, e2⟩ :=
      groundPoint_planeHeightHomeomorph (L.shadow (V.comp (c, false)) (V.time (c, false)), B - 1)
    have hX : q ∈ L.complement := fun h => by
      have := hB ⟨q, h, rfl⟩
      simp only [q] at this
      rw [e2] at this
      simp only at this
      linarith
    have hbelow : V.IsBelow c q := ⟨e1.symm, e2.trans_le (by
      linarith [hB ⟨L.curve (V.comp (c, false)) (V.time (c, false)),
        mem_iUnion.2 ⟨_, _, rfl⟩, rfl⟩])⟩
    obtain ⟨C, -⟩ := V.exists_crossBox (q := ⟨q, hX⟩) hbelow (O := univ) univ_mem
    exact C.lower_eq hx₀ hg

end Canon.LinkDiagram.Visits
