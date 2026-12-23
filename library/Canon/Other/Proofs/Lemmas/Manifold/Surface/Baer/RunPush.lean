import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.GraphFixed
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.QuarterPush
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.RunSlide

/-!
# Pushing the pieces of a run to its shadow

The pieces of a run with a free shadow are pushed, one after the other and each inside its
quarter, into any neighbourhood of the shadow. The rest of the curve does not move.

## Main results

* `Canon.Necklace.Frame.IsFreeShadow.exists_push_piece`: one piece;
* `Canon.Necklace.Frame.IsFreeShadow.exists_push_pieces`: all of them.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.Necklace

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  {n : ℕ} {N : Necklace F n}

omit [T2Space F] in
/-- The times of a curve in a closed quarter outside the translates of a piece between crossings
form a closed set, and each of them in the open quarter leads in it to a meeting with the
necklace. -/
theorem IsPosition.isClosed_compl_piece {P : Set F} {β : SimpleClosedCurve (𝓡 2) F}
    (hβ : N.IsPosition P β) {q : Bool × Bool} {T T' : ℝ} (hp : N.IsPiece β q T T') {j j' : ZMod n}
    (hT : N.IsCrossing β T j) (hT' : N.IsCrossing β T' j') :
    IsClosed {τ : ℝ | β τ ∈ N.closedQuarter q ∧ ∀ z : ℤ, τ + z ∉ uIcc T T'} ∧
      ∀ τ, β τ ∈ N.quarter q → (∀ z : ℤ, τ + z ∉ uIcc T T') → ∃ τ' > τ, β τ' ∈ N.graph ∧
        ∀ σ ∈ Icc τ τ', β σ ∈ N.closedQuarter q ∧ ∀ z : ℤ, σ + z ∉ uIcc T T' := by
  have hcont := β.contMDiff_toFun.continuous
  have hz : ∀ (τ : ℝ) (z : ℤ), β (τ + z) = β τ := fun τ z => by
    simpa using β.periodic.int_mul z τ
  have e₀ := hp.eventually_mem_uIcc hT
  have e₁ : ∀ᶠ u in 𝓝 T', β u ∈ N.closedQuarter q → u ∈ uIcc T T' := by
    rw [uIcc_comm]; exact hp.symm.eventually_mem_uIcc hT'
  refine ⟨?_, fun τ hτ hout => ?_⟩
  · set W := interior {u | β u ∈ N.closedQuarter q → u ∈ uIcc T T'}
    have hW : uIcc T T' ⊆ W := fun u hu => by
      by_cases h₀ : u = T
      · subst h₀; exact mem_interior_iff_mem_nhds.2 e₀
      by_cases h₁ : u = T'
      · subst h₁; exact mem_interior_iff_mem_nhds.2 e₁
      refine mem_interior.2 ⟨uIoo T T', fun x hx _ => uIoo_subset_uIcc_self hx, isOpen_Ioo, ?_⟩
      rw [uIcc, mem_Icc] at hu
      refine ⟨hu.1.lt_of_ne fun he => ?_, hu.2.lt_of_ne fun he => ?_⟩
      · rcases min_choice T T' with h | h
        exacts [h₀ (he.symm.trans h), h₁ (he.symm.trans h)]
      · rcases max_choice T T' with h | h
        exacts [h₀ (he.trans h), h₁ (he.trans h)]
    have he : {τ : ℝ | β τ ∈ N.closedQuarter q ∧ ∀ z : ℤ, τ + z ∉ uIcc T T'} =
        β ⁻¹' N.closedQuarter q ∩ ⋂ z : ℤ, (fun τ : ℝ => τ + z) ⁻¹' Wᶜ := by
      ext τ
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter, mem_compl_iff]
      exact and_congr_right fun hq => forall_congr' fun z => not_congr
        ⟨fun h => hW h, fun h => interior_subset (s := {u | β u ∈ _ → u ∈ uIcc T T'}) h
          ((hz τ z).symm ▸ hq)⟩
    rw [he]
    exact ((N.isClosed_closedQuarter q).preimage hcont).inter
      (isClosed_iInter fun z => isOpen_interior.isClosed_compl.preimage (continuous_add_const _))
  have hτg := N.notMem_graph_of_mem_quarter hτ
  obtain ⟨τ', ⟨hτ'1, hτ'2⟩, hmin⟩ := (hβ.finite_events τ (τ + 1)).exists_minimal
    ⟨T + ⌈τ - T⌉, ⟨by linarith [Int.le_ceil (τ - T)], by linarith [Int.ceil_lt_add_one (τ - T)]⟩,
      show β _ ∈ N.graph by rw [hz]; exact hp.mem_left⟩
  have hlt : τ < τ' := hτ'1.1.lt_of_ne fun e => hτg (e ▸ hτ'2)
  have hoff : ∀ u ∈ Ico τ τ', β u ∉ N.graph := fun u hu hm => hu.2.not_ge
    (hmin ⟨⟨hu.1, hu.2.le.trans hτ'1.2⟩, hm⟩ hu.2.le)
  have hq := mapsTo_quarter_of_isPreconnected hcont isPreconnected_Ico hoff
    (left_mem_Ico.2 hlt) hτ
  refine ⟨τ', hlt, hτ'2, fun σ hσ => ⟨?_, fun z hzσ => ?_⟩⟩
  · refine (N.isClosed_closedQuarter q).closure_subset_iff.2 (N.quarter_subset_closedQuarter q)
      (map_mem_closure hcont ?_ hq)
    rwa [closure_Ico hlt.ne]
  have hlo : τ + z < min T T' := not_le.1 fun h => hout z ⟨h, by linarith [hzσ.2, hσ.1]⟩
  have hE : β (min T T' - z) ∈ N.graph := by
    rw [← hz, sub_add_cancel]
    rcases min_choice T T' with h | h <;> rw [h]
    exacts [hp.mem_left, hp.mem_right]
  have hEq : τ' + z = min T T' := by
    have h1 : min T T' - z ≤ τ' := by linarith [hzσ.1, hσ.2]
    have := hmin ⟨⟨by linarith, h1.trans hτ'1.2⟩, hE⟩ h1
    linarith
  have eE : ∀ᶠ u in 𝓝 (min T T'), β u ∈ N.closedQuarter q → u ∈ uIcc T T' := by
    rcases min_choice T T' with h | h <;> rw [h]
    exacts [e₀, e₁]
  obtain ⟨u, hu, hu'⟩ :=
    ((eE.filter_mono (nhdsWithin_le_nhds (s := Iio _))).and (Ioo_mem_nhdsLT hlo)).exists
  refine hu'.2.not_ge (hu ?_).1
  rw [show u = u - z + z by ring, hz]
  exact N.quarter_subset_closedQuarter _ (hq ⟨by linarith [hu'.1], by linarith [hu'.2]⟩)

namespace Frame.IsFreeShadow

variable [IsManifold (𝓡 2) ∞ F] {i : ZMod n} {Φ : N.Frame i} {J : Set (ZMod n)}
  {β : SimpleClosedCurve (𝓡 2) F} {l m : ℕ} {t : ℕ → ℝ} {a b : ℝ} {s : ℕ → ℝ}
  (h : Φ.IsFreeShadow J β l m t a b s) {O : Set F} (hO : IsOpen O)
  (hband : ∀ x ∈ Icc a b, Φ.band (x, 0) ∈ O)
  (harc : ∀ k, 1 ≤ k → k ≤ m → ∀ r ∈ Icc 0 (s k), Φ.arc (decide (Even (l + k))) (r, 0) ∈ O)
include h hO hband harc

/-- A piece of the run moves into a given neighbourhood of the shadow, and nothing else moves. -/
theorem exists_push_piece {k : ℕ} (hk : k ≤ m) :
    ∃ γ : SimpleClosedCurve (𝓡 2) F, Reaches (N.cores J) β γ ∧
      Φ.IsFreeShadow J γ l m t a b s ∧
      N.crossingCount (N.cores J) γ = N.crossingCount (N.cores J) β ∧
      MapsTo γ (uIoo (t k) (t (k + 1))) O ∧
      ∀ τ, γ τ = β τ ∨ γ τ ∈ O ∧ ∃ z : ℤ, τ + z ∈ uIoo (t k) (t (k + 1)) := by
  set q := Φ.piece (l + k)
  set T := t k
  set T' := t (k + 1)
  have hp : N.IsPiece β q T T' := h.toIsShadow.isPiece hk
  obtain ⟨j, hj⟩ := h.isRun.isCrossing k (by omega)
  obtain ⟨j', hj'⟩ := h.isRun.isCrossing (k + 1) (by omega)
  obtain ⟨lo, hi, sl, sr, hlo, hhi, hsl, hsr, ⟨hlol, hlt, hhir⟩, hl, hr, hL, hR⟩ :=
    h.toIsShadow.exists_edge hk
  set A := Φ.edge (l + k) lo hi sl sr
  have ha := h.mem_a
  have hb := h.mem_b
  have hka : k ≠ 0 → a < (((l + k : ℕ) : ℝ) - 1) / 2 := fun e => by
    have : (1 : ℝ) ≤ (k : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 e
    push_cast; linarith [ha.2]
  have hkb : k ≠ m → ((l + k : ℕ) : ℝ) / 2 < b := fun e => by
    have : ((k : ℕ) : ℝ) + 1 ≤ (m : ℕ) := by exact_mod_cast Nat.lt_of_le_of_ne hk e
    have := hb.1
    push_cast at this ⊢; linarith
  have halo : a ≤ lo := by
    rw [hlo]; split_ifs with e
    exacts [le_rfl, (hka e).le]
  have hhib : hi ≤ b := by
    rw [hhi]; split_ifs with e
    exacts [le_rfl, (hkb e).le]
  have hsl0 : k = 0 → sl < 0 := fun e => by rw [hsl, if_pos e]; norm_num
  have hsr0 : k = m → sr < 0 := fun e => by rw [hsr, if_pos e]; norm_num
  have hAq := Φ.edge_subset hlol hhir (hl.elim (fun e => e.trans (by norm_num)) fun e => e.1.2)
    (hr.elim (fun e => e.trans (by norm_num)) fun e => e.1.2) (sl := sl) (sr := sr)
  obtain ⟨hiff, hpre⟩ := Φ.mem_edge_diff hlol hlt hhir hl hr
  rw [hL, hR] at hiff hpre
  have hAr : ∀ z ∈ A \ {β T, β T'}, z ∉ range β := by
    intro z hz
    rcases (hiff z).1 hz with ⟨x, hx, hx0, hx1, rfl⟩ | ⟨r, hr', rfl⟩ | ⟨r, hr', rfl⟩
    · refine h.band_free x ⟨?_, ?_⟩
      · rcases eq_or_ne k 0 with e | e
        · have := hx0 (hsl0 e); rwa [hlo, if_pos e] at this
        · exact (hka e).trans_le (hlol.trans hx.1)
      · rcases eq_or_ne k m with e | e
        · have := hx1 (hsr0 e); rwa [hhi, if_pos e] at this
        · exact (hx.2.trans hhir).trans_lt (hkb e)
    · have e : k ≠ 0 := fun e => by linarith [hsl0 e, hr'.1, hr'.2]
      rw [hsl, if_neg e] at hr'
      exact h.arc_free k (by omega) hk r hr'
    · have e : k ≠ m := fun e => by linarith [hsr0 e, hr'.1, hr'.2]
      rw [hsr, if_neg e] at hr'
      rw [add_assoc]
      exact h.arc_free (k + 1) (by omega) (by omega) r hr'
  have hAO : A ⊆ O := by
    rintro _ ((⟨x, hx, rfl⟩ | ⟨r, hr', rfl⟩) | ⟨r, hr', rfl⟩)
    · exact hband x ⟨halo.trans hx.1, hx.2.trans hhib⟩
    · have e : k ≠ 0 := fun e => by linarith [hsl0 e, hr'.1, hr'.2]
      rw [hsl, if_neg e] at hr'
      exact harc k (by omega) hk r hr'
    · have e : k ≠ m := fun e => by linarith [hsr0 e, hr'.1, hr'.2]
      rw [hsr, if_neg e] at hr'
      show Φ.arc (decide (Even (l + k + 1))) (r, 0) ∈ O
      rw [add_assoc]
      exact harc (k + 1) (by omega) (by omega) r hr'
  have hAg : A ⊆ N.closedQuarter q ∩ N.graph := fun z hz =>
    ⟨(hAq hz).1, by_contra fun hg => (hAq hz).2 (N.mem_quarter_of_notMem_graph (hAq hz).1 hg)⟩
  have hAc : IsClosed A := by
    refine (((isCompact_Icc.image ?_).union (isCompact_Icc.image ?_)).union
      (isCompact_Icc.image ?_)).isClosed
    · exact Φ.isCircleBand.isAnnularBand.contMDiff.continuous.comp (by fun_prop)
    all_goals exact (Φ.isCircleBand_arc _).isAnnularBand.contMDiff.continuous.comp (by fun_prop)
  have hAconn : IsConnected A := ⟨⟨_, .inl (.inl ⟨lo, ⟨le_rfl, hlt.le⟩, rfl⟩)⟩,
    Φ.isPreconnected_edge hlt.le (hl.imp_right And.right) (hr.imp_right And.right)⟩
  have h0 : β T ∈ A := by
    rw [← hL, edgeLeft]; split_ifs with e
    · exact .inl (.inl ⟨lo, ⟨le_rfl, hlt.le⟩, rfl⟩)
    · exact .inl (.inr ⟨sl, ⟨not_lt.1 e, le_rfl⟩, rfl⟩)
  have h1 : β T' ∈ A := by
    rw [← hR, edgeRight]; split_ifs with e
    · exact .inl (.inl ⟨hi, ⟨hlt.le, le_rfl⟩, rfl⟩)
    · exact .inr ⟨sr, ⟨not_lt.1 e, le_rfl⟩, rfl⟩
  -- the rest of the curve in the quarter
  have hz : ∀ (τ : ℝ) (z : ℤ), β (τ + z) = β τ := fun τ z => by
    simpa using β.periodic.int_mul z τ
  obtain ⟨hS, hnext⟩ := h.isPosition.isClosed_compl_piece hp hj hj'
  set S : Set ℝ := {τ | β τ ∈ N.closedQuarter q ∧ ∀ z : ℤ, τ + z ∉ uIcc T T'}
  set X := β '' (S ∩ Icc 0 1)
  have hSX : ∀ τ ∈ S, β τ ∈ X := fun τ hτ => by
    refine ⟨τ + ((-⌊τ⌋ : ℤ) : ℝ), ⟨⟨by rw [hz]; exact hτ.1, fun z hm => hτ.2 (-⌊τ⌋ + z) ?_⟩,
      by push_cast; linarith [Int.floor_le τ], by push_cast; linarith [Int.lt_floor_add_one τ]⟩,
      hz _ _⟩
    rwa [Int.cast_add, ← add_assoc]
  have hmem : ∀ x ∈ Ioo (0 : ℝ) 1, T + x * (T' - T) ∈ uIoo T T' := fun x hx => by
    rcases lt_or_gt_of_ne hp.ne with e | e
    · rw [uIoo_of_lt e]; constructor <;> nlinarith [hx.1, hx.2]
    · rw [uIoo_of_gt e]; constructor <;> nlinarith [hx.1, hx.2]
  have hout : ∀ τ ∈ S, ∀ u ∈ uIcc T T', β τ ≠ β u := fun τ hτ u hu e => by
    obtain ⟨z, hz'⟩ := β.injective_mod _ _ e
    exact hτ.2 z (hz' ▸ hu)
  obtain ⟨g, ⟨Ψ, hΨs, hΨi, hΨ0, hΨ, K, hK, hKU, hfix⟩, hgO⟩ := N.exists_push_chord
    (q := q) (u := fun x => β (T + x * (T' - T)))
    (β.contMDiff_toFun.continuous.comp (by fun_prop)).continuousOn
    (hp.injOn_lineMap β.periodic β.injective_mod hj) (fun x hx => hp.mapsTo (hmem x hx))
    hAg hAc hAconn (by simpa using h0) (by simpa using h1) (by simpa using hpre) (X := X)
    (((isCompact_Icc.inter_left hS).image β.contMDiff_toFun.continuous).isClosed)
    (image_subset_iff.2 fun τ hτ => hτ.1.1)
    (disjoint_left.2 fun z hzX hzA => by
      obtain ⟨τ, ⟨hτ, -⟩, rfl⟩ := hzX
      refine hAr _ ⟨hzA, ?_⟩ ⟨τ, rfl⟩
      rintro (e | e)
      exacts [hout τ hτ T left_mem_uIcc e, hout τ hτ T' right_mem_uIcc e])
    (disjoint_left.2 fun z hzX hzu => by
      obtain ⟨τ, ⟨hτ, -⟩, rfl⟩ := hzX
      obtain ⟨x, hx, e⟩ := hzu
      exact hout τ hτ _ (uIoo_subset_uIcc_self (hmem x hx)) e.symm)
    (fun z hzX hzq => by
      obtain ⟨τ, ⟨hτ, -⟩, rfl⟩ := hzX
      obtain ⟨τ', hlt', hg', hall⟩ := hnext τ hzq hτ.2
      exact ⟨β '' Icc τ τ', image_subset_iff.2 fun σ hσ => hSX σ (hall σ hσ),
        isPreconnected_Icc.image _ β.contMDiff_toFun.continuous.continuousOn,
        mem_image_of_mem _ ⟨le_rfl, hlt'.le⟩, β τ', mem_image_of_mem _ ⟨hlt'.le, le_rfl⟩, hg'⟩)
    hO hAO
  have hiso : IsSmoothlyIsotopicToId (𝓡 2) (N.cores J) g :=
    IsIsotopicToIdIn.isSmoothlyIsotopicToId ⟨Ψ, hΨs, hΨi, hΨ0, hΨ, K, hK, hKU, hfix⟩
      (disjoint_left.2 fun z hzq hzc => N.notMem_graph_of_mem_quarter hzq.1
        (iUnion₂_subset (fun j _ => subset_iUnion N.core j) hzc))
  obtain ⟨γ, hγ, hγg⟩ := exists_reaches β hiso
  have hgfix : ∀ z ∉ K, g z = z := fun z hz' => hΨ ▸ hfix 1 z hz'
  have hginj : Injective g := hΨ ▸ (Ψ 1).injective
  have hgK : ∀ z ∈ K, g z ∈ K := fun z hz' => by_contra fun hn =>
    hn (by rwa [hginj (hgfix _ hn)])
  have hgraph : ∀ z, z ∈ N.graph ∨ g z ∈ N.graph → g z = z := fun z hz' => by
    rcases hz' with hz' | hz'
    · exact hgfix z fun hn => N.notMem_graph_of_mem_quarter (hKU hn).1 hz'
    · exact hginj (hgfix _ fun hn => N.notMem_graph_of_mem_quarter (hKU hn).1 hz')
  have hmoved : ∀ τ, β τ ∈ K → ∃ z : ℤ, τ + z ∈ uIoo T T' := fun τ hτ => by
    obtain ⟨hτq, hτX⟩ := hKU hτ
    obtain ⟨z, hz'⟩ : ∃ z : ℤ, τ + z ∈ uIcc T T' := by
      by_contra hne
      exact hτX (hSX τ ⟨N.quarter_subset_closedQuarter _ hτq, not_exists.1 hne⟩)
    rw [← hz τ z] at hτq
    refine ⟨z, ⟨hz'.1.lt_of_ne fun e => ?_, hz'.2.lt_of_ne fun e => ?_⟩⟩
    · rcases min_choice T T' with e' | e' <;>
        refine N.notMem_graph_of_mem_quarter hτq (?_ : β (τ + z) ∈ N.graph) <;>
        rw [← e, e']
      exacts [hp.mem_left, hp.mem_right]
    · rcases max_choice T T' with e' | e' <;>
        refine N.notMem_graph_of_mem_quarter hτq (?_ : β (τ + z) ∈ N.graph) <;>
        rw [e, e']
      exacts [hp.mem_left, hp.mem_right]
  have hgu : ∀ τ ∈ uIoo T T', g (β τ) ∈ O := fun τ hτ => by
    refine hgO ⟨β τ, ⟨(τ - T) / (T' - T), ?_, ?_⟩, rfl⟩
    · rcases lt_or_gt_of_ne hp.ne with e | e
      · rw [uIoo_of_lt e] at hτ
        exact ⟨div_pos (by linarith [hτ.1]) (by linarith),
          (div_lt_one (by linarith)).2 (by linarith [hτ.2])⟩
      · rw [uIoo_of_gt e] at hτ
        exact ⟨div_pos_of_neg_of_neg (by linarith [hτ.2]) (by linarith),
          (div_lt_one_of_neg (by linarith)).2 (by linarith [hτ.1])⟩
    · show β _ = β τ
      rw [div_mul_cancel₀ _ (sub_ne_zero.2 hp.ne.symm), add_sub_cancel]
  have hfixgr : ∀ τ, γ τ ∈ N.graph ∨ β τ ∈ N.graph → γ τ = β τ := fun τ hτ => by
    rw [hγg] at hτ ⊢
    exact hgraph _ hτ.symm
  obtain ⟨hnew, hcount⟩ := h.of_reaches hγ
    (fun τ => ⟨fun hm => hfixgr τ (.inl hm) ▸ hm, fun hm => by rwa [hfixgr τ (.inr hm)]⟩)
    (fun τ c hc => by
      obtain ⟨δ, hδ, hev, hrest⟩ := id hc
      have hnK : β τ ∉ K := fun hn => N.notMem_graph_of_mem_quarter (hKU hn).1
        (mem_iUnion.2 ⟨c, hc.mem_core_iff.2 rfl⟩)
      refine ⟨δ, hδ, Filter.EventuallyEq.trans ?_ hev, hrest⟩
      filter_upwards [β.contMDiff_toFun.continuous.continuousAt.eventually_mem
        (hK.isClosed.isOpen_compl.mem_nhds hnK)] with u hu
      rw [hγg, hgfix _ hu])
    (fun τ q' hq' => by
      rw [hγg]
      by_cases hn : β τ ∈ K
      · rw [N.eq_of_mem_quarter hq' (hKU hn).1]; exact (hKU (hgK _ hn)).1
      · rwa [hgfix _ hn])
    (fun τ hτ => hfixgr τ (hτ.imp (fun hm => mem_iUnion.2 ⟨i, hm⟩)
      fun hm => mem_iUnion.2 ⟨i, hm⟩))
    (s' := s) (fun k' h1' h2' => ⟨h.mem_s k' h1' h2', (hfixgr _ (.inr (h.eq_s k' h1' h2' ▸
      mem_iUnion.2 ⟨_, (Φ.isCircleBand_arc _).apply_mem_core _⟩))).trans (h.eq_s k' h1' h2')⟩)
    (fun k' h1' h2' r hr' ⟨τ, hτ⟩ => h.arc_free k' h1' h2' r hr' ⟨τ, (hfixgr τ (.inl (hτ ▸
      mem_iUnion.2 ⟨_, (Φ.isCircleBand_arc _).apply_mem_core _⟩))).symm.trans hτ⟩)
  refine ⟨γ, hγ, hnew, hcount, fun τ hτ => by rw [hγg]; exact hgu τ hτ, fun τ => ?_⟩
  by_cases hn : β τ ∈ K
  · obtain ⟨z, hz'⟩ := hmoved τ hn
    refine .inr ⟨?_, z, hz'⟩
    rw [hγg, ← hz τ z]
    exact hgu _ hz'
  · exact .inl (by rw [hγg, hgfix _ hn])

/-- **Push.** All pieces of the run move into a given neighbourhood of the shadow. -/
theorem exists_push_pieces :
    ∃ γ : SimpleClosedCurve (𝓡 2) F, Reaches (N.cores J) β γ ∧
      Φ.IsFreeShadow J γ l m t a b s ∧
      N.crossingCount (N.cores J) γ = N.crossingCount (N.cores J) β ∧
      (∀ k ≤ m, MapsTo γ (uIoo (t k) (t (k + 1))) O) ∧
      ∀ τ : ℝ, (∀ z : ℤ, τ + z ∉ uIoo (t 0) (t (m + 1))) → γ τ = β τ := by
  suffices H : ∀ j ≤ m + 1, ∃ γ : SimpleClosedCurve (𝓡 2) F, Reaches (N.cores J) β γ ∧
      Φ.IsFreeShadow J γ l m t a b s ∧
      N.crossingCount (N.cores J) γ = N.crossingCount (N.cores J) β ∧
      (∀ k < j, MapsTo γ (uIoo (t k) (t (k + 1))) O) ∧
      ∀ τ : ℝ, (∀ z : ℤ, τ + z ∉ uIoo (t 0) (t (m + 1))) → γ τ = β τ by
    obtain ⟨γ, hγ, hsh, hc, hO', hfix⟩ := H (m + 1) le_rfl
    exact ⟨γ, hγ, hsh, hc, fun k hk => hO' k (Nat.lt_succ_of_le hk), hfix⟩
  intro j hj
  induction j with
  | zero => exact ⟨β, .refl _ _, h, rfl, fun k hk => absurd hk (Nat.not_lt_zero k), fun _ _ => rfl⟩
  | succ j ih =>
    obtain ⟨γ, hγ, hsh, hc, hO', hfix⟩ := ih (by omega)
    obtain ⟨γ', hγ', hsh', hc', hnew, halt⟩ :=
      hsh.exists_push_piece hO hband harc (k := j) (by omega)
    refine ⟨γ', hγ.trans hγ', hsh', hc'.trans hc, fun k hk τ hτ => ?_, fun τ hτ => ?_⟩
    · rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | hlt
      · exact hnew hτ
      · rcases halt τ with e | ⟨e, -⟩
        · rw [e]; exact hO' k hlt hτ
        · exact e
    · rcases halt τ with e | ⟨-, z, hz⟩
      · exact e.trans (hfix τ hτ)
      · exact absurd (h.toIsShadow.uIoo_subset (by omega) hz) (hτ z)

end Frame.IsFreeShadow

end Canon.Necklace

end
