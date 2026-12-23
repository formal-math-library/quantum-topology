import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Word
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Cluster
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Levels
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Ranks
import Mathlib.Data.Finset.Sort

/-!
# A braided link is the closed link of its word

The angles just after those of the crossings cut a turn into intervals, each with crossings at
one angle only. Their letters form clusters of the word. Over such an interval the strand system
of the link and that of the closed word have the same positions at both ends, and the heights at
the crossing give levels for both, so their links are isotopic.

## Main results

* `Canon.Link.IsBraided.isIsotopic_closedLink_braidWord`
* `Canon.Link.IsBraided.exists_isIsotopic_closedLink`
-/

noncomputable section

open Set Function

namespace Canon

/-- Times cutting the unit interval so that between two of them the values, moved by a small
amount, are all equal, and in every interval but the last there is one. -/
theorem exists_breaks {ι : Type*} [Fintype ι] (a : ι → ℝ) (ha : ∀ c, a c ∈ Ico (0 : ℝ) 1) :
    ∃ η : ℝ, 0 < η ∧ ∃ (m : ℕ) (τ : Fin (m + 2) → ℝ), StrictMono τ ∧ τ 0 = 0 ∧
      τ (Fin.last (m + 1)) = 1 ∧ (∀ c, a c + η ∈ Ioo (0 : ℝ) 1) ∧ (∀ c i, a c + η ≠ τ i) ∧
      (∀ c d, a c < a d → ∃ i, a c + η < τ i ∧ τ i < a d + η) ∧
      (∀ c, a c + η < τ (Fin.last m).castSucc) ∧
      ∀ k : Fin m, ∃ c, a c + η ∈ Ioo (τ k.castSucc.castSucc) (τ k.castSucc.succ) := by
  classical
  set S := Finset.univ.image a with hS
  set f := S.orderEmbOfFin rfl with hf
  have hfmem : ∀ i, ∃ c, a c = f i := fun i =>
    (Finset.mem_image.1 (S.orderEmbOfFin_mem rfl i)).imp fun c h => h.2
  have hfsur : ∀ c, ∃ i, f i = a c := fun c => by
    have : a c ∈ range f := by rw [hf, Finset.range_orderEmbOfFin]; simp [hS]
    exact this
  obtain ⟨η, ⟨hη₁, hη₂, hη'⟩, hη⟩ := ((Filter.eventually_all.2 fun c : ι =>
      Filter.Tendsto.eventually_lt_const (show (0 : ℝ) < (1 - a c) / 3 by linarith [(ha c).2])
        (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ)) Filter.tendsto_id)).and
    ((Filter.eventually_all.2 fun i : Fin S.card => Filter.eventually_all.2 fun j : Fin S.card =>
      show ∀ᶠ η in nhdsWithin (0 : ℝ) (Ioi 0), f i < f j → 3 * η < f j - f i from by
        by_cases h : f i < f j
        · filter_upwards [Filter.Tendsto.eventually_lt_const
            (show (0 : ℝ) < (f j - f i) / 3 by linarith)
            (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ)) Filter.tendsto_id)] with η hη _
          simp only [id] at hη
          linarith
        · exact Filter.Eventually.of_forall fun _ e => absurd e h).and
    (Filter.Tendsto.eventually_lt_const (show (0 : ℝ) < 1 / 3 by norm_num)
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ)) Filter.tendsto_id)))).and
    self_mem_nhdsWithin |>.exists
  simp only [id] at hη₁ hη₂ hη hη'
  let τ : Fin (S.card + 2) → ℝ := Fin.cons 0 (Fin.snoc (fun i => f i + 2 * η) 1)
  have hτs : ∀ i : Fin S.card, τ i.castSucc.succ = f i + 2 * η := fun i => by simp [τ]
  have hτl : τ (Fin.last (S.card + 1)) = 1 := by
    rw [← Fin.succ_last]; simp [τ]
  have hf0 : ∀ i, 0 ≤ f i ∧ 3 * η < 1 - f i := fun i => by
    obtain ⟨c, hc⟩ := hfmem i
    exact ⟨hc ▸ (ha c).1, by have := hη₁ c; rw [hc] at this; linarith⟩
  have hval : ∀ j : Fin (S.card + 2), j = 0 ∨ (∃ i, j = Fin.succ (Fin.castSucc i)) ∨
      j = Fin.last (S.card + 1) := fun j => by
    refine Fin.cases (Or.inl rfl) (fun j => ?_) j
    refine Fin.lastCases (Or.inr (Or.inr (Fin.succ_last _))) (fun i => Or.inr (Or.inl ⟨i, rfl⟩)) j
  refine ⟨η, hη, S.card, τ, Fin.strictMono_iff_lt_succ.2 fun j => ?_, rfl, hτl,
    fun c => ⟨by linarith [(ha c).1], by linarith [hη₁ c]⟩, fun c i => ?_, fun c d hcd => ?_,
    fun c => ?_, fun k => ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) j
    · rcases hval (Fin.succ 0) with h | ⟨i, hi⟩ | h
      · exact absurd h (Fin.succ_ne_zero _)
      · rw [hi, hτs]; show (0 : ℝ) < _; linarith [(hf0 i).1]
      · rw [h, hτl]; exact one_pos
    · rw [Fin.castSucc_succ, hτs]
      rcases hval i.succ.succ with h | ⟨i', hi⟩ | h
      · exact absurd h (Fin.succ_ne_zero _)
      · rw [hi, hτs]
        have hlt : i < i' := by
          simp [Fin.ext_iff] at hi
          exact Fin.lt_def.2 (by omega)
        linarith [f.strictMono hlt]
      · rw [h, hτl]; linarith [(hf0 i).2]
  · obtain ⟨i₀, hi₀⟩ := hfsur c
    rcases hval i with rfl | ⟨j, rfl⟩ | rfl
    · exact (show (0 : ℝ) < a c + η by linarith [(ha c).1]).ne'
    · rw [hτs, ← hi₀]
      intro e
      rcases lt_trichotomy (f i₀) (f j) with h | h | h
      · linarith [hη₂ i₀ j h]
      · linarith
      · linarith [hη₂ j i₀ h]
    · rw [hτl]; exact (show a c + η < 1 by linarith [hη₁ c]).ne
  · obtain ⟨i₀, hi₀⟩ := hfsur c
    obtain ⟨j₀, hj₀⟩ := hfsur d
    refine ⟨i₀.castSucc.succ, ?_, ?_⟩
    · rw [hτs, hi₀]; linarith
    · rw [hτs, ← hj₀]; linarith [hη₂ i₀ j₀ (by rw [hi₀, hj₀]; exact hcd)]
  · obtain ⟨i₀, hi₀⟩ := hfsur c
    rcases hval (Fin.last S.card).castSucc with h | ⟨j, hj⟩ | h
    · rw [Fin.ext_iff] at h
      simp only [Fin.val_castSucc, Fin.val_last, Fin.val_zero] at h
      have := i₀.isLt
      omega
    · rw [hj, hτs, ← hi₀]
      have : i₀ ≤ j := by
        simp [Fin.ext_iff] at hj
        exact Fin.le_def.2 (by omega)
      linarith [f.monotone this]
    · simp [Fin.ext_iff] at h
  · obtain ⟨c, hc⟩ := hfmem k
    refine ⟨c, ?_, ?_⟩
    · rcases hval k.castSucc.castSucc with h | ⟨j, hj⟩ | h
      · rw [h]; show (0 : ℝ) < _; linarith [(ha c).1]
      · rw [hj, hτs, hc]
        have : j < k := by
          simp [Fin.ext_iff] at hj
          exact Fin.lt_def.2 (by omega)
        linarith [hη₂ j k (f.strictMono this)]
      · have := k.isLt; simp [Fin.ext_iff] at h; omega
    · rw [hτs, hc]; linarith

namespace Link.IsBraided

open BraidGroup StrandSystem

variable {L : Link} (hb : L.IsBraided)
include hb

/-- A braided link in general position is isotopic to the closed link of the word of its
crossings. -/
theorem isIsotopic_closedLink_braidWord (hL : L.IsGeneric) {D : LinkDiagram}
    {strand : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ}
    (hs : D.IsProjectionVia L strand) :
    L.IsIsotopic (hb.braidWord hs.isVisitPlacement).closedLink := by
  classical
  have hV := hs.isVisitPlacement
  set w := hb.braidWord hV with hw
  obtain ⟨η, hη, m, τ, hτ, hτ0, hτ1, hmem, hreg, hsep, hlast, hne⟩ :=
    exists_breaks (L.crossingAngle strand) fun c =>
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  set tc : Fin D.numCrossings → ℝ := fun c => L.crossingAngle strand c + η with htc
  -- a time in the unit interval at the angle of a crossing is the time of the crossing
  have htime : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c (l : ℤ), t + -η = L.crossingAngle strand c + l →
      t = tc c := fun t ht c l h => by
    have h₁ : ((l : ℤ) : ℝ) < 1 := by linarith [ht.2, (hmem c).1]
    have h₂ : (-1 : ℝ) < l := by linarith [ht.1, (hmem c).2]
    have : l = 0 := by
      have : l < 1 := by exact_mod_cast h₁
      have : (-1 : ℤ) < l := by exact_mod_cast h₂
      omega
    subst this
    simp [htc] at h ⊢
    linarith
  have hnd : ∀ t ∈ Icc (0 : ℝ) 1, (∀ c, tc c ≠ t) → ∀ a,
      ¬ L.IsDoublePoint (hb.pointAt a (t + -η)) := fun t ht hc a h => by
    obtain ⟨x, -, l, hl⟩ := hb.exists_visit_pointAt hV h
    exact hc x.1 (htime t ht _ l hl).symm
  have hτmem : ∀ i, τ i ∈ Icc (0 : ℝ) 1 := fun i =>
    ⟨hτ0 ▸ hτ.monotone (Fin.zero_le i), hτ1 ▸ hτ.monotone (Fin.le_last i)⟩
  -- the system of the link, numbered by the positions at the start
  let rank₀ : hb.Sheet → Fin (Fintype.card hb.Sheet) := fun a =>
    ⟨hb.sheetRank a (0 + -η), by rw [← hb.rank_pointAt]; exact hb.rank_lt_card _ _⟩
  have hlt : ∀ i a b, a ≠ b → (hb.sheetCoord a (τ i + -η)).1 ≠ (hb.sheetCoord b (τ i + -η)).1 :=
    fun i a b hab e => hnd _ (hτmem i) (fun c => hreg c i) a (hb.isDoublePoint_of_fst_eq hab e)
  have hrank₀ : Bijective rank₀ := by
    refine (Fintype.bijective_iff_injective_and_card rank₀).2 ⟨fun a b h => ?_, by simp⟩
    by_contra hab
    have h' := congrArg Fin.val h
    simp only [rank₀, ← hτ0] at h'
    rcases (hlt 0 a b hab).lt_or_gt with e | e
    · exact (hb.sheetRank_lt_of_fst_lt e).ne h'
    · exact (hb.sheetRank_lt_of_fst_lt e).ne' h'
  set e₀ : Fin (Fintype.card hb.Sheet) ≃ hb.Sheet := (Equiv.ofBijective rank₀ hrank₀).symm with he₀
  let P : StrandSystem (Fintype.card hb.Sheet) :=
    { perm := e₀.trans (hb.nextSheet.trans e₀.symm)
      point := fun p t => hb.sheetCoord (e₀ p) (t + -η)
      contDiff := fun p => by
        have := hb.sheetSystem.contDiff (hb.sheetOf.symm (e₀ p))
        simp only [sheetSystem, Equiv.apply_symm_apply] at this
        exact this.comp (contDiff_id.add contDiff_const)
      point_add_one := fun p t => by
        simp only [Equiv.trans_apply, Equiv.apply_symm_apply, add_right_comm t 1 (-η),
          hb.sheetCoord_add_one]
      injective := fun t p q h => e₀.injective <| hb.sheetOf.symm.injective <|
        hb.sheetSystem.injective (t + -η) (by simpa [sheetSystem] using h) }
  have hiso : L.IsIsotopic P.toLink :=
    (hb.isIsotopic_sheetSystem.trans (hb.sheetSystem.isIsotopic_shift (-η))).trans
      ((hb.sheetSystem.shift (-η)).isIsotopic_relabel P (e₀.trans hb.sheetOf.symm) fun p t => by
        simp [P, StrandSystem.shift, sheetSystem])
  -- the letters before a time
  set f : Fin w.length → ℝ := fun j => tc ((hb.letterEquiv hV).symm j) with hfdef
  have hf : Monotone f := fun x y h => by
    have := hb.monotone_angle hV h
    simp only [comp_apply] at this
    simp only [hfdef, htc]
    linarith
  let J : ℝ → ℕ := fun t => (Finset.univ.filter fun j => f j < t).card
  have hJle : ∀ t, J t ≤ w.length := fun t => (Finset.card_filter_le _ _).trans (by simp)
  have hJmono : Monotone J := fun s t h => Finset.card_le_card fun j hj => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.trans_le h
  have hJlast : ∀ t, (∀ c, tc c < t) → J t = w.length := fun t h => by
    simp only [J]
    rw [Finset.filter_true_of_mem fun j _ => h _]
    simp
  -- the letters of an interval
  let seg : Fin (m + 1) → BraidWord (Fintype.card hb.Sheet) := fun k =>
    w.segment (J (τ k.castSucc)) (J (τ k.succ))
  have hτk : ∀ k : Fin (m + 1), τ k.castSucc < τ k.succ := fun k => hτ Fin.castSucc_lt_succ
  have hsame : ∀ (k : Fin (m + 1)) c d, tc c ∈ Ioo (τ k.castSucc) (τ k.succ) →
      tc d ∈ Ioo (τ k.castSucc) (τ k.succ) → tc c = tc d := by
    intro k c d hc hd
    by_contra hcd
    wlog h : L.crossingAngle strand c < L.crossingAngle strand d generalizing c d
    · refine this d c hd hc (Ne.symm hcd) ((not_lt.1 h).lt_of_ne fun e => hcd ?_)
      simp [htc, e]
    obtain ⟨i, hi₁, hi₂⟩ := hsep c d h
    rcases le_or_gt i k.castSucc with hi | hi
    · linarith [hτ.monotone hi, hc.1]
    · linarith [hτ.monotone (Fin.castSucc_lt_iff_succ_le.1 hi), hd.2]
  have hletter : ∀ c, ((w.get (hb.letterEquiv hV c)).1 : ℕ) = hb.level strand c ∧
      (w.get (hb.letterEquiv hV c)).2 = D.isPositive c := hb.get_letterEquiv hV
  have hseg : ∀ k, ∀ x ∈ seg k, ∃ c, tc c ∈ Ioo (τ k.castSucc) (τ k.succ) ∧
      (x.1 : ℕ) = hb.level strand c ∧ x.2 = D.isPositive c := by
    intro k x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    simp only [seg, BraidWord.segment, List.length_drop, List.length_take] at hi
    have hi' : J (τ k.castSucc) + i < w.length := by have := hJle (τ k.succ); omega
    refine ⟨(hb.letterEquiv hV).symm ⟨_, hi'⟩, ⟨?_, ?_⟩, ?_⟩
    · refine lt_of_le_of_ne (not_lt.1 fun h => ?_) fun h => hreg _ _ h.symm
      have := (BraidWord.lt_card_filter_iff hf ⟨_, hi'⟩ _).2 h
      simp only [J] at this
      omega
    · exact (BraidWord.lt_card_filter_iff hf ⟨_, hi'⟩ _).1 (show _ < J (τ k.succ) by
        show J (τ k.castSucc) + i < J (τ k.succ); omega)
    · have := hletter ((hb.letterEquiv hV).symm ⟨_, hi'⟩)
      rw [Equiv.apply_symm_apply] at this
      simpa [seg, BraidWord.segment, List.getElem_drop, List.getElem_take] using this
  have hseg' : ∀ k c, tc c ∈ Ioo (τ k.castSucc) (τ k.succ) →
      w.get (hb.letterEquiv hV c) ∈ seg k := by
    intro k c hc
    set j := hb.letterEquiv hV c with hj
    have hfj : f j = tc c := by simp [hfdef, hj]
    have h₁ : ¬ (j : ℕ) < J (τ k.castSucc) := fun h =>
      absurd ((BraidWord.lt_card_filter_iff hf j _).1 h) (by rw [hfj]; exact not_lt.2 hc.1.le)
    have h₂ : (j : ℕ) < J (τ k.succ) :=
      (BraidWord.lt_card_filter_iff hf j _).2 (by rw [hfj]; exact hc.2)
    refine List.mem_iff_getElem.2 ⟨(j : ℕ) - J (τ k.castSucc), ?_, ?_⟩
    · have := hJle (τ k.succ)
      simp only [seg, BraidWord.segment, List.length_drop, List.length_take]
      omega
    · simp [seg, BraidWord.segment, List.getElem_drop, List.getElem_take,
        Nat.add_sub_cancel' (not_lt.1 h₁)]
  have hapart : ∀ k, (seg k).IsApart := fun k => List.pairwise_iff_getElem.2 fun i j hi hj hij => by
    have hlen := hi; have hlen' := hj
    simp only [seg, BraidWord.segment, List.length_drop, List.length_take] at hlen hlen'
    have hiw : J (τ k.castSucc) + i < w.length := by omega
    have hjw : J (τ k.castSucc) + j < w.length := by omega
    set c := (hb.letterEquiv hV).symm ⟨_, hiw⟩ with hc
    set d := (hb.letterEquiv hV).symm ⟨_, hjw⟩ with hd
    have hcI : tc c ∈ Ioo (τ k.castSucc) (τ k.succ) := by
      refine ⟨lt_of_le_of_ne (not_lt.1 fun h => ?_) fun h => hreg _ _ h.symm,
        (BraidWord.lt_card_filter_iff hf ⟨_, hiw⟩ _).1 (show _ < J (τ k.succ) by
          show J (τ k.castSucc) + i < J (τ k.succ); omega)⟩
      have := (BraidWord.lt_card_filter_iff hf ⟨_, hiw⟩ _).2 h
      simp only [J] at this; omega
    have hdI : tc d ∈ Ioo (τ k.castSucc) (τ k.succ) := by
      refine ⟨lt_of_le_of_ne (not_lt.1 fun h => ?_) fun h => hreg _ _ h.symm,
        (BraidWord.lt_card_filter_iff hf ⟨_, hjw⟩ _).1 (show _ < J (τ k.succ) by
          show J (τ k.castSucc) + j < J (τ k.succ); omega)⟩
      have := (BraidWord.lt_card_filter_iff hf ⟨_, hjw⟩ _).2 h
      simp only [J] at this; omega
    have := hb.level_apart hV hL (show L.crossingAngle strand c = L.crossingAngle strand d by
      have := hsame k c d hcI hdI; simp [htc] at this; exact this)
      ((hb.letterEquiv hV).symm.injective.ne (fun e => by simp at e; omega))
    rw [← (hletter c).1, ← (hletter d).1, hc, hd, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply] at this
    simpa [seg, BraidWord.segment, List.getElem_drop, List.getElem_take] using this
  -- the rank of a sheet over an interval
  have hstep : ∀ (k : Fin (m + 1)) (a : hb.Sheet) (q : Fin (Fintype.card hb.Sheet)),
      (q : ℕ) = hb.sheetRank a (τ k.castSucc + -η) →
        (((BraidWord.track (seg k)).perm q : Fin _) : ℕ) = hb.sheetRank a (τ k.succ + -η) := by
    intro k a q hq
    by_cases hd : ∃ t ∈ Icc (τ k.castSucc) (τ k.succ), L.IsDoublePoint (hb.pointAt a (t + -η))
    · obtain ⟨t, ht, hdp⟩ := hd
      have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨(hτmem _).1.trans ht.1, ht.2.trans (hτmem _).2⟩
      obtain ⟨x, hx, l, hl⟩ := hb.exists_visit_pointAt hV hdp
      obtain rfl := htime t ht01 x.1 l hl
      have htI : tc x.1 ∈ Ioo (τ k.castSucc) (τ k.succ) :=
        ⟨ht.1.lt_of_ne (hreg x.1 _).symm, ht.2.lt_of_ne (hreg x.1 _)⟩
      obtain ⟨hb₀, hb₁⟩ := hb.sheetRank_visit hV hL (a := a) (φ₀ := τ k.castSucc + -η)
        (φ := tc x.1 + -η) (φ₁ := τ k.succ + -η) (by linarith [htI.1]) (by linarith [htI.2]) hx
        fun ψ hψ hψne hψd => by
          obtain ⟨y, -, l', hl'⟩ := hb.exists_visit_pointAt hV hψd
          have ht' := htime (ψ + η) ⟨by linarith [hψ.1, (hτmem k.castSucc).1],
            by linarith [hψ.2, (hτmem k.succ).2]⟩ y.1 l' (by rw [add_neg_cancel_right, hl'])
          have hyI : tc y.1 ∈ Ioo (τ k.castSucc) (τ k.succ) := by
            rw [← ht']
            refine ⟨lt_of_le_of_ne (by linarith [hψ.1]) fun e => hreg y.1 k.castSucc ?_,
              lt_of_le_of_ne (by linarith [hψ.2]) fun e => hreg y.1 k.succ ?_⟩
            · exact ht'.symm.trans e.symm
            · exact ht'.symm.trans e
          exact hψne (by linarith [hsame k y.1 x.1 hyI htI])
      have hm := hseg' k x.1 htI
      obtain ⟨hl₁, -⟩ := hletter x.1
      obtain ⟨hL', hR'⟩ := BraidWord.perm_track_apply_of_mem (hapart k) hm
      rw [hb₁]
      rw [hb₀] at hq
      cases hpb : (D.isPositive x.1 != x.2) <;> simp [hpb] at hq ⊢
      · rw [show q = right (w.get (hb.letterEquiv hV x.1)).1 from
          Fin.ext (by simp only [right]; omega), hR']
        simpa [left] using hl₁
      · rw [show q = left (w.get (hb.letterEquiv hV x.1)).1 from
          Fin.ext (by simp only [left]; omega), hL']
        simpa [right] using hl₁
    · push Not at hd
      obtain ⟨hc, hne'⟩ := hb.sheetRank_eq_of_noDoublePoint hV (a := a)
        (φ₀ := τ k.castSucc + -η) (φ₁ := τ k.succ + -η) (by linarith [hτk k]) fun ψ hψ => by
          simpa using hd (ψ + η) ⟨by linarith [hψ.1], by linarith [hψ.2]⟩
      rw [hc, ← hq, BraidWord.perm_track_apply_of_notTouched _ fun x hx => ?_]
      obtain ⟨c, hcI, hx₁, -⟩ := hseg k x hx
      obtain ⟨e₁, e₂⟩ := hne' c 0 (by
        simp [htc] at hcI ⊢
        constructor <;> linarith [hcI.1, hcI.2])
      constructor <;> · intro e; subst e; simp [left, right] at hq; omega
  have hposP : ∀ i p, (((BraidWord.track (w.take (J (τ i)))).perm p : Fin _) : ℕ) =
      hb.sheetRank (e₀ p) (τ i + -η) := by
    intro i p
    induction i using Fin.induction with
    | zero =>
      have hJ0 : J (τ 0) = 0 := by
        simp only [J, Finset.card_eq_zero, Finset.filter_eq_empty_iff, hτ0]
        exact fun j _ => not_lt.2 (hmem _).1.le
      rw [hJ0, List.take_zero, BraidWord.perm_track_apply_of_notTouched _ (by simp), hτ0]
      conv_lhs => rw [← (Equiv.ofBijective rank₀ hrank₀).apply_symm_apply p]
      rfl
    | succ k ih =>
      rw [BraidWord.perm_track_take w (hJmono (hτk k).le) p]
      exact hstep k (e₀ p) _ ih
  -- the levels: the heights at the crossing of each interval
  let z : Fin (m + 1) → Fin (Fintype.card hb.Sheet) → ℝ := fun k p =>
    if h : ∃ c, tc c ∈ Ioo (τ k.castSucc) (τ k.succ) then (P.point p (tc h.choose)).2 else 0
  have hz : ∀ k c p, tc c ∈ Ioo (τ k.castSucc) (τ k.succ) → z k p = (P.point p (tc c)).2 :=
    fun k c p hc => by
      simp only [z, dif_pos (show ∃ c, tc c ∈ Ioo (τ k.castSucc) (τ k.succ) from ⟨c, hc⟩)]
      rw [hsame k _ c (Exists.choose_spec (p := fun c => tc c ∈ _) _) hc]
  let lev : Fin (m + 1) → Fin (Fintype.card hb.Sheet) → ℤ := fun k p =>
    ((Finset.univ.filter fun q => z k q < z k p ∨ z k q = z k p ∧ q < p).card : ℤ)
  have hlev : ∀ k p q, z k p < z k q ∨ z k p = z k q ∧ p < q → lev k p < lev k q := by
    intro k p q h
    refine Nat.cast_lt.2 (Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset fun r hr => ?_).2 ⟨p, by simpa using h, by simp⟩))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    rcases hr with hr | ⟨hr, hr'⟩ <;> rcases h with h | ⟨h, h'⟩
    · exact Or.inl (hr.trans h)
    · exact Or.inl (h ▸ hr)
    · exact Or.inl (hr ▸ h)
    · exact Or.inr ⟨hr.trans h, hr'.trans h'⟩
  have hlev_inj : ∀ k, Injective (lev k) := fun k p q h => by
    by_contra hne'
    rcases lt_trichotomy (z k p) (z k q) with e | e | e
    · exact (hlev k p q (Or.inl e)).ne h
    · rcases Ne.lt_or_gt hne' with e' | e'
      · exact (hlev k p q (Or.inr ⟨e, e'⟩)).ne h
      · exact (hlev k q p (Or.inr ⟨e.symm, e'⟩)).ne h.symm
    · exact (hlev k q p (Or.inl e)).ne h.symm
  have hlev_sign : ∀ k p q, z k p ≠ z k q →
      0 < (z k p - z k q) * ((lev k p : ℝ) - lev k q) := fun k p q h => by
    rcases h.lt_or_gt with e | e
    · exact mul_pos_of_neg_of_neg (sub_neg.2 e)
        (sub_neg.2 (Int.cast_lt.2 (hlev k p q (Or.inl e))))
    · exact mul_pos (sub_pos.2 e) (sub_pos.2 (Int.cast_lt.2 (hlev k q p (Or.inl e))))
  have hP : P.HasLevels τ fun k p => (lev k p : ℝ) := by
    refine ⟨fun i p q e => ?_, fun k t ht p q hpq e => ?_⟩
    · by_contra hpq
      exact hlt i _ _ (e₀.injective.ne hpq) e
    · have hd := hb.isDoublePoint_of_fst_eq (e₀.injective.ne hpq) e
      obtain ⟨x, -, l, hl⟩ := hb.exists_visit_pointAt hV hd
      obtain rfl := htime t ⟨(hτmem _).1.trans ht.1.le, ht.2.le.trans (hτmem _).2⟩ x.1 l hl
      rw [← hz k x.1 p ht, ← hz k x.1 q ht]
      refine hlev_sign k p q fun hzeq => hpq (P.injective (tc x.1) ?_)
      rw [hz k x.1 p ht, hz k x.1 q ht] at hzeq
      exact Prod.ext e hzeq
  -- the ranks in depth of a segment
  let r : Fin (m + 1) → Fin (Fintype.card hb.Sheet) → ℤ := fun k j =>
    -lev k ((BraidWord.track (w.take (J (τ k.castSucc)))).perm.symm j)
  have hfront : ∀ k, BraidWord.FrontOrdered (seg k) (r k) := fun k =>
    BraidWord.frontOrdered_of_isApart (hapart k) fun x hx => by
      obtain ⟨c, hcI, hx₁, hx₂⟩ := hseg k x hx
      have hvisit : ∀ b : Bool, ∃ p, ((BraidWord.track (w.take (J (τ k.castSucc)))).perm p : ℕ) =
          hb.level strand c + (if (D.isPositive c != b) then 0 else 1) ∧
          z k p = L.curve (strand (c, b)).1 (strand (c, b)).2 2 := by
        intro b
        obtain ⟨-, j, hj⟩ := hb.turns_visit hV (c, b)
        obtain ⟨a, ha⟩ := hb.exists_sheet (j := (strand (c, b)).1) (t := (strand (c, b)).2)
          (φ := L.crossingAngle strand c) (k := j) hj
        have hφ : tc c + -η = L.crossingAngle strand c := by simp [htc]
        refine ⟨e₀.symm a, ?_, ?_⟩
        · rw [hposP, Equiv.apply_symm_apply]
          exact (hb.sheetRank_visit hV hL (a := a) (φ₀ := τ k.castSucc + -η)
            (φ := L.crossingAngle strand c) (φ₁ := τ k.succ + -η) (by linarith [hcI.1])
            (by linarith [hcI.2]) ha fun ψ hψ hψne hψd => by
              obtain ⟨y, -, l', hl'⟩ := hb.exists_visit_pointAt hV hψd
              have ht' := htime (ψ + η) ⟨by linarith [hψ.1, (hτmem k.castSucc).1],
                by linarith [hψ.2, (hτmem k.succ).2]⟩ y.1 l' (by rw [add_neg_cancel_right, hl'])
              refine hψne ?_
              have hyI : tc y.1 ∈ Ioo (τ k.castSucc) (τ k.succ) := by
                rw [← ht']
                refine ⟨lt_of_le_of_ne (by linarith [hψ.1]) fun e => hreg y.1 k.castSucc ?_,
                  lt_of_le_of_ne (by linarith [hψ.2]) fun e => hreg y.1 k.succ ?_⟩
                · exact ht'.symm.trans e.symm
                · exact ht'.symm.trans e
              linarith [hsame k y.1 c hyI hcI]).1
        · rw [hz k c _ hcI]
          show (hb.sheetCoord (e₀ (e₀.symm a)) (tc c + -η)).2 = _
          rw [Equiv.apply_symm_apply, hφ]
          obtain ⟨h₁, i', h₂⟩ := ha
          show L.curve a.1 (hb.paramAt a.1 (L.crossingAngle strand c + (a.2 : ℕ))) 2 = _
          simp only [pointAt] at h₁ h₂
          rw [h₂, ← h₁, L.curve_add_int]
      obtain ⟨p₁, hp₁, hz₁⟩ := hvisit true
      obtain ⟨p₀, hp₀, hz₀⟩ := hvisit false
      have hhigh : z k p₀ < z k p₁ := by rw [hz₀, hz₁]; exact (hs.2.2.1 c).2.1
      have hrp : r k ((BraidWord.track (w.take (J (τ k.castSucc)))).perm p₁) <
          r k ((BraidWord.track (w.take (J (τ k.castSucc)))).perm p₀) := by
        simp only [r, Equiv.symm_apply_apply, neg_lt_neg_iff]
        exact hlev k _ _ (Or.inl hhigh)
      rw [hx₂]
      cases hpc : D.isPositive c <;> simp [hpc] at hp₁ hp₀ ⊢
      · rwa [show right x.1 = (BraidWord.track (w.take (J (τ k.castSucc)))).perm p₀ from
          Fin.ext (by simp only [right]; omega),
          show left x.1 = (BraidWord.track (w.take (J (τ k.castSucc)))).perm p₁ from
          Fin.ext (by simp only [left]; omega)]
      · rwa [show right x.1 = (BraidWord.track (w.take (J (τ k.castSucc)))).perm p₁ from
          Fin.ext (by simp only [right]; omega),
          show left x.1 = (BraidWord.track (w.take (J (τ k.castSucc)))).perm p₀ from
          Fin.ext (by simp only [left]; omega)]
  -- the times of the closed word
  have hℓ : (0 : ℝ) < (w.length : ℝ) + 1 := by positivity
  let σ : Fin (m + 2) → ℝ := fun i =>
    if i = Fin.last (m + 1) then 1 else (J (τ i) : ℝ) / (w.length + 1)
  have hJm : J (τ (Fin.last m).castSucc) = w.length := hJlast _ hlast
  have hJl : J (τ (Fin.last (m + 1))) = w.length := hJlast _ fun c => hτ1 ▸ (hmem c).2
  have hσc : ∀ k : Fin (m + 1), σ k.castSucc = (J (τ k.castSucc) : ℝ) / (w.length + 1) :=
    fun k => if_neg k.castSucc_lt_last.ne
  have hσ : StrictMono σ := Fin.strictMono_iff_lt_succ.2 fun k => by
    rw [hσc]
    simp only [σ]
    split_ifs with hk
    · rw [div_lt_one hℓ]
      exact lt_of_le_of_lt (Nat.cast_le.2 (hJle _)) (lt_add_one _)
    · obtain ⟨k', rfl⟩ : ∃ k' : Fin m, k = k'.castSucc :=
        ⟨k.castLT (by
          refine lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) fun e => hk ?_
          exact Fin.ext (by simp [e])), Fin.ext rfl⟩
      refine div_lt_div_of_pos_right (Nat.cast_lt.2 ?_) hℓ
      obtain ⟨c, hc⟩ := hne k'
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun j hj => ?_).2
        ⟨hb.letterEquiv hV c, ?_, ?_⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj.trans (hτk _)
      · simpa [hfdef] using hc.2
      · simpa [hfdef] using hc.1.le
  have hσ0 : σ 0 = 0 := by
    rw [← Fin.castSucc_zero, hσc, div_eq_zero_iff, Fin.castSucc_zero, hτ0]
    left
    simp only [J, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun j _ => not_lt.2 (hmem _).1.le
  have hσ1 : σ (Fin.last (m + 1)) = 1 := if_pos rfl
  have hσmem : ∀ i, σ i ∈ Icc (0 : ℝ) 1 := fun i =>
    ⟨hσ0 ▸ hσ.monotone (Fin.zero_le i), hσ1 ▸ hσ.monotone (Fin.le_last i)⟩
  have hQpos : ∀ i p, (BraidWord.closedSystem w).point p (σ i) =
      base ((BraidWord.track (w.take (J (τ i)))).perm p) := fun i p => by
    rw [BraidWord.closedSystem_point w p (hσmem i)]
    simp only [σ]
    split_ifs with hi
    · subst hi
      rw [one_mul, hJl, List.take_length, (BraidWord.track w).after _ _ w.length_le_succ]
    · rw [div_mul_cancel₀ _ hℓ.ne', BraidWord.track_point_natCast w (hJle _)]
  have hQ : (BraidWord.closedSystem w).HasLevels σ fun k p => (lev k p : ℝ) := by
    refine ⟨fun i p q e => ?_, fun k t ht p q hpq e => ?_⟩
    · simp only [hQpos] at e
      exact (BraidWord.track _).perm.injective
        (base_injective (Prod.ext e (by simp [base])))
    have ht01 : t ∈ Icc (0 : ℝ) 1 :=
      ⟨(hσmem _).1.trans ht.1.le, ht.2.le.trans (hσmem _).2⟩
    rw [BraidWord.closedSystem_point w p ht01, BraidWord.closedSystem_point w q ht01] at e ⊢
    have hlo : (J (τ k.castSucc) : ℝ) < t * (w.length + 1) := by
      have := ht.1; rw [hσc, div_lt_iff₀ hℓ] at this; exact this
    by_cases hk : k.succ = Fin.last (m + 1)
    · obtain rfl : k = Fin.last m := Fin.succ_injective _ (hk.trans (Fin.succ_last _).symm)
      rw [hJm] at hlo
      rw [(BraidWord.track w).after _ _ hlo.le, (BraidWord.track w).after _ _ hlo.le] at e
      exact absurd ((BraidWord.track w).perm.injective
        (base_injective (Prod.ext e (by simp [base])))) hpq
    have hhi : t * (w.length + 1) ≤ J (τ k.succ) := by
      have := ht.2; simp only [σ, if_neg hk] at this; rw [lt_div_iff₀ hℓ] at this; exact this.le
    rw [BraidWord.track_point_segment w (hJmono (hτk k).le) (hJle _) p ⟨hlo.le, hhi⟩,
      BraidWord.track_point_segment w (hJmono (hτk k).le) (hJle _) q ⟨hlo.le, hhi⟩] at e ⊢
    have hd := (hfront k).depth e ((BraidWord.track _).perm.injective.ne hpq)
    simp only [r, Equiv.symm_apply_apply, Int.cast_neg] at hd
    simp only [BraidWord.track]
    simp only [BraidWord.track] at hd
    linarith
  have hord : ∀ i p q, (P.point p (τ i)).1 < (P.point q (τ i)).1 →
      ((BraidWord.closedSystem w).point p (σ i)).1 <
        ((BraidWord.closedSystem w).point q (σ i)).1 := fun i p q h => by
    have h' := hb.sheetRank_lt_of_fst_lt h
    rw [← hposP i p, ← hposP i q] at h'
    simpa [hQpos, base] using h'
  have hperm : (BraidWord.closedSystem w).perm = P.perm := Equiv.ext fun p => by
    apply Fin.ext
    have h₁ := hposP (Fin.last (m + 1)) p
    rw [hJl, List.take_length, hτ1, add_comm (1 : ℝ), hb.sheetRank_add_one] at h₁
    rw [show (BraidWord.closedSystem w).perm p = (BraidWord.track w).perm p from rfl, h₁]
    have h₂ := hposP 0 (P.perm p)
    rw [hτ0, show J 0 = 0 from by
      simp only [J, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun j _ => not_lt.2 (hmem _).1.le, List.take_zero,
      BraidWord.perm_track_apply_of_notTouched _ (by simp)] at h₂
    rw [h₂]
    simp [P]
  exact hiso.trans (isIsotopic_of_levels P _ hperm hτ hσ hτ0 hτ1 hσ0 hσ1
    (fun k => Int.cast_injective.comp (hlev_inj k)) hP hQ hord)

/-- A braided link in general position is a closure of a word and isotopic to its closed link. -/
theorem exists_isIsotopic_closedLink (hg : L.IsGeneric) :
    ∃ (n : ℕ) (u : BraidWord n),
      BraidGroup.IsClosure (BraidGroup.ofWord u) L ∧ L.IsIsotopic u.closedLink := by
  obtain ⟨D, -, strand, hs⟩ := hg.exists_isProjectionOf
  exact ⟨_, hb.braidWord hs.isVisitPlacement,
    ⟨_, rfl, (hb.isProjectionOf_braidWord hg hs).represents⟩,
    hb.isIsotopic_closedLink_braidWord hg hs⟩

end Link.IsBraided

end Canon
