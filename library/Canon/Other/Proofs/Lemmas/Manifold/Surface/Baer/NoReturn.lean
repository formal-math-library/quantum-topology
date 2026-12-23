import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Lines
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Run

/-!
# A curve without returns meets a necklace like a circle of it

Let a lifted curve and a lifted circle of a necklace be moved by one deck transformation and
agree where the curve is pinned, at the turns of some of the neighbours of the circle. If the
curve returns to no circle except from pin to pin, then in each period it meets the necklace at
two times: once for each neighbour, at the pin or in a crossing.

## Main results

* `Canon.Necklace.mem_of_mem_wall`: a lifted curve without returns repeats walls at pins only.
* `Canon.Necklace.events_of_no_return`: the meetings of a curve without returns.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.Necklace

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {n : ℕ}
  {N : Necklace F n} [T2Space F] {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] {p : E → F} {hp : IsCoveringMap p} {P : Set F}
  {β : SimpleClosedCurve (𝓡 2) F} {b : ℝ → E} (hpos : N.IsPosition P β)
  (hbp : ∀ s, p (b s) = β s)
include hpos hbp

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- Off the pins a lifted curve meets a wall in a crossing of its circle. -/
theorem isCrossing_of_mem_wall {D : (N.family hp).Wall} {s : ℝ} (hs : β s ∉ P)
    (h : b s ∈ D.1.2) : N.IsCrossing β s D.1.1 := by
  have h' : β s ∈ N.core D.1.1 := hbp s ▸ D.proj_mem h
  obtain ⟨j, hj⟩ := hpos.crossing s (mem_iUnion.2 ⟨_, h'⟩) hs
  rwa [hj.mem_core_iff.1 h']

variable (hb : Continuous b)
  (hret : ∀ i m t, N.IsReturn β i m t → β (t 0) ∈ P ∧ β (t (m + 1)) ∈ P)
include hb hret

/-- If a curve returns from pin to pin only, then a lift meets a wall twice only at the ends of
a stretch without pins, both pinned. -/
theorem mem_of_mem_wall {W : (N.family hp).Wall} {s s' : ℝ} (hss : s < s')
    (hP : ∀ u ∈ Ioo s s', β u ∉ P) (h : b s ∈ W.1.2) (h' : b s' ∈ W.1.2) :
    β s ∈ P ∧ β s' ∈ P := by
  classical
  have hgr : ∀ {u : ℝ} {D : (N.family hp).Wall}, b u ∈ D.1.2 → β u ∈ N.graph := fun {u D} hu =>
    mem_iUnion.2 ⟨D.1.1, hbp u ▸ D.proj_mem hu⟩
  set T := (hpos.finite_events s s').toFinset with hT
  have hmT : ∀ {u}, u ∈ T ↔ u ∈ Icc s s' ∧ β u ∈ N.graph := fun {u} => by
    rw [hT, Set.Finite.mem_toFinset]; rfl
  have hsT : s ∈ T := hmT.2 ⟨left_mem_Icc.2 hss.le, hgr h⟩
  have hsT' : s' ∈ T := hmT.2 ⟨right_mem_Icc.2 hss.le, hgr h'⟩
  have hcard : 1 < T.card := Finset.one_lt_card.2 ⟨s, hsT, s', hsT', hss.ne⟩
  set e := T.orderEmbOfFin rfl
  set t : ℕ → ℝ := fun l => if hl : l < T.card then e ⟨l, hl⟩ else s' with ht
  have htT : ∀ l, t l ∈ T := fun l => by
    simp only [ht]; split_ifs
    · exact Finset.orderEmbOfFin_mem _ _ _
    · exact hsT'
  obtain ⟨k, hk⟩ : ∃ k, T.card = k + 1 := ⟨T.card - 1, by omega⟩
  have hlt : ∀ {l m}, l < m → m ≤ k → t l < t m := fun {l m} hlm hmk => by
    simp only [ht, dif_pos (show m < T.card by omega), dif_pos (show l < T.card by omega)]
    exact e.strictMono hlm
  have ht0 : t 0 = s := by
    simp only [ht, dif_pos (show 0 < T.card by omega), e, Finset.orderEmbOfFin_zero]
    exact le_antisymm (Finset.min'_le _ _ hsT) (hmT.1 (Finset.min'_mem _ _)).1.1
  have htk : t k = s' := by
    simp only [ht, dif_pos (show k < T.card by omega)]
    rw [show (⟨k, by omega⟩ : Fin T.card) = ⟨T.card - 1, by omega⟩ from Fin.ext (by simp; omega)]
    simp only [e, Finset.orderEmbOfFin_last _ (by omega : 0 < T.card)]
    exact le_antisymm (hmT.1 (Finset.max'_mem _ _)).1.2 (Finset.le_max' _ _ hsT')
  have hgap : ∀ l < k, ∀ u ∈ Ioo (t l) (t (l + 1)), β u ∉ N.graph := by
    intro l hl u hu hgu
    have huT : u ∈ T := hmT.2 ⟨⟨(hmT.1 (htT l)).1.1.trans hu.1.le,
      hu.2.le.trans (hmT.1 (htT (l + 1))).1.2⟩, hgu⟩
    obtain ⟨⟨m, hm⟩, rfl⟩ : u ∈ range e := by
      rw [Finset.range_orderEmbOfFin]; exact huT
    rw [show e ⟨m, hm⟩ = t m by simp only [ht, dif_pos hm]] at hu
    rcases lt_or_ge l m with h1 | h1
    · rcases (Nat.succ_le_of_lt h1).eq_or_lt with h2 | h2
      · exact hu.2.ne (congrArg t h2.symm)
      · exact (hlt h2 (by omega)).not_gt hu.2
    · rcases h1.eq_or_lt with h2 | h2
      · exact hu.1.ne (congrArg t h2.symm)
      · exact (hlt h2 hl.le).not_gt hu.1
  have hint : ∀ l, 0 < l → l < k → β (t l) ∉ P := fun l h0 hl =>
    hP _ ⟨ht0 ▸ hlt h0 hl.le, htk ▸ hlt hl le_rfl⟩
  have hwall : ∀ l, ∃ D : (N.family hp).Wall, b (t l) ∈ D.1.2 := fun l => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hmT.1 (htT l)).2
    obtain ⟨D, -, hD⟩ := TwoSidedFamily.exists_wall (F := N.family hp) (y := b (t l)) (i := j)
      (show p (b (t l)) ∈ N.core j by rwa [hbp])
    exact ⟨D, hD⟩
  choose D hD using hwall
  set w : ℕ → (N.family hp).Wall := fun l => if l = 0 ∨ l = k then W else D l with hw
  have hwm : ∀ l, b (t l) ∈ (w l).1.2 := fun l => by
    simp only [hw]; split_ifs with hl
    · rcases hl with rfl | rfl
      · rwa [ht0]
      · rwa [htk]
    · exact hD l
  have hcr : ∀ l, 0 < l → l < k → N.IsCrossing β (t l) (w l).1.1 := fun l h0 hl =>
    isCrossing_of_mem_wall hpos hbp (hint l h0 hl) (hwm l)
  have hwalk : (N.family hp).configuration.IsWalk k w (b ∘ t) := by
    refine TwoSidedFamily.isWalk hb (fun l hl => hlt l.lt_succ_self hl) (fun l _ => hwm l)
      (fun l hl u hu V hV => hgap l hl u hu (hgr hV))
      (fun l h0 hl V hV => TwoSidedFamily.Wall.eq_of_mem
        ((hcr l h0 hl).mem_core_iff.1 (hbp _ ▸ V.proj_mem hV)) hV (hwm l)) fun l h0 hl => ?_
    obtain ⟨c, hcl, hcr'⟩ := (hcr l h0 hl).exists_flip hb hbp (hwm l)
    have hev : ∀ᶠ u in 𝓝[≠] t l, b u ∉ (w l).1.2 ∧
        SignType.sign ((w l).sideFun (b u)) = SignType.sign
          (TwoSidedLift.height ((N.family hp).collar (w l).1.1) ((N.family hp).proj (b u))) := by
      filter_upwards [(hcr l h0 hl).eventually_side.1,
        (hb.continuousAt.eventually ((w l).eventually_sign_sideFun (hwm l))).filter_mono
          nhdsWithin_le_nhds] with u hu hs using ⟨fun hm => hu (hgr hm), hs⟩
    have key : ∀ {u : ℝ} {d : Bool}, b u ∉ (w l).1.2 →
        SignType.sign ((w l).sideFun (b u)) = SignType.sign
          (TwoSidedLift.height ((N.family hp).collar (w l).1.1) ((N.family hp).proj (b u))) →
        (N.family hp).configuration.side (w l) (b u) = d →
        0 < (bif d then (1 : ℝ) else -1) *
          TwoSidedLift.height ((N.family hp).collar (w l).1.1) ((N.family hp).proj (b u)) := by
      intro u d hu hs hd
      have hne : (w l).sideFun (b u) ≠ 0 := fun h0 => hu (((w l).sideFun_eq_zero _).1 h0)
      cases d
      · rw [cond_false, neg_one_mul, neg_pos]
        rw [← sign_eq_neg_one_iff, ← hs, sign_eq_neg_one_iff]
        exact hne.lt_of_le (not_lt.1 (of_decide_eq_false hd))
      · rw [cond_true, one_mul]
        rw [← sign_eq_one_iff, ← hs, sign_eq_one_iff]
        exact of_decide_eq_true hd
    refine ⟨bif c then 1 else -1, ?_, ?_⟩
    · filter_upwards [hev.filter_mono (nhdsWithin_mono _ fun u hu => ne_of_lt hu), hcl]
        with u hu hc using key hu.1 hu.2 hc
    · filter_upwards [hev.filter_mono (nhdsWithin_mono _ fun u hu => ne_of_gt hu), hcr']
        with u hu hc
      have := key hu.1 hu.2 hc
      cases c <;> simp at this ⊢ <;> linarith
  obtain ⟨i₀, j₀, hij, hjk, heq, -, hmeet, -⟩ :=
    hwalk.exists_minimal_return ⟨0, k, by omega, le_rfl, by simp [hw]⟩
  have hidx : ∀ l, β (t l) ∈ N.core (w l).1.1 := fun l =>
    hbp (t l) ▸ (w l).proj_mem (hwm l)
  obtain ⟨m, rfl⟩ : ∃ m, j₀ = i₀ + (m + 1) := ⟨j₀ - i₀ - 1, by omega⟩
  obtain ⟨hPi, hPj⟩ := hret (w i₀).1.1 m (fun l => t (i₀ + l))
    { lt_succ := fun l hl => hlt (Nat.lt_succ_self (i₀ + l)) (by omega)
      notMem := fun l hl => hgap (i₀ + l) (by omega)
      mem_first := hidx i₀
      mem_last := heq ▸ hidx _
      crossing := fun l h1 hl => by
        obtain ⟨hne, x, hx, hx'⟩ := hmeet (i₀ + l) (by omega) (by omega)
        refine ⟨_, ?_, hcr (i₀ + l) (by omega) (by omega)⟩
        rcases N.eq_or_adjacent (i := (w i₀).1.1) (j := (w (i₀ + l)).1.1)
            ⟨_, (w i₀).proj_mem hx', (w (i₀ + l)).proj_mem hx⟩ with e | e | e
        · exact absurd (TwoSidedFamily.Wall.eq_of_mem e hx hx') hne
        · exact .inr e
        · exact .inl (eq_sub_of_add_eq e.symm)
      alternate := fun l h1 hl j hj hj' => hint (i₀ + l) (by omega) (by omega)
        (hret j 0 (fun q => t (i₀ + l + q))
          { lt_succ := fun q hq => hlt (Nat.lt_succ_self (i₀ + l + q)) (by omega)
            notMem := fun q hq => hgap (i₀ + l + q) (by omega)
            mem_first := hj
            mem_last := hj'
            crossing := fun q h2 hq => by omega
            alternate := fun q h2 hq => by omega }).1 }
  have hi0 : i₀ = 0 := by_contra fun hne => hint i₀ (by omega) (by omega) hPi
  have hjk' : i₀ + (m + 1) = k := by_contra fun hne => hint _ (by omega) (by omega) hPj
  rw [← ht0, ← htk, ← hjk']
  exact ⟨by simpa [hi0] using hPi, hPj⟩

/-- Two meetings of a wall with no pin from one to the other are one. -/
theorem eq_of_mem_wall {W : (N.family hp).Wall} {s s' : ℝ} (hP : ∀ u ∈ uIcc s s', β u ∉ P)
    (h : b s ∈ W.1.2) (h' : b s' ∈ W.1.2) : s = s' := by
  rcases lt_trichotomy s s' with hlt | heq | hlt
  · exact absurd (mem_of_mem_wall hpos hbp hb hret hlt
      (fun u hu => hP u (Icc_subset_uIcc (Ioo_subset_Icc_self hu))) h h').1 (hP s left_mem_uIcc)
  · exact heq
  · exact absurd (mem_of_mem_wall hpos hbp hb hret hlt
      (fun u hu => hP u (Icc_subset_uIcc' (Ioo_subset_Icc_self hu))) h' h).1 (hP s' right_mem_uIcc)

/-- A curve without returns which meets a wall between two times without pins in between, both
off the wall, has them on different sides. -/
theorem side_lift_ne {W : (N.family hp).Wall} {a t c : ℝ} (h : b t ∈ W.1.2) (hat : a < t)
    (htc : t < c) (hP : ∀ u ∈ Ioo a c, β u ∉ P) (ha : b a ∉ W.1.2) (hc : b c ∉ W.1.2) :
    (N.family hp).configuration.side W (b a) ≠ (N.family hp).configuration.side W (b c) := by
  obtain ⟨d, hl, hr⟩ :=
    (isCrossing_of_mem_wall hpos hbp (hP t ⟨hat, htc⟩) h).exists_flip hb hbp h
  refine TwoSidedFamily.side_ne_of_flip hb hat htc (fun s hs hsW => ?_) hl hr
  refine eq_of_mem_wall hpos hbp hb hret (fun u hu => hP u (ordConnected_Ioo.uIcc_subset
    ⟨hs.1.lt_of_ne fun e => ha (e ▸ hsW), hs.2.lt_of_ne fun e => hc (e ▸ hsW)⟩ ⟨hat, htc⟩ hu))
    hsW h

omit hret hb hbp hpos

/-- Without pins each wall which a lifted circle meets of another circle is met by the lifted
curve and conversely, at one time each. -/
theorem events_of_no_pins (hp : IsCoveringMap p) (hpos : N.IsPosition P β) (hb : Continuous b)
    (hbp : ∀ s, p (b s) = β s)
    (hret : ∀ i m t, N.IsReturn β i m t → β (t 0) ∈ P ∧ β (t (m + 1)) ∈ P)
    (hP : ∀ s, β s ∉ P) {i : ZMod n} {C : ℝ → E} (hC : Continuous C)
    (hCp : ∀ s, p (C s) = N.band i (s, 0)) (g : deckTransformations p)
    (hCg : ∀ s, C (s + 1) = g • C s) (hbg : ∀ s, b (s + 1) = g • b s) :
    ∃ τ : Bool → ℝ, (∀ c, N.IsCrossing β (τ c) (bif c then i + 1 else i - 1)) ∧
      ∀ s, β s ∈ N.graph → ∃ c, ∃ k : ℤ, s = τ c + k := by
  have : NeZero n := ⟨by have := N.four_le; omega⟩
  have hne : ∀ (W : (N.family hp).Wall) (s : ℝ), b s ∈ W.1.2 →
      ∀ j : ℤ, j ≠ 0 → g ^ j • b s ∉ W.1.2 := fun W s hs j hj hmem => hj <| by
    erw [← deckTransformations_apply_add_int g hbg] at hmem
    simpa using eq_of_mem_wall hpos hbp hb hret (fun u _ => hP u) hmem hs
  have hex : ∀ c, ∃ τ, ∃ V : (N.family hp).Wall, V.1.1 = (bif c then i + 1 else i - 1) ∧
      C (bif c then 1 / 2 else 0) ∈ V.1.2 ∧ b τ ∈ V.1.2 := by
    intro c
    obtain ⟨V, hV, hVC⟩ := TwoSidedFamily.exists_wall (F := N.family hp)
      (y := C (bif c then 1 / 2 else 0)) (i := bif c then i + 1 else i - 1)
      (show p (C _) ∈ N.core _ by simpa using line_proj_mem_nbr hCp c 0)
    have hVi : V.1.1 ≠ i := hV ▸ N.nbr_ne i c
    obtain ⟨τ, hτ⟩ := exists_mem_of_line_mem hCp hC g hCg hb hbg hVi hVC
    exact ⟨τ, V, hV, hVC, hτ⟩
  choose τ V hV hVC hτ using hex
  refine ⟨τ, fun c => hV c ▸ isCrossing_of_mem_wall hpos hbp (hP _) (hτ c), fun s hs => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 hs
  obtain ⟨W, -, hW⟩ := TwoSidedFamily.exists_wall (F := N.family hp) (y := b s) (i := j)
    (show p (b s) ∈ N.core j by rwa [hbp])
  obtain ⟨M, hM⟩ := TwoSidedFamily.exists_bound_side_eq (F := N.family hp) g W hW (hne W s hW)
    hCg hbg
  obtain ⟨K, hK, hKs⟩ : ∃ K : ℕ, M ≤ K ∧ |s| < K :=
    ⟨max M (⌊|s|⌋₊ + 1), le_max_left _ _, lt_of_lt_of_le
      (by exact_mod_cast Nat.lt_floor_add_one |s|)
      (Nat.cast_le.2 (le_max_right _ _))⟩
  obtain ⟨hs1, hs2⟩ := abs_lt.1 hKs
  have hoff : ∀ u, u ≠ s → b u ∉ W.1.2 := fun u hu hm =>
    hu (eq_of_mem_wall hpos hbp hb hret (fun v _ => hP v) hm hW)
  have hsd := side_lift_ne hpos hbp hb hret hW (a := (((-(K : ℤ)) : ℤ) : ℝ)) (c := ((K : ℤ) : ℝ))
    (by push_cast; linarith) (by push_cast; linarith) (fun u _ => hP u)
    (hoff _ (by push_cast; linarith)) (hoff _ (by push_cast; linarith))
  rw [← hM _ (by omega), ← hM _ (by omega)] at hsd
  obtain ⟨u, -, hu⟩ := TwoSidedFamily.exists_mem_of_side_ne hC (by push_cast; linarith) hsd
  have hWi : W.1.1 ≠ i := fun e => by
    refine hne W s hW 1 one_ne_zero ?_
    rw [zpow_one]
    exact TwoSidedFamily.smul_mem (F := N.family hp) g rfl hu
      (hCg u ▸ line_mem_of_mem hCp hC e hu (u + 1)) hW
  obtain ⟨c, hc, k, rfl⟩ := index_of_line_mem hCp hWi hu
  refine ⟨c, k, eq_of_mem_wall hpos hbp hb hret (fun v _ => hP v) hW ?_⟩
  rw [deckTransformations_apply_add_int g hbg]
  refine TwoSidedFamily.smul_mem (F := N.family hp) (g ^ k) ((hV c).trans hc.symm) (hVC c) ?_
    (hτ c)
  erw [← deckTransformations_apply_add_int g hCg]
  exact hu

/-- The turns of a circle at which it meets its neighbours are the half integers. -/
theorem half_turn_eq (c : Bool) (k : ℤ) :
    (bif c then 1 / 2 else 0) + (k : ℝ) = ((2 * k + bif c then 1 else 0 : ℤ) : ℝ) / 2 := by
  cases c <;> simp; ring

/-- **A curve without returns meets the necklace like the circle**: twice in each period, at the
pins among the turns `0` and `1/2` of the circle and in crossings of the other neighbours. -/
theorem events_of_no_return (hp : IsCoveringMap p) {J : Bool → Prop} {i : ZMod n} {C : ℝ → E}
    {d : E → E} (hC : Continuous C) (hCp : ∀ s, p (C s) = N.band i (s, 0)) (hb : Continuous b)
    (hbp : ∀ s, p (b s) = β s) (hd : Continuous d) (hpd : ∀ e, p (d e) = p e)
    (hCd : ∀ s, C (s + 1) = d (C s)) (hbd : ∀ s, b (s + 1) = d (b s))
    (hpos : N.IsPosition P β)
    (hpin : ∀ s, β s ∈ P ↔ ∃ c, J c ∧ ∃ k : ℤ, s = (bif c then 1 / 2 else 0) + k)
    (hpinC : ∀ s, β s ∈ P → b s = C s)
    (hret : ∀ i m t, N.IsReturn β i m t → β (t 0) ∈ P ∧ β (t (m + 1)) ∈ P) :
    ∃ t : Bool → ℝ, t false < t true ∧ t true < t false + 1 ∧
      (∀ s, β s ∈ N.graph → ∃ c, ∃ k : ℤ, s = t c + k) ∧
      ∀ c, (J c → t c = bif c then 1 / 2 else 0) ∧
        (¬ J c → N.IsCrossing β (t c) (bif c then i + 1 else i - 1)) := by
  have hnbr := N.sub_one_ne_add_one i
  obtain ⟨g, hg⟩ := exists_smul_eq_deck hp (C 0) hd hpd
  simp only [← hg] at hCd hbd
  by_cases hJ : ∃ c, J c
  swap
  · obtain ⟨τ, hcr, hev⟩ := events_of_no_pins hp hpos hb hbp hret
      (fun s hs => hJ (((hpin s).1 hs).imp fun _ h => h.1)) hC hCp g hCd hbd
    have hfr : Int.fract (τ true - τ false) ≠ 0 := fun h => by
      obtain ⟨m, hm⟩ := Int.fract_eq_zero_iff.1 h
      have h2 := (hcr false).add_int β.periodic m
      rw [show τ false + (m : ℝ) = τ true by linarith] at h2
      exact hnbr ((hcr true).mem_core_iff.1 (h2.mem_core_iff.2 rfl))
    refine ⟨fun c => bif c then τ true + (-⌊τ true - τ false⌋ : ℤ) else τ false, ?_, ?_, ?_,
      fun c => ⟨fun h => absurd ⟨c, h⟩ hJ, fun _ => ?_⟩⟩
    · have := (Int.fract_nonneg _).lt_of_ne' hfr
      rw [Int.fract] at this
      push_cast [cond_true, cond_false]
      linarith
    · have := Int.fract_lt_one (τ true - τ false)
      rw [Int.fract] at this
      push_cast [cond_true, cond_false]
      linarith
    · intro s hs
      obtain ⟨c, k, hk⟩ := hev s hs
      cases c
      · exact ⟨false, k, hk⟩
      · exact ⟨true, k + ⌊τ true - τ false⌋, by rw [hk]; push_cast [cond_true]; ring⟩
    · cases c
      · exact hcr false
      · exact (hcr true).add_int β.periodic _
  -- between two pins the lifted curve meets the walls which the lifted circle meets
  have hwall : ∀ {a c : ℝ}, a < c → β a ∈ P → β c ∈ P → (∀ v ∈ Ioo a c, β v ∉ P) →
      ∀ {W : (N.family hp).Wall} {s : ℝ}, s ∈ Ioo a c → b s ∈ W.1.2 →
        ∃ u ∈ Ioo a c, W.1.1 ≠ i ∧ C u ∈ W.1.2 := by
    intro a c hac ha hc hP W s hs hW
    have hoff : b a ∉ W.1.2 ∧ b c ∉ W.1.2 :=
      ⟨fun h => hP s hs (mem_of_mem_wall hpos hbp hb hret hs.1
          (fun v hv => hP v ⟨hv.1, hv.2.trans hs.2⟩) h hW).2,
        fun h => hP s hs (mem_of_mem_wall hpos hbp hb hret hs.2
          (fun v hv => hP v ⟨hs.1.trans hv.1, hv.2⟩) hW h).1⟩
    have hsd := side_lift_ne hpos hbp hb hret hW hs.1 hs.2 hP hoff.1 hoff.2
    rw [hpinC a ha, hpinC c hc] at hsd hoff
    obtain ⟨u, hu, huW⟩ := TwoSidedFamily.exists_mem_of_side_ne hC hac.le hsd
    exact ⟨u, ⟨hu.1.lt_of_ne fun e => hoff.1 (e ▸ huW),
      hu.2.lt_of_ne fun e => hoff.2 (e ▸ huW)⟩,
      fun e => hoff.1 (line_mem_of_mem hCp hC e huW a), huW⟩
  obtain ⟨c₀, hc₀⟩ := hJ
  by_cases hall : J (!c₀)
  · have hboth : ∀ c, J c := fun c => by cases c <;> cases c₀ <;> assumption
    refine ⟨fun c => bif c then 1 / 2 else 0, by norm_num, by norm_num, fun s hs => ?_,
      fun c => ⟨fun _ => rfl, fun h => absurd (hboth c) h⟩⟩
    by_cases hsP : β s ∈ P
    · exact ((hpin s).1 hsP).imp fun _ h => h.2
    exfalso
    have hhalf : ∀ m : ℤ, β ((m : ℝ) / 2) ∈ P := fun m => by
      obtain ⟨q, rfl⟩ | ⟨q, rfl⟩ := m.even_or_odd
      · exact (hpin _).2 ⟨false, hboth _, q, by push_cast [cond_false]; ring⟩
      · exact (hpin _).2 ⟨true, hboth _, q, by push_cast [cond_true]; ring⟩
    set m := ⌊2 * s⌋
    have hno : ∀ (c : Bool) (k : ℤ),
        (bif c then 1 / 2 else 0) + (k : ℝ) ∉ Ioo ((m : ℝ) / 2) (((m + 1 : ℤ) : ℝ) / 2) := by
      intro c k hk
      rw [half_turn_eq, mem_Ioo, div_lt_div_iff_of_pos_right two_pos,
        div_lt_div_iff_of_pos_right two_pos, Int.cast_lt, Int.cast_lt] at hk
      omega
    have hsm : s ∈ Ioo ((m : ℝ) / 2) (((m + 1 : ℤ) : ℝ) / 2) := by
      refine ⟨lt_of_le_of_ne (by linarith [Int.floor_le (2 * s)]) fun e => hsP (e ▸ hhalf m), ?_⟩
      push_cast
      linarith [Int.lt_floor_add_one (2 * s)]
    obtain ⟨j, hj⟩ := mem_iUnion.1 hs
    obtain ⟨W, -, hW⟩ := TwoSidedFamily.exists_wall (F := N.family hp) (y := b s) (i := j)
      (show p (b s) ∈ N.core j by rwa [hbp])
    obtain ⟨u, hu, hWi, huW⟩ := hwall (hsm.1.trans hsm.2) (hhalf m) (hhalf (m + 1))
      (fun v hv hvP => let ⟨c, _, k, hk⟩ := (hpin v).1 hvP; hno c k (hk ▸ hv)) hsm hW
    obtain ⟨c, -, k, rfl⟩ := index_of_line_mem hCp hWi huW
    exact hno c k hu
  have honly : ∀ c, J c → c = c₀ := fun c hc => by
    by_contra h
    exact hall (Bool.eq_not.2 h ▸ hc)
  set a : ℝ := bif c₀ then 1 / 2 else 0 with ha
  have haP : ∀ k : ℤ, β (a + k) ∈ P := fun k => (hpin _).2 ⟨c₀, hc₀, k, rfl⟩
  have ha1 : β (a + 1) ∈ P := by simpa using haP 1
  have ha0 : β a ∈ P := by simpa using haP 0
  have hP : ∀ v ∈ Ioo a (a + 1), β v ∉ P := fun v hv hvP => by
    obtain ⟨c, hc, k, rfl⟩ := (hpin v).1 hvP
    rw [honly c hc, ← ha] at hv
    have h1 : (0 : ℤ) < k := by exact_mod_cast (by linarith [hv.1] : (0 : ℝ) < k)
    have h2 : k < 1 := by exact_mod_cast (by linarith [hv.2] : (k : ℝ) < 1)
    omega
  obtain ⟨e, he⟩ : ∃ e : ℤ, a + 1 / 2 = (bif !c₀ then 1 / 2 else 0) + (e : ℝ) := by
    cases c₀
    · exact ⟨0, by simp [ha]⟩
    · exact ⟨1, by simp [ha]; norm_num⟩
  obtain ⟨V, hV, hVC⟩ := TwoSidedFamily.exists_wall (F := N.family hp) (y := C (a + 1 / 2))
    (i := bif !c₀ then i + 1 else i - 1)
    (show p (C _) ∈ N.core _ by rw [he]; exact line_proj_mem_nbr hCp (!c₀) e)
  have hVi : V.1.1 ≠ i := hV ▸ N.nbr_ne i (!c₀)
  have hsd := side_line_ne hCp hC hVi hVC (a := a) (c := a + 1) (by linarith) (by linarith)
  rw [← hpinC a ha0, ← hpinC _ ha1] at hsd
  obtain ⟨τ, hτI, hτ⟩ := TwoSidedFamily.exists_mem_of_side_ne hb (by linarith) hsd
  have hτo : τ ∈ Ioo a (a + 1) := by
    refine ⟨hτI.1.lt_of_ne fun h => ?_, hτI.2.lt_of_ne fun h => ?_⟩
    · rw [← h, hpinC a ha0] at hτ
      linarith [eq_of_line_mem hCp hC hVi hτ hVC]
    · rw [h, hpinC _ ha1] at hτ
      linarith [eq_of_line_mem hCp hC hVi hτ hVC]
  have hτcr : N.IsCrossing β τ (bif !c₀ then i + 1 else i - 1) :=
    hV ▸ isCrossing_of_mem_wall hpos hbp (hP τ hτo) hτ
  have huniq : ∀ s, β s ∈ N.graph → β s ∉ P → ∃ k : ℤ, s = τ + k := by
    intro s hs hsP
    refine ⟨⌊s - a⌋, ?_⟩
    set m := ⌊s - a⌋
    have hβm : β (s - m) = β s := by
      simpa using β.periodic.sub_int_mul_eq (n := m) (x := s)
    have hsm : s - m ∈ Ioo a (a + 1) := by
      refine ⟨lt_of_le_of_ne (by linarith [Int.floor_le (s - a)])
        fun h => hsP (hβm ▸ h ▸ ha0), by linarith [Int.lt_floor_add_one (s - a)]⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hs
    obtain ⟨W, -, hW⟩ := TwoSidedFamily.exists_wall (F := N.family hp) (y := b (s - m)) (i := j)
      (show p (b (s - m)) ∈ N.core j by rwa [hbp, hβm])
    obtain ⟨u, hu, hWi, huW⟩ := hwall (lt_add_one a) ha0 ha1 hP hsm hW
    obtain ⟨c, hc, k, rfl⟩ := index_of_line_mem hCp hWi huW
    have hck : c = !c₀ ∧ (bif c then 1 / 2 else 0) + (k : ℝ) = a + 1 / 2 := by
      have ha' : a = ((bif c₀ then 1 else 0 : ℤ) : ℝ) / 2 := by
        simpa [ha] using half_turn_eq c₀ 0
      rw [he, half_turn_eq, half_turn_eq, div_left_inj' two_ne_zero, Int.cast_inj]
      rw [half_turn_eq, ha', mem_Ioo, div_add_one two_ne_zero,
        div_lt_div_iff_of_pos_right two_pos, div_lt_div_iff_of_pos_right two_pos] at hu
      rw [half_turn_eq, ha', ← add_div, div_left_inj' two_ne_zero] at he
      norm_cast at hu he
      cases c₀ <;> cases c <;>
        simp only [cond_true, cond_false, Bool.not_false, Bool.not_true] at hu he ⊢ <;>
        simp <;> omega
    rw [hck.2] at huW
    obtain rfl := TwoSidedFamily.Wall.eq_of_mem (by rw [hc, hck.1, hV]) huW hVC
    have := eq_of_mem_wall hpos hbp hb hret
      (fun v hv => hP v (ordConnected_Ioo.uIcc_subset hsm hτo hv)) hW hτ
    linarith
  have hcases : ∀ s, β s ∈ N.graph →
      (∃ k : ℤ, s = a + k) ∨ ∃ k : ℤ, s = τ + k := fun s hs => by
    by_cases hsP : β s ∈ P
    · obtain ⟨c, hc, k, hk⟩ := (hpin s).1 hsP
      exact .inl ⟨k, hk.trans (by rw [honly c hc])⟩
    · exact .inr (huniq s hs hsP)
  obtain ⟨hτ1, hτ2⟩ := hτo
  cases c₀ <;> simp only [ha, cond_true, cond_false, Bool.not_false, Bool.not_true] at *
  · refine ⟨fun c => bif c then τ else 0, by simpa using hτ1, by simpa using hτ2,
      fun s hs => (hcases s hs).elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩, fun c => ?_⟩
    cases c
    · exact ⟨fun _ => rfl, fun h => absurd hc₀ h⟩
    · exact ⟨fun h => absurd (honly _ h) (by simp), fun _ => hτcr⟩
  · refine ⟨fun c => bif c then 1 / 2 else τ + ((-1 : ℤ) : ℝ), ?_, ?_,
      fun s hs => (hcases s hs).elim (fun h => ⟨true, h⟩) fun ⟨k, h⟩ =>
        ⟨false, k + 1, by push_cast [cond_false]; linarith⟩, fun c => ?_⟩
    · push_cast [cond_true, cond_false]; linarith
    · push_cast [cond_true, cond_false]; linarith
    cases c
    · exact ⟨fun h => absurd (honly _ h) (by simp), fun _ => hτcr.add_int β.periodic _⟩
    · exact ⟨fun _ => rfl, fun h => absurd hc₀ h⟩

end Canon.Necklace

end
