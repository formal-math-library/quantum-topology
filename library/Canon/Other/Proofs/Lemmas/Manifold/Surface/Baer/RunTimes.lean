import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Shadow

/-!
# The times of a run

A run over a segment shorter than a whole turn passes its crossings one after the other within
one period and has at most two crossings of the neighbours. Just before and just after it the
curve is on the other side of the circle.

## Main results

* `Canon.Necklace.Frame.IsShadow.abs_sub_lt_one`: a run takes less than a period.
* `Canon.Necklace.Frame.eventually_outside`: where the curve is next to a run.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.Necklace

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {n : ℕ}
  {N : Necklace F n}

/-- A connected stretch of a curve off the necklace stays in one quarter. -/
theorem mapsTo_quarter_of_isPreconnected {β : ℝ → F} (hβ : Continuous β) {S : Set ℝ}
    (hS : IsPreconnected S) (h : ∀ s ∈ S, β s ∉ N.graph) {q : Bool × Bool} {s₀ : ℝ} (hs₀ : s₀ ∈ S)
    (hq : β s₀ ∈ N.quarter q) : MapsTo β S (N.quarter q) := fun s hs => by
  have key : ∀ c, N.side c (β s) = N.side c (β s₀) := fun c =>
    decide_eq_decide.2 (TwoSidedLift.pos_iff_of_isPreconnected
      ((N.height c).continuous.comp hβ) hS
      (fun z hz h0 => h z hz (N.mem_graph_iff.2 ⟨c, h0⟩)) hs hs₀)
  have := N.mem_quarter_side (h s hs)
  rwa [key, key, N.eq_of_mem_quarter (N.mem_quarter_side (h s₀ hs₀)) hq] at this

/-- Near its end a piece is all of the curve in its closed quarter. -/
theorem IsPiece.eventually_mem_uIcc {β : ℝ → F} {q : Bool × Bool} {τ τ' : ℝ}
    (h : N.IsPiece β q τ τ') {j : ZMod n} (hc : N.IsCrossing β τ j) :
    ∀ᶠ s in 𝓝 τ, β s ∈ N.closedQuarter q → s ∈ uIcc τ τ' := by
  obtain ⟨hne, -, b, hl, hr⟩ := hc.eventually_side
  have key : ∀ {s}, β s ∈ N.quarter q →
      N.side (N.plane j) (β s) = bif N.plane j then q.2 else q.1 := by
    intro s hs
    have := N.eq_of_mem_quarter (N.mem_quarter_side (N.notMem_graph_of_mem_quarter hs)) hs
    cases hb : N.plane j <;> simp [← this]
  have hne' := eventually_nhdsWithin_iff.1 hne
  have hl' := eventually_nhdsWithin_iff.1 hl
  have hr' := eventually_nhdsWithin_iff.1 hr
  rcases lt_or_gt_of_ne h.ne with hlt | hlt
  · obtain ⟨s₀, h₀, h₀'⟩ := (hr.and (Ioo_mem_nhdsGT hlt)).exists
    have hb := h₀.symm.trans (key (h.mapsTo (by rwa [uIoo_of_lt hlt])))
    filter_upwards [hne', hl', gt_mem_nhds hlt] with s hns hls hst hq
    rw [uIcc_of_le hlt.le]
    refine ⟨not_lt.1 fun hs => ?_, hst.le⟩
    have := (hls hs).symm.trans (key (N.mem_quarter_of_notMem_graph hq (hns hs.ne)))
    rw [← hb] at this
    exact Bool.not_ne_self _ this.symm
  · obtain ⟨s₀, h₀, h₀'⟩ := (hl.and (Ioo_mem_nhdsLT hlt)).exists
    have hb := h₀.symm.trans (key (h.mapsTo (by rwa [uIoo_of_gt hlt])))
    filter_upwards [hne', hr', lt_mem_nhds hlt] with s hns hrs hst hq
    rw [uIcc_of_ge hlt.le]
    refine ⟨hst.le, not_lt.1 fun hs => ?_⟩
    have := (hrs hs).symm.trans (key (N.mem_quarter_of_notMem_graph hq (hns hs.ne')))
    rw [← hb] at this
    exact Bool.not_ne_self _ this

/-- The intervals between successive terms cover that between the first and the last one. -/
theorem exists_eq_or_mem_uIoo {t : ℕ → ℝ} {m : ℕ} {τ : ℝ} (hτ : τ ∈ uIcc (t 0) (t (m + 1))) :
    (∃ k ≤ m + 1, τ = t k) ∨ ∃ k ≤ m, τ ∈ uIoo (t k) (t (k + 1)) := by
  have key : ∀ q ≤ m + 1, τ ∈ uIcc (t 0) (t q) →
      (∃ k ≤ m + 1, τ = t k) ∨ ∃ k ≤ m, τ ∈ uIoo (t k) (t (k + 1)) := by
    intro q hq
    induction q with
    | zero => intro h0; exact .inl ⟨0, Nat.zero_le _, by simpa using h0⟩
    | succ q ih =>
      intro hm
      rcases uIcc_subset_uIcc_union_uIcc (b := t q) hm with h0 | h0
      · exact ih (by omega) h0
      · rcases eq_or_ne τ (t q) with e | e
        · exact .inl ⟨q, by omega, e⟩
        rcases eq_or_ne τ (t (q + 1)) with e' | e'
        · exact .inl ⟨q + 1, hq, e'⟩
        refine .inr ⟨q, by omega, ?_⟩
        rw [uIcc, mem_Icc] at h0
        refine ⟨h0.1.lt_of_ne fun he => ?_, h0.2.lt_of_ne fun he => ?_⟩
        · rcases min_choice (t q) (t (q + 1)) with h' | h'
          exacts [e (he.symm.trans h'), e' (he.symm.trans h')]
        · rcases max_choice (t q) (t (q + 1)) with h' | h'
          exacts [e (he.trans h'), e' (he.trans h')]
  exact key _ le_rfl hτ

namespace Frame

variable {i : ZMod n} (Φ : N.Frame i)

/-- Consecutive pieces are different quarters. -/
theorem piece_succ_ne (j : ℕ) : Φ.piece (j + 1) ≠ Φ.piece j := fun h => by
  cases hp : N.plane i <;> cases ho : Φ.other <;> by_cases hj : Even j <;>
    simp [piece, sides, hp, ho, hj, Nat.even_add_one] at h

/-- The side of a frame is that of the positive heights only. -/
theorem pos_of_side {x y : ℝ} (hy : y ≠ 0) (h : N.side (N.plane i) (Φ.band (x, y)) = Φ.above) :
    0 < y := by
  obtain ⟨ε, η, m, -, hη, he⟩ := Φ.isCircleBand
  have h1 := Φ.side_band x 1 one_pos
  rw [he, N.side_band] at h1 h
  rw [← h1] at h
  refine hy.lt_or_gt.resolve_left fun hneg => ?_
  have := decide_eq_decide.1 h
  rcases hη with rfl | rfl
  · linarith [this.2 (by norm_num)]
  · linarith [this.1 (by linarith)]

variable [T2Space F]

/-- Next to the end of a piece on the circle the curve is in the piece or on the other side. -/
theorem eventually_outside {β : ℝ → F} {T T' : ℝ} {j : ℕ}
    (hp : N.IsPiece β (Φ.piece j) T T') (hc : N.IsCrossing β T i) {c : ℝ}
    (hcj : c ∈ Ioo (((j : ℝ) - 1) / 2) ((j : ℝ) / 2)) (hTc : β T = Φ.band (c, 0)) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ s in 𝓝 T, s ∈ uIcc T T' ∨ ∃ x y, β s = Φ.band (x, y) ∧ y < 0 ∧ |x - c| < δ := by
  obtain ⟨γ, hγ, hu, h0, -, -⟩ := Φ.isCircleBand.exists_coord_axis hc
  have hb := Φ.isCircleBand.isAnnularBand
  obtain ⟨-, k, hk⟩ := hb.injective_mod (c, 0) (γ T) (by rw [← hTc, hu.self_of_nhds]; rfl)
  simp only at hk
  set g : ℝ → ℝ := fun s => (γ s).1 - k with hg
  have hgc : Tendsto g (𝓝 T) (𝓝 c) := by
    have h : ContinuousAt g T := hγ.continuousAt.fst.sub continuousAt_const
    have hgT : g T = c := by show (γ T).1 - k = c; rw [hk]; ring
    have := h.tendsto
    rwa [hgT] at this
  filter_upwards [hu, hp.eventually_mem_uIcc hc,
    hgc.eventually (Ioo_mem_nhds hcj.1 hcj.2),
    hgc.eventually (Ioo_mem_nhds (show c - δ < c by linarith) (show c < c + δ by linarith))]
    with s hs hq hI hd
  by_cases hin : s ∈ uIcc T T'
  · exact .inl hin
  have he : β s = Φ.band (g s, (γ s).2) := by
    rw [hs, comp_apply, ← hb.apply_add_int (g s) (γ s).2 k]
    simp [hg]
  refine .inr ⟨_, _, he, not_le.1 fun hy => hin (hq ?_),
    abs_lt.2 ⟨by linarith [hd.1], by linarith [hd.2]⟩⟩
  rw [he]
  rcases hy.eq_or_lt with e | e
  · rw [← e]; exact (Φ.band_mem_closedQuarter (Ioo_subset_Icc_self hI)).1
  · exact N.quarter_subset_closedQuarter _ (Φ.band_mem_piece hI e)

namespace IsShadow

variable {Φ} {β : SimpleClosedCurve (𝓡 2) F} {l m : ℕ} {t : ℕ → ℝ} {a b : ℝ} {s : ℕ → ℝ}
  (h : Φ.IsShadow β l m t a b s)
include h

/-- The times of a run increase or decrease. -/
theorem lt_succ_or : (∀ k ≤ m, t k < t (k + 1)) ∨ ∀ k ≤ m, t (k + 1) < t k := by
  have step : ∀ k < m, (t k < t (k + 1) ↔ t (k + 1) < t (k + 2)) := fun k hk => by
    have h₁ := h.isPiece hk.le
    have h₂ := h.isPiece (k := k + 1) hk
    rw [← add_assoc] at h₂
    have key : ∀ u, u ∈ uIoo (t k) (t (k + 1)) → u ∈ uIoo (t (k + 1)) (t (k + 2)) → False :=
      fun u hu hu' => Φ.piece_succ_ne (l + k)
        (N.eq_of_mem_quarter (h₂.mapsTo hu') (h₁.mapsTo hu))
    have hne₁ := h₁.ne
    have hne₂ : t (k + 1) ≠ t (k + 2) := h₂.ne
    by_contra hiff
    rcases hne₁.lt_or_gt with e | e <;> rcases hne₂.lt_or_gt with e' | e'
    · exact hiff (iff_of_true e e')
    · obtain ⟨u, hu⟩ := exists_between (max_lt e e')
      exact key u (by rw [uIoo_of_lt e]; exact ⟨(le_max_left _ _).trans_lt hu.1, hu.2⟩)
        (by rw [uIoo_of_gt e']; exact ⟨(le_max_right _ _).trans_lt hu.1, hu.2⟩)
    · obtain ⟨u, hu⟩ := exists_between (lt_min e e')
      exact key u (by rw [uIoo_of_gt e]; exact ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩)
        (by rw [uIoo_of_lt e']; exact ⟨hu.1, hu.2.trans_le (min_le_right _ _)⟩)
    · exact hiff (iff_of_false e.not_gt e'.not_gt)
  have hall : ∀ k ≤ m, (t 0 < t 1 ↔ t k < t (k + 1)) := fun k hk => by
    induction k with
    | zero => rfl
    | succ k ih => exact (ih (by omega)).trans (step k hk)
  by_cases h0 : t 0 < t 1
  · exact .inl fun k hk => (hall k hk).1 h0
  · exact .inr fun k hk => ((h.isRun.ne k hk).lt_or_gt).resolve_left fun e => h0 ((hall k hk).2 e)

/-- The crossings of the neighbours come between the ends. -/
theorem mem_uIoo {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) : t k ∈ uIoo (t 0) (t (m + 1)) := by
  rcases h.lt_succ_or with hs | hs
  · have hlt : ∀ q ≤ m + 1, ∀ p < q, t p < t q := fun q hq => by
      induction q with
      | zero => intro p hp; omega
      | succ q ih =>
        intro p hp
        rcases (Nat.le_of_lt_succ hp).eq_or_lt with rfl | hpq
        · exact hs _ (by omega)
        · exact (ih (by omega) p hpq).trans (hs q (by omega))
    rw [uIoo_of_lt (hlt _ le_rfl 0 (by omega))]
    exact ⟨hlt k (by omega) 0 hk1, hlt _ le_rfl k (by omega)⟩
  · have hlt : ∀ q ≤ m + 1, ∀ p < q, t q < t p := fun q hq => by
      induction q with
      | zero => intro p hp; omega
      | succ q ih =>
        intro p hp
        rcases (Nat.le_of_lt_succ hp).eq_or_lt with rfl | hpq
        · exact hs _ (by omega)
        · exact (hs q (by omega)).trans (ih (by omega) p hpq)
    rw [uIoo_of_gt (hlt _ le_rfl 0 (by omega))]
    exact ⟨hlt _ le_rfl k (by omega), hlt k (by omega) 0 hk1⟩

/-- The pieces lie between the ends. -/
theorem uIoo_subset {k : ℕ} (hk : k ≤ m) :
    uIoo (t k) (t (k + 1)) ⊆ uIoo (t 0) (t (m + 1)) := by
  have hmem : ∀ q ≤ m + 1, t q ∈ uIcc (t 0) (t (m + 1)) := fun q hq => by
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · exact left_mem_uIcc
    rcases hq.eq_or_lt with rfl | hlt
    · exact right_mem_uIcc
    exact uIoo_subset_uIcc_self (h.mem_uIoo hq0 (by omega))
  intro x hx
  have h1 := hmem k (by omega)
  have h2 := hmem (k + 1) (by omega)
  rw [uIcc, mem_Icc] at h1 h2
  exact ⟨(le_min h1.1 h2.1).trans_lt hx.1, hx.2.trans_le (max_le h1.2 h2.2)⟩

variable (hba : b < a + 1)
include hba

omit [T2Space F] in
/-- A run over less than a whole turn crosses the neighbours twice at most. -/
theorem le_two : m ≤ 2 := by
  have h1 := h.mem_a
  have h2 := h.mem_b
  have : ((m : ℕ) : ℝ) < 3 := by push_cast at h2; linarith [h1.2, h2.1]
  have : m < 3 := by exact_mod_cast this
  omega

/-- A run over less than a whole turn takes less than a period. -/
theorem abs_sub_lt_one : |t (m + 1) - t 0| < 1 := by
  by_contra hge
  obtain ⟨q, hq⟩ : ∃ q : ℤ, t 0 + q ∈ uIcc (t 0) (t (m + 1)) ∧ q ≠ 0 := by
    rcases le_or_gt 1 (t (m + 1) - t 0) with e | e
    · refine ⟨1, ?_, one_ne_zero⟩
      rw [uIcc_of_le (by linarith)]; push_cast; constructor <;> linarith
    · have e' : t (m + 1) - t 0 ≤ -1 := by
        rcases le_abs'.1 (not_lt.1 hge) with e' | e' <;> linarith
      refine ⟨-1, ?_, by norm_num⟩
      rw [uIcc_of_ge (by linarith)]; push_cast; constructor <;> linarith
  have he : β (t 0 + q) = β (t 0) := by simpa using β.periodic.int_mul q (t 0)
  have hi : N.IsCrossing β (t 0 + q) i := h.crossing_first.add_int β.periodic q
  rcases exists_eq_or_mem_uIoo hq.1 with ⟨k, hk, e⟩ | ⟨k, hk, hin⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact hq.2 (by exact_mod_cast (by linarith : (q : ℝ) = 0))
    rcases hk.eq_or_lt with rfl | hlt
    · rw [e, h.eq_a, h.eq_b] at he
      obtain ⟨-, p, hp⟩ := Φ.isCircleBand.isAnnularBand.injective_mod (a, 0) (b, 0) he.symm
      simp only at hp
      have h1 : (0 : ℝ) < p := by linarith [h.lt]
      have h2 : (p : ℝ) < 1 := by linarith
      have h1' : (0 : ℤ) < p := by exact_mod_cast h1
      have h2' : p < 1 := by exact_mod_cast h2
      omega
    · rw [e] at hi
      have := congrArg N.plane
        ((h.crossing_middle hk0 (by omega)).mem_core_iff.1 (hi.mem_core_iff.2 rfl))
      rw [Φ.plane_nbr] at this
      exact Bool.not_ne_self _ this.symm
  · exact (h.isPiece hk).notMem hin (mem_iUnion.2 ⟨i, hi.mem_core_iff.2 rfl⟩)

omit hba

variable {J : Set (ZMod n)} (hP : ∀ τ, β τ ∈ N.cores J → ∃ k, β τ = N.vertex k)
include hP

/-- The circle of a run is not pinned. -/
theorem notMem_self : i ∉ J := fun hi =>
  h.crossing_first.notMem_cores hP (mem_iUnion₂.2 ⟨i, hi, h.crossing_first.mem_core_iff.2 rfl⟩)

/-- Neighbours crossed by a run are not pinned. -/
theorem nbr_notMem {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    Φ.nbr (decide (Even (l + k))) ∉ J := fun hi =>
  (h.crossing_middle hk1 hkm).notMem_cores hP
    (mem_iUnion₂.2 ⟨_, hi, (h.crossing_middle hk1 hkm).mem_core_iff.2 rfl⟩)

/-- The fibres over the segment and the two half turns of its ends are not pinned. -/
theorem band_notMem_cores {x : ℝ}
    (hx : x ∈ Ioo (((l : ℝ) - 1) / 2) (((l + m : ℕ) : ℝ) / 2)) (y : ℝ) :
    Φ.band (x, y) ∉ N.cores J := fun hm => by
  obtain ⟨j, hj, hjm⟩ := mem_iUnion₂.1 hm
  by_cases hs : Real.sin (2 * π * x) = 0
  · obtain ⟨p, hp⟩ : ∃ p : ℤ, x = p / 2 := by
      obtain ⟨p, rfl | rfl⟩ := sin_two_pi_mul_eq_zero_iff.1 hs
      · exact ⟨2 * p, by push_cast; ring⟩
      · exact ⟨2 * p + 1, by push_cast; ring⟩
    subst hp
    push_cast at hx
    obtain ⟨q, rfl⟩ : ∃ q : ℕ, p = (l + q : ℕ) := by
      have h1 : ((l : ℤ) : ℝ) < (p : ℝ) + 1 := by push_cast; linarith [hx.1]
      have h1' : (l : ℤ) < p + 1 := by exact_mod_cast h1
      exact ⟨(p - l).toNat, by omega⟩
    push_cast at hx
    have hqm : q < m := by exact_mod_cast (by linarith [hx.2] : (q : ℝ) < m)
    set e : ℝ × ℝ → F := fun z => Φ.band (z.1 + (((l + q : ℕ) : ℤ) : ℝ) / 2, z.2)
    have he : N.IsCircleBand e i := by
      obtain ⟨ε, η, k, hε, hη, hee⟩ := Φ.isCircleBand
      rcases hε with rfl | rfl
      · exact ⟨1, η, k + (l + q : ℕ), .inl rfl, hη, fun z => by
          simp only [e, hee]; push_cast; ring_nf⟩
      · exact ⟨-1, η, k - (l + q : ℕ), .inr rfl, hη, fun z => by
          simp only [e, hee]; push_cast; ring_nf⟩
    obtain ⟨j₀, -, hpl, hcore, huniq⟩ := he.exists_fibre
    have h0 : e (0, 0) ∈ N.core j := by
      rcases eq_or_ne y 0 with rfl | hy
      · simpa [e] using hjm
      · obtain rfl := huniq y hy j (by simpa [e] using hjm)
        exact hcore 0
    have hv : e (0, 0) ∈ N.core (Φ.nbr (decide (Even (l + (q + 1))))) := by
      have := (Φ.isCircleBand_arc (decide (Even (l + (q + 1))))).apply_mem_core 0
      rw [Φ.arc_even_zero] at this
      convert this using 3
      push_cast; ring
    rcases eq_or_ne (N.plane j) (N.plane i) with hp' | hp'
    · rcases eq_or_ne j i with rfl | hne
      · exact h.notMem_self hP hj
      · exact disjoint_left.1 (N.disjoint_of_plane_eq j i hne hp') h0 (he.apply_mem_core 0)
    · refine h.nbr_notMem hP (k := q + 1) (by omega) hqm ?_
      rwa [← by_contra fun hne => disjoint_left.1 (N.disjoint_of_plane_eq j _ hne
        (by rw [Φ.plane_nbr, ← Bool.eq_not.2 hp'])) h0 hv]
  · rcases eq_or_ne y 0 with rfl | hy
    · exact h.notMem_self hP (Φ.isCircleBand.eq_of_mem_core hs hjm ▸ hj)
    · exact absurd ((Φ.isCircleBand.mem_graph_iff x y).1 (mem_iUnion.2 ⟨j, hjm⟩))
        (not_or.2 ⟨hy, hs⟩)

end IsShadow

end Frame

end Canon.Necklace

end
