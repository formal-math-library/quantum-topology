import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Shadow

/-!
# A shortest run has a free shadow

Among the runs of a curve in position take one with the fewest crossings of the neighbours, and
among these in the same frame one over the shortest segment of the circle. The curve meets the
segment and the arcs under this run only in the run itself, which so goes round less than once.

## Main results

* `Canon.Necklace.exists_free_run`: a run with a free shadow.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.Necklace

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {n : ℕ} {N : Necklace F n} {β : SimpleClosedCurve (𝓡 2) F}

/-- A piece between two crossings of one circle is a run. -/
theorem IsPiece.exists_isRun_zero {q : Bool × Bool} {τ τ' : ℝ} (h : N.IsPiece β q τ τ')
    {j : ZMod n} (hc : N.IsCrossing β τ j) (hc' : N.IsCrossing β τ' j) :
    ∃ (Φ : N.Frame j) (t : ℕ → ℝ), Φ.IsRun β 0 0 t := by
  set t : ℕ → ℝ := fun k => if k = 0 then min τ τ' else max τ τ' with ht
  have hmem : ∀ k, N.IsCrossing β (t k) j := fun k => by
    rcases le_total τ τ' with e | e <;> by_cases hk : k = 0 <;> simpa [ht, hk, e]
  have hr : N.IsReturn β j 0 t :=
    { lt_succ := fun k hk => by
        obtain rfl : k = 0 := by omega
        simp [ht, h.ne.symm]
      notMem := fun k hk s hs => by
        obtain rfl : k = 0 := by omega
        exact h.notMem (by simpa [ht, uIoo] using hs)
      mem_first := (hmem 0).mem_core_iff.2 rfl
      mem_last := (hmem 1).mem_core_iff.2 rfl
      crossing := fun k h1 h2 => absurd h1 (by omega)
      alternate := fun k h1 h2 => absurd h1 (by omega) }
  obtain ⟨Φ, hΦ⟩ := hr.exists_isRun β.contMDiff_toFun.continuous (hmem 0) (hmem 1)
  exact ⟨Φ, t, hΦ⟩

namespace Frame

variable {i : ZMod n} {Φ : N.Frame i}

omit [T2Space F] in
/-- Coordinates of a run. -/
theorem IsRun.exists_isShadow {l m : ℕ} {t : ℕ → ℝ} (h : Φ.IsRun β l m t) :
    ∃ t a b s, Φ.IsShadow β l m t a b s := by
  obtain ⟨a, ha, ea⟩ := h.first
  obtain ⟨b, hb, eb⟩ := h.last
  choose! s hs es using h.middle
  have hne : m = 0 → a ≠ b := by
    rintro rfl e
    subst e
    obtain ⟨j, hj⟩ := h.isCrossing 0 (Nat.zero_le _)
    have hp : N.IsPiece β (Φ.piece (l + 0)) (t 0) (t 1) :=
      ⟨h.ne 0 le_rfl, mem_iUnion.2 ⟨i, ea ▸ Φ.isCircleBand.apply_mem_core a⟩,
        mem_iUnion.2 ⟨i, eb ▸ Φ.isCircleBand.apply_mem_core a⟩, h.mapsTo 0 le_rfl⟩
    obtain ⟨k, e1, e2⟩ := hp.eq_add_int β.periodic β.injective_mod hj hp.symm (eb.trans ea.symm)
    exact hp.ne (by linarith)
  by_cases hab : a < b
  · exact ⟨t, a, b, s, h, ha, ea, hb, eb, hab, hs, es⟩
  obtain rfl : m = 0 := by
    by_contra hm
    have : (1 : ℝ) ≤ (m : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm
    push_cast at hb
    exact hab (by linarith [ha.2, hb.1])
  refine ⟨fun k => t (1 - k), b, a, s, ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_,
    ⟨b, by simpa using hb, eb⟩, fun k h1 h2 => absurd h1 (by omega), ⟨a, by simpa using ha, ea⟩⟩,
    by simpa using hb, eb, by simpa using ha, ea, (not_lt.1 hab).lt_of_ne (hne rfl).symm,
    fun k h1 h2 => absurd h1 (by omega), fun k h1 h2 => absurd h1 (by omega)⟩
  · exact h.isCrossing _ (by omega)
  · obtain rfl : k = 0 := by omega
    exact (h.ne 0 le_rfl).symm
  · obtain rfl : k = 0 := by omega
    rw [uIoo_comm]
    exact h.mapsTo 0 le_rfl

omit [T2Space F] in
/-- There are finitely many points over a bounded segment. -/
theorem finite_band_mem_range {J : Set (ZMod n)} (hβ : N.IsPosition (N.cores J) β)
    (Φ : N.Frame i) (c d : ℝ) :
    {x ∈ Icc c d | Φ.band (x, 0) ∈ range β}.Finite := by
  have hS : ((fun x => Φ.band (x, 0)) '' {x ∈ Icc c d | Φ.band (x, 0) ∈ range β}).Finite := by
    refine ((hβ.finite_events 0 1).image β).subset ?_
    rintro _ ⟨x, ⟨-, τ, hτ⟩, rfl⟩
    have hfr : β (Int.fract τ) = β τ := by
      rw [← Int.self_sub_floor]
      simpa using β.periodic.sub_int_mul_eq ⌊τ⌋ (x := τ)
    refine ⟨Int.fract τ, ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩, hfr.trans hτ⟩
    show β (Int.fract τ) ∈ N.graph
    rw [hfr, hτ]
    exact mem_iUnion.2 ⟨i, Φ.isCircleBand.apply_mem_core x⟩
  refine (hS.biUnion (t := fun z => {x ∈ Icc c d | Φ.band (x, 0) = z}) fun z _ => ?_).subset
    fun x hx => mem_biUnion (mem_image_of_mem _ hx) ⟨hx.1, rfl⟩
  rcases Set.eq_empty_or_nonempty {x ∈ Icc c d | Φ.band (x, 0) = z} with h | ⟨x₀, -, h₀⟩
  · rw [h]; exact finite_empty
  · refine ((Set.finite_Icc ⌊c - x₀⌋ ⌈d - x₀⌉).image fun k : ℤ => x₀ + k).subset ?_
    rintro x ⟨hx, hx'⟩
    obtain ⟨-, k, hk⟩ :=
      Φ.isCircleBand.isAnnularBand.injective_mod (x₀, 0) (x, 0) (h₀.trans hx'.symm)
    simp only at hk
    refine ⟨k, ⟨?_, ?_⟩, hk.symm⟩
    · exact Int.floor_le_iff.2 (by linarith [hx.1])
    · exact Int.le_ceil_iff.2 (by linarith [hx.2])

variable {J : Set (ZMod n)} (hβ : N.IsPosition (N.cores J) β)
  (hP : ∀ τ, β τ ∈ N.cores J → ∃ k, β τ = N.vertex k) {l m : ℕ} {t : ℕ → ℝ} {a b : ℝ}
  {s : ℕ → ℝ}
include hβ hP

/-- If no run is shorter a crossing below the run on an arc leads on to the right until the circle
is reached. -/
theorem IsShadow.exists_path_right (h : Φ.IsShadow β l m t a b s)
    (hm : ∀ i' (Φ' : N.Frame i') l' m' t', Φ'.IsRun β l' m' t' → m ≤ m') :
    ∀ d k, 1 ≤ k → k + d = m → ∀ σ, ∀ r ∈ Ioo 0 (s k),
      β σ = Φ.arc (decide (Even (l + k))) (r, 0) →
      ∃ (m' : ℕ) (t' : ℕ → ℝ) (x : ℝ), k + m' ≤ m ∧ t' 0 = σ ∧ x ∈ Ioo a b ∧
        x ∈ Ioo ((((l + k + m' : ℕ) : ℝ) - 1) / 2) (((l + k + m' : ℕ) : ℝ) / 2) ∧
        β (t' (m' + 1)) = Φ.band (x, 0) ∧
        (∀ q ≤ m', N.IsPiece β (Φ.piece (l + k + q)) (t' q) (t' (q + 1))) ∧
        (∀ q ≤ m' + 1, ∃ j, N.IsCrossing β (t' q) j) ∧
        ∀ q, 1 ≤ q → q ≤ m' →
          ∃ r ∈ Ioo (0 : ℝ) (1 / 2), β (t' q) = Φ.arc (decide (Even (l + k + q))) (r, 0) := by
  intro d
  induction d with
  | zero =>
    intro k hk1 hkd σ r hr e
    have hr' : r ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hr.1, hr.2.trans (h.mem_s k hk1 (by omega)).2⟩
    have hg : β σ ∈ N.graph :=
      mem_iUnion.2 ⟨_, e ▸ (Φ.isCircleBand_arc _).apply_mem_core r⟩
    have hcσ := hβ.isCrossing_of_mem hP (e ▸ (Φ.isCircleBand_arc _).apply_mem_core r) fun q =>
      e ▸ (Φ.isCircleBand_arc _).ne_vertex (Real.sin_pos_of_pos_of_lt_pi
        (by nlinarith [hr'.1, Real.pi_pos]) (by nlinarith [hr'.2, Real.pi_pos])).ne' q
    obtain ⟨σ', hp⟩ := hβ.exists_piece hcσ hg
      (bif decide (Even (l + k)) then Φ.other else !Φ.other)
    rw [e, Φ.side_arc_axis (l + k) hr'] at hp
    rcases h.classify hβ hP (by omega) hp (.inr (.inl ⟨hk1, r, hr, e⟩)) with
      ⟨x, hx, hxI, hex, hcx⟩ | ⟨-, r', -, -, hc'⟩ | ⟨hlt, -⟩
    · refine ⟨0, fun q => if q = 0 then σ else σ', x, by omega, if_pos rfl, hx, hxI,
        by simpa using hex, fun q hq => ?_, fun q hq => ?_, fun q h1 h2 => absurd h1 (by omega)⟩
      · obtain rfl : q = 0 := by omega
        simpa using hp
      · rcases Nat.eq_zero_or_pos q with rfl | hq0
        · exact ⟨_, by simpa using hcσ⟩
        · exact ⟨_, by simpa [hq0.ne'] using hcx⟩
    · obtain ⟨Φ', t', h'⟩ := hp.exists_isRun_zero hcσ hc'
      have := hm _ Φ' 0 0 t' h'
      omega
    · omega
  | succ d ih =>
    intro k hk1 hkd σ r hr e
    have hr' : r ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hr.1, hr.2.trans (h.mem_s k hk1 (by omega)).2⟩
    have hg : β σ ∈ N.graph :=
      mem_iUnion.2 ⟨_, e ▸ (Φ.isCircleBand_arc _).apply_mem_core r⟩
    have hcσ := hβ.isCrossing_of_mem hP (e ▸ (Φ.isCircleBand_arc _).apply_mem_core r) fun q =>
      e ▸ (Φ.isCircleBand_arc _).ne_vertex (Real.sin_pos_of_pos_of_lt_pi
        (by nlinarith [hr'.1, Real.pi_pos]) (by nlinarith [hr'.2, Real.pi_pos])).ne' q
    obtain ⟨σ', hp⟩ := hβ.exists_piece hcσ hg
      (bif decide (Even (l + k)) then Φ.other else !Φ.other)
    rw [e, Φ.side_arc_axis (l + k) hr'] at hp
    rcases h.classify hβ hP (by omega) hp (.inr (.inl ⟨hk1, r, hr, e⟩)) with
      ⟨x, hx, hxI, hex, hcx⟩ | ⟨-, r', -, -, hc'⟩ | ⟨hlt, r₂, hr₂, e₂, -⟩
    · refine ⟨0, fun q => if q = 0 then σ else σ', x, by omega, if_pos rfl, hx, hxI,
        by simpa using hex, fun q hq => ?_, fun q hq => ?_, fun q h1 h2 => absurd h1 (by omega)⟩
      · obtain rfl : q = 0 := by omega
        simpa using hp
      · rcases Nat.eq_zero_or_pos q with rfl | hq0
        · exact ⟨_, by simpa using hcσ⟩
        · exact ⟨_, by simpa [hq0.ne'] using hcx⟩
    · obtain ⟨Φ', t', h'⟩ := hp.exists_isRun_zero hcσ hc'
      have := hm _ Φ' 0 0 t' h'
      omega
    · obtain ⟨m', t', x, hle, ht0, hx, hxI, hex, hps, hcs, hmid⟩ :=
        ih (k + 1) (by omega) (by omega) σ' r₂ hr₂ (by rw [e₂, add_assoc])
      refine ⟨m' + 1, fun q => if q = 0 then σ else t' (q - 1), x, by omega, if_pos rfl, hx,
        by simpa [add_assoc, add_comm, add_left_comm] using hxI, by simpa using hex,
        fun q hq => ?_, fun q hq => ?_, fun q h1 h2 => ?_⟩
      · rcases Nat.eq_zero_or_pos q with rfl | hq0
        · simpa [ht0] using hp
        · obtain ⟨q, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
          have := hps q (by omega)
          simpa [add_assoc, add_comm, add_left_comm] using this
      · rcases Nat.eq_zero_or_pos q with rfl | hq0
        · exact ⟨_, by simpa using hcσ⟩
        · obtain ⟨q, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
          simpa using hcs q (by omega)
      · obtain ⟨q, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
        rcases Nat.eq_zero_or_pos q with rfl | hq0
        · refine ⟨r₂, ⟨hr₂.1, hr₂.2.trans (h.mem_s (k + 1) (by omega) (by omega)).2⟩, ?_⟩
          simpa [ht0, add_assoc] using e₂
        · obtain ⟨r₃, hr₃, e₃⟩ := hmid q hq0 (by omega)
          exact ⟨r₃, hr₃, by simpa [add_assoc, add_comm, add_left_comm] using e₃⟩

/-- To the left of all meetings on the segment the arcs below the run are free. -/
theorem IsShadow.arc_free_left (h : Φ.IsShadow β l m t a b s)
    (hm : ∀ i' (Φ' : N.Frame i') l' m' t', Φ'.IsRun β l' m' t' → m ≤ m') {c : ℝ}
    (hc : ∀ x ∈ Ioo a b, x < c → Φ.band (x, 0) ∉ range β) :
    ∀ k, 1 ≤ k → k ≤ m → (((l + k : ℕ) : ℝ) - 1) / 2 ≤ c → ∀ r ∈ Ioo 0 (s k),
      Φ.arc (decide (Even (l + k))) (r, 0) ∉ range β := by
  intro k
  induction k with
  | zero => intro h1; omega
  | succ k ih =>
    rintro - hkm hkc r hr ⟨σ, e⟩
    have hr' : r ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hr.1, hr.2.trans (h.mem_s _ (by omega) hkm).2⟩
    have hg : β σ ∈ N.graph :=
      mem_iUnion.2 ⟨_, e ▸ (Φ.isCircleBand_arc _).apply_mem_core r⟩
    have hcσ := hβ.isCrossing_of_mem hP (e ▸ (Φ.isCircleBand_arc _).apply_mem_core r) fun q =>
      e ▸ (Φ.isCircleBand_arc _).ne_vertex (Real.sin_pos_of_pos_of_lt_pi
        (by nlinarith [hr'.1, Real.pi_pos]) (by nlinarith [hr'.2, Real.pi_pos])).ne' q
    obtain ⟨σ', hp⟩ := hβ.exists_piece hcσ hg
      (bif decide (Even (l + k)) then Φ.other else !Φ.other)
    rw [e, Φ.side_arc_axis (l + k) hr'] at hp
    rcases h.classify hβ hP (by omega) hp (.inr (.inr ⟨by omega, r, hr, by rw [e, add_assoc]⟩)) with
      ⟨x, hx, hxI, hex, -⟩ | ⟨hk1, r', hr'', e', -⟩ | ⟨-, r', -, -, hc'⟩
    · exact hc x hx (lt_of_lt_of_le hxI.2 (le_trans (by push_cast; linarith) hkc)) ⟨σ', hex⟩
    · exact ih hk1 (by omega) (le_trans (by push_cast; linarith) hkc) r' hr'' ⟨σ', e'⟩
    · rw [show l + k + 1 = l + (k + 1) from rfl] at hc'
      obtain ⟨Φ', t', h'⟩ := hp.exists_isRun_zero hcσ hc'
      have := hm _ Φ' 0 0 t' h'
      omega

/-- If no run has fewer crossings and none of this frame with as many is over a shorter segment,
the segment under the run is free. -/
theorem IsShadow.band_free (h : Φ.IsShadow β l m t a b s)
    (hm : ∀ i' (Φ' : N.Frame i') l' m' t', Φ'.IsRun β l' m' t' → m ≤ m')
    (hlen : ∀ l' t' a' b' s', Φ.IsShadow β l' m t' a' b' s' → b - a ≤ b' - a') :
    ∀ x ∈ Ioo a b, Φ.band (x, 0) ∉ range β := by
  by_contra hne
  push Not at hne
  set S := {x ∈ Icc a b | Φ.band (x, 0) ∈ range β} ∩ Ioo a b
  have hfin : S.Finite := (Frame.finite_band_mem_range hβ Φ a b).inter_of_left _
  obtain ⟨x₁, hx₁, hx₁r⟩ := hne
  obtain ⟨x₀, ⟨⟨-, σ, hσ⟩, hx₀⟩, hmin⟩ :=
    hfin.exists_minimal ⟨x₁, ⟨Ioo_subset_Icc_self hx₁, hx₁r⟩, hx₁⟩
  have hc : ∀ x ∈ Ioo a b, x < x₀ → Φ.band (x, 0) ∉ range β := fun x hx hlt hr =>
    hlt.not_ge (hmin ⟨⟨Ioo_subset_Icc_self hx, hr⟩, hx⟩ hlt.le)
  have ha := h.mem_a
  have hb := h.mem_b
  -- the half turn of the point
  obtain ⟨k, hk, hxI⟩ : ∃ k ≤ m,
      x₀ ∈ Ioo ((((l + k : ℕ) : ℝ) - 1) / 2) (((l + k : ℕ) : ℝ) / 2) := by
    have hex : ∃ k, x₀ ≤ ((l + k : ℕ) : ℝ) / 2 := ⟨m, (hx₀.2.trans hb.2).le⟩
    have hle : Nat.find hex ≤ m := Nat.find_min' hex (hx₀.2.trans hb.2).le
    refine ⟨Nat.find hex, hle, ?_, lt_of_le_of_ne (Nat.find_spec hex) fun e => ?_⟩
    · rcases Nat.eq_zero_or_pos (Nat.find hex) with e | e
      · rw [e]; simpa using ha.1.trans hx₀.1
      · have h1 := not_le.1 (Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega))
        rw [show (((l + (Nat.find hex - 1) : ℕ) : ℝ)) = ((l + Nat.find hex : ℕ) : ℝ) - 1 by
          rw [Nat.add_sub_assoc e l |>.symm, Nat.cast_sub (by omega), Nat.cast_one]] at h1
        exact h1
    · have hlt : Nat.find hex < m := hle.lt_of_ne fun e' => by
        rw [e'] at e
        linarith [hb.2, hx₀.2]
      refine h.vertex_notMem hβ hP (k := Nat.find hex + 1) (by omega) hlt ⟨σ, ?_⟩
      refine hσ.trans (congrArg (fun z => Φ.band (z, 0)) (e.trans ?_))
      push_cast
      ring
  have hg : β σ ∈ N.graph := mem_iUnion.2 ⟨i, hσ ▸ Φ.isCircleBand.apply_mem_core x₀⟩
  have hcσ := hβ.isCrossing_of_mem hP (hσ ▸ Φ.isCircleBand.apply_mem_core x₀) fun q =>
    hσ ▸ Φ.isCircleBand.ne_vertex (Frame.sin_neg_iff hxI).1 q
  obtain ⟨σ', hp⟩ := hβ.exists_piece hcσ hg Φ.above
  rw [hσ, Φ.side_band_axis hxI] at hp
  rcases h.classify hβ hP hk hp (.inl ⟨x₀, hx₀, hxI, hσ⟩) with
    ⟨x, hx, hxI', hex, hc'⟩ | ⟨hk1, r, hr, e, -⟩ | ⟨hlt, r, hr, e, -⟩
  · obtain ⟨Φ', t', h'⟩ := hp.exists_isRun_zero hcσ hc'
    have hm0 : m = 0 := by have := hm _ Φ' 0 0 t' h'; omega
    subst hm0
    obtain rfl : k = 0 := by omega
    have hrun : Φ.IsRun β l 0 (fun q => if q = 0 then σ else σ') :=
      { isCrossing := fun q _ => ⟨i, by by_cases hq : q = 0 <;> simpa [hq]⟩
        ne := fun q hq => by
          obtain rfl : q = 0 := by omega
          simpa using hp.ne
        mapsTo := fun q hq => by
          obtain rfl : q = 0 := by omega
          simpa using hp.mapsTo
        first := ⟨x₀, by simpa using hxI, by simpa using hσ⟩
        middle := fun q h1 h2 => absurd h1 (by omega)
        last := ⟨x, hxI', by simpa using hex⟩ }
    have hne : x₀ ≠ x := by
      rintro rfl
      obtain ⟨q, e1, e2⟩ := hp.eq_add_int β.periodic β.injective_mod hcσ hp.symm
        (hex.trans hσ.symm)
      exact hp.ne (by linarith)
    have hlt : x₀ < x := (not_lt.1 fun hlt => hc x hx hlt ⟨σ', hex⟩).lt_of_ne hne
    have := hlen l _ x₀ x s ⟨hrun, by simpa using hxI, by simpa using hσ, hxI',
      by simpa using hex, hlt, fun q h1 h2 => absurd h1 (by omega),
      fun q h1 h2 => absurd h1 (by omega)⟩
    linarith [hx₀.1, hx.2]
  · exact h.arc_free_left hβ hP hm hc k hk1 hk hxI.1.le r hr ⟨σ', e⟩
  · obtain ⟨m', t', x, hle, ht0, hx, hxI', hex, hps, hcs, hmid⟩ :=
      h.exists_path_right hβ hP hm (m - (k + 1)) (k + 1) (by omega) (by omega) σ' r hr
        (by rw [e, add_assoc])
    set T : ℕ → ℝ := fun q => if q = 0 then σ else t' (q - 1) with hT
    have hmidT : ∀ q, 1 ≤ q → q ≤ m' + 1 →
        ∃ r ∈ Ioo (0 : ℝ) (1 / 2), β (T q) = Φ.arc (decide (Even (l + k + q))) (r, 0) := by
      intro q h1 h2
      obtain ⟨q, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
      rcases Nat.eq_zero_or_pos q with rfl | hq0
      · refine ⟨r, ⟨hr.1, hr.2.trans (h.mem_s (k + 1) (by omega) (by omega)).2⟩, ?_⟩
        simpa [hT, ht0] using e
      · obtain ⟨r₃, hr₃, e₃⟩ := hmid q hq0 (by omega)
        exact ⟨r₃, hr₃, by simpa [hT, add_assoc, add_comm, add_left_comm] using e₃⟩
    have hrun : Φ.IsRun β (l + k) (m' + 1) T :=
      { isCrossing := fun q hq => by
          rcases Nat.eq_zero_or_pos q with rfl | hq0
          · exact ⟨i, by simpa [hT] using hcσ⟩
          · simpa [hT, hq0.ne'] using hcs (q - 1) (by omega)
        ne := fun q hq => by
          rcases Nat.eq_zero_or_pos q with rfl | hq0
          · simpa [hT, ht0] using hp.ne
          · obtain ⟨q, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
            simpa [hT] using (hps q (by omega)).ne
        mapsTo := fun q hq => by
          rcases Nat.eq_zero_or_pos q with rfl | hq0
          · simpa [hT, ht0] using hp.mapsTo
          · obtain ⟨q, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
            simpa [hT, add_assoc, add_comm, add_left_comm] using (hps q (by omega)).mapsTo
        first := ⟨x₀, hxI, by simpa [hT] using hσ⟩
        middle := hmidT
        last := ⟨x, by simpa [add_assoc, add_comm, add_left_comm] using hxI',
          by simpa [hT] using hex⟩ }
    have hm' := hm _ Φ _ _ T hrun
    obtain rfl : k = 0 := by omega
    obtain rfl : m = m' + 1 := by omega
    choose! s' hs' es' using hmidT
    have := hlen l T x₀ x s' ⟨hrun, by simpa using hxI, by simpa [hT] using hσ,
      by simpa [add_assoc, add_comm, add_left_comm] using hxI', by simpa [hT] using hex,
      (hxI.2.trans_le (by push_cast; linarith [(Nat.cast_nonneg m' : (0 : ℝ) ≤ m')])).trans hxI'.1,
      hs', by simpa using es'⟩
    linarith [hx₀.1, hx.2]

end Frame

/-- **A shortest run has a free shadow.** It goes round less than once. -/
theorem exists_free_run {J : Set (ZMod n)} (hβ : N.IsPosition (N.cores J) β)
    (hP : ∀ τ, β τ ∈ N.cores J → ∃ k, β τ = N.vertex k)
    (hex : ∃ (i : ZMod n) (Φ : N.Frame i) (l m : ℕ) (t : ℕ → ℝ), Φ.IsRun β l m t) :
    ∃ (i : ZMod n) (Φ : N.Frame i) (l m : ℕ) (t : ℕ → ℝ) (a b : ℝ) (s : ℕ → ℝ),
      Φ.IsShadow β l m t a b s ∧ b < a + 1 ∧ (∀ x ∈ Ioo a b, Φ.band (x, 0) ∉ range β) ∧
      ∀ k, 1 ≤ k → k ≤ m → ∀ r ∈ Ico 0 (s k),
        Φ.arc (decide (Even (l + k))) (r, 0) ∉ range β := by
  classical
  have hex' : ∃ m, ∃ (i : ZMod n) (Φ : N.Frame i) (l : ℕ) (t : ℕ → ℝ), Φ.IsRun β l m t :=
    let ⟨i, Φ, l, m, t, h⟩ := hex; ⟨m, i, Φ, l, t, h⟩
  set m := Nat.find hex' with hmdef
  obtain ⟨i, Φ, l, t, hrun⟩ := Nat.find_spec hex'
  have hm : ∀ i' (Φ' : N.Frame i') l' m' t', Φ'.IsRun β l' m' t' → m ≤ m' :=
    fun i' Φ' l' m' t' h => Nat.find_min' hex' ⟨i', Φ', l', t', h⟩
  obtain ⟨t₁, a₁, b₁, s₁, h₁⟩ := hrun.exists_isShadow
  -- the lengths of the segments
  set R : ℝ := (m : ℝ) + 2
  set T := {x ∈ Icc (-R) R | Φ.band (x, 0) ∈ range β}
  have hT : T.Finite := Frame.finite_band_mem_range hβ Φ _ _
  set L : Set ℝ := {L | ∃ l t a b s, Φ.IsShadow β l m t a b s ∧ b - a = L}
  have hL : L.Finite := by
    refine (hT.image2 (fun u v => v - u) hT).subset ?_
    rintro _ ⟨l', t', a', b', s', h', rfl⟩
    have hwin : b' - a' ≤ (m : ℝ) / 2 + 1 / 2 := by
      have := h'.mem_a.1
      have := h'.mem_b.2
      push_cast at this
      linarith
    have hz : ∀ x, Φ.band (x, 0) ∈ range β → Φ.band (x - ⌊a'⌋, 0) ∈ range β := fun x hx => by
      rwa [← Φ.isCircleBand.isAnnularBand.apply_add_int (x - ⌊a'⌋) 0 ⌊a'⌋, sub_add_cancel]
    have h1 := Int.floor_le a'
    have h2 := Int.lt_floor_add_one a'
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    refine ⟨a' - ⌊a'⌋, ⟨⟨by simp only [R]; linarith, by simp only [R]; linarith⟩,
      hz _ ⟨_, h'.eq_a⟩⟩, b' - ⌊a'⌋, ⟨⟨by simp only [R]; linarith [h'.lt],
        by simp only [R]; linarith⟩, hz _ ⟨_, h'.eq_b⟩⟩, sub_sub_sub_cancel_right _ _ _⟩
  obtain ⟨_, ⟨l₂, t₂, a, b, s, h, rfl⟩, hmin⟩ := hL.exists_minimal ⟨_, l, t₁, a₁, b₁, s₁, h₁, rfl⟩
  have hlen : ∀ l' t' a' b' s', Φ.IsShadow β l' m t' a' b' s' → b - a ≤ b' - a' :=
    fun l' t' a' b' s' h' => not_lt.1 fun hlt => hlt.not_ge (hmin ⟨_, _, _, _, _, h', rfl⟩ hlt.le)
  have hband := h.band_free hβ hP hm hlen
  refine ⟨i, Φ, l₂, m, t₂, a, b, s, h, ?_, hband, fun k hk1 hkm r hr => ?_⟩
  · by_contra hge
    rcases (not_lt.1 hge).eq_or_lt with he | hlt
    · have h3 := h.mem_b
      rw [← he] at h3
      have ha := h.mem_a
      have hm2 : m = 2 := by
        have e1 : ((m : ℕ) : ℝ) < 3 := by push_cast at h3; linarith [h3.1, ha.2]
        have e2 : (1 : ℝ) < (m : ℕ) := by push_cast at h3; linarith [h3.2, ha.1]
        have : m < 3 := by exact_mod_cast e1
        have : 1 < m := by exact_mod_cast e2
        omega
      rw [hm2] at h
      have hp := h.isPiece (Nat.zero_le 2)
      have hp' := (h.isPiece (le_refl 2)).symm
      rw [show Φ.piece (l₂ + 2) = Φ.piece (l₂ + 0) by
        simp [Frame.piece, Nat.even_add_one]] at hp'
      obtain ⟨q, -, e2⟩ := hp.eq_add_int β.periodic β.injective_mod h.crossing_first hp' (by
        rw [h.eq_b, h.eq_a, ← he, show ((a + 1, (0 : ℝ))) = ((a + (1 : ℤ), (0 : ℝ))) by simp,
          Φ.isCircleBand.isAnnularBand.apply_add_int])
      have hc1 := h.crossing_middle le_rfl (by norm_num : 1 ≤ 2)
      have hc2 := h.crossing_middle (by norm_num : 1 ≤ 2) le_rfl
      have hc1' := hc1.add_int β.periodic q
      rw [show t₂ (0 + 1) = t₂ 1 from rfl] at e2
      rw [← e2] at hc1'
      have hnbr := hc2.mem_core_iff.1 (hc1'.mem_core_iff.2 rfl)
      rw [show decide (Even (l₂ + 2)) = !decide (Even (l₂ + 1)) by
        rw [← decide_not, decide_eq_decide, show l₂ + 2 = l₂ + 1 + 1 by omega,
          Nat.even_add_one]] at hnbr
      revert hnbr
      cases decide (Even (l₂ + 1)) <;> intro hnbr <;>
        first | exact Φ.nbr_ne hnbr | exact Φ.nbr_ne hnbr.symm
    · refine hband (a + 1) ⟨by linarith, hlt⟩ ⟨t₂ 0, ?_⟩
      rw [h.eq_a, show ((a + 1, (0 : ℝ))) = ((a + (1 : ℤ), (0 : ℝ))) by simp,
        Φ.isCircleBand.isAnnularBand.apply_add_int]
  · rcases hr.1.eq_or_lt with rfl | hr0
    · rw [Φ.arc_even_zero]
      exact h.vertex_notMem hβ hP hk1 hkm
    · rintro ⟨σ, e⟩
      obtain ⟨m', t', x, -, -, hx, -, hex, -⟩ :=
        h.exists_path_right hβ hP hm (m - k) k hk1 (by omega) σ r ⟨hr0, hr.2⟩ e
      exact hband x hx ⟨_, hex⟩

end Canon.Necklace

end
