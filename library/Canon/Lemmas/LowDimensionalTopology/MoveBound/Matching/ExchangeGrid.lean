/-
The grid side of an exchange at a point with two partners.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.GridRim
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.TwoValent
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.EulerCount
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridMoves.GeneralisedExchange
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridMoves.MovesWithin

/-!
# Exchanges on grid diagrams

The permutation of the vertices of an exchange of two intervals of the binding is, up to a cyclic
shift of the columns, an exchange of two blocks of columns.  When the levels at which one of the
intervals is closed follow one another, the rows allow a generalised exchange, so two cyclic
permutations and at most three quarters of `n²` commutations carry the diagram along.

## Main results

* `LowDimensionalTopology.Matching.BlockCuts.movesWithin_relabelCols`
* `LowDimensionalTopology.Matching.Sheet.exists_exchange_grid`
-/

namespace LowDimensionalTopology.Matching

open Equiv Grid Grid.Diagram GridMoves

variable {n : ℕ}

/-- A property of the levels that changes at most three times holds on successive levels. -/
theorem exists_interval_of_changes [NeZero n] (f : ZMod n → Bool)
    (h : (Finset.univ.filter fun k => f (k + 1) ≠ f k).card ≤ 3) :
    ∃ (k₁ : ZMod n) (t : ℕ), t ≤ n ∧ ∀ i < n, f (k₁ + i) = decide (i < t) := by
  classical
  by_cases hall : ∀ k, f k = true
  · exact ⟨0, n, le_rfl, fun i hi => by simp [hall, hi]⟩
  by_cases hnone : ∀ k, f k = false
  · exact ⟨0, 0, Nat.zero_le n, fun i _ => by simp [hnone]⟩
  push Not at hall hnone
  obtain ⟨a, ha⟩ := hall
  obtain ⟨b, hb⟩ := hnone
  rw [ne_eq, Bool.not_eq_true] at ha
  rw [ne_eq, Bool.not_eq_false] at hb
  have hex : ∃ k, f k = true ∧ f (k - 1) = false := by
    by_contra hn
    push Not at hn
    have hdown : ∀ i : ℕ, f (b - i) = true := fun i => by
      induction i with
      | zero => simpa using hb
      | succ i ih => simpa [sub_sub] using hn _ ih
    have := hdown (b - a).val
    rw [ZMod.natCast_zmod_val, sub_sub_cancel, ha] at this
    exact Bool.false_ne_true this
  obtain ⟨k₁, h₁, h₀⟩ := hex
  have hlast : f (k₁ + ((n - 1 : ℕ) : ZMod n)) = false := by
    rw [Nat.cast_sub (NeZero.pos n), ZMod.natCast_self, Nat.cast_one, zero_sub, ← sub_eq_add_neg]
    exact h₀
  have hexit : ∃ i, f (k₁ + ((i : ℕ) : ZMod n)) = false := ⟨n - 1, hlast⟩
  set t := Nat.find hexit
  have ht : f (k₁ + (t : ZMod n)) = false := Nat.find_spec hexit
  have ht0 : t ≠ 0 := fun e => by simp [e, h₁] at ht
  have htn : t < n := lt_of_le_of_lt (Nat.find_min' hexit hlast) (by have := NeZero.pos n; omega)
  refine ⟨k₁, t, htn.le, fun i hi => ?_⟩
  rcases Nat.lt_or_ge i t with hit | hit
  · simpa [hit] using Nat.find_min hexit hit
  rw [decide_eq_false hit.not_gt]
  by_contra hi'
  rw [Bool.not_eq_false] at hi'
  -- a second rise would give four changes
  have hrise : ∃ s, t ≤ s ∧ s < i ∧ f (k₁ + (s : ZMod n)) = false ∧
      f (k₁ + ((s + 1 : ℕ) : ZMod n)) = true := by
    by_contra hn
    push Not at hn
    have hkeep : ∀ d, t + d ≤ i → f (k₁ + ((t + d : ℕ) : ZMod n)) = false := fun d => by
      induction d with
      | zero => intro _; simpa using ht
      | succ d ih =>
        intro hd
        simpa [← add_assoc] using hn (t + d) (by omega) (by omega) (ih (by omega))
    have := hkeep (i - t) (by omega)
    rw [Nat.add_sub_cancel' hit, hi'] at this
    exact Bool.noConfusion this
  have hfall : ∃ s, i ≤ s ∧ s < n - 1 ∧ f (k₁ + (s : ZMod n)) = true ∧
      f (k₁ + ((s + 1 : ℕ) : ZMod n)) = false := by
    by_contra hn
    push Not at hn
    have hkeep : ∀ d, i + d ≤ n - 1 → f (k₁ + ((i + d : ℕ) : ZMod n)) = true := fun d => by
      induction d with
      | zero => intro _; simpa using hi'
      | succ d ih =>
        intro hd
        simpa [← add_assoc] using hn (i + d) (by omega) (by omega) (ih (by omega))
    have := hkeep (n - 1 - i) (by omega)
    rw [Nat.add_sub_cancel' (by omega : i ≤ n - 1), hlast] at this
    exact Bool.noConfusion this
  obtain ⟨p, hp, hpi, hp₀, hp₁⟩ := hrise
  obtain ⟨q, hq, hqn, hq₁, hq₀⟩ := hfall
  let S : Finset ℕ := {t - 1, p, q, n - 1}
  have hS : ∀ s ∈ S, s < n := fun s hs => by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
    omega
  have hsub : S.image (fun s : ℕ => k₁ + (s : ZMod n)) ⊆
      Finset.univ.filter fun k => f (k + 1) ≠ f k := by
    intro k hk
    simp only [S, Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
      Finset.mem_singleton] at hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hk with rfl | rfl | rfl | rfl
    · have e₁ : f (k₁ + ((t - 1 : ℕ) : ZMod n)) = true := by
        simpa using Nat.find_min hexit (show t - 1 < t by omega)
      rw [e₁, add_assoc, show ((t - 1 : ℕ) : ZMod n) + 1 = (t : ZMod n) by
        rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one, sub_add_cancel], ht]
      decide
    · rw [hp₀, add_assoc, ← Nat.cast_one, ← Nat.cast_add, hp₁]; decide
    · rw [hq₁, add_assoc, ← Nat.cast_one, ← Nat.cast_add, hq₀]; decide
    · rw [hlast, add_assoc, show ((n - 1 : ℕ) : ZMod n) + 1 = 0 by
        rw [Nat.cast_sub (NeZero.pos n), ZMod.natCast_self, Nat.cast_one, sub_add_cancel],
        add_zero, h₁]
      decide
  have hinj : Set.InjOn (fun s : ℕ => k₁ + (s : ZMod n)) S := fun u hu v hv huv => by
    have := congrArg ZMod.val (add_left_cancel huv)
    rwa [ZMod.val_natCast_of_lt (hS u hu), ZMod.val_natCast_of_lt (hS v hv)] at this
  have hcard : S.card = 4 := by
    simp only [S]
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_pair (by omega)]
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, hcard] at this
  omega

/-- Relabelling the vertices goes with relabelling the columns. -/
theorem Rim.IsRimOf.relabel {R : Rim n} {G : Diagram n} (h : R.IsRimOf G) (σ : Perm (Fin n)) :
    (R.relabel σ).IsRimOf (relabelCols G σ) :=
  ⟨fun s => h.hi_lt (σ.symm s), fun s => h.rows (σ.symm s)⟩

namespace BlockCuts

variable (C : BlockCuts n)

/-- The column of a vertex counted from the first cut. -/
def offset [NeZero n] : Perm (Fin n) :=
  finCycle ⟨(n - C.j) % n, Nat.mod_lt _ (NeZero.pos n)⟩

/-- The value of the counted column. -/
theorem offset_val [NeZero n] (s : Fin n) :
    (C.offset s).val = if C.j ≤ s.val then s.val - C.j else s.val + n - C.j := by
  have h1 := C.one_le
  have h2 := C.j_le
  have hs := s.isLt
  have hmod : (n - C.j) % n = n - C.j := Nat.mod_eq_of_lt (by omega)
  simp only [offset, finCycle_apply, Fin.val_add, hmod]
  split_ifs with h
  · rw [show s.val + (n - C.j) = s.val - C.j + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- The second interval at a vertex. -/
theorem inFirst_vertex [NeZero n] (s : Fin n) (l : ℤ) :
    C.inFirst (toLex (2 * (s : ℤ), l)) = true ↔ InBlock C.a C.b (C.offset s) := by
  rw [InBlock, C.offset_val, C.inFirst_iff]
  have := C.one_le; have := C.j_le; have := C.a_le; have := C.b_le
  simp only [site, isBefore, ofLex_toLex, decide_eq_true_eq, Prod.Lex.toLex_lt_toLex]
  split_ifs <;> omega

/-- The third interval at a vertex. -/
theorem inSecond_vertex [NeZero n] (s : Fin n) (l : ℤ) :
    C.inSecond (toLex (2 * (s : ℤ), l)) = true ↔ InBlock C.b n (C.offset s) := by
  rw [InBlock, C.offset_val, C.inSecond_iff]
  have := C.one_le; have := C.j_le; have := C.a_le; have := C.b_le
  have := s.isLt
  simp only [site, isBefore, ofLex_toLex, decide_eq_true_eq, Prod.Lex.toLex_lt_toLex]
  split_ifs <;> omega

/-- The site of a vertex read from the first cut. -/
theorem site_vertex [NeZero n] (s : Fin n) (l : ℤ) :
    C.site (toLex (2 * (s : ℤ), l)) = 2 * ((C.j : ℤ) + (C.offset s).val) := by
  rw [C.offset_val]
  have := C.one_le; have := C.j_le
  simp only [site, isBefore, ofLex_toLex, decide_eq_true_eq, Prod.Lex.toLex_lt_toLex]
  split_ifs <;> omega

/-- The new numbering is an exchange of two blocks, counted from the first cut. -/
theorem vertexPerm_eq [NeZero n] :
    C.vertexPerm = C.offset⁻¹ * blockSwap C.a C.b n ⟨C.a_le, C.b_le, le_rfl⟩ * C.offset := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  refine Equiv.ext fun s => Fin.ext ?_
  set i := C.offset s with hi
  set i' := blockSwap C.a C.b n ⟨C.a_le, C.b_le, le_rfl⟩ i with hi'
  have hi'v : (i'.val : ℤ) = if InBlock C.a C.b i then (i.val : ℤ) + n - C.b
      else if InBlock C.b n i then (i.val : ℤ) + C.a - C.b else i.val := by
    have := C.a_le; have := C.b_le
    simp only [hi', blockSwap, Equiv.coe_fn_mk, InBlock]
    split_ifs <;> omega
  have hnew : C.newSite (toLex (2 * (s : ℤ), 0)) = 2 * ((C.j : ℤ) + i'.val) := by
    rw [newSite, hi'v, C.site_vertex]
    simp only [C.inFirst_vertex, C.inSecond_vertex, ← hi]
    split_ifs <;> ring
  have hval : ((C.vertexPerm s).val : ℤ) =
      if C.j + i'.val < n then (C.j : ℤ) + i'.val else C.j + i'.val - n := by
    have hb := C.orderSite_bounds (x := toLex (2 * (s : ℤ), 0)) (by simp)
    simp only [vertexPerm, Equiv.ofBijective_apply, vertexSite]
    rw [orderSite, isWrapped, hnew] at hb ⊢
    simp only [decide_eq_true_eq] at hb ⊢
    split_ifs at hb ⊢ <;> omega
  show (C.offset (C.vertexPerm s)).val = i'.val
  rw [C.offset_val]
  have := C.j_le
  have := i'.isLt
  split_ifs at hval <;> split_ifs <;> omega

/-- **The exchange on a grid diagram.**  When the levels with the second interval closed follow one
another and the others have the first closed, the diagram is carried along by two cyclic
permutations and commutations. -/
theorem movesWithin_relabelCols [NeZero n] {R : Rim n} (S : Sheet R) {G : Diagram n}
    (hR : R.IsRimOf G) (k₁ : ZMod n) (t : ℕ)
    (hsnd : ∀ i < n, i < t → S.IsClosedAt (k₁ + i) C.inSecond)
    (hfst : ∀ i < n, t ≤ i → S.IsClosedAt (k₁ + i) C.inFirst) :
    MovesWithin n (3 * (n * n / 4)) 2 0 G (relabelCols G C.vertexPerm) := by
  set τ := C.offset with hτ
  set K : Fin n := ⟨k₁.val, ZMod.val_lt k₁⟩
  set G₀ := relabelCols G τ
  have hex : IsExchangeable (relabelRows G₀ (finCycle (-K))) C.a C.b n t := by
    intro r
    -- the decorations of the row in the given diagram
    set r₀ := (finCycle (-K)).symm r with hr₀
    have hlev : ((r₀.val : ℕ) : ZMod n) = k₁ + (r.val : ℕ) := by
      have e : r₀ = r + K := by
        rw [hr₀, Equiv.symm_apply_eq, finCycle_apply, add_neg_cancel_right]
      rw [e, Fin.val_add, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val, add_comm]
    have hO : (relabelRows G₀ (finCycle (-K))).O.symm r = τ (G.O.symm r₀) := rfl
    have hX : (relabelRows G₀ (finCycle (-K))).X.symm r = τ (G.X.symm r₀) := rfl
    rw [hO, hX]
    have hne : G.X.symm r₀ ≠ G.O.symm r₀ := fun e => G.O_ne_X (G.O.symm r₀) (by
      conv_lhs => rw [apply_symm_apply]
      rw [← e, apply_symm_apply])
    obtain ⟨u, v, hmem, hmate⟩ : ∃ u v : ℤ,
        (.inr (G.O.symm r₀, u) : Point n) ∈ R.levelPts S.pts (k₁ + (r.val : ℕ)) ∧
        S.mate (k₁ + (r.val : ℕ)) (.inr (G.O.symm r₀, u)) = .inr (G.X.symm r₀, v) := by
      rw [← hlev]
      rcases hR.eq_lo_or_eq_hi (G.O.symm r₀) (r := r₀) (Or.inl (by simp)) with e | e <;>
        rcases hR.eq_lo_or_eq_hi (G.X.symm r₀) (r := r₀) (Or.inr (by simp)) with e' | e'
      · refine ⟨R.lo (G.O.symm r₀), R.lo (G.X.symm r₀), (S.startPt_mem_iff).2 e.symm, ?_⟩
        rw [e]
        exact (S.mate_start _).trans (congrArg R.startPt
          ((R.eq_or_eq_of_lo _ _ (e'.symm.trans e)).resolve_left hne).symm)
      · exact absurd (e.symm.trans e') (R.lo_ne_hi _ _)
      · exact absurd (e'.symm.trans e) (R.lo_ne_hi _ _)
      · refine ⟨R.hi (G.O.symm r₀), R.hi (G.X.symm r₀), (S.endPt_mem_iff).2 e.symm, ?_⟩
        rw [e]
        exact (S.mate_end _).trans (congrArg R.endPt
          ((R.eq_or_eq_of_hi _ _ (e'.symm.trans e)).resolve_left hne).symm)
    refine ⟨fun hrt => ?_, fun hrt => ?_⟩
    · have := hsnd r.val r.isLt hrt _ hmem
      rw [hmate, Bool.eq_iff_iff] at this
      simp only [Rim.key, inSecond_vertex] at this
      exact this.symm
    · have := hfst r.val r.isLt hrt _ hmem
      rw [hmate, Bool.eq_iff_iff] at this
      simp only [Rim.key, inFirst_vertex] at this
      exact this.symm
  obtain ⟨-, hcomm, -⟩ := exchangeBlocks_of_shift ⟨C.a_le, C.b_le, le_rfl⟩ (-K) hex
  have hinv : ∀ c : Fin n, (finCycle c)⁻¹ = finCycle (-c) := fun c =>
    inv_eq_of_mul_eq_one_right (Equiv.ext fun i => by simp [add_assoc])
  have hτinv : τ⁻¹ = finCycle (-⟨(n - C.j) % n, Nat.mod_lt _ (NeZero.pos n)⟩) := hinv _
  have hfirst : G.IsCyclicPermutation (relabelRows G₀ (finCycle (-K))) :=
    ⟨-K, -⟨(n - C.j) % n, Nat.mod_lt _ (NeZero.pos n)⟩,
      by simp only [relabelRows, G₀, relabelCols, hτinv, mul_assoc],
      by simp only [relabelRows, G₀, relabelCols, hτinv, mul_assoc]⟩
  have hlast : (relabelRows (relabelCols G₀ (blockSwap C.a C.b n ⟨C.a_le, C.b_le, le_rfl⟩))
      (finCycle (-K))).IsCyclicPermutation (relabelCols G C.vertexPerm) := by
    refine ⟨K, ⟨(n - C.j) % n, Nat.mod_lt _ (NeZero.pos n)⟩, ?_, ?_⟩ <;>
      simp only [relabelRows, relabelCols, G₀, C.vertexPerm_eq, mul_inv_rev, inv_inv,
        ← hinv, mul_assoc, mul_inv_cancel_left] <;>
      rfl
  exact ((MovesWithin.of_isCyclicPermutation le_rfl hfirst).trans
    ((MovesWithin.of_commutesWithin le_rfl hcomm).trans
      (MovesWithin.of_isCyclicPermutation le_rfl hlast))).mono (by omega) le_rfl le_rfl

end BlockCuts

/-- **Exchange at a point with two partners, with the grid diagram.**  As `exists_exchange`, when
the chords at the point change at most three times: the new rim is one of a diagram reached by two
cyclic permutations and at most three quarters of `n²` commutations. -/
theorem Sheet.exists_exchange_grid [NeZero n] {R : Rim n} (S : Sheet R) {G : Diagram n}
    (hR : R.IsRimOf G) (hS : S.IsSpherical) {x y z : Fin n × ℤ} (hx : x ∈ S.pts)
    (hval : S.valence x < 4) (hyx : y.1 ≠ x.1) (hzx : z.1 ≠ x.1) (hzy : z.1 ≠ y.1)
    (hcyc : (((z.1 : ℕ) : ℤ) - y.1) % n < (((x.1 : ℕ) : ℤ) - y.1) % n)
    (hall : ∀ k, S.mate k (.inl x) = .inl y ∨ S.mate k (.inl x) = .inl z)
    {k₀ : ZMod n} (hk₀ : S.mate k₀ (.inl x) = .inl y) (P : Finset ℤ)
    (hP : ∀ i ∈ P, (x.1, i) ∈ S.pts ∧ i ≤ x.2 ∧
      ∃ j, S.mate k₀ (.inl (x.1, i)) = .inl (y.1, j)) :
    ∃ (R' : Rim n) (G' : Diagram n) (S' : Sheet R'), R'.IsRimOf G' ∧ S'.IsSpherical ∧
      S'.weight + 2 * P.card ≤ S.weight ∧ MovesWithin n (3 * (n * n / 4)) 2 0 G G' := by
  classical
  obtain ⟨hclosed, S', hS', hw⟩ := S.exists_exchange hS hx hyx hzx hzy hcyc hall hk₀ P hP
  let f : ZMod n → Bool := fun k => decide (S.mate k (.inl x) = .inl y)
  have hf : (Finset.univ.filter fun k => f (k + 1) ≠ f k).card ≤ 3 := by
    refine le_trans (Finset.card_le_card fun k hk => ?_) (Nat.le_of_lt_succ hval)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    refine fun hb => hk (decide_eq_decide.2 ?_)
    have hb' : S.mate (k + 1) (.inl x) = next (S.mate k (.inl x)) := hb
    rw [hb', ← next_inl y, next.injective.eq_iff]
    rfl
  obtain ⟨k₁, t, -, ht⟩ := exists_interval_of_changes f hf
  refine ⟨_, _, S', hR.relabel _, hS', hw,
    (exchangeCuts x y z hcyc).movesWithin_relabelCols S hR k₁ t (fun i hi hit => ?_)
      fun i hi hit => ?_⟩
  · exact (hclosed _).1 (of_decide_eq_true ((ht i hi).trans (decide_eq_true hit)))
  · exact (hclosed _).2 ((hall _).resolve_left
      (of_decide_eq_false ((ht i hi).trans (decide_eq_false hit.not_gt))))

end LowDimensionalTopology.Matching
