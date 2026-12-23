import Canon.Other.Proofs.Lemmas.FiniteType.LMO.CableCupsTurn

/-!
# A letter on top of a cable

On top of a cable whose outermost strand is doubled, a letter between the inner copy and the
single strand next to them is, glued with caps at all positions, the crossing of that strand with
the inner copy beside the outer one, between the regroupings of the braid at that strand, below
the regrouping at one cap on the strand and the outer copy.

## Main results

* `Canon.FiniteType.CupTree.glue_letter_cupRegroupInv`.
-/

noncomputable section

namespace Canon.FiniteType

open HorizontalChordAlgebra GradedCompletion StrandBlocks FiniteType.Gluing ChordSeries BraidWord
  CableFormula

variable {R : Type*} [CommRing R] {n N l : ℕ} {Φ : FreeSeries R (Fin 2)}

/-- Joining renamed strands is joining along the renamed pieces. -/
theorem ChordSeries.join_permuteStrands {m : ℕ} {q : Fin l → List (Fin m × Bool)}
    (hq : IsGluing q) (σ : Equiv.Perm (Fin m)) :
    ∃ hq' : IsGluing fun c => (q c).map (Prod.map σ.symm id), ∀ Z : ChordSeries R m,
      join hq (permuteStrands σ Z) = join hq' Z := by
  have h : (fun c => (q c).map (Prod.map σ.symm id)) =
      Gluing.comp q (singlePieces σ.toEmbedding) := funext fun c => by
    rw [Gluing.comp, ← List.flatMap_singleton' (List.map _ _), List.flatMap_map]
    refine List.flatMap_congr fun y _ => ?_
    have e : singlePieces σ.toEmbedding y.1 = [(σ.symm y.1, true)] := by
      conv_lhs => rw [← σ.apply_symm_apply y.1]
      exact singlePieces_apply σ.toEmbedding _
    obtain ⟨y, _ | _⟩ := y <;> simp [substPieces, e]
  refine ⟨h ▸ hq.comp (isGluing_singlePieces σ.toEmbedding), fun Z => ?_⟩
  rw [permuteStrands, ← join_singlePieces, ChordSeries.join_join]
  exact join_congr _ _ h.symm Z

namespace CupTree

attribute [local simp] mem_insideFrom leftStrand_mem_leftBetween rightStrand_mem_rightBetween
  rightStrand_notMem_leftBetween leftStrand_notMem_rightBetween

/-- A set of strands that holds or misses with each braided strand its new name is kept. -/
theorem map_rightPerm_eq_self {σ : Equiv.Perm (Fin N)} {A : Finset (Fin (N + N))}
    (h : ∀ x, rightStrand (σ x) ∈ A ↔ rightStrand x ∈ A) :
    A.map (rightPerm σ).toEmbedding = A := by
  ext z
  obtain ⟨y, rfl⟩ := (rightPerm σ).surjective z
  rw [← Equiv.coe_toEmbedding, Finset.mem_map', Equiv.coe_toEmbedding]
  induction y using strand_cases with
  | hl x => rw [rightPerm_leftStrand]
  | hr x => rw [rightPerm_rightStrand]; exact (h x).symm

/-- Turns at fixed neighbours do not see a renaming. -/
theorem permuteStrands_turnAt {σ : Equiv.Perm (Fin N)} {k : ℕ}
    (h : ∀ x : Fin N, k ≤ x → (x : ℕ) ≤ k + 1 → σ x = x) (u : ChordSeries R 2) :
    permuteStrands (rightPerm σ) (turnAt u N k) = turnAt u N k := by
  unfold turnAt
  split_ifs with hk
  · exact extendStrands_extendStrands _ _ (rightPair hk) (fun a => by
      have := a.isLt
      change rightPerm σ (rightPair hk a) = rightPair hk a
      rw [rightPair_apply, rightPerm_rightStrand, h _ (by simp; omega) (by simp)]) _
  · exact map_one _

variable [Algebra ℚ R]

variable (hΦ : IsDrinfeldSeries Φ) {s : Fin (n + 2) → ℕ} (hs : ∀ p, s p = 1 ∨ s p = 2)
  (hN : ∑ p, s p = N) (h0 : s 0 = 2) (h1 : s 1 = 1) (g : Fin (N - 1)) (hg : (g : ℕ) = 1)
include hs hN h0 h1

omit hs hN h1 [Algebra ℚ R] in
/-- The first block starts at the first place. -/
theorem blockStart_zero_one : blockStart s 0 = 0 ∧ blockStart s 1 = 2 := by
  have h₀ : (Finset.Iio (0 : Fin (n + 2))) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun x hx => by simp at hx
  have h : (Finset.Iio (1 : Fin (n + 2))) = {0} := by
    ext x
    simp only [Finset.mem_Iio, Finset.mem_singleton, Fin.lt_def, Fin.ext_iff, Fin.val_one,
      Fin.val_zero]
    omega
  exact ⟨by rw [blockStart, h₀, Finset.sum_empty], by rw [blockStart, h, Finset.sum_singleton, h0]⟩

omit hs hN [Algebra ℚ R] in
/-- The blocks after the first two lie after three places. -/
theorem three_le_blockStart (p : Fin n) : 3 ≤ blockStart s p.succ.succ := by
  have := blockStart_add_le s (show (1 : Fin (n + 2)) < p.succ.succ by simp [Fin.lt_def])
  rw [(blockStart_zero_one h0).2, h1] at this
  omega

omit hs hN h0 in
variable (Φ) in
/-- The inverse regroupings at the blocks after the first two. -/
theorem cupRegroupInv_eq (hΦ : IsDrinfeldSeries Φ) :
    cupRegroupInv Φ N s = cupFactorInv Φ N s 0 *
      (((List.finRange n).map fun p => p.succ.succ).map (cupFactorInv Φ N s)).prod := by
  have e : cupFactorInv Φ N s 1 = 1 := by
    simp [cupFactorInv, h1, leftBetween_of_le, rightBetween_of_le, assoc_empty_middle hΦ,
      assoc_empty_right hΦ]
  rw [cupRegroupInv, List.finRange_succ, List.map_cons, List.prod_cons, List.finRange_succ]
  simp only [List.map_cons, List.map_map, List.prod_cons]
  rw [show (0 : Fin (n + 1)).succ = (1 : Fin (n + 2)) from rfl, e, one_mul]
  rfl

include hΦ hg

omit hs in
/-- The letter above the regrouping of the first block is that regrouping, renamed, above the
crossing between the regroupings at the next strand. -/
theorem letterSeries_mul_cupFactorInv {T : gradedCompletion (degree R ((n + 2) + (n + 2)))}
    (hT : T * combFactor Φ 1 = 1) (e : ℤ) :
    letterSeries Φ g e * cupFactorInv Φ N s 0 =
      relabel (rightPerm (Equiv.swap (BraidGroup.left g) (BraidGroup.right g)))
          (cupFactorInv Φ N s 0) *
        (relabel (rightPerm (Equiv.swap (BraidGroup.left g) (BraidGroup.right g)))
            (strandMapSeries (cablePlaces N s) T) *
          (strandMapSeries rightPlaces (placeCrossing Φ g e) *
            strandMapSeries (cablePlaces N s) (combFactor Φ 1))) := by
  have hN3 : 3 ≤ N := by
    have := g.isLt
    omega
  obtain ⟨hb0, hb1⟩ := blockStart_zero_one h0
  set S := relabel (R := R) (rightPerm (Equiv.swap (BraidGroup.left g) (BraidGroup.right g)))
  have hl : combFactor Φ (BraidGroup.left g) = combAt Φ N 1 := by
    rw [combAt, dif_pos (by omega)]
    exact congrArg _ (Fin.ext (by simp [BraidGroup.left, hg]))
  have hr : combFactor Φ (BraidGroup.right g) = combAt Φ N 2 := by
    rw [combAt, dif_pos (by omega)]
    exact congrArg _ (Fin.ext (by simp [BraidGroup.right, hg]))
  have hF : strandMapSeries (cablePlaces N s) (combFactor Φ 1) =
      combFactor Φ (BraidGroup.right g) := by
    rw [strandMapSeries_cablePlaces_combFactor hN, hr, combAt_eq (by omega), hb1, h1]
  set F₁ := combFactor Φ (BraidGroup.left g)
  set F₂ := combFactor Φ (BraidGroup.right g)
  set Kx := strandMapSeries rightPlaces (placeCrossing Φ g e) with hKx
  set T' := strandMapSeries (cablePlaces N s) T
  set I₀ := cupFactorInv Φ N s 0
  set Q := assoc (leftBetween N 0 1) (leftBetween N 1 2)
    (leftBetween N 2 N ∪ rightBetween N 0 N) Φ with hQ
  have key : S (F₂ * F₁) * letterSeries Φ g e = Kx * (F₂ * F₁) :=
    relabel_combFactor_mul_letterSeries hΦ g e
  have hFT : F₂ * T' = 1 := by
    have h : T' * F₂ = 1 := by rw [← hF, ← map_mul, hT, map_one]
    refine (isUnit_combFactor hΦ (BraidGroup.right g)).mul_right_cancel ?_
    rw [mul_assoc, h, mul_one, one_mul]
  have hFI : F₁ * I₀ = Q := by
    have e₁ : leftBetween N 2 N ∪ rightBetween N 1 N = insideFrom N 2 ∪ rightBetween N 1 2 := by
      ext z
      induction z using strand_cases <;> simp
      omega
    simp only [I₀, cupFactorInv, hb0, h0, zero_add, hl, combAt_eq (show 1 < N by omega)]
    rw [show (1 : ℕ) + 1 = 2 from rfl, e₁]
    simp only [mul_assoc]
    have d : ∀ {a b a' b'}, Disjoint (leftBetween N a b) (rightBetween N a' b') :=
      fun {a b a' b'} => disjoint_leftBetween_rightBetween a b a' b'
    have h₁ : assoc (leftBetween N 1 2) (insideFrom N 2 ∪ rightBetween N 1 2) (rightBetween N 0 1)
          Φ *
        assoc (rightBetween N 0 1) (insideFrom N 2 ∪ rightBetween N 1 2) (leftBetween N 1 2) Φ =
          1 := by
      refine assoc_mul_rev hΦ (Finset.disjoint_union_right.2 ⟨?_, d⟩) d
        (Finset.disjoint_union_left.2 ⟨?_, disjoint_rightBetween (by omega)⟩)
      · exact Finset.disjoint_union_right.2 ⟨disjoint_leftBetween (by omega), d⟩
      · exact Finset.disjoint_union_left.2 ⟨d, disjoint_rightBetween (by omega)⟩
    have h₂ : assoc (insideFrom N 2) (rightBetween N 1 2) (rightBetween N 0 1) Φ *
        assoc (rightBetween N 0 1) (rightBetween N 1 2) (insideFrom N 2) Φ = 1 :=
      assoc_mul_rev hΦ (Finset.disjoint_union_left.2 ⟨d, disjoint_rightBetween (by omega)⟩)
        (Finset.disjoint_union_left.2 ⟨d, disjoint_rightBetween (by omega)⟩)
        (disjoint_rightBetween (by omega))
    rw [← mul_assoc (assoc (leftBetween N 1 2) _ _ Φ), h₁, one_mul,
      ← mul_assoc (assoc (insideFrom N 2) _ _ Φ), h₂, one_mul]
  have hSQ : S Q = Q := by
    simp only [S, hQ, relabel_assoc]
    rw [map_rightPerm_eq_self fun x => ?_, map_rightPerm_eq_self fun x => ?_,
      map_rightPerm_eq_self fun x => ?_]
    all_goals simp
  have hQF : Commute F₂ Q := by
    rw [hr, combAt_eq (by omega)]
    refine (?_ : Commute _ Q).mul_left ?_ <;>
      refine commute_assoc_of_mem (assoc_mem_seriesInside ?_ ?_ ?_) (.inr (.inr subset_rfl))
        ?_ ?_ ?_
    all_goals first
      | exact disjoint_leftBetween (by omega)
      | exact Finset.disjoint_union_right.2
          ⟨disjoint_leftBetween (by omega), disjoint_leftBetween_rightBetween _ _ _ _⟩
      | (intro z hz
         induction z using strand_cases <;> simp at hz ⊢ <;> omega)
  have hQK : Commute Kx Q := by
    refine commute_assoc_of_mem (strandMapSeries_mem_seriesInside (S := rightBetween N 0 N) _
      (fun c hc => ?_) _) (.inr (.inr Finset.subset_union_right)) (disjoint_leftBetween (by omega))
      (Finset.disjoint_union_right.2
        ⟨disjoint_leftBetween (by omega), disjoint_leftBetween_rightBetween _ _ _ _⟩)
      (Finset.disjoint_union_right.2
        ⟨disjoint_leftBetween (by omega), disjoint_leftBetween_rightBetween _ _ _ _⟩)
    induction c using strand_cases with
    | hl y => exact absurd (by simp [rightPlaces, leftStrand]) hc
    | hr y => simp
  rw [hF]
  refine (((isUnit_combFactor hΦ (BraidGroup.right g)).mul
    (isUnit_combFactor hΦ (BraidGroup.left g))).map S).mul_left_cancel ?_
  calc S (F₂ * F₁) * (letterSeries Φ g e * I₀) = Kx * F₂ * Q := by
        rw [← mul_assoc, key, ← hFI]
        simp only [mul_assoc]
    _ = Q * (Kx * F₂) := (hQK.mul_left hQF).eq
    _ = S F₂ * Q * (S T' * (Kx * F₂)) := by
        have h := (hQF.map S).eq
        rw [hSQ] at h
        rw [h, mul_assoc Q, ← mul_assoc (S F₂), ← map_mul, hFT, map_one, one_mul]
    _ = _ := by
        rw [← hSQ, ← hFI]
        simp only [map_mul, mul_assoc]
        rfl

/-- **The top of a cable with a letter.** Glued with caps at all positions, the letter on the
inverse regroupings of the cups is the crossing between the regroupings of the braid, the
regrouping at one cap at the new outer pair and at the other doubled strands. -/
theorem join_letter_cupRegroupInv {q : Fin l → List (Fin (N + N) × Bool)} (hq : IsGluing q)
    {π : Equiv.Perm (Fin N)}
    (hcap : ∀ k, IsTurn q
      (rightStrand (π (Equiv.swap (BraidGroup.left g) (BraidGroup.right g) k)), true)
      (leftStrand k, false))
    {T : gradedCompletion (degree R ((n + 2) + (n + 2)))} (hT : T * combFactor Φ 1 = 1) (b : Bool)
    (Y : ChordSeries R (N + N)) :
    join hq (permuteStrands (rightPerm π)
        (letterValue (toChordSeries (onThreeStrands Φ)) g b *
          toChordSeries (cupRegroupInv Φ N s)) * Y) =
      join hq (permuteStrands (rightPerm π)
        (permuteStrands (rightPerm (Equiv.swap (BraidGroup.left g) (BraidGroup.right g)))
            (toChordSeries (strandMapSeries (cablePlaces N s) T)) *
          permuteStrands (rightPerm (Equiv.swap (BraidGroup.left g) (BraidGroup.right g)))
            (turnAt (capTurn Φ) N 0) *
          toChordSeries (blockCrossing (rightBetween N 0 1) {rightStrand (BraidGroup.right g)}
            {rightStrand (BraidGroup.left g)} (if b then 1 else -1) Φ) *
          toChordSeries (strandMapSeries (cablePlaces N s) (combFactor Φ 1)) *
          doubledTurns (capTurn Φ) N s ((List.finRange n).map fun p => p.succ.succ)) * Y) := by
  set sw := Equiv.swap (BraidGroup.left g) (BraidGroup.right g) with hsw
  set P := permuteStrands (R := R) (rightPerm sw)
  obtain ⟨hb0, hb1⟩ := blockStart_zero_one h0
  have hN3 : 3 ≤ N := by
    have := g.isLt
    omega
  set K := (List.finRange n).map fun p : Fin n => p.succ.succ with hK
  set R' := (K.map (cupFactorInv Φ N s)).prod with hR'
  set C := doubledTurns (capTurn Φ) N s K with hC
  set F := strandMapSeries (cablePlaces N s) (combFactor Φ 1)
  have hlow : ∀ p ∈ K, 3 ≤ blockStart s p := fun p hp => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hp
    exact three_le_blockStart h0 h1 p
  have hle : ∀ p, blockStart s p + s p ≤ N := blockStart_add_le_of_sum hN
  have hfix : ∀ x : Fin N, 3 ≤ (x : ℕ) → sw x = x := fun x hx => by
    refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;>
      simp [Fin.ext_iff, BraidGroup.left, BraidGroup.right] <;> omega
  have hPC : P C = C := by
    rw [hC, doubledTurns, map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun p hp => ?_)
    have := hlow p hp
    by_cases h : s p = 2
    · simp only [Function.comp_apply, if_pos h]
      exact permuteStrands_turnAt (fun x hx _ => hfix x (by omega)) _
    · simp only [Function.comp_apply, if_neg h]
      exact map_one _
  have hPR : P (toChordSeries R') = toChordSeries R' := by
    rw [permuteStrands_toChordSeries]
    refine congrArg toChordSeries ?_
    rw [hR', map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun p hp => ?_)
    have := hlow p hp
    simp only [Function.comp_apply, cupFactorInv, map_mul (relabel _), relabel_assoc]
    have hx' : ∀ x : Fin N, ((sw x : ℕ) = x) ∨ ((x : ℕ) < 3 ∧ (sw x : ℕ) < 3) := fun x => by
      rw [hsw, Equiv.swap_apply_def]
      split_ifs <;> simp_all [BraidGroup.left, BraidGroup.right]
    repeat rw [map_rightPerm_eq_self fun x => ?_]
    all_goals
      have := hx' x
      simp <;> omega
  have hasc : K.Pairwise fun p r => blockStart s p + s p ≤ blockStart s r :=
    List.pairwise_map.2 ((List.pairwise_lt_finRange n).imp fun h =>
      blockStart_add_le s (Fin.succ_lt_succ_iff.2 (Fin.succ_lt_succ_iff.2 h)))
  -- the horizontal series below
  have hF : F = combAt Φ N 2 := by
    simp only [F, strandMapSeries_cablePlaces_combFactor hN]
    rw [combAt_eq (by omega), hb1, h1]
  have hRF : Commute R' F := by
    refine Commute.list_prod_left _ _ fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    have := hlow p hp
    have hm : cupFactorInv Φ N s p ∈ seriesInside (R := R) (insideFrom N 3) := by
      have := hle p
      refine mul_mem (mul_mem ?_ ?_) ?_ <;> refine assoc_mem_seriesInside ?_ ?_ ?_
      all_goals
        intro z hz
        induction z using strand_cases <;> simp at hz ⊢ <;> omega
    rw [hF, combAt_eq (by omega)]
    refine (commute_assoc_of_mem hm (.inl subset_rfl) ?_ ?_
        (disjoint_rightBetween (by omega))).mul_right
      (commute_assoc_of_mem hm (.inr (.inl Finset.subset_union_left)) ?_
        (disjoint_leftBetween_rightBetween _ _ _ _) ?_)
    all_goals
      refine Finset.disjoint_left.2 fun z hz hz' => ?_
      induction z using strand_cases <;> simp at hz hz'
      omega
  have hone : ({rightStrand (BraidGroup.left g)} : Finset (Fin (N + N))) = rightBetween N 1 2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, rightBetween_singleton (show 1 < N by omega)]
    exact congrArg (fun x => {rightStrand x}) (Fin.ext (by simp [BraidGroup.left, hg]))
  have htwo : ({rightStrand (BraidGroup.right g)} : Finset (Fin (N + N))) = rightBetween N 2 3 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, rightBetween_singleton (show 2 < N by omega)]
    exact congrArg (fun x => {rightStrand x}) (Fin.ext (by simp [BraidGroup.right, hg]))
  set Kx := toChordSeries (blockCrossing (rightBetween N 0 1) {rightStrand (BraidGroup.right g)}
    {rightStrand (BraidGroup.left g)} (if b then 1 else -1) Φ) with hKx
  have hKxe : toChordSeries (strandMapSeries rightPlaces
      (placeCrossing Φ g (if b then 1 else -1))) = Kx := by
    rw [strandMapSeries_rightPlaces_placeCrossing, hKx]
    congr 3
    ext z
    induction z using strand_cases <;>
      simp [leftStrand_notMem_rightBelow, rightStrand_mem_rightBelow, Fin.lt_def, BraidGroup.left,
        hg]
  have hRK : Commute (toChordSeries R') Kx := by
    have hm : R' ∈ seriesInside (R := R) (insideFrom N 3) := by
      refine list_prod_mem fun x hx => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      have := hlow p hp
      have := hle p
      refine mul_mem (mul_mem ?_ ?_) ?_ <;> refine assoc_mem_seriesInside ?_ ?_ ?_
      all_goals
        intro z hz
        induction z using strand_cases <;> simp at hz ⊢ <;> omega
    refine Commute.map ?_ toChordSeries
    rw [hone, htwo]
    refine commute_of_disjoint (T := rightBetween N 0 3) hm (mul_mem (mul_mem
      (assoc_mem_seriesInside ?_ ?_ ?_) (halfBraid_mem_seriesInside ?_ ?_ _))
      (assoc_mem_seriesInside ?_ ?_ ?_)) ?_
    rotate_right
    · refine Finset.disjoint_left.2 fun z hz hz' => ?_
      induction z using strand_cases <;> simp at hz hz'
      omega
    all_goals
      intro z hz
      induction z using strand_cases <;> simp at hz ⊢
      omega
  -- the series on pairs
  set c₀ := turnAt (capTurn Φ) N 0
  have hcR : Commute c₀ (toChordSeries R') := by
    rw [hR', map_list_prod, List.map_map]
    refine Commute.list_prod_right _ _ fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact (commute_turnAt_cupFactor (by have := hlow p hp; omega) _).2
  have hturn : ∀ k, k = 0 ∨ 3 ≤ k → Commute (turnAt (capTurn Φ) N k) (toChordSeries F) := by
    intro k hk
    unfold turnAt
    split_ifs with h
    · rw [hF, combAt_eq (by omega), map_mul toChordSeries]
      rcases hk with rfl | hk
      · refine Commute.mul_right ?_ ?_ <;>
          refine commute_extendStrands_assoc _ (i := some 2) (fun a => ?_) _ Φ <;>
          · have := a.isLt
            simp only [rightPair_apply, StrandBlocks.blockMap, Finset.mem_union, mem_insideFrom,
              rightStrand_mem_rightBetween, rightStrand_notMem_leftBetween, false_or]
            split_ifs <;> first | omega | rfl | contradiction
      · refine Commute.mul_right
          (commute_extendStrands_assoc _ (i := some 0) (fun a => ?_) _ Φ)
          (commute_extendStrands_assoc _ (i := some 1) (fun a => ?_) _ Φ) <;>
          · have := a.isLt
            simp only [rightPair_apply, StrandBlocks.blockMap, Finset.mem_union, mem_insideFrom,
              rightStrand_mem_rightBetween, rightStrand_notMem_leftBetween, false_or]
            split_ifs <;> first | omega | rfl | contradiction
    · exact Commute.one_left _
  have hC' : ∀ x ∈ K.map fun p => if s p = 2 then turnAt (capTurn Φ) N (blockStart s p) else 1,
      Commute x Kx ∧ Commute x (toChordSeries F) ∧ Commute x c₀ := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    have := hlow p hp
    by_cases h : s p = 2
    · rw [if_pos h]
      refine ⟨?_, hturn _ (.inr (hlow p hp)), (commute_turnAt (by omega) _ _).symm⟩
      unfold turnAt
      split_ifs with h'
      · rw [hKx, blockCrossing, map_mul toChordSeries, map_mul toChordSeries, hone, htwo]
        refine (Commute.mul_right ?_ ?_).mul_right ?_
        rotate_left
        · rw [← hone, ← htwo]
          refine commute_extendStrands_halfBraid _ ?_ (fun a => ?_) _ _
          · simp [rightStrand_inj, BraidGroup.left, BraidGroup.right]
          · have := a.isLt
            simp [rightPair_apply, rightStrand_inj, BraidGroup.left, BraidGroup.right]
            omega
        all_goals
          refine commute_extendStrands_assoc _ (i := none) (fun a => ?_) _ Φ
          have := a.isLt
          simp only [rightPair_apply, StrandBlocks.blockMap, rightStrand_mem_rightBetween]
          split_ifs <;> first | omega | rfl
      · exact Commute.one_left _
    · rw [if_neg h]
      exact ⟨Commute.one_left _, Commute.one_left _, Commute.one_left _⟩
  have hFT : toChordSeries F * toChordSeries (strandMapSeries (cablePlaces N s) T) = 1 ∧
      toChordSeries (strandMapSeries (cablePlaces N s) T) * toChordSeries F = 1 := by
    have h := (isUnit_combFactor hΦ (1 : Fin (n + 2))).mul_right_cancel
      (show combFactor Φ 1 * T * combFactor Φ 1 = 1 * combFactor Φ 1 by
        rw [mul_assoc, hT, mul_one, one_mul])
    constructor <;> rw [← map_mul, ← map_mul]
    · rw [h, map_one, map_one]
    · rw [hT, map_one, map_one]
  set T' := toChordSeries (strandMapSeries (cablePlaces N s) T)
  have inv : ∀ {x : ChordSeries R (N + N)}, Commute x (P (toChordSeries F)) →
      Commute x (P T') := fun h => Commute.units_inv_right
    (u := ⟨P (toChordSeries F), P T', by rw [← map_mul, hFT.1, map_one],
      by rw [← map_mul, hFT.2, map_one]⟩) h
  have hR₁ : Commute (toChordSeries R') (P T') :=
    inv (hPR ▸ (hRF.map toChordSeries).map P)
  have hC₁ : Commute C (P T') := inv (hPC ▸
    (Commute.list_prod_left _ _ fun x hx => (hC' x hx).2.1 : Commute C (toChordSeries F)).map P)
  have hc₁ : Commute (P c₀) (P T') :=
    (Commute.units_inv_right (u := ⟨_, _, hFT.1, hFT.2⟩) (hturn 0 (.inl rfl))).map P
  have hC₀ : Commute C (P c₀) :=
    hPC ▸ (Commute.list_prod_left _ _ fun x hx => (hC' x hx).2.2 : Commute C c₀).map P
  have hCM : Commute C (P c₀ * (P T' * (Kx * toChordSeries F))) :=
    hC₀.mul_right (hC₁.mul_right ((Commute.list_prod_left _ _ fun x hx => (hC' x hx).1).mul_right
      (Commute.list_prod_left _ _ fun x hx => (hC' x hx).2.1)))
  -- join along the pieces renamed
  obtain ⟨hq', hrename⟩ := ChordSeries.join_permuteStrands (R := R) hq (rightPerm π)
  have hcap' : ∀ k, IsTurn (fun c => (q c).map (Prod.map (rightPerm π).symm id))
      (rightStrand (sw k), true) (leftStrand k, false) := fun k => by
    obtain ⟨c, L₁, L₂, h⟩ := hcap k
    refine ⟨c, L₁.map (Prod.map (rightPerm π).symm id), L₂.map (Prod.map (rightPerm π).symm id), ?_⟩
    simp only [h, List.map_append, List.map_cons, Prod.map, id,
      show (rightPerm π).symm (rightStrand (π (sw k))) = rightStrand (sw k) from
        (Equiv.symm_apply_eq _).2 (rightPerm_rightStrand π (sw k)).symm,
      show (rightPerm π).symm (leftStrand k) = leftStrand k from
        (Equiv.symm_apply_eq _).2 (rightPerm_leftStrand π k).symm]
  suffices H : ∀ Y, join hq' (letterValue (toChordSeries (onThreeStrands Φ)) g b *
      toChordSeries (cupRegroupInv Φ N s) * Y) =
      join hq' (P T' * P c₀ * Kx * toChordSeries F * C * Y) by
    obtain ⟨Y', rfl⟩ : ∃ Y', permuteStrands (rightPerm π) Y' = Y :=
      ⟨permuteStrands (rightPerm π).symm Y, by
        rw [permuteStrands, permuteStrands, extendStrands_extendStrands _ _
          (Function.Embedding.refl _) (fun a => by simp), extendStrands_refl]⟩
    rw [← map_mul, ← map_mul, hrename, hrename]
    exact H Y'
  intro Y
  rw [letterValue_toChordSeries, cupRegroupInv_eq Φ h1 hΦ, ← map_mul toChordSeries,
    ← mul_assoc, letterSeries_mul_cupFactorInv hΦ hN h0 h1 g hg hT]
  simp only [map_mul toChordSeries]
  rw [← permuteStrands_toChordSeries, ← permuteStrands_toChordSeries, hKxe, ← hR', mul_assoc,
    mul_assoc, join_cupFactorInv hΦ hq' hs hN hcap' 0, if_pos h0, hb0]
  have e₁ : P c₀ * (P T' * (Kx * toChordSeries F) * (toChordSeries R' * Y)) =
      toChordSeries R' * (P c₀ * (P T' * (Kx * toChordSeries F)) * Y) := by
    have h : Commute (toChordSeries R') (P c₀ * (P T' * (Kx * toChordSeries F))) :=
      (hPR ▸ (hcR.map P).symm).mul_right (hR₁.mul_right (hRK.mul_right (hRF.map toChordSeries)))
    rw [← mul_assoc (P c₀), ← mul_assoc, ← mul_assoc (toChordSeries R'), h.eq]
  erw [e₁]
  rw [← hPR, hR', join_cupFactorInv_list hΦ hq' hs hN hcap' K hasc, hPC, ← mul_assoc, hCM.eq]
  simp only [← mul_assoc, hc₁.eq]

/-- The top of a cable with a letter, glued into circles. -/
theorem glue_letter_cupRegroupInv {k : ℕ} {p : Fin k → List (Fin (N + N) × Bool)}
    (hp : IsGluing p) {π : Equiv.Perm (Fin N)}
    (hcap : ∀ a, IsCap p
      (rightStrand (π (Equiv.swap (BraidGroup.left g) (BraidGroup.right g) a))) (leftStrand a))
    {T : gradedCompletion (degree R ((n + 2) + (n + 2)))} (hT : T * combFactor Φ 1 = 1) (b : Bool)
    (Y : ChordSeries R (N + N)) (d : ℕ) :
    FramedChordSpace.glue hp (component R (N + N) d (permuteStrands (rightPerm π)
        (letterValue (toChordSeries (onThreeStrands Φ)) g b *
          toChordSeries (cupRegroupInv Φ N s)) * Y)) =
      FramedChordSpace.glue hp (component R (N + N) d (permuteStrands (rightPerm π)
        (permuteStrands (rightPerm (Equiv.swap (BraidGroup.left g) (BraidGroup.right g)))
            (toChordSeries (strandMapSeries (cablePlaces N s) T)) *
          permuteStrands (rightPerm (Equiv.swap (BraidGroup.left g) (BraidGroup.right g)))
            (turnAt (capTurn Φ) N 0) *
          toChordSeries (blockCrossing (rightBetween N 0 1) {rightStrand (BraidGroup.right g)}
            {rightStrand (BraidGroup.left g)} (if b then 1 else -1) Φ) *
          toChordSeries (strandMapSeries (cablePlaces N s) (combFactor Φ 1)) *
          doubledTurns (capTurn Φ) N s ((List.finRange n).map fun p => p.succ.succ)) * Y)) :=
  glue_eq_of_join_of_turns hp
    (s := fun a => (rightStrand (π (Equiv.swap (BraidGroup.left g) (BraidGroup.right g) a)), true))
    (t := fun a => (leftStrand a, false)) hcap (fun a b h => by simp at h)
    (fun q hq hturn => join_letter_cupRegroupInv hΦ hs hN h0 h1 g hg hq hturn hT b Y) d

end CupTree

end Canon.FiniteType

end
