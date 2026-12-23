/-
The chains of the inverse of the top block are the transport paths of the turned triangle.
-/
import Canon.Lemmas.QuantumTrace.SLn.TransportEval

/-!
# Chains as transport paths of the rotated triangle

A chain of segments records on each line `M` the number `S M` of its points left of the chain.
The points right of it, turned by the rotation of the triangle, form a region in the sense of
`SLnTriangle.IsRegion`, and every region arises once.  So the exponents of the chains of an entry
of the inverse of the top block are those of the transport paths of the rotated triangle
(`SLnTriangle.inverse_exponents_perm`), and so are those of a chain preceded by the entering
steps of a bottom source (`SLnTriangle.turn_exponents_perm`).
-/

open Finset

namespace SLnTriangle

variable {n : ℕ}

/-- Above the last line a chain keeps the position of its source. -/
theorem eq_source_of_mem_chains (n : ℕ) : ∀ (M s I : ℕ) (q : ℕ → ℕ), q ∈ chains n M s I →
    ∀ N, M < N → q N = I
  | 0, s, I, q, hq, N, _ => by
    by_cases h : s = I
    · simp only [chains, h, if_true, List.mem_singleton] at hq
      subst hq
      rfl
    · simp [chains, h] at hq
  | M + 1, s, I, q, hq, N, hN => by
    simp only [chains, List.mem_flatMap, List.mem_filter, List.mem_map] at hq
    obtain ⟨r, -, q₀, hq₀, rfl⟩ := hq
    rw [Function.update_of_ne (by omega)]
    exact eq_source_of_mem_chains n M r I q₀ hq₀ N (by omega)

/-- Every sequence of segments is one of the chains. -/
theorem exists_mem_chains (n : ℕ) : ∀ (M : ℕ) (q : ℕ → ℕ),
    (∀ m, m < M → IsSegment n m (q (m + 1)) (q m)) →
      ∃ q' ∈ chains n M (q M) (q 0), ∀ N, N ≤ M → q' N = q N
  | 0, q, _ => ⟨fun _ => q 0, by simp [chains], fun N hN => by rw [Nat.le_zero.1 hN]⟩
  | M + 1, q, hq => by
    obtain ⟨q', hq', heq⟩ := exists_mem_chains n M q fun m hm => hq m (by omega)
    refine ⟨Function.update q' (M + 1) (q (M + 1)), ?_, fun N hN => ?_⟩
    · simp only [chains, List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_range,
        decide_eq_true_eq]
      have h := hq M (by omega)
      exact ⟨q M, ⟨lt_of_le_of_lt h.1 h.2.1, h⟩, q', hq', rfl⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hN) with h | rfl
      · rw [Function.update_of_ne (by omega), heq N (by omega)]
      · rw [Function.update_self]

/-- The list of chains has no repetition. -/
theorem nodup_chains (n : ℕ) : ∀ M s I, (chains n M s I).Nodup
  | 0, s, I => by
    unfold chains
    split_ifs <;> simp
  | M + 1, s, I => by
    unfold chains
    rw [List.nodup_flatMap]
    refine ⟨fun r _ => ?_, ?_⟩
    · refine List.Nodup.map_on (fun q hq q' hq' h => ?_) (nodup_chains n M r I)
      funext N
      by_cases hN : N = M + 1
      · rw [hN, eq_source_of_mem_chains n M r I q hq _ (by omega),
          eq_source_of_mem_chains n M r I q' hq' _ (by omega)]
      · simpa [Function.update_of_ne hN] using congrFun h N
    · refine List.Pairwise.imp ?_ ((List.nodup_range (n := n)).filter _)
      intro r r' hne q hq hq'
      obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.1 hq
      obtain ⟨q₁, hq₁, h⟩ := List.mem_map.1 hq'
      have h0 := congrFun h M
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        (eq_and_isSegment_of_mem_chains n M r I q₀ hq₀).2.1,
        (eq_and_isSegment_of_mem_chains n M r' I q₁ hq₁).2.1] at h0
      exact hne h0.symm

/-- The position of a chain from the number of the points of the line on its left. -/
def chainPosition (n I M s : ℕ) : ℕ := if M + I < n then I else n + s - (M + 1)

/-- The numbers of the points left of a chain on its lines. -/
theorem lineState_chain {M s I : ℕ} {q : ℕ → ℕ} (hq : q ∈ chains n M s I) (hI : I < n) :
    ∀ N, N ≤ M → lineState n N (q N) ≤ N ∧ (lineState n N (q N) = 0 ↔ N + I < n) ∧
      q N = chainPosition n I N (lineState n N (q N)) := by
  intro N hN
  obtain ⟨h1, h2, h3⟩ := position_of_mem_chains hq hI N hN
  simp only [chainPosition, lineState]
  split_ifs <;> omega

/-- Along a chain the count grows once it is positive. -/
theorem succ_lineState_chain {M s I : ℕ} {q : ℕ → ℕ} (hq : q ∈ chains n M s I) (hI : I < n)
    {N : ℕ} (hN : N < M) : lineState n (N + 1) (q (N + 1)) = 0 ∨
      lineState n N (q N) + 1 ≤ lineState n (N + 1) (q (N + 1)) := by
  obtain ⟨h1, h2, h3⟩ := position_of_mem_chains hq hI N (by omega)
  obtain ⟨g1, g2, g3⟩ := position_of_mem_chains hq hI (N + 1) hN
  obtain ⟨hle, -, -⟩ := (eq_and_isSegment_of_mem_chains n M s I q hq).2.2 N hN
  unfold lineState
  omega

/-- The rows of a chain. -/
theorem rows_chainWeight (n : ℕ) (q : ℕ → ℕ) : ∀ M M' j, (chainWeight n M q).2.1 M' j =
    -(if M' ≤ M ∧ j < lineState n M' (q M') then 1 else 0)
  | 0, M', j => by
    by_cases h : M' = 0
    · subst h
      simp [chainWeight, startVec, rowVec]
    · simp [chainWeight, startVec, rowVec, h]
  | M + 1, M', j => by
    simp only [chainWeight, segmentVec, Prod.snd_add, Prod.fst_add, Pi.add_apply, Pi.neg_apply,
      rows_chainWeight n q M M' j, rowVec]
    by_cases h : M' = M + 1
    · subst h
      simp
    · by_cases h' : M' ≤ M
      · simp [h', h, Nat.le_succ_of_le h']
      · simp [h', h, (show ¬ M' ≤ M + 1 by omega)]

/-- The degree of a chain is `-1`. -/
theorem degree_chainWeight (n : ℕ) (q : ℕ → ℕ) : ∀ M, (chainWeight n M q).2.2 = -1
  | 0 => rfl
  | M + 1 => by simp [chainWeight, segmentVec, degree_chainWeight n q M]

/-- The counts on the lines of the region of the rotated triangle with the source `K` and the
sink `J`. -/
structure IsChainState (n K J : ℕ) (S : ℕ → ℕ) : Prop where
  /-- The count leaves out the last point of the line. -/
  le_self : ∀ M, M ≤ n → M ≤ K → S M ≤ M
  /-- The lines without points on the left. -/
  eq_zero_iff : ∀ M, M ≤ n → ((M ≤ K ∧ S M = 0) ↔ M ≤ J)
  /-- The count grows once it is positive. -/
  succ : ∀ M, M < n → M + 1 ≤ K → S (M + 1) = 0 ∨ S M + 1 ≤ S (M + 1)
  /-- The count on the last line. -/
  last : ∀ j, j ≤ n → ((n ≤ K ∧ S n ≤ j) ↔ 2 * n ≤ K + j)

/-- The points right of a chain up to the line `K`, turned by the rotation. -/
def turnedRegion (n K : ℕ) (S : ℕ → ℕ) (p : Point n) : Prop :=
  n - p.1.1 + p.1.2 ≤ K ∧ S (n - p.1.1 + p.1.2) ≤ n - p.1.1

/-- The exponent of the turned region of a chain, in the coordinates of the chain. -/
def turnedExponent (n K : ℕ) (S : ℕ → ℕ) (p : Point n) : ℤ :=
  (if p.1.1 ≤ K ∧ S p.1.1 ≤ p.1.2 then (n : ℤ) else 0) + p.1.1 - n -
    if n ≤ K then (p.1.2 : ℤ) else 0

/-- A rotated point is in the region exactly when it is right of the chain. -/
theorem turnedRegion_rotate (K : ℕ) (S : ℕ → ℕ) (p : Point n) :
    turnedRegion n K S (rotate n p) ↔ p.1.1 ≤ K ∧ S p.1.1 ≤ p.1.2 := by
  obtain ⟨⟨M, j⟩, h1, h2⟩ := p
  dsimp only [turnedRegion, rotate]
  rw [show n - (n - j) + (M - j) = M by omega, show n - (n - j) = j by omega]

/-- The exponent of the region is that of the chain. -/
theorem regionExponent_turnedRegion (K : ℕ) (S : ℕ → ℕ) :
    regionExponent n K (turnedRegion n K S) ∘ rotate n = turnedExponent n K S := by
  funext p
  simp only [Function.comp_apply, regionExponent, turnedExponent, turnedRegion_rotate]
  obtain ⟨⟨M, j⟩, h1, h2⟩ := p
  simp only [rotate]
  rw [Nat.cast_sub (by omega : j ≤ n), Nat.cast_sub h1]
  split_ifs <;> ring

/-- The exponent depends on the chain up to the last line only. -/
theorem turnedExponent_congr {K : ℕ} {S S' : ℕ → ℕ} (h : ∀ M, M ≤ n → M ≤ K → S M = S' M) :
    turnedExponent n K S = turnedExponent n K S' := by
  funext ⟨⟨M, j⟩, h1, h2⟩
  simp only [turnedExponent]
  by_cases hK : M ≤ K
  · rw [h M h2 hK]
  · simp [hK]

/-- The turned exponents determine the counts. -/
theorem eq_of_turnedExponent_eq (hn : 0 < n) {K : ℕ} {S S' : ℕ → ℕ}
    (h : turnedExponent n K S = turnedExponent n K S') {M : ℕ} (hM : M ≤ n) (hK : M ≤ K)
    (hS : S M ≤ M) (hS' : S' M ≤ M) : S M = S' M := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := congrFun h ⟨(M, S M), hS, hM⟩
    simp [turnedExponent, hK, Nat.not_le.2 hlt] at this
    omega
  · have := congrFun h ⟨(M, S' M), hS', hM⟩
    simp [turnedExponent, hK, Nat.not_le.2 hlt] at this
    omega

/-- A chain gives a region. -/
theorem isRegion_turnedRegion {K J : ℕ} {S : ℕ → ℕ} (h : IsChainState n K J S) :
    IsRegion n K J (turnedRegion n K S) := by
  obtain ⟨hle, hzero, hsucc, hlast⟩ := h
  refine ⟨fun M j h h' hm => ?_, fun M j h h' hm => ?_, fun M h => ?_, fun M h => ?_, fun j h => ?_⟩
  all_goals simp only [turnedRegion] at *
  · obtain ⟨hmK, hS⟩ := hm
    rw [show n - M + j = n - (M + 1) + j + 1 by omega] at hmK hS
    rcases hsucc (n - (M + 1) + j) (by omega) hmK with h0 | h0
    · refine ⟨by omega, ?_⟩
      have h3 := (hzero (n - (M + 1) + j + 1) (by omega)).1 ⟨hmK, h0⟩
      have h4 := (hzero (n - (M + 1) + j) (by omega)).2 (by omega)
      omega
    · exact ⟨by omega, by omega⟩
  · rw [show n - (M + 1) + (j + 1) = n - M + j by omega] at hm
    exact ⟨hm.1, by omega⟩
  · simp only [Nat.add_zero]
    constructor
    · intro h'
      omega
    · intro h'
      exact ⟨by omega, hle _ (by omega) (by omega)⟩
  · rw [show n - M + M = n by omega, hlast _ (by omega)]
    omega
  · rw [show n - n + j = j by omega, Nat.sub_self, Nat.le_zero, hzero j h.1]

/-- **Every region of the rotated triangle is turned from a count on the lines.** -/
theorem exists_chainState {K J : ℕ} {χ : Point n → Prop} (hχ : IsRegion n K J χ) :
    ∃ S, IsChainState n K J S ∧ χ = turnedRegion n K S ∧
      ∀ M, M ≤ n → S M ≤ M ∧ (K < M → S M = M) := by
  classical
  let σ : ℕ → ℕ → Prop := fun M j => ∃ h : j ≤ M ∧ M ≤ n, χ (rotate n ⟨(M, j), h⟩)
  have hsucc : ∀ M j, M + 1 ≤ n → σ (M + 1) (j + 1) → σ M j := by
    rintro M j hM ⟨h, hm⟩
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have e : rotate n ⟨(M + 1, j + 1), h⟩ = ⟨(n - (j + 1), M - j), by omega, by omega⟩ :=
      Subtype.ext (Prod.ext rfl (Nat.succ_sub_succ M j))
    rw [e] at hm
    have := hχ.succ_mem _ _ _ ⟨by omega, by omega⟩ hm
    convert this using 1
    exact Subtype.ext (Prod.ext (by simp [rotate]; omega) rfl)
  have hup : ∀ M j, j + 1 ≤ M → M ≤ n → σ M j → σ M (j + 1) := by
    rintro M j hj hM ⟨h, hm⟩
    refine ⟨⟨hj, hM⟩, ?_⟩
    have e : rotate n ⟨(M, j), h⟩ = ⟨(n - (j + 1) + 1, M - (j + 1) + 1), by omega, by omega⟩ :=
      Subtype.ext (Prod.ext (by simp [rotate]; omega) (by simp [rotate]; omega))
    rw [e] at hm
    exact hχ.pred_mem _ _ _ (rotate n ⟨(M, j + 1), hj, hM⟩).2 hm
  have hdiag : ∀ M, M ≤ n → (σ M M ↔ M ≤ K) := by
    intro M hM
    have hl := hχ.left_iff (n - M) ⟨by omega, by omega⟩
    constructor
    · rintro ⟨h, hm⟩
      have e : rotate n ⟨(M, M), h⟩ = ⟨(n - M, 0), by omega, by omega⟩ :=
        Subtype.ext (Prod.ext rfl (Nat.sub_self M))
      rw [e, hl] at hm
      omega
    · intro hK
      refine ⟨⟨le_rfl, hM⟩, ?_⟩
      convert hl.2 (by omega) using 1
      exact Subtype.ext (Prod.ext rfl (Nat.sub_self M))
  have hleK : ∀ M j, σ M j → M ≤ K := by
    intro M j hm
    have hjM := hm.1
    have key : ∀ d, j + d ≤ M → σ M (j + d) := by
      intro d
      induction d with
      | zero => exact fun _ => hm
      | succ d ih => exact fun hd => hup M (j + d) hd hjM.2 (ih (by omega))
    have := key (M - j) (by omega)
    rw [show j + (M - j) = M by omega] at this
    exact (hdiag M hjM.2).1 this
  have hex : ∀ M, ∃ j, M ≤ j ∨ σ M j := fun M => ⟨M, Or.inl le_rfl⟩
  let S : ℕ → ℕ := fun M => Nat.find (hex M)
  have hS : ∀ M, S M ≤ M := fun M => Nat.find_le (Or.inl le_rfl)
  have hmem : ∀ M j, j ≤ M → M ≤ n → (σ M j ↔ M ≤ K ∧ S M ≤ j) := by
    intro M j hj hM
    constructor
    · exact fun hm => ⟨hleK M j hm, Nat.find_le (Or.inr hm)⟩
    · rintro ⟨hK, hSj⟩
      have h0 : σ M (S M) := by
        rcases Nat.find_spec (hex M) with h | h
        · have h' : M ≤ S M := h
          rw [le_antisymm (hS M) h']
          exact (hdiag M hM).2 hK
        · exact h
      obtain ⟨d, rfl⟩ : ∃ d, j = S M + d := ⟨j - S M, by omega⟩
      clear hSj
      induction d with
      | zero => exact h0
      | succ d ih => exact hup M (S M + d) hj hM (ih (by omega))
  refine ⟨S, ⟨fun M _ _ => hS M, fun M hM => ?_, fun M hM hK => ?_, fun j hj => ?_⟩, ?_,
    fun M hM => ⟨hS M, fun hK => ?_⟩⟩
  · have := hmem M 0 (Nat.zero_le M) hM
    rw [Nat.le_zero] at this
    rw [← this]
    have hr := hχ.right_iff M ⟨hM, le_rfl⟩
    constructor
    · rintro ⟨h, hm⟩
      exact hr.1 hm
    · exact fun h => ⟨⟨Nat.zero_le M, hM⟩, hr.2 h⟩
  · rcases Nat.eq_zero_or_pos (S (M + 1)) with h0 | h0
    · exact Or.inl h0
    · obtain ⟨t, ht⟩ : ∃ t, S (M + 1) = t + 1 := ⟨S (M + 1) - 1, by omega⟩
      have hle := hS (M + 1)
      have := hsucc M t (by omega) ((hmem (M + 1) (t + 1) (by omega) hM).2 ⟨hK, by omega⟩)
      have := ((hmem M t (by omega) (by omega)).1 this).2
      exact Or.inr (by omega)
  · have hb := hχ.bottom_iff (n - j) ⟨le_rfl, by omega⟩
    rw [← hmem n j hj le_rfl]
    constructor
    · rintro ⟨h, hm⟩
      have := hb.1 hm
      omega
    · exact fun h => ⟨⟨hj, le_rfl⟩, hb.2 (by omega)⟩
  · funext p
    have hp := rotate_rotate_rotate n p
    have hq := hmem _ _ (rotate n (rotate n p)).2.1 (rotate n (rotate n p)).2.2
    refine propext ?_
    rw [← hp, turnedRegion_rotate, ← hq]
    exact ⟨fun h => ⟨_, h⟩, fun ⟨_, h⟩ => h⟩
  · by_contra hne
    have hlt : S M < M := lt_of_le_of_ne (hS M) hne
    rcases Nat.find_spec (hex M) with h | h
    · have h' : M ≤ S M := h
      omega
    · exact absurd (hleK M _ h) (by omega)

/-- Composition with the rotation is injective. -/
theorem comp_rotate_injective :
    Function.Injective fun v : Point n → ℤ => v ∘ rotate n := fun v v' h => funext fun p => by
  rw [← rotate_rotate_rotate n p]
  exact congrFun h (rotate n (rotate n p))

/-- A sequence of counts is that of a chain. -/
theorem exists_chain_of_state {M₀ r : ℕ} {S : ℕ → ℕ} (hr : r < n) (hM₀ : M₀ ≤ n)
    (hle : ∀ N, N ≤ M₀ → S N ≤ N) (hzero : ∀ N, N ≤ M₀ → (S N = 0 ↔ N + r < n))
    (hsucc : ∀ N, N < M₀ → S (N + 1) = 0 ∨ S N + 1 ≤ S (N + 1)) :
    ∃ q ∈ chains n M₀ (chainPosition n r M₀ (S M₀)) r,
      ∀ N, N ≤ M₀ → lineState n N (q N) = S N := by
  let q : ℕ → ℕ := fun N => chainPosition n r N (S N)
  have hseg : ∀ N, N < M₀ → IsSegment n N (q (N + 1)) (q N) := by
    intro N hN
    have := hle N hN.le
    have := hle (N + 1) hN
    have := hzero N hN.le
    have := hzero (N + 1) hN
    have := hsucc N hN
    simp only [q, chainPosition, IsSegment]
    split_ifs <;> omega
  obtain ⟨q', hq', heq⟩ := exists_mem_chains n M₀ q hseg
  have h0 : q 0 = r := by simp [q, chainPosition, hr]
  rw [h0] at hq'
  refine ⟨q', hq', fun N hN => ?_⟩
  have := hle N hN
  have := hzero N hN
  rw [heq N hN]
  simp only [q, chainPosition, lineState]
  split_ifs <;> omega

/-- Two chains with the same counts coincide. -/
theorem chain_ext {M s I : ℕ} {q q' : ℕ → ℕ} (hI : I < n) (hq : q ∈ chains n M s I)
    (hq' : q' ∈ chains n M s I)
    (h : ∀ N, N ≤ M → lineState n N (q N) = lineState n N (q' N)) : q = q' := by
  funext N
  by_cases hN : N ≤ M
  · rw [(lineState_chain hq hI N hN).2.2, (lineState_chain hq' hI N hN).2.2, h N hN]
  · rw [eq_source_of_mem_chains n M s I q hq N (by omega),
      eq_source_of_mem_chains n M s I q' hq' N (by omega)]

/-- **The chains of the inverse of the top block give the paths of the rotated triangle.** -/
theorem inverse_exponents_perm {I r : ℕ} (hI : I < n) (hr : r < n) :
    ((chains n n I r).map fun q => onPoints n (pathExponent n (chainWeight n n q))).Perm
      ((pathExponents n (2 * n - 1 - I) (n - 1 - r)).map (· ∘ rotate n)) := by
  have hn : 0 < n := by omega
  have hexp : ∀ q ∈ chains n n I r, onPoints n (pathExponent n (chainWeight n n q)) =
      turnedExponent n (2 * n - 1 - I) fun M => lineState n M (q M) := by
    intro q hq
    funext ⟨⟨M, j⟩, h1, h2⟩
    have h0 := ((lineState_chain hq hr) 0 (Nat.zero_le n)).1
    simp only [onPoints_apply, pathExponent, AddMonoidHom.mk'_apply, rows_chainWeight,
      degree_chainWeight, turnedExponent]
    rw [if_pos (show n ≤ 2 * n - 1 - I by omega)]
    simp only [show M ≤ 2 * n - 1 - I by omega, h2, Nat.zero_le, true_and,
      show ¬ 0 < lineState n 0 (q 0) by omega, if_false]
    split_ifs <;> omega
  refine (List.perm_ext_iff_of_nodup ?_ ?_).2 fun v => ?_
  · refine List.Nodup.map_on (fun q hq q' hq' h => ?_) (nodup_chains n n I r)
    rw [hexp q hq, hexp q' hq'] at h
    exact chain_ext hr hq hq' fun N hN => eq_of_turnedExponent_eq hn h hN (by omega)
      (lineState_chain hq hr N hN).1 (lineState_chain hq' hr N hN).1
  · exact List.Nodup.map comp_rotate_injective (nodup_pathExponents hn (by omega) (by omega))
  · simp only [List.mem_map, mem_pathExponents_iff hn (show 2 * n - 1 - I < 2 * n by omega)
      (show n - 1 - r < n by omega)]
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨_, ⟨_, isRegion_turnedRegion (K := 2 * n - 1 - I) (S := fun M => lineState n M (q M))
        ⟨fun M hM _ => (lineState_chain hq hr M hM).1, fun M hM => ?_,
          fun M hM _ => succ_lineState_chain hq hr hM, fun j hj => ?_⟩, rfl⟩, ?_⟩
      · have := (lineState_chain hq hr M hM).2.1
        omega
      · have := (eq_and_isSegment_of_mem_chains n n I r q hq).2.1
        have := (lineState_chain hq hr n le_rfl).1
        simp only [lineState] at *
        omega
      · rw [regionExponent_turnedRegion, hexp q hq]
    · rintro ⟨v, ⟨χ, hχ, rfl⟩, rfl⟩
      obtain ⟨S, ⟨-, hzero, hsucc, hlast⟩, rfl, hS⟩ := exists_chainState hχ
      obtain ⟨q, hq, hqS⟩ := exists_chain_of_state (M₀ := n) hr le_rfl (fun N hN => (hS N hN).1)
        (fun N hN => by have := hzero N hN; omega) fun N hN => hsucc N hN (by omega)
      have htop : chainPosition n r n (S n) = I := by
        have h1 := (hlast (S n) (hS n le_rfl).1).1 ⟨by omega, le_rfl⟩
        have h2 := (hlast (I + 1) (by omega)).2 (by omega)
        simp only [chainPosition]
        split_ifs <;> omega
      rw [htop] at hq
      refine ⟨q, hq, ?_⟩
      rw [hexp q hq, regionExponent_turnedRegion]
      exact turnedExponent_congr fun M hM _ => hqS M hM

/-- **A chain after the entering steps of a bottom source gives the paths of the rotated
triangle.** -/
theorem turn_exponents_perm {m r : ℕ} (hm : m < n) (hr : r < n) :
    ((chains n (m + 1) (n - 1) r).map fun q => onPoints n
        (pathExponent n (pathWeight n (m + 1) (entryPath (n + m)) + chainWeight n (m + 1) q))).Perm
      ((pathExponents n m (n - 1 - r)).map (· ∘ rotate n)) := by
  have hn : 0 < n := by omega
  have hexp : ∀ q ∈ chains n (m + 1) (n - 1) r, onPoints n
      (pathExponent n (pathWeight n (m + 1) (entryPath (n + m)) + chainWeight n (m + 1) q)) =
        turnedExponent n m fun M => lineState n M (q M) := by
    intro q hq
    funext ⟨⟨M, j⟩, h1, h2⟩
    have h0 := ((lineState_chain hq hr) 0 (Nat.zero_le _)).1
    have hqm := (eq_and_isSegment_of_mem_chains n (m + 1) (n - 1) r q hq).2.1
    have he : ∀ N, lineState n N (entryPath (n + m) N) = if N ≤ m then N + 1 else
        min (N + 1) (n + m - N + N + 1 - n) := by
      intro N
      simp only [entryPath, lineState]
      split_ifs <;> omega
    simp only [onPoints_apply, pathExponent, AddMonoidHom.mk'_apply, Prod.snd_add, Prod.fst_add,
      Pi.add_apply, rows_chainWeight, degree_chainWeight, rows_pathWeight, degree_pathWeight, he,
      turnedExponent]
    rw [if_neg (show ¬ n ≤ m by omega)]
    by_cases hM : M = m + 1
    · subst hM
      simp only [hqm, show ¬ m + 1 ≤ m by omega, Nat.zero_le, if_false, if_true, false_and,
        le_refl, true_and, show ¬ 0 < lineState n 0 (q 0) by omega, Nat.zero_lt_succ,
        show lineState n (m + 1) (n - 1) = m + 1 by simp only [lineState]; omega,
        show min (m + 1 + 1) (n + m - (m + 1) + (m + 1) + 1 - n) = m + 1 by omega]
      push_cast
      ring
    · by_cases hM' : M ≤ m
      · simp only [hM', show M ≤ m + 1 by omega, Nat.zero_le, if_true, if_false, true_and,
          show j < M + 1 by omega, show ¬ 0 < lineState n 0 (q 0) by omega, Nat.zero_lt_succ]
        split_ifs <;> omega
      · simp only [hM', show ¬ M ≤ m + 1 by omega, Nat.zero_le, if_true, if_false, false_and,
          true_and, show ¬ 0 < lineState n 0 (q 0) by omega, Nat.zero_lt_succ]
        push_cast
        ring
  refine (List.perm_ext_iff_of_nodup ?_ ?_).2 fun v => ?_
  · refine List.Nodup.map_on (fun q hq q' hq' h => ?_) (nodup_chains n _ _ r)
    rw [hexp q hq, hexp q' hq'] at h
    refine chain_ext hr hq hq' fun N hN => ?_
    by_cases hN' : N ≤ m
    · exact eq_of_turnedExponent_eq hn h (by omega) hN'
        (lineState_chain hq hr N hN).1 (lineState_chain hq' hr N hN).1
    · obtain rfl : N = m + 1 := by omega
      rw [(eq_and_isSegment_of_mem_chains n _ _ r q hq).2.1,
        (eq_and_isSegment_of_mem_chains n _ _ r q' hq').2.1]
  · exact List.Nodup.map comp_rotate_injective (nodup_pathExponents hn (by omega) (by omega))
  · simp only [List.mem_map, mem_pathExponents_iff hn (show m < 2 * n by omega)
      (show n - 1 - r < n by omega)]
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hqm := (eq_and_isSegment_of_mem_chains n (m + 1) (n - 1) r q hq).2.1
      have htop : n ≤ m + 1 + r := by
        have := position_of_mem_chains hq hr (m + 1) le_rfl
        omega
      refine ⟨_, ⟨_, isRegion_turnedRegion (K := m) (S := fun M => lineState n M (q M))
        ⟨fun M _ hM => (lineState_chain hq hr M (by omega)).1, fun M _ => ?_,
          fun M _ hM => succ_lineState_chain hq hr (by omega), fun j hj => ?_⟩, rfl⟩, ?_⟩
      · by_cases hM : M ≤ m
        · have := (lineState_chain hq hr M (by omega)).2.1
          omega
        · omega
      · omega
      · rw [regionExponent_turnedRegion, hexp q hq]
    · rintro ⟨v, ⟨χ, hχ, rfl⟩, rfl⟩
      obtain ⟨S, ⟨-, hzero, hsucc, -⟩, rfl, hS⟩ := exists_chainState hχ
      have htop : n ≤ m + 1 + r := by
        by_contra h
        have := (hzero (m + 1) (by omega)).2 (by omega)
        omega
      have hSm : S (m + 1) = m + 1 := (hS (m + 1) (by omega)).2 (by omega)
      obtain ⟨q, hq, hqS⟩ := exists_chain_of_state (S := S) (M₀ := m + 1) hr (by omega)
        (fun N hN => (hS N (by omega)).1)
        (fun N hN => by
          by_cases hN' : N ≤ m
          · have := hzero N (by omega)
            omega
          · obtain rfl : N = m + 1 := by omega
            omega)
        (fun N hN => by
          by_cases hN' : N + 1 ≤ m
          · exact hsucc N (by omega) hN'
          · obtain rfl : N = m := by omega
            have := (hS N (by omega)).1
            omega)
      have hpos : chainPosition n r (m + 1) (S (m + 1)) = n - 1 := by
        rw [hSm]
        simp only [chainPosition]
        split_ifs <;> omega
      rw [hpos] at hq
      refine ⟨q, hq, ?_⟩
      rw [hexp q hq, regionExponent_turnedRegion]
      exact turnedExponent_congr fun M _ hM => hqS M (by omega)

end SLnTriangle
