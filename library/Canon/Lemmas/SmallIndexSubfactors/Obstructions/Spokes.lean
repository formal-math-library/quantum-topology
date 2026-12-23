import Canon.Lemmas.SmallIndexSubfactors.Obstructions.Stability.Popa
import Mathlib.Tactic

/-!
# Quadruple points with one short arm at index five

Let both principal graphs at index five be stable at the first branch depth `n`, which is a
quadruple point with one univalent branch in the first graph. By Popa's stability both other
branches are finite paths, so the weight of the branch point divides into four ratios of
consecutive chain weights, and only two arm patterns remain: `n = 4` with branches of weight `4`,
and `n = 6` with branches of weights `10` and `11`. These are the weeds with a stable quadruple
point and one short arm.

## Main results

* `SmallIndexSubfactors.exists_arm`: above stable depths a branch is a finite path.
* `SmallIndexSubfactors.weights_of_stable_arms`: the two patterns, on one graph.
* `SmallIndexSubfactors.stable_pair_ends`: a stable pair stays stable and ends.
-/

open GapArithmetic LambdaLattice Subfactor.Gap

namespace SmallIndexSubfactors

/-- Above depths that are all stable, a branch with a single parent is a finite path: the weights
of parent and branch are consecutive chain weights times the weight at the end of the path. -/
theorem exists_arm {V : Type*} {G : WGraph V} {d : ℝ} (h : G.IsGraded d) {n N : ℕ}
    (hs : ∀ l, n ≤ l → IsStableDepth G l) (hN : ∀ v, G.depth v < N) {v u : V} {k : ℕ}
    (hnk : n ≤ k + 1) (hu : G.depth u = k) (hv : G.depth v = k + 1) (huv : G.adj u v = 1)
    (hone : ∀ z, G.depth z = k → G.adj z v ≠ 0 → z = u) :
    ∃ l e, 1 ≤ e ∧ G.wt u = cheb d (l + 1) * e ∧ G.wt v = cheb d l * e := by
  classical
  induction i : N - k using Nat.strong_induction_on generalizing k u v with
  | _ i ih =>
    subst i
    have hsum : ∑ z ∈ G.level k, (G.adj v z : ℝ) * G.wt z = G.wt u := by
      rw [Finset.sum_eq_single_of_mem u (h.mem_level.2 hu)]
      · rw [h.adj_comm, huv, Nat.cast_one, one_mul]
      · intro z hz hzu
        by_contra h0
        refine hzu (hone z (h.mem_level.1 hz) fun h1 => h0 ?_)
        rw [h.adj_comm, h1, Nat.cast_zero, zero_mul]
    have heq := h.up_add_sum_level hv
    rw [hsum] at heq
    by_cases hup : ∀ y, G.depth y = G.depth v + 1 → G.adj v y = 0
    · refine ⟨0, G.wt v, h.one_le_wt v, ?_, by rw [cheb_zero, one_mul]⟩
      rw [(h.up_eq_zero_iff v).2 hup] at heq
      rw [zero_add, cheb_one]
      linarith
    push Not at hup
    obtain ⟨w, hw, hvw⟩ := hup
    rw [hv] at hw
    have hst := hs (k + 1) hnk
    have hadj := (hst v v w w hv hv hw hw hvw hvw).2
    have hwN := hN w
    obtain ⟨l, e, he, hlv, hlw⟩ := ih (N - (k + 1)) (by omega) (by omega) hv hw hadj
      (fun z hz hzw => (hst z v w w hz hv hw hw hzw hvw).1.2 rfl) rfl
    have hupv : G.up v = G.wt w := by
      rw [WGraph.up, hv, Finset.sum_eq_single_of_mem w (h.mem_level.2 hw),
        hadj, Nat.cast_one, one_mul]
      intro y hy hyw
      by_contra h0
      have hy0 : G.adj v y ≠ 0 := fun h1 => h0 (by rw [h1, Nat.cast_zero, zero_mul])
      exact hyw ((hst v v y w hv hv (h.mem_level.1 hy) hw hy0 hvw).1.1 rfl)
    refine ⟨l + 1, e, he, ?_, hlv⟩
    rw [hupv, hlw, hlv] at heq
    rw [cheb_add_two]
    linarith

/-- At `√5` the ratios `√5 cheb k / cheb (k + 1)` increase and stay below `(5 - √5) / 2`. -/
theorem sqrt_five_ratio_bounds (k : ℕ) :
    0 < cheb √5 k ∧ 0 < cheb √5 (k + 1) ∧
      √5 * cheb √5 k / cheb √5 (k + 1) < √5 * cheb √5 (k + 1) / cheb √5 (k + 2) ∧
      √5 * cheb √5 k / cheb √5 (k + 1) < (5 - √5) / 2 := by
  have h5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hlo : (2.236 : ℝ) < √5 := by nlinarith [Real.sqrt_nonneg 5]
  have hhi : √5 < 2.2361 := by nlinarith [Real.sqrt_nonneg 5]
  have key : ∀ j, 0 < cheb √5 j ∧ 2 * cheb √5 j < (√5 - 1) * cheb √5 (j + 1) ∧
      cheb √5 (j + 1) ^ 2 - cheb √5 j * cheb √5 (j + 2) = 1 := by
    intro j
    induction j with
    | zero =>
      rw [cheb_zero, cheb_one, cheb_two]
      refine ⟨one_pos, by nlinarith, by nlinarith⟩
    | succ j ih =>
      obtain ⟨h0, h1, h2⟩ := ih
      have hpos : 0 < cheb √5 (j + 1) := by
        by_contra hle
        nlinarith [not_lt.1 hle]
      rw [show j + 1 + 2 = j + 1 + 1 + 1 by rfl, show j + 1 + 1 = j + 2 by rfl,
        show j + 2 + 1 = j + 1 + 2 by rfl, cheb_add_two √5 (j + 1),
        show j + 1 + 1 = j + 2 by rfl]
      refine ⟨hpos, ?_, ?_⟩
      · rw [cheb_add_two]
        nlinarith
      · rw [cheb_add_two] at h2 ⊢
        linear_combination h2
  obtain ⟨h0, h1, h2⟩ := key k
  obtain ⟨h0', -, -⟩ := key (k + 1)
  obtain ⟨h0'', -, -⟩ := key (k + 2)
  refine ⟨h0, h0', ?_, ?_⟩
  · rw [div_lt_div_iff₀ h0' h0'']
    nlinarith
  · rw [div_lt_iff₀ h0']
    nlinarith [mul_lt_mul_of_pos_left h1 (show (0 : ℝ) < √5 by linarith)]

/-- The solutions of `r i + r a + r b = 4` for the ratios `r k = √5 cheb k / cheb (k + 1)`. -/
theorem sqrt_five_ratio_sum {r : ℕ → ℝ} (hr : ∀ k, r k = √5 * cheb √5 k / cheb √5 (k + 1))
    {i a b : ℕ} (h : r i + r a + r b = 4) :
    (i = 2 ∧ a = 2 ∧ b = 2) ∨ (i = 1 ∧ a = 4 ∧ b = 4) ∨ (i = 4 ∧ a = 1 ∧ b = 4) ∨
      (i = 4 ∧ a = 4 ∧ b = 1) := by
  have h5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hlo : (2.236 : ℝ) < √5 := by nlinarith [Real.sqrt_nonneg 5]
  have hhi : √5 < 2.2361 := by nlinarith [Real.sqrt_nonneg 5]
  have hmono : StrictMono r :=
    strictMono_nat_of_lt_succ fun k => by rw [hr, hr]; exact (sqrt_five_ratio_bounds k).2.2.1
  have hlim : ∀ k, r k < (5 - √5) / 2 := fun k => by
    rw [hr]; exact (sqrt_five_ratio_bounds k).2.2.2
  have e2 : cheb √5 2 = 4 := by rw [cheb_two]; nlinarith
  have e3 : cheb √5 3 = 3 * √5 := by rw [cheb_add_two, e2, cheb_one]; ring
  have e4 : cheb √5 4 = 11 := by rw [cheb_add_two, e3, e2]; linear_combination 3 * h5
  have e5 : cheb √5 5 = 8 * √5 := by rw [cheb_add_two, e4, e3]; ring
  have r0 : r 0 = 1 := by rw [hr, cheb_zero, cheb_one, mul_one, div_self (by linarith)]
  have r1 : r 1 = 5 / 4 := by rw [hr, cheb_one, e2, h5]
  have r2 : r 2 = 4 / 3 := by rw [hr, e2, e3]; field_simp
  have r3 : r 3 = 15 / 11 := by rw [hr, e3, e4]; linear_combination (3 / 11) * h5
  have r4 : r 4 = 11 / 8 := by rw [hr, e4, e5]; field_simp
  -- an arm of two vertices leaves two of five
  have two : ∀ x y, r x + r y = 11 / 4 → x = 4 ∧ y = 4 := by
    intro x y hxy
    have hx : 4 ≤ x := by
      by_contra hlt
      linarith [hmono.monotone (show x ≤ 3 by omega), hlim y]
    have hy : 4 ≤ y := by
      by_contra hlt
      linarith [hmono.monotone (show y ≤ 3 by omega), hlim x]
    refine ⟨hmono.injective ?_, hmono.injective ?_⟩
    · linarith [hmono.monotone hx, hmono.monotone hy]
    · linarith [hmono.monotone hx, hmono.monotone hy]
  have pos : ∀ x y z, r x + r y + r z = 4 → x ≠ 0 := by
    rintro x y z hxyz rfl
    linarith [hlim y, hlim z]
  have hi := pos i a b h
  have ha := pos a i b (by linarith)
  have hb := pos b i a (by linarith)
  by_cases hi1 : i = 1
  · subst hi1
    obtain ⟨rfl, rfl⟩ := two a b (by linarith)
    exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  by_cases ha1 : a = 1
  · subst ha1
    obtain ⟨rfl, rfl⟩ := two i b (by linarith)
    exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  by_cases hb1 : b = 1
  · subst hb1
    obtain ⟨rfl, rfl⟩ := two i a (by linarith)
    exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
  have hi2 := hmono.monotone (show 2 ≤ i by omega)
  have ha2 := hmono.monotone (show 2 ≤ a by omega)
  have hb2 := hmono.monotone (show 2 ≤ b by omega)
  exact Or.inl ⟨hmono.injective (by linarith), hmono.injective (by linarith),
    hmono.injective (by linarith)⟩

/-- **Stable quadruple points with one short arm, on a graph.** In a graded graph of eigenvalue
`√5` that ends and is stable from the depth `n ≥ 2` of a quadruple point on, let `B` be a univalent
vertex of depth `n` and `P`, `Q` the others. Then `n = 4` and `P`, `Q` have weight `4`, or `n = 6`
and they have weights `10` and `11`. -/
theorem weights_of_stable_arms {V : Type*} {G : WGraph V} (g : G.IsGraded √5) {n N : ℕ}
    (hn : 2 ≤ n) (hall : ∀ l, n ≤ l → IsStableDepth G l) (hN : ∀ v, G.depth v < N)
    {c : ℕ → V} (hc : G.IsChainOf n c) {B P Q : V} (hBP : B ≠ P) (hBQ : B ≠ Q) (hPQ : P ≠ Q)
    (hlev : ∀ w, G.depth w = n ↔ w = B ∨ w = P ∨ w = Q)
    (hdown : ∀ w, G.depth w = n → G.adj (c (n - 1)) w = 1)
    (hB : ∀ y, G.depth y = n + 1 → G.adj B y = 0) :
    (n = 4 ∧ G.wt P = 4 ∧ G.wt Q = 4) ∨
      (n = 6 ∧ ((G.wt P = 10 ∧ G.wt Q = 11) ∨ (G.wt P = 11 ∧ G.wt Q = 10))) := by
  classical
  have h5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hlo : (2.236 : ℝ) < √5 := by nlinarith [Real.sqrt_nonneg 5]
  have hBd := (hlev B).2 (Or.inl rfl)
  have hPd := (hlev P).2 (Or.inr (Or.inl rfl))
  have hQd := (hlev Q).2 (Or.inr (Or.inr rfl))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega] at hdown
  have harm : ∀ w, G.depth w = m + 2 → ∃ l e, 1 ≤ e ∧
      cheb √5 (m + 1) = cheb √5 (l + 1) * e ∧ G.wt w = cheb √5 l * e := by
    intro w hw
    have := exists_arm g hall hN (by omega) (hc.1 (m + 1) (by omega)).1 hw
      (hdown w hw) fun z hz _ => (hc.1 (m + 1) (by omega)).2 z hz
    rwa [g.wt_chain_eq_cheb hc (m + 1) (by omega)] at this
  -- the equations at `B` and at the branch point
  have hBe := g.up_add_sum_level (hBd : G.depth B = m + 1 + 1)
  rw [(g.up_eq_zero_iff B).2 fun y hy => hB y (by omega),
    g.level_eq_of_isChainOf hc (by omega : m + 1 < m + 2), Finset.sum_singleton, g.adj_comm,
    hdown B hBd, Nat.cast_one, one_mul, zero_add, g.wt_chain_eq_cheb hc (m + 1) (by omega)] at hBe
  have htop := g.up_chain_top hc
  have hlevel : G.level (m + 1 + 1) = {B, P, Q} := by
    ext w
    rw [g.mem_level, show m + 1 + 1 = m + 2 by rfl, hlev]
    simp
  rw [WGraph.up, (hc.1 (m + 1) (by omega)).1, hlevel,
    Finset.sum_insert (by simp [hBP, hBQ]), Finset.sum_insert (by simp [hPQ]),
    Finset.sum_singleton, hdown B hBd, hdown P hPd, hdown Q hQd,
    g.wt_chain_eq_cheb hc (m + 1) (by omega), g.wt_chain_eq_cheb hc m (by omega)] at htop
  simp only [Nat.cast_one, one_mul] at htop
  obtain ⟨a, e, he, hea, hwP⟩ := harm P hPd
  obtain ⟨b, f, hf, hfb, hwQ⟩ := harm Q hQd
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℝ, ∀ k, r k = √5 * cheb √5 k / cheb √5 (k + 1) := ⟨_, fun _ => rfl⟩
  have hmul : ∀ k, r k * cheb √5 (k + 1) = √5 * cheb √5 k := fun k => by
    rw [hr, div_mul_cancel₀ _ (sqrt_five_ratio_bounds k).2.1.ne']
  have hPr : √5 * G.wt P = r a * cheb √5 (m + 1) := by
    rw [hwP, hea, ← mul_assoc (r a), hmul]; ring
  have hQr : √5 * G.wt Q = r b * cheb √5 (m + 1) := by
    rw [hwQ, hfb, ← mul_assoc (r b), hmul]; ring
  have hsum : r m + r a + r b = 4 := by
    refine mul_right_cancel₀ (sqrt_five_ratio_bounds m).2.1.ne' ?_
    rw [add_mul, add_mul, hmul, ← hPr, ← hQr]
    linear_combination √5 * htop + hBe + cheb √5 (m + 1) * h5
  have e2 : cheb √5 2 = 4 := by rw [cheb_two]; nlinarith
  have e3 : cheb √5 3 = 3 * √5 := by rw [cheb_add_two, e2, cheb_one]; ring
  have e4 : cheb √5 4 = 11 := by rw [cheb_add_two, e3, e2]; linear_combination 3 * h5
  have e5 : cheb √5 5 = 8 * √5 := by rw [cheb_add_two, e4, e3]; ring
  have h0 : (√5 : ℝ) ≠ 0 := by linarith
  have hone : r 1 * 4 = 5 := by rw [← e2, hmul 1, cheb_one, h5]
  rcases sqrt_five_ratio_sum hr hsum with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩
  · rw [hmul 2, e2] at hPr hQr
    exact Or.inl ⟨rfl, mul_left_cancel₀ h0 hPr, mul_left_cancel₀ h0 hQr⟩
  · rw [e2, e5] at hfb
    have := mul_le_mul_of_nonneg_left hf (show (0 : ℝ) ≤ 8 * √5 by linarith)
    linarith
  · rw [e5] at hPr
    rw [hmul 4, e4] at hQr
    exact Or.inr ⟨rfl, Or.inl ⟨mul_left_cancel₀ h0 (by linear_combination hPr + 2 * √5 * hone),
      mul_left_cancel₀ h0 hQr⟩⟩
  · rw [e5] at hQr
    rw [hmul 4, e4] at hPr
    exact Or.inr ⟨rfl, Or.inr ⟨mul_left_cancel₀ h0 hPr,
      mul_left_cancel₀ h0 (by linear_combination hQr + 2 * √5 * hone)⟩⟩


variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- At index five a pair that is stable at a depth `n ≥ 2` with two vertices is stable from `n`
on, and both graphs end. -/
theorem stable_pair_ends (hst : L.IsStandard) (hd : L.modulus = √5) {n : ℕ} (hn : 2 ≤ n)
    {c : ℕ → L.PrincipalVertex} (hc : L.wgraph.IsChainOf n c) {B P : L.PrincipalVertex}
    (hBP : B ≠ P) (hBd : L.wgraph.depth B = n) (hPd : L.wgraph.depth P = n)
    (h : IsStableDepth L.wgraph n) (h' : IsStableDepth L.dual.wgraph n) :
    L.wgraph.IsGraded √5 ∧ (∀ l, n ≤ l → IsStableDepth L.wgraph l) ∧
      (∀ l, n ≤ l → IsStableDepth L.dual.wgraph l) ∧
      ∃ N, (∀ v, L.wgraph.depth v < N) ∧ ∀ v, L.dual.wgraph.depth v < N := by
  have hlo : (2 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hnot : ¬ L.wgraph.IsChain (n + 1) := fun ⟨e, he⟩ =>
    hBP (((he.1 n (by omega)).2 B hBd).trans ((he.1 n (by omega)).2 P hPd).symm)
  obtain ⟨p, hp, hp1, hroot, hall, -, -⟩ :=
    popa_stability hst (by rw [hd]; exact hlo) hn le_rfl ⟨c, hc⟩ hnot h h'
  have g := L.isGraded_wgraph hst
  have g' := L.dual.isGraded_wgraph (L.dual_isStandard hst)
  rw [L.dual_modulus] at g'
  obtain ⟨N, hN⟩ := exists_bound_depth g hp hp1 hroot (hall n le_rfl).1 (hall n le_rfl).2.1
  obtain ⟨N', hN'⟩ :=
    exists_bound_depth g' hp hp1 hroot (hall n le_rfl).2.2.1 (hall n le_rfl).2.2.2
  rw [hd] at g
  exact ⟨g, fun l hl => (hall l hl).1, fun l hl => (hall l hl).2.2.1, max N N',
    fun v => lt_of_lt_of_le (hN v) (le_max_left N N'),
    fun v => lt_of_lt_of_le (hN' v) (le_max_right N N')⟩

end SmallIndexSubfactors
