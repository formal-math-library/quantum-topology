import Canon.Lemmas.SmallIndexSubfactors.Cyclotomic.OneLeafSpokes
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.QuadrupleSpokeArm
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.Spokes

/-!
# Stable quadruple points with one univalent branch below index five

Let the principal graph of a standard λ-lattice of modulus `d`, `4 < d ^ 2 < 5`, be a chain up to
depth `n ≥ 3` with three vertices there, exactly one of them univalent, and let both graphs be
stable at depth `n`. By Popa's stability the other branches are finite paths, so with
`r k = d cheb k / cheb (k + 1)` the branch point gives `r (n - 2) + r a + r b = d ^ 2 - 1`. As `r`
increases this leaves the sides `1, j, k` with `j ≤ 3`, and a cyclotomic `d ^ 2` only `1, 1, 1`:
the `2221` spoke, which has no vertex deeper than four.

## Main results

* `SmallIndexSubfactors.eq_one_of_oneLeaf_sides`: the arithmetic of the sides.
* `SmallIndexSubfactors.depth_le_of_oneLeaf_spoke`: the spoke is `2221`.
-/

open GapArithmetic LambdaLattice Subfactor.Gap

namespace SmallIndexSubfactors

/-- The ratios `d cheb k / cheb (k + 1)` increase, and their denominators are positive. -/
theorem strictMono_cheb_ratio {d : ℝ} (hd : 2 < d) :
    (∀ k, 0 < cheb d k) ∧ StrictMono fun k => d * cheb d k / cheb d (k + 1) := by
  have hpos : ∀ k, 0 < cheb d k := fun k => (cheb_pos_and_le_succ hd.le k).1
  refine ⟨hpos, strictMono_nat_of_lt_succ fun k => ?_⟩
  have hdet : ∀ j, cheb d (j + 1) ^ 2 - cheb d j * cheb d (j + 2) = 1 := by
    intro j
    induction j with
    | zero => rw [cheb_zero, cheb_one, cheb_two]; ring
    | succ j ih =>
      rw [show j + 1 + 2 = j + 1 + 1 + 1 by rfl, show j + 1 + 1 = j + 2 by rfl,
        show j + 2 + 1 = j + 1 + 2 by rfl, cheb_add_two d (j + 1)]
      rw [cheb_add_two] at ih ⊢
      linear_combination ih
  rw [show k + 1 + 1 = k + 2 by rfl, div_lt_div_iff₀ (hpos _) (hpos _)]
  nlinarith [hdet k]

/-- **The sides of a one-leaf spoke.** For `4 < d ^ 2 < 5` with cyclotomic `d ^ 2`, three sides
of positive length whose ratios sum to `d ^ 2 - 1` all have length one. -/
theorem eq_one_of_oneLeaf_sides {d : ℝ} (hd : 2 < d) (h5 : d ^ 2 < 5)
    (hcyc : ((d ^ 2 : ℝ) : ℂ) ∈ maxCyclotomic ℂ) {r : ℕ → ℝ}
    (hr : ∀ k, r k = d * cheb d k / cheb d (k + 1)) {m a b : ℕ} (hm : 1 ≤ m) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (h : r m + r a + r b = d ^ 2 - 1) : m = 1 ∧ a = 1 ∧ b = 1 := by
  obtain ⟨hpos, hmono'⟩ := strictMono_cheb_ratio hd
  have hmono : StrictMono r := by rwa [funext hr]
  have hd0 : d ≠ 0 := by linarith
  have hmul : ∀ k, r k * cheb d (k + 1) = d * cheb d k := fun k => by
    rw [hr, div_mul_cancel₀ _ (hpos _).ne']
  have c2 := cheb_two d
  have c3 : cheb d 3 = d * (d ^ 2 - 2) := by rw [cheb_add_two, c2, cheb_one]; ring
  have c4 : cheb d 4 = d ^ 4 - 3 * d ^ 2 + 1 := by rw [cheb_add_two, c3, c2]; ring
  have c5 : cheb d 5 = d * (d ^ 4 - 4 * d ^ 2 + 3) := by rw [cheb_add_two, c4, c3]; ring
  have h4 : 4 < d ^ 2 := by nlinarith
  have e1 : r 1 * (d ^ 2 - 1) = d ^ 2 := by
    have := hmul 1
    rw [c2, cheb_one] at this
    linear_combination this
  have e2 : r 2 * (d ^ 2 - 2) = d ^ 2 - 1 := by
    refine mul_left_cancel₀ hd0 ?_
    have := hmul 2
    rw [c3, c2] at this
    linear_combination this
  have e3 : r 3 * (d ^ 4 - 3 * d ^ 2 + 1) = d ^ 2 * (d ^ 2 - 2) := by
    have := hmul 3
    rw [c4, c3] at this
    linear_combination this
  have e4 : r 4 * (d ^ 4 - 4 * d ^ 2 + 3) = d ^ 4 - 3 * d ^ 2 + 1 := by
    refine mul_left_cancel₀ hd0 ?_
    have := hmul 4
    rw [c5, c4] at this
    linear_combination this
  -- two sides next to a side of one edge
  have two : ∀ x y, 1 ≤ x → x ≤ y → r 1 + r x + r y = d ^ 2 - 1 → x = 1 ∧ y = 1 := by
    intro x y hx hxy hs
    have hy := hmul y
    rcases (show x = 1 ∨ x = 2 ∨ x = 3 ∨ 4 ≤ x by omega) with rfl | rfl | rfl | hx4
    · refine ⟨rfl, eq_one_of_oneLeaf_modulus hd hxy ?_ hcyc⟩
      linear_combination -(d ^ 2 - 1) * hy + (d ^ 2 - 1) * cheb d (y + 1) * hs -
        2 * cheb d (y + 1) * e1
    · refine absurd hcyc (notMem_of_oneLeaf_modulus_two hd hxy ?_)
      linear_combination -(d ^ 4 - 3 * d ^ 2 + 2) * hy +
        (d ^ 4 - 3 * d ^ 2 + 2) * cheb d (y + 1) * hs -
        (d ^ 2 - 2) * cheb d (y + 1) * e1 - (d ^ 2 - 1) * cheb d (y + 1) * e2
    · refine absurd hcyc (notMem_of_oneLeaf_modulus_three hd hxy ?_)
      linear_combination -(d ^ 6 - 4 * d ^ 4 + 4 * d ^ 2 - 1) * hy +
        (d ^ 6 - 4 * d ^ 4 + 4 * d ^ 2 - 1) * cheb d (y + 1) * hs -
        (d ^ 4 - 3 * d ^ 2 + 1) * cheb d (y + 1) * e1 - (d ^ 2 - 1) * cheb d (y + 1) * e3
    · exfalso
      have hpx := hmono.monotone hx4
      have hpy := hmono.monotone (le_trans hx4 hxy)
      have hA : (r x + r y) * (d ^ 2 - 1) = d ^ 4 - 3 * d ^ 2 + 1 := by
        linear_combination (d ^ 2 - 1) * hs - e1
      have hB : r 4 * (d ^ 2 - 3) * (d ^ 2 - 1) = d ^ 4 - 3 * d ^ 2 + 1 := by
        linear_combination e4
      have h41 : 0 < r 4 * (d ^ 2 - 1) :=
        mul_pos (by rw [hr]; exact div_pos (mul_pos (by linarith) (hpos _)) (hpos _)) (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right (add_le_add hpx hpy)
        (show (0 : ℝ) ≤ d ^ 2 - 1 by linarith),
        mul_lt_mul_of_pos_left (show d ^ 2 - 3 < 2 by linarith) h41]
  have one : ∀ x y, 1 ≤ x → 1 ≤ y → r 1 + r x + r y = d ^ 2 - 1 → x = 1 ∧ y = 1 := by
    intro x y hx hy hs
    rcases le_total x y with hxy | hxy
    · exact two x y hx hxy hs
    · exact (two y x hy hxy (by linarith)).symm
  rcases (show m = 1 ∨ a = 1 ∨ b = 1 ∨ (2 ≤ m ∧ 2 ≤ a ∧ 2 ≤ b) by omega) with
    rfl | rfl | rfl | ⟨hm2, ha2, hb2⟩
  · exact ⟨rfl, one a b ha hb h⟩
  · obtain ⟨rfl, rfl⟩ := one m b hm hb (by linarith)
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := one m a hm ha (by linarith)
    exact ⟨rfl, rfl, rfl⟩
  · exfalso
    have hm' := hmono.monotone hm2
    have ha' := hmono.monotone ha2
    have hb' := hmono.monotone hb2
    have h2 : 0 < r 2 := by
      rw [hr]; exact div_pos (mul_pos (by linarith) (hpos _)) (hpos _)
    nlinarith [mul_lt_mul_of_pos_left (show d ^ 2 - 2 < 3 by linarith) h2]

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

/-- **The arms of a one-leaf spoke.** Above a stable quadruple point with exactly one univalent
branch both other branches are finite paths: with `r k = d cheb k / cheb (k + 1)` their lengths
`a`, `b` solve `r (n - 2) + r a + r b = d ^ 2 - 1`, and the depth is finite. -/
theorem exists_oneLeaf_arms (hst : L.IsStandard) (hd : 2 < L.modulus) {m : ℕ}
    {c : ℕ → L.PrincipalVertex} (hc : L.wgraph.IsChainOf (m + 2) c) {B P Q : L.PrincipalVertex}
    (hBP : B ≠ P) (hBQ : B ≠ Q) (hPQ : P ≠ Q)
    (hlev : ∀ w, L.wgraph.depth w = m + 2 ↔ w = B ∨ w = P ∨ w = Q)
    (hdown : ∀ w, L.wgraph.depth w = m + 2 → L.wgraph.adj (c (m + 1)) w = 1)
    (hB : ∀ y, L.wgraph.depth y = m + 2 + 1 → L.wgraph.adj B y = 0)
    (hP : ∃ y, L.wgraph.depth y = m + 2 + 1 ∧ L.wgraph.adj P y ≠ 0)
    (hQ : ∃ y, L.wgraph.depth y = m + 2 + 1 ∧ L.wgraph.adj Q y ≠ 0)
    (h : IsStableDepth L.wgraph (m + 2)) (h' : IsStableDepth L.dual.wgraph (m + 2)) :
    L.HasFiniteDepth ∧ (∀ l, m + 2 ≤ l → IsStableDepth L.wgraph l) ∧
      ∃ a b e f, 1 ≤ a ∧ 1 ≤ b ∧ cheb L.modulus (m + 1) = cheb L.modulus (a + 1) * e ∧
        L.wgraph.wt P = cheb L.modulus a * e ∧
        cheb L.modulus (m + 1) = cheb L.modulus (b + 1) * f ∧
        L.wgraph.wt Q = cheb L.modulus b * f ∧
        L.modulus * cheb L.modulus m / cheb L.modulus (m + 1) +
          L.modulus * cheb L.modulus a / cheb L.modulus (a + 1) +
          L.modulus * cheb L.modulus b / cheb L.modulus (b + 1) = L.modulus ^ 2 - 1 := by
  classical
  set d := L.modulus
  have g : L.wgraph.IsGraded d := L.isGraded_wgraph hst
  have hBd := (hlev B).2 (.inl rfl)
  have hPd := (hlev P).2 (.inr (.inl rfl))
  have hQd := (hlev Q).2 (.inr (.inr rfl))
  have hnot : ¬ L.wgraph.IsChain (m + 2 + 1) := fun ⟨e, he⟩ =>
    hBP (((he.1 (m + 2) (by omega)).2 B hBd).trans ((he.1 (m + 2) (by omega)).2 P hPd).symm)
  obtain ⟨p, hp, hp1, hroot, hall, -, -⟩ :=
    popa_stability hst hd (by omega) le_rfl ⟨c, hc⟩ hnot h h'
  obtain ⟨N, hN⟩ := exists_bound_depth g hp hp1 hroot (hall (m + 2) le_rfl).1
    (hall (m + 2) le_rfl).2.1
  have hs : ∀ l, m + 2 ≤ l → IsStableDepth L.wgraph l := fun l hl => (hall l hl).1
  obtain ⟨hpos, -⟩ := strictMono_cheb_ratio hd
  have harm : ∀ w, L.wgraph.depth w = m + 2 →
      (∃ y, L.wgraph.depth y = m + 2 + 1 ∧ L.wgraph.adj w y ≠ 0) →
      ∃ l e, 1 ≤ l ∧ cheb d (m + 1) = cheb d (l + 1) * e ∧
        L.wgraph.wt w = cheb d l * e := by
    intro w hw ⟨y, hy, hwy⟩
    obtain ⟨l, e, he, hle, hlw⟩ := exists_arm g hs hN (by omega) (hc.1 (m + 1) (by omega)).1 hw
      (hdown w hw) fun z hz _ => (hc.1 (m + 1) (by omega)).2 z hz
    rw [g.wt_chain_eq_cheb hc (m + 1) (by omega)] at hle
    have hup : L.wgraph.up w = d * L.wgraph.wt w - cheb d (m + 1) := by
      refine up_spoke_vertex g (k := m + 1) hw ?_
      rw [g.level_eq_of_isChainOf hc (by omega), Finset.sum_singleton, g.adj_comm, hdown w hw,
        Nat.cast_one, one_mul, g.wt_chain_eq_cheb hc (m + 1) (by omega)]
    refine ⟨l, e, Nat.pos_of_ne_zero fun h0 => ?_, hle, hlw⟩
    subst h0
    rw [hlw, hle, cheb_zero, zero_add, cheb_one, one_mul, sub_self] at hup
    exact hwy ((g.up_eq_zero_iff w).1 hup y (by omega))
  obtain ⟨a, e, ha, hea, hwP⟩ := harm P hPd hP
  obtain ⟨b, f, hb, hfb, hwQ⟩ := harm Q hQd hQ
  -- the equations at the leaf and at the branch point
  have hBe := g.up_add_sum_level (hBd : L.wgraph.depth B = m + 1 + 1)
  rw [(g.up_eq_zero_iff B).2 fun y hy => hB y (by omega),
    g.level_eq_of_isChainOf hc (by omega : m + 1 < m + 2), Finset.sum_singleton, g.adj_comm,
    hdown B hBd, Nat.cast_one, one_mul, zero_add, g.wt_chain_eq_cheb hc (m + 1) (by omega)] at hBe
  have htop := g.up_chain_top hc
  have hlevel : L.wgraph.level (m + 1 + 1) = {B, P, Q} := by
    ext w
    rw [g.mem_level, show m + 1 + 1 = m + 2 by rfl, hlev]
    simp
  rw [WGraph.up, (hc.1 (m + 1) (by omega)).1, hlevel,
    Finset.sum_insert (by simp [hBP, hBQ]), Finset.sum_insert (by simp [hPQ]),
    Finset.sum_singleton, hdown B hBd, hdown P hPd, hdown Q hQd,
    g.wt_chain_eq_cheb hc (m + 1) (by omega), g.wt_chain_eq_cheb hc m (by omega)] at htop
  simp only [Nat.cast_one, one_mul] at htop
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℝ, ∀ k, r k = d * cheb d k / cheb d (k + 1) :=
    ⟨_, fun _ => rfl⟩
  have hmul : ∀ k, r k * cheb d (k + 1) = d * cheb d k := fun k => by
    rw [hr, div_mul_cancel₀ _ (hpos _).ne']
  have hsum : r m + r a + r b = d ^ 2 - 1 := by
    refine mul_right_cancel₀ (hpos (m + 1)).ne' ?_
    have hPr : d * L.wgraph.wt P = r a * cheb d (m + 1) := by
      rw [hwP, hea, ← mul_assoc (r a), hmul]; ring
    have hQr : d * L.wgraph.wt Q = r b * cheb d (m + 1) := by
      rw [hwQ, hfb, ← mul_assoc (r b), hmul]; ring
    rw [add_mul, add_mul, hmul, ← hPr, ← hQr]
    linear_combination d * htop + hBe
  refine ⟨hasFiniteDepth_of_bound hN, hs, a, b, e, f, ha, hb, hea, hwP, hfb, hwQ, ?_⟩
  rw [← hr, ← hr, ← hr]
  exact hsum

/-- **Only `2221`.** A stable quadruple point at depth `n ≥ 3` with exactly one univalent branch,
in a standard λ-lattice with `4 < d ^ 2 < 5` and `d ^ 2` cyclotomic at finite depth, has `n = 3`
and no vertex deeper than four. -/
theorem depth_le_of_oneLeaf_spoke (hst : L.IsStandard) (h4 : 4 < L.modulus ^ 2)
    (h5 : L.modulus ^ 2 < 5)
    (hcyc : L.HasFiniteDepth → ((L.modulus ^ 2 : ℝ) : ℂ) ∈ maxCyclotomic ℂ) {n : ℕ}
    (hn : 3 ≤ n)
    {c : ℕ → L.PrincipalVertex} (hc : L.wgraph.IsChainOf n c) {B P Q : L.PrincipalVertex}
    (hBP : B ≠ P) (hBQ : B ≠ Q) (hPQ : P ≠ Q)
    (hlev : ∀ w, L.wgraph.depth w = n ↔ w = B ∨ w = P ∨ w = Q)
    (hdown : ∀ w, L.wgraph.depth w = n → L.wgraph.adj (c (n - 1)) w = 1)
    (hB : ∀ y, L.wgraph.depth y = n + 1 → L.wgraph.adj B y = 0)
    (hP : ∃ y, L.wgraph.depth y = n + 1 ∧ L.wgraph.adj P y ≠ 0)
    (hQ : ∃ y, L.wgraph.depth y = n + 1 ∧ L.wgraph.adj Q y ≠ 0)
    (h : IsStableDepth L.wgraph n) (h' : IsStableDepth L.dual.wgraph n) :
    n = 3 ∧ ∀ v, L.wgraph.depth v ≤ 4 := by
  classical
  set d := L.modulus
  have g : L.wgraph.IsGraded d := L.isGraded_wgraph hst
  have hd : 2 < d := by nlinarith [L.modulus_pos]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega] at hdown
  obtain ⟨hpos, -⟩ := strictMono_cheb_ratio hd
  obtain ⟨hfin, hs, a, b, e, f, ha, hb, hea, hwP, hfb, hwQ, hsum⟩ :=
    exists_oneLeaf_arms hst hd hc hBP hBQ hPQ hlev hdown hB hP hQ h h'
  obtain ⟨rfl, rfl, rfl⟩ :=
    eq_one_of_oneLeaf_sides hd h5 (hcyc hfin) (r := fun k => d * cheb d k / cheb d (k + 1))
      (fun _ => rfl) (by omega) ha hb hsum
  refine ⟨rfl, ?_⟩
  -- the vertices at depth four have no edge up
  have hend : ∀ x y, L.wgraph.depth y = 4 → L.wgraph.depth x = 5 → L.wgraph.adj y x = 0 := by
    intro x y hy hx
    obtain ⟨w, hw, hwy⟩ := g.exists_parent y (by omega)
    have hwd : L.wgraph.depth w = 3 := by omega
    have hwB : w ≠ B := by rintro rfl; exact hwy (hB y (by omega))
    obtain ⟨hlw, hle⟩ : L.wgraph.wt w = cheb d 1 ∧ cheb d (1 + 1) = d ^ 2 - 1 := by
      refine ⟨?_, cheb_two d⟩
      have he1 : e = 1 := mul_left_cancel₀ (hpos (1 + 1)).ne' (hea.symm.trans (mul_one _).symm)
      have hf1 : f = 1 := mul_left_cancel₀ (hpos (1 + 1)).ne' (hfb.symm.trans (mul_one _).symm)
      rcases (hlev w).1 hwd with rfl | rfl | rfl
      · exact absurd rfl hwB
      · rw [hwP, he1, mul_one]
      · rw [hwQ, hf1, mul_one]
    have hup : L.wgraph.up w = d * L.wgraph.wt w - cheb d (1 + 1) := by
      refine up_spoke_vertex g (k := 2) hwd ?_
      rw [g.level_eq_of_isChainOf hc (by omega), Finset.sum_singleton, g.adj_comm,
        hdown w hwd, Nat.cast_one, one_mul, g.wt_chain_eq_cheb hc 2 (by omega)]
    have hw1 : L.wgraph.up w = L.wgraph.wt y := by
      have hone := (hs 3 (by omega) w w y y hwd hwd (by omega) (by omega) hwy hwy).2
      rw [WGraph.up, hwd, Finset.sum_eq_single_of_mem y (g.mem_level.2 (by omega)), hone,
        Nat.cast_one, one_mul]
      intro z hz hzy
      by_contra h0
      have hz0 : L.wgraph.adj w z ≠ 0 := fun h1 => h0 (by rw [h1, Nat.cast_zero, zero_mul])
      exact hzy ((hs 3 (by omega) w w z y hwd hwd (g.mem_level.1 hz) (by omega) hz0 hwy).1.1 rfl)
    have hupy : L.wgraph.up y = 0 := by
      rw [up_spoke_vertex g (k := 3) (a := L.wgraph.wt w) hy ?_, ← hw1, hup, hlw, hle, cheb_one]
      · ring
      · have hone := (hs 3 (by omega) w w y y hwd hwd (by omega) (by omega) hwy hwy).2
        rw [Finset.sum_eq_single_of_mem w (g.mem_level.2 hwd), g.adj_comm, hone, Nat.cast_one,
          one_mul]
        intro z hz hzw
        by_contra h0
        have hz0 : L.wgraph.adj z y ≠ 0 := fun h1 => h0 (by
          rw [g.adj_comm, h1, Nat.cast_zero, zero_mul])
        exact hzw ((hs 3 (by omega) z w y y (g.mem_level.1 hz) hwd (by omega) (by omega)
          hz0 hwy).1.2 rfl)
    exact (g.up_eq_zero_iff y).1 hupy x (by omega)
  intro v
  induction i : L.wgraph.depth v using Nat.strong_induction_on generalizing v with
  | _ i ih =>
    subst i
    by_contra hlt
    obtain ⟨w, hw, hwv⟩ := g.exists_parent v (by omega)
    have hw4 := ih (L.wgraph.depth w) (by omega) w rfl
    exact hwv (hend v w (by omega) (by omega))

end SmallIndexSubfactors
