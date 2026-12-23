import Canon.Lemmas.SmallIndexSubfactors.Cyclotomic.OneLeafSpokesUpper
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.OneLeafBranchInequality
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.OneLeafSpoke

/-!
# Stable quadruple points with one univalent branch above index five

Let both principal graphs of a standard λ-lattice of modulus `d`, `5 < d ^ 2 ≤ 21 / 4`, be chains
up to depth `n - 1` with three simple branches at depth `n`, one univalent, and be stable at `n`.
With `r k = d cheb k / cheb (k + 1)` the sides solve `r m + r a + r b = d ^ 2 - 1`, and the square
at the branch point gives `r i ≤ 1 + d / cheb (j + 1) + d / cheb (l + 1)` for each side `i` and
the other two `j`, `l`. This leaves the sides `2, 2, k`, `2, 3, 3` and `3, 3, 3`, none of which
has a cyclotomic squared modulus.

## Main results

* `SmallIndexSubfactors.false_of_oneLeaf_sides_upper`: the arithmetic of the sides.
* `SmallIndexSubfactors.false_of_oneLeaf_spoke_upper`: there is no such lattice of finite depth
  with cyclotomic squared modulus.
-/

open GapArithmetic LambdaLattice Subfactor.Gap

namespace SmallIndexSubfactors

/-- For `d ^ 2 ≥ 5` the ratios stay below `1385 / 1000`. -/
theorem cheb_ratio_lt {d : ℝ} (hd : 2 < d) (h5 : 5 ≤ d ^ 2) :
    ∀ k, d * cheb d k < 1385 / 1000 * cheb d (k + 1) := by
  intro k
  induction k with
  | zero => rw [cheb_zero, cheb_one]; linarith
  | succ k ih =>
    have hp : 0 < cheb d (k + 1) := (strictMono_cheb_ratio hd).1 _
    refine lt_of_mul_lt_mul_left ?_ (le_of_lt (by linarith : 0 < d))
    rw [show k + 1 + 1 = k + 2 by rfl, cheb_add_two]
    nlinarith [mul_le_mul_of_nonneg_right h5 hp.le]

/-- The inequality of the square for the sides `2`, at least `3` and at least `4`, cleared of
denominators, with `D = d ^ 2`. -/
private theorem square_bound {d D : ℝ} (hD : 5 < D) (hD' : D ≤ 21 / 4)
    (hd : d ≤ 2 / 9 * D + 9 / 8) :
    (D - 2) * (d * (D ^ 2 - 4 * D + 3) + (D ^ 2 - 3 * D + 1)) <
      (D ^ 2 - 3 * D + 1) * (D ^ 2 - 4 * D + 3) := by
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 < t ∧ D = 5 + t := ⟨D - 5, by linarith, by ring⟩
  have hB : 0 ≤ (5 + t - 2) * ((5 + t) ^ 2 - 4 * (5 + t) + 3) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hd hB, mul_pos ht ht, pow_pos ht 3, pow_pos ht 4]

/-- **The sides above five.** Three sides with the sum and the inequalities of the square have a
squared modulus that is not cyclotomic. -/
theorem false_of_oneLeaf_sides_upper {d : ℝ} (hd : 2 < d) (h5 : 5 < d ^ 2)
    (h21 : d ^ 2 ≤ 21 / 4) (hcyc : ((d ^ 2 : ℝ) : ℂ) ∈ maxCyclotomic ℂ) {r : ℕ → ℝ}
    (hr : ∀ k, r k = d * cheb d k / cheb d (k + 1)) {m a b : ℕ}
    (h : r m + r a + r b = d ^ 2 - 1)
    (hm : r m ≤ 1 + d / cheb d (a + 1) + d / cheb d (b + 1))
    (ha : r a ≤ 1 + d / cheb d (b + 1) + d / cheb d (m + 1))
    (hb : r b ≤ 1 + d / cheb d (m + 1) + d / cheb d (a + 1)) : False := by
  obtain ⟨hpos, hmono'⟩ := strictMono_cheb_ratio hd
  have hmono : StrictMono r := by rwa [funext hr]
  have hd0 : 0 < d := by linarith
  have hcmono : Monotone fun k => cheb d (k + 1) :=
    monotone_nat_of_le_succ fun k => (cheb_pos_and_le_succ hd.le (k + 1)).2
  have hinv : ∀ {i j : ℕ}, i ≤ j → d / cheb d (j + 1) ≤ d / cheb d (i + 1) :=
    fun {i j} hij =>
    div_le_div_of_nonneg_left hd0.le (hpos _) (hcmono hij)
  have hmul : ∀ k, r k * cheb d (k + 1) = d * cheb d k := fun k => by
    rw [hr, div_mul_cancel₀ _ (hpos _).ne']
  have hlim : ∀ k, r k < 1385 / 1000 := fun k => by
    rw [hr, div_lt_iff₀ (hpos _)]; exact cheb_ratio_lt hd h5.le k
  have c2 := cheb_two d
  have c3 : cheb d 3 = d * (d ^ 2 - 2) := by rw [cheb_add_two, c2, cheb_one]; ring
  have c4 : cheb d 4 = d ^ 4 - 3 * d ^ 2 + 1 := by rw [cheb_add_two, c3, c2]; ring
  have c5 : cheb d 5 = d * (d ^ 4 - 4 * d ^ 2 + 3) := by rw [cheb_add_two, c4, c3]; ring
  have r0 : r 0 = 1 := by rw [hr, cheb_zero, cheb_one, mul_one, div_self hd0.ne']
  have e1 : r 1 * (d ^ 2 - 1) = d ^ 2 := by
    have := hmul 1
    rw [c2, cheb_one] at this
    linear_combination this
  have e2 : r 2 * (d ^ 2 - 2) = d ^ 2 - 1 := by
    refine mul_left_cancel₀ hd0.ne' ?_
    have := hmul 2
    rw [c3, c2] at this
    linear_combination this
  have e3 : r 3 * (d ^ 4 - 3 * d ^ 2 + 1) = d ^ 2 * (d ^ 2 - 2) := by
    have := hmul 3
    rw [c4, c3] at this
    linear_combination this
  have i5 : d / cheb d 5 * (d ^ 4 - 4 * d ^ 2 + 3) = 1 := by
    have h0 := (hpos 5).ne'
    rw [c5] at h0 ⊢
    rw [div_mul_eq_mul_div, div_self h0]
  have i4 : d / cheb d 4 * (d ^ 4 - 3 * d ^ 2 + 1) = d := by
    rw [← c4, div_mul_cancel₀ _ (hpos 4).ne']
  have hA : 0 < d ^ 4 - 3 * d ^ 2 + 1 := by rw [← c4]; exact hpos 4
  have hB : 0 < d ^ 4 - 4 * d ^ 2 + 3 := by
    rw [show d ^ 4 - 4 * d ^ 2 + 3 = (d ^ 2 - 1) * (d ^ 2 - 3) by ring]
    exact mul_pos (by linarith) (by linarith)
  have hdl : d ≤ d ^ 2 / (9 / 2) + 9 / 8 := by nlinarith [sq_nonneg (d - 9 / 4)]
  -- the side inequality for the least side
  have core : ∀ x y z, x ≤ y → y ≤ z → r x + r y + r z = d ^ 2 - 1 →
      r x ≤ 1 + d / cheb d (y + 1) + d / cheb d (z + 1) → False := by
    intro x y z hxy hyz hs hi
    rcases (show x = 0 ∨ x = 1 ∨ 2 ≤ x by omega) with rfl | rfl | hx
    · linarith [hlim y, hlim z]
    · rcases (show y ≤ 3 ∨ 4 ≤ y by omega) with hy | hy
      · have h1 : r 1 < 5 / 4 := by
          refine lt_of_mul_lt_mul_right ?_ (show (0 : ℝ) ≤ d ^ 2 - 1 by linarith)
          linarith
        have h3 : r 3 < 15 / 11 := by
          refine lt_of_mul_lt_mul_right ?_ hA.le
          nlinarith [mul_pos (sub_pos.2 h5) hd0, mul_pos (sub_pos.2 h5) (sub_pos.2 h5)]
        linarith [hmono.monotone hy, hlim z]
      · have h6 : ∀ i, 4 ≤ i → d / cheb d (i + 1) ≤ d / cheb d 5 := fun i hi => hinv hi
        have h7 := mul_le_mul_of_nonneg_right
          (show r 1 - 1 ≤ 2 * (d / cheb d 5) by linarith [h6 y hy, h6 z (le_trans hy hyz)]) hB.le
        rw [mul_assoc, i5, show (r 1 - 1) * (d ^ 4 - 4 * d ^ 2 + 3) = d ^ 2 - 3 by
          linear_combination (d ^ 2 - 3) * e1] at h7
        linarith
    · have hx2 := hmono.monotone hx
      rcases (show (y ≤ 3 ∧ z ≤ 3) ∨ (y = 2 ∧ 4 ≤ z) ∨ (3 ≤ y ∧ 4 ≤ z) by omega)
        with
        ⟨hy, hz⟩ | ⟨rfl, hz⟩ | ⟨hy, hz⟩
      · rcases (show (x = 2 ∧ y = 2 ∧ z = 2) ∨ (x = 2 ∧ y = 2 ∧ z = 3) ∨
            (x = 2 ∧ y = 3 ∧ z = 3) ∨ (x = 3 ∧ y = 3 ∧ z = 3) by omega) with
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · nlinarith
        · refine absurd hcyc (notMem_of_oneLeaf_modulus_two_two hd le_rfl ?_)
          linear_combination -(d ^ 2 - 2) * hmul 3 + (d ^ 2 - 2) * cheb d 4 * hs -
            2 * cheb d 4 * e2
        · refine notMem_of_oneLeaf_quartic (x := d ^ 2) ?_ hcyc
          linear_combination (d ^ 4 - 3 * d ^ 2 + 1) * e2 + 2 * (d ^ 2 - 2) * e3 -
            (d ^ 2 - 2) * (d ^ 4 - 3 * d ^ 2 + 1) * hs
        · refine notMem_of_oneLeaf_cubic (x := d ^ 2) ?_ hcyc
          linear_combination 3 * e3 - (d ^ 4 - 3 * d ^ 2 + 1) * hs
      · obtain rfl : x = 2 := by omega
        refine absurd hcyc (notMem_of_oneLeaf_modulus_two_two hd (k := z) (by omega) ?_)
        linear_combination -(d ^ 2 - 2) * hmul z + (d ^ 2 - 2) * cheb d (z + 1) * hs -
          2 * cheb d (z + 1) * e2
      · have key : d / cheb d 4 + d / cheb d 5 < r 2 - 1 := by
          refine lt_of_mul_lt_mul_right ?_ (mul_pos (mul_pos hA hB)
            (show (0 : ℝ) < d ^ 2 - 2 by linarith)).le
          rw [show (d / cheb d 4 + d / cheb d 5) *
              ((d ^ 4 - 3 * d ^ 2 + 1) * (d ^ 4 - 4 * d ^ 2 + 3) * (d ^ 2 - 2)) =
            (d ^ 2 - 2) * (d * ((d ^ 2) ^ 2 - 4 * d ^ 2 + 3) + ((d ^ 2) ^ 2 - 3 * d ^ 2 + 1)) by
              linear_combination (d ^ 4 - 4 * d ^ 2 + 3) * (d ^ 2 - 2) * i4 +
                (d ^ 4 - 3 * d ^ 2 + 1) * (d ^ 2 - 2) * i5,
            show (r 2 - 1) * ((d ^ 4 - 3 * d ^ 2 + 1) * (d ^ 4 - 4 * d ^ 2 + 3) * (d ^ 2 - 2)) =
              ((d ^ 2) ^ 2 - 3 * d ^ 2 + 1) * ((d ^ 2) ^ 2 - 4 * d ^ 2 + 3) by
              linear_combination (d ^ 4 - 3 * d ^ 2 + 1) * (d ^ 4 - 4 * d ^ 2 + 3) * e2]
          exact square_bound h5 h21 (by linarith)
        linarith [hinv hy, hinv hz]
  rcases le_total m a with h1 | h1 <;> rcases le_total a b with h2 | h2 <;>
    rcases le_total m b with h3 | h3
  all_goals first
    | exact core m a b h1 h2 h hm
    | exact core m b a h3 h2 (by linarith) (by linarith)
    | exact core a m b h1 h3 (by linarith) (by linarith)
    | exact core a b m h2 h3 (by linarith) (by linarith)
    | exact core b m a h3 h1 (by linarith) (by linarith)
    | exact core b a m h2 h1 (by linarith) (by linarith)

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

/-- **No one-leaf spoke above five.** A stable quadruple point at depth `n ≥ 2` with exactly one
univalent branch on both sides does not occur in a standard λ-lattice with `5 < d ^ 2 ≤ 21 / 4`
and `d ^ 2` cyclotomic at finite depth. -/
theorem false_of_oneLeaf_spoke_upper (hst : L.IsStandard) (h5 : 5 < L.modulus ^ 2)
    (h21 : L.modulus ^ 2 ≤ 21 / 4)
    (hcyc : L.HasFiniteDepth → ((L.modulus ^ 2 : ℝ) : ℂ) ∈ maxCyclotomic ℂ) {n : ℕ}
    (hn : 2 ≤ n) {c : ℕ → L.PrincipalVertex} {c' : ℕ → L.dual.PrincipalVertex}
    (hc : L.wgraph.IsChainOf n c)
    (hc' : L.dual.wgraph.IsChainOf n c') {B P Q : L.PrincipalVertex}
    {B' P' Q' : L.dual.PrincipalVertex} (hBP : B ≠ P) (hBQ : B ≠ Q) (hPQ : P ≠ Q)
    (hlev : ∀ w, L.wgraph.depth w = n ↔ w = B ∨ w = P ∨ w = Q)
    (hdown : ∀ w, L.wgraph.depth w = n → L.wgraph.adj (c (n - 1)) w = 1)
    (hB : ∀ y, L.wgraph.depth y = n + 1 → L.wgraph.adj B y = 0)
    (hP : ∃ y, L.wgraph.depth y = n + 1 ∧ L.wgraph.adj P y ≠ 0)
    (hQ : ∃ y, L.wgraph.depth y = n + 1 ∧ L.wgraph.adj Q y ≠ 0)
    (hBP' : B' ≠ P') (hBQ' : B' ≠ Q') (hPQ' : P' ≠ Q')
    (hlev' : ∀ w, L.dual.wgraph.depth w = n ↔ w = B' ∨ w = P' ∨ w = Q')
    (hdown' : ∀ w, L.dual.wgraph.depth w = n → L.dual.wgraph.adj (c' (n - 1)) w = 1)
    (hB' : ∀ y, L.dual.wgraph.depth y = n + 1 → L.dual.wgraph.adj B' y = 0)
    (hP' : ∃ y, L.dual.wgraph.depth y = n + 1 ∧ L.dual.wgraph.adj P' y ≠ 0)
    (hQ' : ∃ y, L.dual.wgraph.depth y = n + 1 ∧ L.dual.wgraph.adj Q' y ≠ 0)
    (h : IsStableDepth L.wgraph n) (h' : IsStableDepth L.dual.wgraph n) : False := by
  classical
  have hd : 2 < L.modulus := by nlinarith [L.modulus_pos]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [show k + 2 - 1 = k + 1 by omega] at hdown hdown'
  obtain ⟨hfin, -, a, b, e, f, -, -, hea, hwP, hfb, hwQ, hsum⟩ :=
    exists_oneLeaf_arms hst hd hc hBP hBQ hPQ hlev hdown hB hP hQ h h'
  set d := L.modulus with hddef
  obtain ⟨hpos, -⟩ := strictMono_cheb_ratio hd
  have he : 0 < e := pos_of_mul_pos_right (hea ▸ hpos (k + 1)) (hpos _).le
  have hf : 0 < f := pos_of_mul_pos_right (hfb ▸ hpos (k + 1)) (hpos _).le
  have three : ∀ {V : Type _} (G : WGraph V) (X Y Z : V), X ≠ Y → X ≠ Z → Y ≠ Z →
      (∀ w, G.depth w = k + 2 ↔ w = X ∨ w = Y ∨ w = Z) →
      Function.Injective ![X, Y, Z] ∧ ∀ w, G.depth w = k + 2 ↔ ∃ i, ![X, Y, Z] i = w := by
    intro V G X Y Z h1 h2 h3 hl
    refine ⟨fun i j hij => ?_, fun w => by simp [hl, Fin.exists_fin_succ, eq_comm]⟩
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  obtain ⟨i1, l1⟩ := three L.wgraph B P Q hBP hBQ hPQ hlev
  obtain ⟨i2, l2⟩ := three L.wgraph B Q P hBQ hBP hPQ.symm fun w => by rw [hlev]; tauto
  obtain ⟨i', l'⟩ := three L.dual.wgraph B' P' Q' hBP' hBQ' hPQ' hlev'
  have up' : ∀ i : Fin 3, i ≠ 0 →
      ∃ y, L.dual.wgraph.depth y = k + 2 + 1 ∧ L.dual.wgraph.adj (![B', P', Q'] i) y ≠ 0 := by
    intro i hi
    fin_cases i
    exacts [absurd rfl hi, hP', hQ']
  -- the square roots on the diagonal are the weights at the ends of the arms
  have diag : ∀ (j : ℕ) (x : ℝ), cheb d (k + 1) = cheb d (j + 1) * x →
      x ^ 2 = (cheb d j * x) ^ 2 - cheb d (k + 1) * (d * (cheb d j * x) - cheb d (k + 1)) := by
    intro j x hx
    rw [hx]
    linear_combination -x ^ 2 * cheb_cassini d j
  have hr1 := branch_le_of_oneLeaf_pair hst hc hc' i1 i' l1 l'
    (fun i => hdown _ ((l1 _).2 ⟨i, rfl⟩)) (fun i => hdown' _ ((l' _).2 ⟨i, rfl⟩)) hB hB'
    (fun i hi => by fin_cases i; exacts [absurd rfl hi, hP, hQ]) up' h he.le hf.le
    (by simp only [Matrix.cons_val, hwP]; exact diag a e hea)
    (by simp only [Matrix.cons_val, hwQ]; exact diag b f hfb)
  have hr2 := (branch_le_of_oneLeaf_pair hst hc hc' i2 i' l2 l'
    (fun i => hdown _ ((l2 _).2 ⟨i, rfl⟩)) (fun i => hdown' _ ((l' _).2 ⟨i, rfl⟩)) hB hB'
    (fun i hi => by fin_cases i; exacts [absurd rfl hi, hQ, hP]) up' h hf.le he.le
    (by simp only [Matrix.cons_val, hwQ]; exact diag b f hfb)
    (by simp only [Matrix.cons_val, hwP]; exact diag a e hea)).2
  obtain ⟨hm, ha⟩ := hr1
  change d * L.wgraph.wt P ≤ _ at ha
  change d * L.wgraph.wt Q ≤ _ at hr2
  rw [hwP] at ha
  rw [hwQ] at hr2
  have hv := (hpos (k + 1)).ne'
  have hca := (hpos (a + 1)).ne'
  have hcb := (hpos (b + 1)).ne'
  refine false_of_oneLeaf_sides_upper hd h5 h21 (hcyc hfin)
    (r := fun j => d * cheb d j / cheb d (j + 1)) (fun _ => rfl) hsum ?_ ?_ ?_
  · refine le_of_mul_le_mul_right ?_ (hpos (k + 1))
    have e1 : d / cheb d (a + 1) * cheb d (k + 1) = d * e := by rw [hea]; field_simp
    have e2 : d / cheb d (b + 1) * cheb d (k + 1) = d * f := by rw [hfb]; field_simp
    rw [div_mul_cancel₀ _ hv, add_mul, add_mul, one_mul, e1, e2]
    linarith
  · refine le_of_mul_le_mul_right ?_ (hpos (k + 1))
    have e1 : d * cheb d a / cheb d (a + 1) * cheb d (k + 1) = d * (cheb d a * e) := by
      rw [hea]; field_simp
    have e2 : d / cheb d (b + 1) * cheb d (k + 1) = d * f := by rw [hfb]; field_simp
    rw [e1, add_mul, add_mul, one_mul, e2, div_mul_cancel₀ _ hv]
    linarith
  · refine le_of_mul_le_mul_right ?_ (hpos (k + 1))
    have e1 : d * cheb d b / cheb d (b + 1) * cheb d (k + 1) = d * (cheb d b * f) := by
      rw [hfb]; field_simp
    have e2 : d / cheb d (a + 1) * cheb d (k + 1) = d * e := by rw [hea]; field_simp
    rw [e1, add_mul, add_mul, one_mul, e2, div_mul_cancel₀ _ hv]
    linarith

end SmallIndexSubfactors
