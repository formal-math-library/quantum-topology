import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Connected diagrams with marks at least two

Let `a` be the entries of a connected generalised Cartan matrix and `n` a vector of integers
`≥ 2`, equal to two at a node `i`, with `∑ l, a l k * n l` equal to one at `k = i` and zero
elsewhere. Walking from `i` the marks rise by one until the diagram ends in a multiple bond or
branches into arms that leave only one possibility; these are the extended diagrams of types `G₂`,
`F₄` and `E₈`. In each case some mark is three and the sum of the marks is `5`, `11` or `29`; in
the first two cases some node has a greater symmetriser than `i`.

The coefficients of the coroot of a highest short root or of a highest root are such marks when
none of them is one.

## Main result

* `Canon.DiagramMarks.exists_eq_three_and_classification`
-/

open Finset

namespace Canon.DiagramMarks

variable {I : Type*} [Fintype I] [DecidableEq I] (a : I → I → ℤ) (n : I → ℤ) (d : I → ℕ)

/-- The weighted sum of the marks next to `k` outside a set of nodes. -/
private def outer (k : I) (S : Finset I) : ℤ :=
  ∑ l ∈ univ \ S, -a l k * n l

/-- The data of the statement. -/
private structure IsMarked (i : I) : Prop where
  self : ∀ k, a k k = 2
  nonpos : ∀ ⦃k l⦄, k ≠ l → a k l ≤ 0
  symm : ∀ {k l}, a k l = 0 → a l k = 0
  conn : ∀ s : Set I, s.Nonempty → s ≠ Set.univ → ∃ k ∈ s, ∃ l ∉ s, a k l ≠ 0
  two_le : ∀ k, 2 ≤ n k
  marked : n i = 2
  eqn : ∀ k, ∑ l, a l k * n l = if k = i then 1 else 0

/-- The nodes walked through: a chain `c 0 = i, …, c L = v` of marks `2, …, m` joined by simple
bonds, with the symmetriser of `i` at its end. -/
private def IsChain (i : I) (S : Finset I) (v : I) (m : ℤ) : Prop :=
  ∃ (L : ℕ) (c : ℕ → I), m = L + 2 ∧ c L = v ∧ S = (range (L + 1)).image c ∧ d v = d i ∧
    (∀ p ≤ L, n (c p) = p + 2) ∧
    ∀ p ≤ L, ∀ q ≤ L, a (c p) (c q) = if p = q then 2 else if p + 1 = q ∨ q + 1 = p then -1 else 0

variable {a n d} {i k u v w : I} {S : Finset I}

private lemma outer_eq_add (k : I) {l : I} (hl : l ∉ S) :
    outer a n k S = -a l k * n l + outer a n k (insert l S) := by
  simp only [outer]
  rw [show univ \ insert l S = (univ \ S).erase l by ext; simp,
    Finset.add_sum_erase _ (fun l => -a l k * n l) (by simp [hl])]

private lemma IsMarked.outer_nonneg (h : IsMarked a n i) (hk : k ∈ S) : 0 ≤ outer a n k S :=
  Finset.sum_nonneg fun l hl => mul_nonneg
    (neg_nonneg.2 (h.nonpos (by rintro rfl; simp [hk] at hl))) (by linarith [h.two_le l])

/-- Either nothing outside is adjacent, or something is. -/
private lemma IsMarked.exists_or (h : IsMarked a n i) (hk : k ∈ S) :
    outer a n k S = 0 ∨
      ∃ u ∉ S, u ≠ k ∧ a k u ≤ -1 ∧ a u k ≤ -1 := by
  by_cases hex : ∃ u ∉ S, a k u ≠ 0
  · obtain ⟨u, hu, ha⟩ := hex
    have hne : u ≠ k := fun e => hu (e ▸ hk)
    have h1 := h.nonpos hne
    have h2 := h.nonpos hne.symm
    have h3 : a u k ≠ 0 := fun e => ha (h.symm e)
    exact .inr ⟨u, hu, hne, by omega, by omega⟩
  · push Not at hex
    exact .inl (Finset.sum_eq_zero fun l hl => by simp [h.symm (hex l (by simpa using hl))])

private lemma IsMarked.eq_zero_of_outer_eq_zero (h : IsMarked a n i) (hk : k ∈ S)
    (h0 : outer a n k S = 0) {l : I} (hl : l ∉ S) : a k l = 0 := by
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun m hm => mul_nonneg
    (neg_nonneg.2 (h.nonpos (by rintro rfl; simp [hk] at hm))) (by linarith [h.two_le m])).1 h0 l
    (by simpa using hl)
  rcases mul_eq_zero.1 h1 with h1 | h1
  · exact h.symm (neg_eq_zero.1 h1)
  · linarith [h.two_le l]

private lemma IsMarked.two_le_outer (h : IsMarked a n i) (hk : k ∈ S)
    (h0 : outer a n k S ≠ 0) : 2 ≤ outer a n k S := by
  rcases h.exists_or hk with e | ⟨u, hu, -, -, ha⟩
  · exact absurd e h0
  · rw [outer_eq_add k hu]
    have := h.outer_nonneg (Finset.mem_insert_of_mem (b := u) hk)
    have := h.two_le u
    nlinarith

/-- The equation at a node adjacent to a set at a single node. -/
private lemma IsMarked.outer_insert (h : IsMarked a n i) (hu : u ∉ S) (hv : v ∈ S) (hiS : i ∈ S)
    (hS : ∀ k ∈ S, k ≠ v → a k u = 0) :
    outer a n u (insert u S) = 2 * n u + a v u * n v := by
  have hsum := h.eqn u
  rw [if_neg (show u ≠ i from fun e => hu (e ▸ hiS)), ← Finset.sum_sdiff (Finset.subset_univ
    (insert u S)),
    Finset.sum_insert hu, h.self,
    Finset.sum_eq_single_of_mem v hv (fun k hk hkv => by rw [hS k hk hkv, zero_mul])] at hsum
  simp only [outer, neg_mul, Finset.sum_neg_distrib]
  linarith

private lemma IsMarked.eq_univ (h : IsMarked a n i) (hS : S.Nonempty)
    (hcl : ∀ k ∈ S, ∀ l ∉ S, a k l = 0) : S = univ := by
  by_contra hne
  obtain ⟨k, hk, l, hl, ha⟩ := h.conn S (by simpa using hS)
    (fun e => hne (Finset.coe_eq_univ.1 e))
  exact ha (hcl k hk l hl)

/-- Two negative integers of product at most one are both minus one. -/
private lemma eq_neg_one_of_mul_le {x y : ℤ} (hx : x ≤ -1) (hy : y ≤ -1) (hxy : x * y ≤ 1) :
    x = -1 ∧ y = -1 := by
  constructor <;> nlinarith

/-- A rising chain that ends in a double bond is completed by one mark two: type `F₄`. -/
private lemma IsMarked.of_double_bond (h : IsMarked a n i) (hiS : i ∈ S) (hu : u ∈ S) {m : ℤ}
    (hnu : n u = m) (hm : 3 ≤ m) (hout : outer a n u S = 2)
    (hsum : 2 * ∑ k ∈ S, n k = m * (m + 1) - 2)
    (hcl : ∀ k ∈ S, k ≠ u → ∀ l ∉ S, a k l = 0) : ∑ k, n k = 11 := by
  rcases h.exists_or hu with e | ⟨w, hw, hwu, haw, haw'⟩
  · omega
  have split := outer_eq_add (a := a) (n := n) u hw
  have hu0 := h.outer_nonneg (Finset.mem_insert_of_mem (b := w) hu)
  have hnw := h.two_le w
  have hw2 : n w = 2 := by nlinarith
  have hu00 : outer a n u (insert w S) = 0 := by nlinarith
  have ew := h.outer_insert hw hu hiS fun k hk hku => hcl k hk hku w hw
  rw [hw2, hnu] at ew
  have ew0 := h.outer_nonneg (Finset.mem_insert_self w S)
  have hb : a u w = -1 := by
    have : -2 < a u w := by nlinarith
    omega
  rw [hb] at ew
  have hm4 : m = 4 := by
    rcases (show m = 3 ∨ m = 4 ∨ 5 ≤ m by omega) with e | e | e
    · have := h.two_le_outer (Finset.mem_insert_self w S) (by omega)
      omega
    · exact e
    · omega
  have hall : insert w S = univ := h.eq_univ ⟨w, by simp⟩ fun k hk l hl => by
    rcases Finset.mem_insert.1 hk with e | hk'
    · exact h.eq_zero_of_outer_eq_zero hk (by rw [e]; omega) hl
    replace hk := hk'
    rcases eq_or_ne k u with e | hku
    · exact h.eq_zero_of_outer_eq_zero (Finset.mem_insert_of_mem hk) (by rw [e]; exact hu00) hl
    · exact hcl k hk hku l fun hl' => hl (Finset.mem_insert_of_mem hl')
  rw [← hall, Finset.sum_insert hw, hw2]
  rw [hm4] at hsum
  linarith

/-- A branch node has a leaf and an arm with one more node: type `E₈`. -/
private lemma IsMarked.of_branch (h : IsMarked a n i) (hiS : i ∈ S) (hv : v ∈ S) {m : ℤ}
    (hnv : n v = m) (hm : 3 ≤ m) (hu : u ∉ S) (hw : w ∉ S) (huw : u ≠ w)
    (hcl : ∀ k ∈ S, k ≠ v → ∀ l ∉ S, a k l = 0)
    (hbu : a v u = -1) (hbw : a v w = -1) (hnuw : n u + n w = m + 1) (hle : n u ≤ n w)
    (hout : outer a n v (insert w (insert u S)) = 0)
    (hbu' : a u v = -1) (hbw' : a w v = -1) (hch : IsChain a n d i S v m)
    (hsum : 2 * ∑ k ∈ S, n k = m * (m + 1) - 2) :
    ∑ k, n k = 29 ∧ ∃ e : I ≃ Fin 8, ∀ k l, a k l = CartanMatrix.E₈ (e k) (e l) := by
  have eu := h.outer_insert hu hv hiS fun k hk hkv => hcl k hk hkv u hu
  rw [hnv, hbu] at eu
  have eu0 := h.outer_nonneg (Finset.mem_insert_self u S)
  have huz : outer a n u (insert u S) = 0 := by
    by_contra hne
    have := h.two_le_outer (Finset.mem_insert_self u S) hne
    omega
  have huleaf : ∀ l ∉ insert u S, a u l = 0 := fun l hl =>
    h.eq_zero_of_outer_eq_zero (Finset.mem_insert_self u S) huz hl
  have hwS : w ∉ insert u S := by simp [hw, huw.symm]
  have ew : outer a n w (insert w (insert u S)) = 2 * n w - m := by
    rw [h.outer_insert hwS (Finset.mem_insert_of_mem hv) (Finset.mem_insert_of_mem hiS)
      (fun k hk hkv => ?_), hbw, hnv]
    · ring
    rcases Finset.mem_insert.1 hk with e | hk
    · exact e ▸ huleaf w hwS
    · exact hcl k hk hkv w hw
  rcases h.exists_or (Finset.mem_insert_self w (insert u S)) with e | ⟨x, hx, hxw, hax, hax'⟩
  · omega
  have split := outer_eq_add (a := a) (n := n) w hx
  have hw0 := h.outer_nonneg (k := w) (S := insert x (insert w (insert u S))) (by simp)
  have hnx := h.two_le x
  have hx2 : n x = 2 := by nlinarith
  have hw00 : outer a n w (insert x (insert w (insert u S))) = 0 := by nlinarith
  have hScl : ∀ k ∈ S, ∀ l ∉ insert w (insert u S), a k l = 0 := fun k hk l hl => by
    rcases eq_or_ne k v with e | hkv
    · exact h.eq_zero_of_outer_eq_zero (by simp [hk]) (by rw [e]; exact hout) hl
    · exact hcl k hk hkv l fun h' => hl (by simp [h'])
  have ex := h.outer_insert hx (Finset.mem_insert_self w _) (by simp [hiS]) fun k hk hkw => by
    rcases Finset.mem_insert.1 hk with e | hk
    · exact absurd e hkw
    rcases Finset.mem_insert.1 hk with e | hk
    · exact e ▸ huleaf x fun h' => hx (Finset.mem_insert_of_mem h')
    · exact hScl k hk x hx
  rw [hx2] at ex
  have ex0 := h.outer_nonneg (Finset.mem_insert_self x (insert w (insert u S)))
  have hm6 : m = 6 ∧ outer a n x (insert x (insert w (insert u S))) = 0 := by
    have := h.two_le u
    rcases (show n w = 3 ∨ n w = 4 ∨ 5 ≤ n w ∨ n w ≤ 2 by omega) with e | e | e | e
    · rw [e] at ex
      have : a w x = -1 := by nlinarith
      have := h.two_le_outer (Finset.mem_insert_self x (insert w (insert u S))) (by omega)
      omega
    · rw [e] at ex
      have : a w x = -1 := by nlinarith
      omega
    · nlinarith
    · omega
  have hall : insert x (insert w (insert u S)) = univ := h.eq_univ ⟨x, by simp⟩ fun k hk l hl => by
    have hl' : l ∉ insert w (insert u S) := fun h' => hl (Finset.mem_insert_of_mem h')
    rcases Finset.mem_insert.1 hk with e | hk'
    · exact h.eq_zero_of_outer_eq_zero hk (by rw [e]; exact hm6.2) hl
    rcases Finset.mem_insert.1 hk' with e | hk'
    · exact h.eq_zero_of_outer_eq_zero hk (by rw [e]; exact hw00) hl
    rcases Finset.mem_insert.1 hk' with e | hk'
    · exact e ▸ huleaf l fun h' => hl' (Finset.mem_insert_of_mem h')
    · exact hScl k hk' l hl'
  refine ⟨?_, ?_⟩
  · rw [← hall, Finset.sum_insert hx, Finset.sum_insert hwS, Finset.sum_insert hu, hx2]
    rw [hm6.1] at hsum
    omega
  have := h.two_le u
  rw [hx2] at split
  obtain ⟨hnw4, hwx⟩ : n w = 4 ∧ a w x = -1 := by
    have := hm6.1
    have h4 : n w ≤ 5 := by omega
    have h3 : 4 ≤ n w := by omega
    rcases (show n w = 4 ∨ n w = 5 by omega) with e | e <;> rw [e] at ex
    · exact ⟨e, by omega⟩
    · omega
  have hxw : a x w = -1 := by have := hm6.1; omega
  obtain ⟨L, c, hmL, hcL, hS, -, hcn, hct⟩ := hch
  obtain rfl : L = 4 := by have := hm6.1; omega
  have hmem : ∀ p ≤ 4, c p ∈ S := fun p hp => by
    rw [hS]
    exact Finset.mem_image.2 ⟨p, Finset.mem_range.2 (by omega), rfl⟩
  have hne : ∀ p < 4, c p ≠ v := fun p hp e => by
    have := congrArg n e
    rw [← hcL, hcn p hp.le, hcn 4 le_rfl] at this
    omega
  have hxS : x ∉ S := fun h' => hx (by simp [h'])
  have hxwu : x ∉ insert w (insert u S) := hx
  have h01 : a u w = 0 := huleaf w hwS
  have h02 : a u x = 0 := huleaf x fun h' => hx (Finset.mem_insert_of_mem h')
  have h03 : ∀ p < 4, a (c p) u = 0 := fun p hp => hcl _ (hmem p hp.le) (hne p hp) u hu
  have h04 : ∀ p < 4, a (c p) w = 0 := fun p hp => hcl _ (hmem p hp.le) (hne p hp) w hw
  have h05 : ∀ p ≤ 4, a (c p) x = 0 := fun p hp => hScl _ (hmem p hp) x hxwu
  rw [← hcL] at hbu hbw hbu' hbw'
  let f : Fin 8 → I := ![x, u, w, c 4, c 3, c 2, c 1, c 0]
  have htab : ∀ p q, a (f p) (f q) = CartanMatrix.E₈ p q := by
    intro p q
    fin_cases p <;> fin_cases q <;>
      simp [f, CartanMatrix.E₈, h.self, hct, hbu, hbw, hbu', hbw', hwx, hxw, h01, h02,
        h.symm h01, h.symm h02, h03, h04, h05, fun p (hp : p < 4) => h.symm (h03 p hp),
        fun p (hp : p < 4) => h.symm (h04 p hp), fun p (hp : p ≤ 4) => h.symm (h05 p hp)]
  have hinj : Function.Injective f := fun p q e => by
    have e' := (htab p q).symm.trans ((congrArg (a · (f q)) e).trans (h.self _))
    revert e'
    fin_cases p <;> fin_cases q <;> simp [CartanMatrix.E₈]
  have hsurj : Function.Surjective f := fun k => by
    have hk : k ∈ insert x (insert w (insert u S)) := hall ▸ Finset.mem_univ k
    simp only [Finset.mem_insert, hS, Finset.mem_image, Finset.mem_range] at hk
    rcases hk with rfl | rfl | rfl | ⟨p, hp, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
    · interval_cases p
      exacts [⟨7, rfl⟩, ⟨6, rfl⟩, ⟨5, rfl⟩, ⟨4, rfl⟩, ⟨3, rfl⟩]
  have hbij : Function.Bijective f := ⟨hinj, hsurj⟩
  refine ⟨(Equiv.ofBijective f hbij).symm, fun k l => ?_⟩
  obtain ⟨p, rfl⟩ := hsurj k
  obtain ⟨q, rfl⟩ := hsurj l
  rw [htab, Equiv.ofBijective_symm_apply_apply, Equiv.ofBijective_symm_apply_apply]

/-- A branch node has two branches, joined by simple bonds. -/
private lemma IsMarked.of_not_single (h : IsMarked a n i) (hiS : i ∈ S) (hv : v ∈ S) {m : ℤ}
    (hnv : n v = m) (hm : 2 ≤ m) (hu : u ∉ S) (hau : a v u ≤ -1) (hau' : a u v ≤ -1)
    (hout : outer a n v S = m + 1) (hrest : outer a n v (insert u S) ≠ 0)
    (hcl : ∀ k ∈ S, k ≠ v → ∀ l ∉ S, a k l = 0)
    (hch : IsChain a n d i S v m) (hsum : 2 * ∑ k ∈ S, n k = m * (m + 1) - 2) :
    3 ≤ m ∧ ∑ k, n k = 29 ∧ ∃ e : I ≃ Fin 8, ∀ k l, a k l = CartanMatrix.E₈ (e k) (e l) := by
  rcases h.exists_or (Finset.mem_insert_of_mem (b := u) hv) with e | ⟨w, hwuS, hwv, haw, haw'⟩
  · exact absurd e hrest
  have hwu : w ≠ u := fun e => hwuS (e ▸ Finset.mem_insert_self u S)
  have hwS : w ∉ S := fun e => hwuS (Finset.mem_insert_of_mem e)
  have split := outer_eq_add (a := a) (n := n) v hu
  have split2 := outer_eq_add (a := a) (n := n) v hwuS
  have hR := h.outer_nonneg (k := v) (S := insert w (insert u S)) (by simp [hv])
  have eu := h.outer_insert hu hv hiS fun k hk hkv => hcl k hk hkv u hu
  have ew := h.outer_insert hwS hv hiS fun k hk hkv => hcl k hk hkv w hwS
  rw [hnv] at eu ew
  have eu0 := h.outer_nonneg (Finset.mem_insert_self u S)
  have ew0 := h.outer_nonneg (Finset.mem_insert_self w S)
  have hnu := h.two_le u
  have hnw := h.two_le w
  have hWu : 2 ≤ -a u v * n u := by nlinarith
  have hWw : 2 ≤ -a w v * n w := by nlinarith
  have hm3 : 3 ≤ m := by nlinarith
  have h2u : -a u v * (-a v u) * m ≤ 2 * (-a u v * n u) := by nlinarith
  have h2w : -a w v * (-a v w) * m ≤ 2 * (-a w v * n w) := by nlinarith
  have hmu : m ≤ 2 * (-a u v * n u) := by nlinarith
  have hmw : m ≤ 2 * (-a w v * n w) := by nlinarith
  have hpu : a u v = -1 ∧ a v u = -1 := by
    refine eq_neg_one_of_mul_le hau' hau (not_lt.1 fun hlt => ?_)
    have : 2 * m ≤ -a u v * (-a v u) * m := by nlinarith
    linarith
  have hpw : a w v = -1 ∧ a v w = -1 := by
    refine eq_neg_one_of_mul_le haw' haw (not_lt.1 fun hlt => ?_)
    have : 2 * m ≤ -a w v * (-a v w) * m := by nlinarith
    linarith
  have hR0 : outer a n v (insert w (insert u S)) = 0 := by
    rcases h.exists_or (k := v) (S := insert w (insert u S)) (by simp [hv]) with
      e | ⟨y, hy, -, hay, hay'⟩
    · exact e
    have hyS : y ∉ S := fun e => hy (by simp [e])
    have split3 := outer_eq_add (a := a) (n := n) v hy
    have := h.outer_nonneg (k := v) (S := insert y (insert w (insert u S))) (by simp [hv])
    have ey := h.outer_insert hyS hv hiS fun k hk hkv => hcl k hk hkv y hyS
    rw [hnv] at ey
    have := h.outer_nonneg (Finset.mem_insert_self y S)
    have := h.two_le y
    have hb : m ≤ 2 * n y := by nlinarith
    have hc : n y ≤ -a y v * n y := le_mul_of_one_le_left (by linarith) (by linarith)
    linarith
  rw [hpu.1] at split
  rw [hpw.1] at split2
  refine ⟨hm3, ?_⟩
  rcases le_total (n u) (n w) with hle | hle
  · exact h.of_branch hiS hv hnv hm3 hu hwS hwu.symm hcl hpu.2 hpw.2 (by linarith) hle hR0
      hpu.1 hpw.1 hch hsum
  · exact h.of_branch hiS hv hnv hm3 hwS hu hwu hcl hpw.2 hpu.2 (by linarith) hle
      (by rwa [Finset.insert_comm]) hpw.1 hpu.1 hch hsum

/-- The walk along the arm of the marked node. -/
private lemma IsMarked.walk (h : IsMarked a n i) (hd : ∀ k, 0 < d k)
    (hsym : ∀ k l, (d k : ℤ) * a k l = d l * a l k) (N : ℕ) :
    ∀ (S : Finset I) (v : I) (m : ℤ), (univ \ S).card = N → i ∈ S → v ∈ S → n v = m → 2 ≤ m →
      outer a n v S = m + 1 → 2 * ∑ k ∈ S, n k = m * (m + 1) - 2 → (3 ≤ m → ∃ j, n j = 3) →
      (∀ k ∈ S, k ≠ v → ∀ l ∉ S, a k l = 0) → IsChain a n d i S v m →
      (∃ j, n j = 3) ∧ ((∃ k, d i < d k) ∧ (∑ k, n k = 5 ∨ ∑ k, n k = 11) ∨
        ∑ k, n k = 29 ∧ ∃ e : I ≃ Fin 8, ∀ k l, a k l = CartanMatrix.E₈ (e k) (e l)) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro S v m hN hiS hv hnv hm hout hsum h3 hcl hch
  rcases h.exists_or hv with e | ⟨u, hu, huv, hau, hau'⟩
  · omega
  by_cases hrest : outer a n v (insert u S) = 0
  swap
  · obtain ⟨hm3, ho⟩ := h.of_not_single hiS hv hnv hm hu hau hau' hout hrest hcl hch hsum
    exact ⟨h3 hm3, .inr ho⟩
  have eu := h.outer_insert hu hv hiS fun k hk hkv => hcl k hk hkv u hu
  rw [hnv] at eu
  have eu0 := h.outer_nonneg (Finset.mem_insert_self u S)
  have split := outer_eq_add (a := a) (n := n) v hu
  rw [hout, hrest, add_zero] at split
  have hnu := h.two_le u
  have hvcl : ∀ k ∈ S, ∀ l ∉ insert u S, a k l = 0 := fun k hk l hl => by
    rcases eq_or_ne k v with e | hkv
    · exact h.eq_zero_of_outer_eq_zero (Finset.mem_insert_of_mem hk) (by rw [e]; exact hrest) hl
    · exact hcl k hk hkv l fun h' => hl (Finset.mem_insert_of_mem h')
  have hA : a u v = -1 := by
    by_contra hA
    rcases (show a u v = -2 ∨ a u v ≤ -3 by omega) with e | e
    · rw [e] at split
      have hB : a v u = -1 := by nlinarith
      have e1 : outer a n u (insert u S) = 1 := by rw [eu, hB]; linarith
      have := h.two_le_outer (Finset.mem_insert_self u S) (by omega)
      omega
    · nlinarith
  rw [hA] at split
  have hnu' : n u = m + 1 := by linarith
  rw [hnu'] at eu
  have hsum' : 2 * ∑ k ∈ insert u S, n k = (m + 1) * (m + 1 + 1) - 2 := by
    rw [Finset.sum_insert hu, hnu']; linarith
  have h3' : ∃ j, n j = 3 := by
    rcases (show m = 2 ∨ 3 ≤ m by omega) with e | e
    · exact ⟨u, by omega⟩
    · exact h3 e
  have hcl' : ∀ k ∈ insert u S, k ≠ u → ∀ l ∉ insert u S, a k l = 0 := fun k hk hku =>
    hvcl k ((Finset.mem_insert.1 hk).resolve_left hku)
  have hdu : (d u : ℤ) = -a v u * d v := by
    have := hsym v u
    rw [hA] at this
    linarith
  obtain ⟨L, c, hmL, hcL, hS, hdv, hcn, hct⟩ := hch
  have hlong : a v u ≤ -2 → ∃ k, d i < d k := fun hle => ⟨u, by
    have := hd v
    rw [← hdv]
    have : 2 * (d v : ℤ) ≤ d u := by rw [hdu]; nlinarith
    omega⟩
  rcases (show a v u = -1 ∨ a v u = -2 ∨ a v u ≤ -3 by omega) with e | e | e
  · have hmem : ∀ p ≤ L, c p ∈ S := fun p hp => by
      rw [hS]
      exact Finset.mem_image.2 ⟨p, Finset.mem_range.2 (by omega), rfl⟩
    have hup : ∀ p ≤ L, Function.update c (L + 1) u p = c p := fun p hp =>
      Function.update_of_ne (by omega) _ _
    have hch' : IsChain a n d i (insert u S) u (m + 1) := by
      refine ⟨L + 1, Function.update c (L + 1) u, by rw [hmL]; push_cast; ring,
        Function.update_self _ _ _, ?_, ?_, fun p hp => ?_, fun p hp q hq => ?_⟩
      · rw [Finset.range_add_one (n := L + 1), Finset.image_insert, Function.update_self, hS]
        exact congrArg _ (Finset.image_congr fun p hp => (hup p (by simp at hp; omega)).symm)
      · rw [e] at hdu
        omega
      · rcases Nat.lt_or_eq_of_le hp with hp | rfl
        · rw [hup p (by omega), hcn p (by omega)]
        · rw [Function.update_self, hnu', hmL]; push_cast; ring
      · have key : ∀ q ≤ L, a (c q) u = (if q = L then -1 else 0) := fun q hq => by
          rcases Nat.lt_or_eq_of_le hq with hlt | rfl
          · rw [if_neg hlt.ne]
            refine hcl _ (hmem q hq) (fun e' => ?_) u hu
            have := congrArg n e'
            rw [hcn q hq, hnv, hmL] at this
            omega
          · rw [if_pos rfl, hcL, e]
        rcases Nat.lt_or_eq_of_le hp with hp | rfl <;> rcases Nat.lt_or_eq_of_le hq with hq | rfl
        · rw [hup p (by omega), hup q (by omega), hct p (by omega) q (by omega)]
        · rw [hup p (by omega), Function.update_self, key p (by omega)]
          split_ifs <;> omega
        · rw [hup q (by omega), Function.update_self]
          have := key q (by omega)
          rcases eq_or_ne q L with rfl | hne
          · rw [hcL, hA]
            split_ifs <;> omega
          · rw [if_neg hne] at this
            rw [h.symm this]
            split_ifs <;> omega
        · rw [Function.update_self, h.self, if_pos rfl]
    refine ih _ ?_ (insert u S) u (m + 1) rfl (Finset.mem_insert_of_mem hiS)
      (Finset.mem_insert_self u S) hnu' (by omega) (by rw [eu, e]; ring) hsum' (fun _ => h3') hcl'
      hch'
    rw [← hN]
    exact Finset.card_lt_card (Finset.ssubset_iff_of_subset
      (Finset.sdiff_subset_sdiff subset_rfl (Finset.subset_insert u S)) |>.2
      ⟨u, by simp [hu]⟩)
  · exact ⟨h3', .inl ⟨hlong (by omega), .inr (h.of_double_bond (Finset.mem_insert_of_mem hiS)
      (Finset.mem_insert_self u S) hnu' (by omega) (by rw [eu, e]; ring) hsum' hcl')⟩⟩
  · have hm2 : m = 2 := by nlinarith
    have hall : insert u S = univ := h.eq_univ ⟨u, by simp⟩ fun k hk l hl => by
      rcases eq_or_ne k u with e' | hku
      · exact h.eq_zero_of_outer_eq_zero hk (by rw [e']; nlinarith) hl
      · exact hcl' k hk hku l hl
    refine ⟨h3', .inl ⟨hlong (by omega), .inl ?_⟩⟩
    rw [← hall]
    rw [hm2] at hsum'
    linarith

/-- In a connected symmetrisable diagram, marks at least two whose weighted sums vanish except at
one node `i` of mark two, where the sum is one, include a three; either some symmetriser is
greater than that of `i` and they sum to five or eleven, or the diagram is that of `E₈` and they
sum to 29. -/
theorem exists_eq_three_and_classification (hself : ∀ k, a k k = 2)
    (hnonpos : ∀ ⦃k l⦄, k ≠ l → a k l ≤ 0) (hsymm : ∀ {k l}, a k l = 0 → a l k = 0)
    (hconn : ∀ s : Set I, s.Nonempty → s ≠ Set.univ → ∃ k ∈ s, ∃ l ∉ s, a k l ≠ 0)
    (hd : ∀ k, 0 < d k) (hsym : ∀ k l, (d k : ℤ) * a k l = d l * a l k)
    (hn : ∀ k, 2 ≤ n k) (hi : n i = 2)
    (heq : ∀ k, ∑ l, a l k * n l = if k = i then 1 else 0) :
    (∃ j, n j = 3) ∧ ((∃ k, d i < d k) ∧ (∑ k, n k = 5 ∨ ∑ k, n k = 11) ∨
      ∑ k, n k = 29 ∧ ∃ e : I ≃ Fin 8, ∀ k l, a k l = CartanMatrix.E₈ (e k) (e l)) := by
  have h : IsMarked a n i := ⟨hself, hnonpos, hsymm, hconn, hn, hi, heq⟩
  refine h.walk hd hsym _ {i} i 2 rfl (by simp) (by simp) hi le_rfl ?_ (by simp [hi]) (by omega) ?_
    ⟨0, fun _ => i, rfl, rfl, by simp, rfl, fun p hp => by simp [hi, Nat.le_zero.1 hp],
      fun p hp q hq => by simp [Nat.le_zero.1 hp, Nat.le_zero.1 hq, hself]⟩
  · have hsum := heq i
    rw [if_pos rfl, ← Finset.sum_sdiff (Finset.subset_univ {i}), Finset.sum_singleton,
      hself, hi] at hsum
    simp only [outer, neg_mul, Finset.sum_neg_distrib]
    linarith
  · intro k hk hne
    exact absurd (Finset.mem_singleton.1 hk) hne

end Canon.DiagramMarks
