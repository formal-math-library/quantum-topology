import Canon.Lemmas.Subfactor.TowerEval

/-!
# Height exchanges with a box in a Jones tower

For lists of slices evaluated in a Jones tower (`Subfactor.Tower.eval`), a box and a slice at a
distance on its right may exchange heights, and so may a cup or a cap and a box on its right:
the shift of the label of a box on `i` strings commutes with the levels below `T i`, and a cup
intertwines the shifts by `i` and by `i + 2`.

## Main results

* `Subfactor.Tower.eval_exchange_box_left`: a box above a slice on its right.
* `Subfactor.Tower.eval_exchange_box_right`: a cup or a cap above a box on its right.
-/

open PlanarAlgebraB

namespace Subfactor

namespace Tower

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} {δ : ℝ}

/-! ### Auxiliary facts -/

/-- The shift by `i` strings of a label on `k` strings lies in the level `T (i + k)`. -/
private theorem shiftBy_mem_level (h : IsAlgebraicJonesTower T e tr) {i k : ℕ} (hi : Even i)
    {x : B} (hx : x ∈ relativeCommutant (T 0) (T k)) : shiftBy T e tr i x ∈ T (i + k) := by
  have := (StarSubalgebra.mem_inf.1 (shiftBy_mem h hi (Nat.zero_le k) hx)).2
  rwa [add_comm k i] at this

/-- The shift by `i` strings of a label commutes with the level `T i`. -/
private theorem shiftBy_mul_comm_of_mem (h : IsAlgebraicJonesTower T e tr) {i k : ℕ}
    (hi : Even i) {x z : B} (hx : x ∈ relativeCommutant (T 0) (T k)) (hz : z ∈ T i) :
    z * shiftBy T e tr i x = shiftBy T e tr i x * z := by
  have := shiftBy_mem h hi (Nat.zero_le k) hx
  rw [zero_add] at this
  exact mul_comm_of_mem_relativeCommutant this hz

/-- A slice that fits below a row of `c` end points lies on the left of the row below it. -/
private theorem pos_le_of_fits {L : ℕ → Type u} {s : Bool} {c : ℕ} {g : Slice L}
    (hg : g.Fits s c) : g.pos ≤ c - g.top + g.bot := by
  rcases g with ⟨i, (_ | _) | y⟩
  · have : i + 2 ≤ c := hg
    show i ≤ c - 2 + 0
    omega
  · have : i ≤ c := hg
    show i ≤ c - 0 + 2
    omega
  · have : i + y.1 ≤ c := hg.1
    show i ≤ c - y.1 + y.1
    omega

/-- The row below a slice has at most two end points more than the row above it. -/
private theorem row_le_of_fits {L : ℕ → Type u} {s : Bool} {c : ℕ} {g : Slice L}
    (hg : g.Fits s c) : c - g.top + g.bot ≤ c + 2 := by
  rcases g with ⟨i, (_ | _) | y⟩
  · show c - 2 + 0 ≤ c + 2
    omega
  · show c - 0 + 2 ≤ c + 2
    omega
  · have : i + y.1 ≤ c := hg.1
    show c - y.1 + y.1 ≤ c + 2
    omega

/-- The element of a list of two slices. -/
private theorem eval_pair (N c : ℕ) (g g' : Slice (Label T)) :
    eval T e tr δ N c [g, g'] = sliceEl T e tr δ N c g *
      (sliceEl T e tr δ N (c - g.top + g.bot) g' *
        padTo e (c - g.top + g.bot - g'.top + g'.bot) N) :=
  rfl

/-- An element of the level `T m` commutes with the element of a slice that has at least `m`
strings on its left. -/
private theorem mul_sliceEl_comm_of_mem (h : IsAlgebraicJonesTower T e tr) {N c m : ℕ}
    {g : Slice (Label T)} (hg : g.Fits false c) (hm : m ≤ g.pos) {z : B} (hz : z ∈ T m) :
    z * sliceEl T e tr δ N c g = sliceEl T e tr δ N c g * z := by
  rcases g with ⟨i, (_ | _) | ⟨k, y⟩⟩
  · have hi : i + 2 ≤ c := hg
    have hm' : m ≤ i := hm
    show z * ((δ : ℂ) ^ (c - 2 - i) • (up e (i + 1) (c - 1 - i) * padTo e c N)) =
      (δ : ℂ) ^ (c - 2 - i) • (up e (i + 1) (c - 1 - i) * padTo e c N) * z
    rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc,
      ← up_mul_comm_of_mem h (Nat.succ_le_succ hm') _ hz, mul_assoc, mul_assoc,
      padTo_mul_comm_of_mem h c N (h.mono_le (by omega : m ≤ c) hz)]
  · have hi : i ≤ c := hg
    have hm' : m ≤ i := hm
    show z * ((δ : ℂ) ^ (c + 1 - i) • (down e (i + 1) (c + 1 - i) * padTo e (c + 2) N)) =
      (δ : ℂ) ^ (c + 1 - i) • (down e (i + 1) (c + 1 - i) * padTo e (c + 2) N) * z
    rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc,
      ← down_mul_comm_of_mem h (Nat.succ_le_succ hm') _ hz, mul_assoc, mul_assoc,
      padTo_mul_comm_of_mem h (c + 2) N (h.mono_le (by omega : m ≤ c + 2) hz)]
  · have hi : i + k ≤ c := hg.1
    have hm' : m ≤ i := hm
    have hev : Even i := (shade_false_eq_false_iff i).1 hg.2
    show z * (shiftBy T e tr i (y : B) * padTo e c N) = shiftBy T e tr i (y : B) * padTo e c N * z
    rw [← mul_assoc, shiftBy_mul_comm_of_mem h hev y.2 (h.mono_le hm' hz), mul_assoc, mul_assoc,
      padTo_mul_comm_of_mem h c N (h.mono_le (by omega : m ≤ c) hz)]

/-! ### Cups, caps and shifted labels -/

/-- The shift by `d` strings of a label on `k` strings, seen as a label on `n ≥ d + k`
strings. -/
private theorem shiftBy_mem_label (h : IsAlgebraicJonesTower T e tr) {d k n : ℕ} (hd : Even d)
    (hn : d + k ≤ n) {x : B} (hx : x ∈ relativeCommutant (T 0) (T k)) :
    shiftBy T e tr d x ∈ relativeCommutant (T 0) (T n) := by
  have hy := shiftBy_mem h hd (Nat.zero_le k) hx
  refine StarSubalgebra.mem_inf.2 ⟨?_, h.mono_le (by omega) (StarSubalgebra.mem_inf.1 hy).2⟩
  exact StarSubalgebra.centralizer_le ℂ _ _
    (fun z hz => h.mono_le (Nat.zero_le (0 + d)) hz) (StarSubalgebra.mem_inf.1 hy).1

/-- The ascending word from `e (p + 1)` intertwines the shifts by `q` and by `q + 2` of a label,
for `p` even and `p ≤ q`. -/
private theorem up_mul_shiftBy_of_even (h : IsAlgebraicJonesTower T e tr) {p q k n : ℕ}
    (hp : Even p) (hq : Even q) (hpq : p ≤ q) (hn : q + k ≤ p + n) {x : B}
    (hx : x ∈ relativeCommutant (T 0) (T k)) :
    up e (p + 1) (n + 1) * shiftBy T e tr q x =
      shiftBy T e tr (q + 2) x * up e (p + 1) (n + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
  have hd : Even d := (Nat.even_add.1 hq).1 hp
  have hx' := shiftBy_mem_label h hd (by omega : d + k ≤ n) hx
  have key := shiftBy_mul_up h hp hx'
  rw [← shiftBy_add T e tr hp hd, ← shiftBy_add T e tr (hp.add even_two) hd] at key
  rw [← key, show p + d + 2 = p + 2 + d by omega]

/-- The ascending word from `e (p + 1)` intertwines the shifts by `q` and by `q + 2` of a label
on `k` strings, when `p ≤ q` and the word ends above the label. -/
private theorem up_mul_shiftBy (h : IsAlgebraicJonesTower T e tr) {p q k n : ℕ} (hq : Even q)
    (hpq : p ≤ q) (hn : q + k ≤ p + n) {x : B} (hx : x ∈ relativeCommutant (T 0) (T k)) :
    up e (p + 1) (n + 1) * shiftBy T e tr q x =
      shiftBy T e tr (q + 2) x * up e (p + 1) (n + 1) := by
  rcases Nat.even_or_odd p with hp | hp
  · exact up_mul_shiftBy_of_even h hp hq hpq hn hx
  · have hpq' : p + 1 ≤ q := by
      rcases hpq.eq_or_lt with rfl | hlt
      · exact absurd hq (Nat.not_even_iff_odd.2 hp)
      · exact hlt
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hcomm : e (p + 1) * shiftBy T e tr (q + 2) x = shiftBy T e tr (q + 2) x * e (p + 1) :=
      shiftBy_mul_comm_of_mem h (hq.add even_two) hx
        (h.mono_le (by omega : p + 2 ≤ q + 2) (h.e_mem p))
    show e (p + 1) * up e (p + 1 + 1) (m + 1) * shiftBy T e tr q x =
      shiftBy T e tr (q + 2) x * (e (p + 1) * up e (p + 1 + 1) (m + 1))
    rw [mul_assoc, up_mul_shiftBy_of_even h hp.add_one hq hpq' (by omega) hx, ← mul_assoc, hcomm,
      mul_assoc]

/-- The descending word to `e (p + 1)` intertwines the shifts by `q + 2` and by `q` of a label,
for `p` even and `p ≤ q`. -/
private theorem down_mul_shiftBy_of_even (h : IsAlgebraicJonesTower T e tr) {p q k n : ℕ}
    (hp : Even p) (hq : Even q) (hpq : p ≤ q) (hn : q + k ≤ p + n) {x : B}
    (hx : x ∈ relativeCommutant (T 0) (T k)) :
    down e (p + 1) (n + 1) * shiftBy T e tr (q + 2) x =
      shiftBy T e tr q x * down e (p + 1) (n + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
  have hd : Even d := (Nat.even_add.1 hq).1 hp
  have hx' := shiftBy_mem_label h hd (by omega : d + k ≤ n) hx
  have key := down_mul_shiftBy h hp hx'
  rw [← shiftBy_add T e tr hp hd, ← shiftBy_add T e tr (hp.add even_two) hd] at key
  rw [← key, show p + d + 2 = p + 2 + d by omega]

/-- The descending word to `e (p + 1)` intertwines the shifts by `q + 2` and by `q` of a label
on `k` strings, when `p ≤ q` and the word starts above the label. -/
private theorem down_mul_shiftBy_of_le (h : IsAlgebraicJonesTower T e tr) {p q k n : ℕ}
    (hq : Even q) (hpq : p ≤ q) (hn : q + k ≤ p + n) {x : B}
    (hx : x ∈ relativeCommutant (T 0) (T k)) :
    down e (p + 1) (n + 1) * shiftBy T e tr (q + 2) x =
      shiftBy T e tr q x * down e (p + 1) (n + 1) := by
  rcases Nat.even_or_odd p with hp | hp
  · exact down_mul_shiftBy_of_even h hp hq hpq hn hx
  · have hpq' : p + 1 ≤ q := by
      rcases hpq.eq_or_lt with rfl | hlt
      · exact absurd hq (Nat.not_even_iff_odd.2 hp)
      · exact hlt
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hcomm : e (p + 1) * shiftBy T e tr (q + 2) x = shiftBy T e tr (q + 2) x * e (p + 1) :=
      shiftBy_mul_comm_of_mem h (hq.add even_two) hx
        (h.mono_le (by omega : p + 2 ≤ q + 2) (h.e_mem p))
    show down e (p + 1 + 1) (m + 1) * e (p + 1) * shiftBy T e tr (q + 2) x =
      shiftBy T e tr q x * (down e (p + 1 + 1) (m + 1) * e (p + 1))
    rw [mul_assoc, hcomm, ← mul_assoc,
      down_mul_shiftBy_of_even h hp.add_one hq hpq' (by omega) hx, mul_assoc]

/-! ### Height exchanges -/

/-- A box above a slice that has all the strings of the box on its left may be moved below
it. -/
private theorem eval_box_slice (h : IsAlgebraicJonesTower T e tr) {N c p k : ℕ} (x : Label T k)
    {g : Slice (Label T)} (hx : p + k ≤ c) (hp : Even p) (hg : g.Fits false c)
    (hpos : p + k ≤ g.pos) (hN' : c + 4 ≤ N) :
    eval T e tr δ N c [Slice.box p x, g] = eval T e tr δ N c [g, Slice.box p x] := by
  have hkc : c - k + k = c := Nat.sub_add_cancel (by omega)
  have hrow := pos_le_of_fits hg
  have hrow' := row_le_of_fits hg
  have hS := shiftBy_mem_level h hp x.2
  rw [eval_pair, eval_pair]
  show shiftBy T e tr p (x : B) * padTo e c N *
      (sliceEl T e tr δ N (c - k + k) g * padTo e (c - k + k - g.top + g.bot) N) =
    sliceEl T e tr δ N c g * (shiftBy T e tr p (x : B) * padTo e (c - g.top + g.bot) N *
      padTo e (c - g.top + g.bot - k + k) N)
  rw [hkc, Nat.sub_add_cancel (by omega : k ≤ c - g.top + g.bot),
    mul_assoc (shiftBy T e tr p (x : B)), ← mul_assoc (padTo e c N),
    padTo_mul_sliceEl h hg (by omega),
    mul_assoc (shiftBy T e tr p (x : B)) (padTo e (c - g.top + g.bot) N), padTo_mul_self h,
    ← mul_assoc, ← mul_assoc, mul_sliceEl_comm_of_mem h hg hpos hS]

/-- Height exchange of a box and a slice at a distance on its right. -/
theorem eval_exchange_box_left (h : IsAlgebraicJonesTower T e tr) {N c c' p d k : ℕ}
    (x : Label T k)
    (t : Bool ⊕ Sigma (Label T))
    (hv : Valid (L := Label T) false c [Slice.box p x, (p + k + d, t)] c') (hN' : c + 4 ≤ N) :
    eval T e tr δ N c [Slice.box p x, (p + k + d, t)] =
      eval T e tr δ N c [(p + k + d, t), Slice.box p x] := by
  have hx : p + k ≤ c := hv.1.1
  have hg : Slice.Fits false c ((p + k + d, t) : Slice (Label T)) := by
    have := hv.2.1
    rwa [show c - (Slice.box p x : Slice (Label T)).top + (Slice.box p x : Slice (Label T)).bot =
      c from Nat.sub_add_cancel (show k ≤ c by omega)] at this
  exact eval_box_slice h x hx ((shade_false_eq_false_iff p).1 hv.1.2) hg (Nat.le_add_right _ _)
    hN'

/-- A cup above a box on its right may be moved below it. -/
private theorem eval_cup_box (h : IsAlgebraicJonesTower T e tr) {N c p q k : ℕ} (x : Label T k)
    (hp : p + 2 ≤ c) (hpq : p ≤ q) (hq : Even q) (hqk : q + k + 2 ≤ c) :
    eval T e tr δ N c [(p, Sum.inl false), Slice.box q x] =
      eval T e tr δ N c [Slice.box (q + 2) x, (p, Sum.inl false)] := by
  have hkc : c - k + k = c := Nat.sub_add_cancel (by omega)
  have hkc' : c - 2 + 0 - k + k = c - 2 := by omega
  have hS : shiftBy T e tr q (x : B) ∈ T c :=
    h.mono_le (by omega) (shiftBy_mem_level h hq x.2)
  have hU : up e (p + 1) (c - 1 - p) ∈ T c := by
    have := up_mem h (Nat.succ_le_succ (Nat.zero_le p)) (c - 1 - p)
    rwa [show p + 1 + (c - 1 - p) = c by omega] at this
  have key : up e (p + 1) (c - 1 - p) * shiftBy T e tr q (x : B) =
      shiftBy T e tr (q + 2) (x : B) * up e (p + 1) (c - 1 - p) := by
    have := up_mul_shiftBy (n := c - 2 - p) h hq hpq (by omega) x.2
    rwa [show c - 2 - p + 1 = c - 1 - p by omega] at this
  rw [eval_pair, eval_pair]
  show (δ : ℂ) ^ (c - 2 - p) • (up e (p + 1) (c - 1 - p) * padTo e c N) *
      (shiftBy T e tr q (x : B) * padTo e (c - 2 + 0) N * padTo e (c - 2 + 0 - k + k) N) =
    shiftBy T e tr (q + 2) (x : B) * padTo e c N *
      ((δ : ℂ) ^ (c - k + k - 2 - p) •
          (up e (p + 1) (c - k + k - 1 - p) * padTo e (c - k + k) N) *
        padTo e (c - k + k - 2 + 0) N)
  rw [hkc, hkc', show c - 2 + 0 = c - 2 from rfl, mul_assoc (shiftBy T e tr q (x : B)),
    padTo_mul_self h, smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
  congr 1
  calc up e (p + 1) (c - 1 - p) * padTo e c N * (shiftBy T e tr q (x : B) * padTo e (c - 2) N)
      = up e (p + 1) (c - 1 - p) * (padTo e c N * shiftBy T e tr q (x : B)) *
          padTo e (c - 2) N := by simp only [mul_assoc]
    _ = up e (p + 1) (c - 1 - p) * shiftBy T e tr q (x : B) * padTo e c N *
          padTo e (c - 2) N := by
        rw [padTo_mul_comm_of_mem h c N hS]; simp only [mul_assoc]
    _ = shiftBy T e tr (q + 2) (x : B) * (up e (p + 1) (c - 1 - p) * (padTo e c N * padTo e c N)) *
          padTo e (c - 2) N := by
        rw [key, padTo_mul_self h]; simp only [mul_assoc]
    _ = shiftBy T e tr (q + 2) (x : B) * (padTo e c N * up e (p + 1) (c - 1 - p) * padTo e c N) *
          padTo e (c - 2) N := by
        rw [padTo_mul_comm_of_mem h c N hU]; simp only [mul_assoc]
    _ = shiftBy T e tr (q + 2) (x : B) * padTo e c N *
          (up e (p + 1) (c - 1 - p) * padTo e c N * padTo e (c - 2) N) := by
        simp only [mul_assoc]

/-- A cap above a box on its right may be moved below it. -/
private theorem eval_cap_box (h : IsAlgebraicJonesTower T e tr) {N c p q k : ℕ} (x : Label T k)
    (hp : p ≤ c) (hpq : p ≤ q) (hq : Even q) (hqk : q + k ≤ c) (hN' : c + 2 ≤ N) :
    eval T e tr δ N c [(p, Sum.inl true), Slice.box (q + 2) x] =
      eval T e tr δ N c [Slice.box q x, (p, Sum.inl true)] := by
  have hkc : c - k + k = c := Nat.sub_add_cancel (by omega)
  have hkc' : c - 0 + 2 - k + k = c + 2 := by omega
  have hS : shiftBy T e tr (q + 2) (x : B) ∈ T (c + 2) :=
    h.mono_le (by omega) (shiftBy_mem_level h (hq.add even_two) x.2)
  have key : down e (p + 1) (c + 1 - p) * shiftBy T e tr (q + 2) (x : B) =
      shiftBy T e tr q (x : B) * down e (p + 1) (c + 1 - p) := by
    have := down_mul_shiftBy_of_le (n := c - p) h hq hpq (by omega) x.2
    rwa [show c - p + 1 = c + 1 - p by omega] at this
  have hfit : Slice.Fits false c ((p, Sum.inl true) : Slice (Label T)) := hp
  have hpad := padTo_mul_sliceEl (δ := δ) h hfit (show c - 0 + 2 ≤ N by omega)
  rw [eval_pair, eval_pair]
  show (δ : ℂ) ^ (c + 1 - p) • (down e (p + 1) (c + 1 - p) * padTo e (c + 2) N) *
      (shiftBy T e tr (q + 2) (x : B) * padTo e (c - 0 + 2) N *
        padTo e (c - 0 + 2 - k + k) N) =
    shiftBy T e tr q (x : B) * padTo e c N *
      (sliceEl T e tr δ N (c - k + k) (p, Sum.inl true) * padTo e (c - k + k - 0 + 2) N)
  rw [hkc, hkc', mul_assoc (shiftBy T e tr q (x : B)), ← mul_assoc (padTo e c N), hpad]
  show (δ : ℂ) ^ (c + 1 - p) • (down e (p + 1) (c + 1 - p) * padTo e (c + 2) N) *
      (shiftBy T e tr (q + 2) (x : B) * padTo e (c + 2) N * padTo e (c + 2) N) =
    shiftBy T e tr q (x : B) *
      ((δ : ℂ) ^ (c + 1 - p) • (down e (p + 1) (c + 1 - p) * padTo e (c + 2) N) *
        padTo e (c + 2) N)
  rw [mul_assoc (shiftBy T e tr (q + 2) (x : B)), padTo_mul_self h, smul_mul_assoc,
    smul_mul_assoc, mul_smul_comm]
  congr 1
  calc down e (p + 1) (c + 1 - p) * padTo e (c + 2) N *
        (shiftBy T e tr (q + 2) (x : B) * padTo e (c + 2) N)
      = down e (p + 1) (c + 1 - p) * (padTo e (c + 2) N * shiftBy T e tr (q + 2) (x : B)) *
          padTo e (c + 2) N := by simp only [mul_assoc]
    _ = down e (p + 1) (c + 1 - p) * shiftBy T e tr (q + 2) (x : B) *
          (padTo e (c + 2) N * padTo e (c + 2) N) := by
        rw [padTo_mul_comm_of_mem h (c + 2) N hS]; simp only [mul_assoc]
    _ = shiftBy T e tr q (x : B) *
          (down e (p + 1) (c + 1 - p) * padTo e (c + 2) N * padTo e (c + 2) N) := by
        rw [key, padTo_mul_self h]; simp only [mul_assoc, padTo_mul_self h]

/-- Height exchange of a cup or a cap and a box at a distance on its right. -/
theorem eval_exchange_box_right (h : IsAlgebraicJonesTower T e tr) {N c c' p d k : ℕ}
    (s : Bool) (x : Label T k)
    (hv : Valid (L := Label T) false c
      [(p, Sum.inl s), Slice.box (p + (if s then 2 else 0) + d) x] c') (hN' : c + 4 ≤ N) :
    eval T e tr δ N c [(p, Sum.inl s), Slice.box (p + (if s then 2 else 0) + d) x] =
      eval T e tr δ N c [Slice.box (p + (if s then 0 else 2) + d) x, (p, Sum.inl s)] := by
  cases s
  · have hp : p + 2 ≤ c := hv.1
    have hb : p + 0 + d + k ≤ c - 2 + 0 := hv.2.1.1
    have hq : Even (p + 0 + d) := (shade_false_eq_false_iff _).1 hv.2.1.2
    have := eval_cup_box (δ := δ) (N := N) (q := p + 0 + d) h x hp (by omega) hq (by omega)
    rwa [show p + 0 + d + 2 = p + 2 + d by omega] at this
  · have hp : p ≤ c := hv.1
    have hb : p + 2 + d + k ≤ c - 0 + 2 := hv.2.1.1
    have hq : Even (p + 2 + d) := (shade_false_eq_false_iff _).1 hv.2.1.2
    have hq' : Even (p + 0 + d) := by
      rw [Nat.even_iff] at hq ⊢
      omega
    have := eval_cap_box (δ := δ) (N := N) (q := p + 0 + d) h x hp (by omega) hq' (by omega)
      (by omega)
    rwa [show p + 0 + d + 2 = p + 2 + d by omega] at this

end Tower

end Subfactor
