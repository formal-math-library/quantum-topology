/-
Composition and trace in the calculus of cups, caps and insertions.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.Calculus

/-!
# Boxes as maps

In the calculus of cups, caps and insertions an element of `gr s (c + b)` acts, as a map from `b`
to `c` strings, on the leftmost strings of other elements.  This file proves that the action is
associative, that nested cups are its identities, that it commutes with what happens on the
further strings, that the reflection reverses it, and that the closure of a composite does not
depend on the order of the factors.
-/

noncomputable section

namespace PlanarEmbedding

variable {W : Bool → Type*} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]

namespace SliceCalculus

variable (K : SliceCalculus W) {s t : Bool}

/-- A cup is the insertion of a cup on nothing. -/
theorem cup_eq_ins {p m : ℕ} {y : W s} (hy : y ∈ K.gr s m) (hp : p ≤ m) :
    K.cup p y = K.ins p (K.cup 0 (K.unit (shade s p))) y := by
  rw [K.ins_cup rfl (K.unit_mem _) hy hp le_rfl, K.unit_ins rfl hy hp, add_zero]

/-- Nested caps remove twice as many points as there are caps. -/
theorem contract_mem {b c m : ℕ} {y : W s} (hy : y ∈ K.gr s (m + (b + b))) (hc : c ≤ m) :
    K.contract c b y ∈ K.gr s m := by
  induction b generalizing c m with
  | zero => simpa using hy
  | succ b ih =>
    rw [contract_succ]
    exact K.cap_mem (ih (m := m + 2) (by convert hy using 2; omega) (by omega)) hc

/-- Nested caps are made of their outer and their inner ones. -/
theorem contract_add (a b c : ℕ) (y : W s) :
    K.contract c (a + b) y = K.contract c a (K.contract (c + a) b y) := by
  induction a generalizing c with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, contract_succ, contract_succ, ih (c + 1),
      show c + 1 + a = c + (a + 1) by omega]

/-- A cap on the right of nested caps may be moved above them. -/
theorem contract_cap_right {b c q m : ℕ} {y : W s} (hy : y ∈ K.gr s (m + 2 + (b + b)))
    (hcq : c ≤ q) (hq : q ≤ m) :
    K.contract c b (K.cap (q + (b + b)) y) = K.cap q (K.contract c b y) := by
  induction b generalizing c q m with
  | zero => simp
  | succ b ih =>
    rw [contract_succ, contract_succ, show q + (b + 1 + (b + 1)) = q + 2 + (b + b) by omega,
      ih (c := c + 1) (m := m + 2) (by convert hy using 2; omega) (by omega) (by omega)]
    exact K.cap_cap (K.contract_mem (by convert hy using 2; omega) (by omega)) hcq hq

/-- Disjoint sets of nested caps may exchange heights. -/
theorem contract_contract {a b c q m : ℕ} {y : W s}
    (hy : y ∈ K.gr s (m + (a + a) + (b + b))) (hcq : c ≤ q) (hq : q ≤ m) :
    K.contract c b (K.contract (q + (b + b)) a y) = K.contract q a (K.contract c b y) := by
  induction a generalizing q m with
  | zero => simp
  | succ a ih =>
    rw [contract_succ, contract_succ, K.contract_cap_right (m := m)
      (K.contract_mem (by convert hy using 2; omega) (by omega)) hcq hq]
    congr 1
    rw [show q + (b + b) + 1 = q + 1 + (b + b) by omega]
    exact ih (m := m + 2) (by convert hy using 2; omega) (by omega) (by omega)

/-- Nested caps may be moved below a box on their left. -/
theorem contract_ins_left {b c p m j : ℕ} {x : W t} {y : W s} (ht : t = shade s p)
    (hx : x ∈ K.gr t j) (hy : y ∈ K.gr s (m + (b + b))) (hpc : p ≤ c) (hc : c ≤ m) :
    K.contract (c + j) b (K.ins p x y) = K.ins p x (K.contract c b y) := by
  induction b generalizing c m with
  | zero => simp
  | succ b ih =>
    rw [contract_succ, contract_succ, show c + j + 1 = c + 1 + j by omega,
      ih (m := m + 2) (by convert hy using 2; omega) (by omega) (by omega)]
    exact K.cap_ins_right ht hx (K.contract_mem (by convert hy using 2; omega) (by omega)) hpc hc

/-- Nested caps may be moved below a box on their right. -/
theorem contract_ins_right {b c q m j : ℕ} {x : W t} {y : W s} (ht : t = shade s q)
    (hx : x ∈ K.gr t j) (hy : y ∈ K.gr s (m + (b + b))) (hcq : c ≤ q) (hq : q ≤ m) :
    K.contract c b (K.ins (q + (b + b)) x y) = K.ins q x (K.contract c b y) := by
  induction b generalizing c q m with
  | zero => simp
  | succ b ih =>
    rw [contract_succ, contract_succ, show q + (b + 1 + (b + 1)) = q + 2 + (b + b) by omega,
      ih (c := c + 1) (m := m + 2) (ht.trans (shade_add_two s q).symm)
        (by convert hy using 2; omega) (by omega) (by omega)]
    exact K.cap_ins_left ht hx (K.contract_mem (by convert hy using 2; omega) (by omega)) hcq hq

/-- Nested caps on a box may be drawn after the box is inserted. -/
theorem ins_contract {b c p m j : ℕ} {x : W t} {y : W s} (ht : t = shade s p)
    (hx : x ∈ K.gr t (j + (b + b))) (hy : y ∈ K.gr s m) (hc : c ≤ j) (hp : p ≤ m) :
    K.ins p (K.contract c b x) y = K.contract (p + c) b (K.ins p x y) := by
  induction b generalizing c j with
  | zero => simp
  | succ b ih =>
    rw [contract_succ, contract_succ, K.ins_cap ht
      (K.contract_mem (m := j + 2) (by convert hx using 2; omega) (by omega)) hy hp hc]
    congr 1
    rw [show p + c + 1 = p + (c + 1) by omega]
    exact ih (j := j + 2) (by convert hx using 2; omega) (by omega)

/-- Nested caps may be moved below a cup on their left. -/
theorem contract_cup_left {b c p m : ℕ} {y : W s} (hy : y ∈ K.gr s (m + (b + b))) (hpc : p ≤ c)
    (hc : c ≤ m) : K.contract (c + 2) b (K.cup p y) = K.cup p (K.contract c b y) := by
  rw [K.cup_eq_ins hy (by omega), K.cup_eq_ins (K.contract_mem hy hc) (by omega)]
  exact K.contract_ins_left rfl (K.cup_mem (m := 0) (K.unit_mem _) le_rfl) hy hpc hc

/-- The identity of `n` strings has `2 * n` points. -/
theorem idn_mem (n : ℕ) : K.idn s n ∈ K.gr s (n + n) := by
  induction n with
  | zero => exact K.unit_mem s
  | succ n ih => rw [idn_succ]; convert K.cup_mem ih (p := n) (by omega) using 2; omega

/-- The action of a box gives the expected number of points. -/
theorem act_mem {c b r : ℕ} {f y : W s} (hf : f ∈ K.gr s (c + b)) (hy : y ∈ K.gr s (b + r)) :
    K.act c b f y ∈ K.gr s (c + r) := by
  refine K.contract_mem ?_ (by omega)
  convert K.ins_mem (shade_zero s).symm hf hy (Nat.zero_le _) using 2
  omega

/-- Bending one more string: one more cap. -/
theorem act_succ (c b : ℕ) (f y : W s) :
    K.act c (b + 1) f y = K.cap c (K.act (c + 1) b f y) := rfl

/-- Acting commutes with a cap on the further strings. -/
theorem act_cap {c b r q : ℕ} {f y : W s} (hf : f ∈ K.gr s (c + b))
    (hy : y ∈ K.gr s (b + r + 2)) (hq : q ≤ r) :
    K.act c b f (K.cap (b + q) y) = K.cap (c + q) (K.act c b f y) := by
  rw [act_apply, act_apply,
    ← K.cap_ins_right (shade_zero s).symm hf hy (Nat.zero_le _) (show b + q ≤ b + r by omega),
    show b + q + (c + b) = c + q + (b + b) by omega]
  refine K.contract_cap_right (m := c + r) ?_ (by omega) (by omega)
  convert K.ins_mem (shade_zero s).symm hf hy (Nat.zero_le _) using 2
  omega

/-- Acting commutes with inserting a box among the further strings. -/
theorem act_ins {c b r q j : ℕ} {f y : W s} {x : W t} (hpar : Even (c + b))
    (ht : t = shade s (b + q)) (hf : f ∈ K.gr s (c + b)) (hx : x ∈ K.gr t j)
    (hy : y ∈ K.gr s (b + r)) (hq : q ≤ r) :
    K.act c b f (K.ins (b + q) x y) = K.ins (c + q) x (K.act c b f y) := by
  have ht' : t = shade s (b + q + (c + b)) := ht.trans (shade_add_even _ _ hpar).symm
  rw [act_apply, act_apply,
    K.ins_comm (shade_zero s).symm ht ht' hf hx hy (Nat.zero_le _) (by omega),
    show b + q + (c + b) = c + q + (b + b) by omega]
  refine K.contract_ins_right (m := c + r) ?_ hx ?_ (by omega) (by omega)
  · rw [ht', show b + q + (c + b) = c + q + (b + b) by omega, shade_add_even _ _ ⟨b, rfl⟩]
  · convert K.ins_mem (shade_zero s).symm hf hy (Nat.zero_le _) using 2
    omega

/-- Acting commutes with a cup among the further strings. -/
theorem act_cup {c b r q : ℕ} {f y : W s} (hpar : Even (c + b)) (hf : f ∈ K.gr s (c + b))
    (hy : y ∈ K.gr s (b + r)) (hq : q ≤ r) :
    K.act c b f (K.cup (b + q) y) = K.cup (c + q) (K.act c b f y) := by
  rw [K.cup_eq_ins hy (by omega), K.cup_eq_ins (K.act_mem hf hy) (by omega)]
  rw [K.act_ins hpar rfl hf (K.cup_mem (m := 0) (K.unit_mem _) le_rfl) hy hq]
  have e : shade s (b + q) = shade s (c + q) := by
    rw [← shade_add_even s (b + q) hpar, show b + q + (c + b) = c + q + (b + b) by omega,
      shade_add_even _ _ ⟨b, rfl⟩]
  rw [e]

/-- The action is associative: `f` may be applied before or after the further `m` strings of
`g` are used. -/
theorem act_assoc_add {c b m a r : ℕ} {f g y : W s} (hf : f ∈ K.gr s (c + b))
    (hg : g ∈ K.gr s (b + m + a)) (hy : y ∈ K.gr s (a + r)) :
    K.act (c + m) a (K.act c b f g) y = K.act c b f (K.act (b + m) a g y) := by
  have hfg : K.ins 0 f g ∈ K.gr s (c + m + a + (b + b)) := by
    convert K.ins_mem (shade_zero s).symm hf hg (Nat.zero_le _) using 2
    omega
  have hgy : K.ins 0 g y ∈ K.gr s (r + b + m + (a + a)) := by
    convert K.ins_mem (shade_zero s).symm hg hy (Nat.zero_le _) using 2
    omega
  have hall : K.ins 0 f (K.ins 0 g y) ∈ K.gr s (c + m + r + (a + a) + (b + b)) := by
    convert K.ins_mem (shade_zero s).symm hf hgy (Nat.zero_le _) using 2
    omega
  simp only [act_apply]
  rw [K.ins_contract (shade_zero s).symm hfg hy (by omega) (Nat.zero_le _), Nat.zero_add,
    K.ins_ins (shade_zero s).symm (shade_zero s).symm hg hf hy (Nat.zero_le _) (Nat.zero_le _),
    ← K.contract_ins_left (shade_zero s).symm hf hgy (Nat.zero_le (b + m)) (by omega),
    show b + m + (c + b) = c + m + (b + b) by omega,
    K.contract_contract hall (by omega) (by omega)]

/-- The action is associative. -/
theorem act_assoc {c b a r : ℕ} {f g y : W s} (hf : f ∈ K.gr s (c + b))
    (hg : g ∈ K.gr s (b + a)) (hy : y ∈ K.gr s (a + r)) :
    K.act c a (K.act c b f g) y = K.act c b f (K.act b a g y) :=
  K.act_assoc_add (m := 0) hf hg hy

/-- Nested cups act as the identity. -/
theorem idn_act {n r : ℕ} {y : W s} (hy : y ∈ K.gr s (n + r)) : K.act n n (K.idn s n) y = y := by
  induction n generalizing r with
  | zero =>
    rw [act_apply, contract_zero, idn_zero]
    exact K.unit_ins (shade_zero s).symm hy (Nat.zero_le _)
  | succ n ih =>
    have hy' : y ∈ K.gr s (n + (r + 1)) := by convert hy using 2; omega
    have hz := K.ins_mem (shade_zero s).symm (K.idn_mem (s := s) n) hy' (Nat.zero_le _)
    rw [act_apply, idn_succ,
      K.ins_cup (shade_zero s).symm (K.idn_mem n) hy' (Nat.zero_le _) (by omega), Nat.zero_add,
      contract_succ, show n + 1 + 1 = n + 2 by omega,
      K.contract_cup_left (m := n + (r + 1)) hz le_rfl (by omega)]
    rw [show K.contract n n (K.ins 0 (K.idn s n) y) = y from ih hy']
    exact K.cap_succ_cup hy' (by omega)

/-- Acting on nested cups gives the box back. -/
theorem act_idn {c b : ℕ} {f : W s} (hf : f ∈ K.gr s (c + b)) (hpar : Even (c + b)) :
    K.act c b f (K.idn s b) = f := by
  induction b generalizing c with
  | zero => exact K.ins_unit hf
  | succ b ih =>
    have hf' : f ∈ K.gr s (c + 1 + b) := by convert hf using 2; omega
    have hpar' : Even (c + 1 + b) := by convert hpar using 1; omega
    rw [act_succ, idn_succ, show K.cup b (K.idn s b) = K.cup (b + 0) (K.idn s b) from rfl,
      K.act_cup hpar' hf' (K.idn_mem b) (Nat.zero_le _), ih hf' hpar', Nat.add_zero]
    exact K.cap_cup_succ hf (by omega)

/-- A box with one more string on its right acts as the box itself. -/
theorem cup_act {c b r : ℕ} {f y : W s} (hf : f ∈ K.gr s (c + b))
    (hy : y ∈ K.gr s (b + 1 + r)) : K.act (c + 1) (b + 1) (K.cup c f) y = K.act c b f y := by
  have hy' : y ∈ K.gr s (b + (1 + r)) := by convert hy using 2; omega
  rw [act_apply, K.ins_cup (shade_zero s).symm hf hy (Nat.zero_le _) (by omega), Nat.zero_add,
    contract_succ, show c + 1 + 1 = c + 2 by omega, K.contract_cup_left (m := c + (1 + r))
      (by convert K.ins_mem (shade_zero s).symm hf hy (Nat.zero_le _) using 2; omega) le_rfl
      (by omega)]
  exact K.cap_succ_cup (K.act_mem hf hy') (by omega)

/-- A cup among the output strings may be drawn in the box. -/
theorem cup_act_left {c b r q : ℕ} {f y : W s} (hf : f ∈ K.gr s (c + b))
    (hy : y ∈ K.gr s (b + r)) (hq : q ≤ c) :
    K.act (c + 2) b (K.cup q f) y = K.cup q (K.act c b f y) := by
  rw [act_apply, K.ins_cup (shade_zero s).symm hf hy (Nat.zero_le _) (by omega), Nat.zero_add,
    K.contract_cup_left (m := c + r)
      (by convert K.ins_mem (shade_zero s).symm hf hy (Nat.zero_le _) using 2; omega) hq (by omega),
    act_apply]

/-- A box inserted among the output strings may be inserted in the box. -/
theorem ins_act_left {c b r q j : ℕ} {f y : W s} {x : W t} (ht : t = shade s q)
    (hf : f ∈ K.gr s (c + b)) (hx : x ∈ K.gr t j) (hy : y ∈ K.gr s (b + r)) (hq : q ≤ c) :
    K.act (c + j) b (K.ins q x f) y = K.ins q x (K.act c b f y) := by
  rw [act_apply, K.ins_ins (shade_zero s).symm ht hf hx hy (Nat.zero_le _) (by omega),
    Nat.zero_add, act_apply, K.contract_ins_left (m := c + r) ht hx
      (by convert K.ins_mem (shade_zero s).symm hf hy (Nat.zero_le _) using 2; omega) hq (by omega)]

/-- A string of the box bent around: the last input string becomes the last output string. -/
theorem act_cup_self {c k r : ℕ} {g y : W s} (hpar : Even (c + 1 + k))
    (hg : g ∈ K.gr s (c + (k + 1))) (hy : y ∈ K.gr s (k + r)) :
    K.act c (k + 1) g (K.cup k y) = K.act (c + 1) k g y := by
  have hg' : g ∈ K.gr s (c + 1 + k) := by convert hg using 2; omega
  rw [act_succ, show K.cup k y = K.cup (k + 0) y from rfl,
    K.act_cup hpar hg' hy (Nat.zero_le _), Nat.add_zero]
  exact K.cap_cup_succ (K.act_mem hg' hy) (by omega)

/-- Two boxes side by side, in either order of drawing. -/
theorem ins_zero_comm {i j : ℕ} {f g : W s} (hf : f ∈ K.gr s i) (hg : g ∈ K.gr s j)
    (hi : Even i) : K.ins 0 f g = K.ins i g f := by
  have h := K.ins_comm (shade_zero s).symm (shade_zero s).symm
    (show s = shade s (0 + i) by rw [Nat.zero_add, shade_even s hi]) hf hg (K.unit_mem s)
    le_rfl le_rfl
  rwa [K.ins_unit hg, K.ins_unit hf, Nat.zero_add] at h

/-- The full closure of two boxes side by side does not depend on their order. -/
theorem contract_ins_symm {n : ℕ} {f g : W s} (hn : Even n) (hf : f ∈ K.gr s n)
    (hg : g ∈ K.gr s n) : K.contract 0 n (K.ins 0 g f) = K.contract 0 n (K.ins 0 f g) := by
  have hs : s = shade s n := (shade_even s hn).symm
  have hs' : s = shade s (n + n) := by rw [shade_add_even s n hn]; exact hs
  have hnest := K.idn_mem (s := s) n
  have h1 : K.ins n f (K.idn s n) ∈ K.gr s (n + (n + n)) := by
    convert K.ins_mem hs hf hnest (by omega) using 2; omega
  have hg2 : K.ins 0 g (K.idn s n) ∈ K.gr s (n + (n + n)) :=
    by convert K.ins_mem (shade_zero s).symm hg hnest (Nat.zero_le _) using 2; omega
  have hall : K.ins (n + n) f (K.ins 0 g (K.idn s n)) ∈ K.gr s (0 + (n + n) + (n + n)) := by
    convert K.ins_mem hs' hf hg2 (by omega) using 2; omega
  conv_lhs => rw [← K.turn hn hf]
  rw [← K.contract_ins_left (shade_zero s).symm hg h1 (Nat.zero_le n) le_rfl,
    K.ins_comm (shade_zero s).symm hs hs' hg hf hnest (Nat.zero_le _) (by omega)]
  have h2 := K.contract_contract hall le_rfl le_rfl
  rw [Nat.zero_add] at h2
  rw [h2]
  have h3 := K.contract_ins_right (c := 0) (shade_zero s).symm hf hg2 le_rfl (Nat.zero_le n)
  rw [Nat.zero_add] at h3
  rw [h3]
  have h4 : K.act 0 n g (K.idn s n) = g :=
    K.act_idn (by rwa [Nat.zero_add]) (by rwa [Nat.zero_add])
  rw [act_apply] at h4
  rw [h4]

/-- The closure of a composite does not depend on the order of the factors. -/
theorem contract_act_comm {a b : ℕ} {f g : W s} (hpar : Even (a + b))
    (hf : f ∈ K.gr s (a + b)) (hg : g ∈ K.gr s (b + a)) :
    K.contract 0 a (K.act a b f g) = K.contract 0 b (K.act b a g f) := by
  have h1 := K.contract_add a b 0 (K.ins 0 f g)
  have h2 := K.contract_add b a 0 (K.ins 0 g f)
  rw [Nat.zero_add] at h1 h2
  rw [act_apply, act_apply, ← h1, ← h2, Nat.add_comm b a]
  exact (K.contract_ins_symm hpar hf (by rwa [Nat.add_comm] at hg)).symm

end SliceCalculus

namespace StarCalculus

variable (K : StarCalculus W) {s : Bool}

/-- Reflection of nested caps. -/
theorem adj_contract {b c d : ℕ} {y : W s} (hy : y ∈ K.gr s (c + d + (b + b))) :
    K.adj (K.contract c b y) = K.contract d b (K.adj y) := by
  induction b generalizing c d with
  | zero => simp
  | succ b ih =>
    rw [SliceCalculus.contract_succ, SliceCalculus.contract_succ,
      K.adj_cap (m := c + d) (K.contract_mem (by convert hy using 2; omega) (by omega)) (by omega),
      ih (c := c + 1) (d := d + 1) (by convert hy using 2; omega), Nat.add_sub_cancel_left]

/-- Reflection fixes nested cups. -/
theorem adj_idn (n : ℕ) : K.adj (K.idn s n) = K.idn s n := by
  induction n with
  | zero => exact K.adj_unit s
  | succ n ih =>
    rw [SliceCalculus.idn_succ, K.adj_cup (K.idn_mem n) (by omega), ih, Nat.add_sub_cancel]

/-- Reflection reverses the action. -/
theorem adj_act {c b a : ℕ} {f g : W s} (hpar : Even (b + a)) (hf : f ∈ K.gr s (c + b))
    (hg : g ∈ K.gr s (b + a)) :
    K.adj (K.act c b f g) = K.act a b (K.adj g) (K.adj f) := by
  have hfg : K.ins 0 f g ∈ K.gr s (c + a + (b + b)) := by
    convert K.ins_mem (shade_zero s).symm hf hg (Nat.zero_le _) using 2
    omega
  rw [SliceCalculus.act_apply, SliceCalculus.act_apply, K.adj_contract hfg,
    K.adj_ins (shade_zero s).symm hf hg (Nat.zero_le _), Nat.sub_zero,
    K.ins_zero_comm (K.adj_mem hg) (K.adj_mem hf) hpar]

end StarCalculus

end PlanarEmbedding

end
