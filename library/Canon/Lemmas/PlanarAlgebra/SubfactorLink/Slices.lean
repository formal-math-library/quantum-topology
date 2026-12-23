/-
The action of a box among other strings, in a calculus of cups, caps and insertions.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.Frame

/-!
# Boxes acting among other strings

A slice of a tangle that is read from the top to the bottom acts on the boxes below it.  A cup, a
cap and a box are all boxes with `c` output and `b` input strings that act at a position `i`, and
this file proves the relations of isotopy for these actions: distant actions commute, the
identity acts trivially and a box may make a full turn.

## Main definitions and results

* `PlanarEmbedding.SliceCalculus.actAt`: a box acting at a position.
* `PlanarEmbedding.SliceCalculus.actAt_exchange`: distant actions commute.
* `PlanarEmbedding.StarCalculus.actAt_turn_left`,
  `PlanarEmbedding.StarCalculus.actAt_turn_right`: the two full turns.
-/

noncomputable section

namespace PlanarEmbedding

variable {W : Bool → Type*} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]

namespace SliceCalculus

variable (K : SliceCalculus W) {s t t' : Bool}

/-- Apply `x`, read as a map from `b` to `c` points, to the `b` points after the first `i`. -/
def actAt (i c b : ℕ) : W t →ₗ[ℂ] W s →ₗ[ℂ] W s :=
  (K.ins i).compr₂ (K.contract (i + c) b)

/-- The action at a position is the insertion followed by the contraction. -/
theorem actAt_apply (i c b : ℕ) (x : W t) (y : W s) :
    K.actAt i c b x y = K.contract (i + c) b (K.ins i x y) := rfl

/-- At the position `0` this is the action of the calculus. -/
theorem actAt_zero (c b : ℕ) (x y : W s) : K.actAt 0 c b x y = K.act c b x y := by
  rw [actAt_apply, act_apply, Nat.zero_add]

/-- The action gives the expected number of points. -/
theorem actAt_mem {i c b r : ℕ} {x : W t} {y : W s} (ht : t = shade s i)
    (hx : x ∈ K.gr t (c + b)) (hy : y ∈ K.gr s (i + b + r)) :
    K.actAt i c b x y ∈ K.gr s (i + c + r) :=
  K.contract_mem (K.mem_of_eq (K.ins_mem ht hx hy (by omega)) (by omega)) (by omega)

/-- The two points of a cup. -/
theorem arc_mem (t : Bool) : K.cup 0 (K.unit t) ∈ K.gr t 2 :=
  K.cup_mem (K.unit_mem t) le_rfl

/-- A cup is the action of an arc with two output points. -/
theorem cup_eq_actAt {i m : ℕ} {y : W s} (hy : y ∈ K.gr s m) (hi : i ≤ m) :
    K.cup i y = K.actAt i 2 0 (K.cup 0 (K.unit (shade s i))) y := by
  rw [actAt_apply, contract_zero, K.cup_eq_ins hy hi]

/-- A cap is the action of an arc with two input points. -/
theorem cap_eq_actAt {i r : ℕ} {y : W s} (hy : y ∈ K.gr s (i + 2 + r)) :
    K.cap i y = K.actAt i 0 2 (K.cup 0 (K.unit (shade s i))) y := by
  rw [actAt_apply, ← K.cup_eq_ins hy (by omega), Nat.add_zero, contract_succ, contract_succ,
    contract_zero, K.cap_succ_cup hy (by omega)]

/-- **Actions on strings side by side commute.** -/
theorem actAt_exchange {i c b d c' b' r : ℕ} {x : W t} {x' : W t'} {y : W s}
    (ht : t = shade s i) (hpar : Even (c + b)) (hx : x ∈ K.gr t (c + b))
    (ht' : t' = shade s (i + b + d)) (hx' : x' ∈ K.gr t' (c' + b'))
    (hy : y ∈ K.gr s (i + b + d + b' + r)) :
    K.actAt i c b x (K.actAt (i + b + d) c' b' x' y) =
      K.actAt (i + c + d) c' b' x' (K.actAt i c b x y) := by
  have hp : i + b + d ≤ i + b + d + b' + r := by omega
  have hy' : K.ins (i + b + d) x' y ∈ K.gr s (i + b + d + c' + r + (b' + b')) :=
    K.mem_of_eq (K.ins_mem ht' hx' hy hp) (by omega)
  have e : shade s (i + c + d) = t' := by
    rw [ht', ← shade_add_even s (i + b + d) hpar,
      show i + b + d + (c + b) = i + c + d + (b + b) by omega, shade_add_even _ _ ⟨b, rfl⟩]
  have hin : K.ins i x y ∈ K.gr s (i + c + d + b' + r + (b + b)) :=
    K.mem_of_eq (K.ins_mem ht hx hy (by omega)) (by omega)
  have hall : K.ins (i + b + d + (c + b)) x' (K.ins i x y) ∈
      K.gr s (i + c + d + c' + r + (b' + b') + (b + b)) :=
    K.mem_of_eq (K.ins_mem (by rw [shade_add_even _ _ hpar, ht']) hx'
      (K.ins_mem ht hx hy (by omega)) (by omega)) (by omega)
  simp only [actAt_apply]
  rw [← K.contract_ins_left ht hx hy' (show i ≤ i + b + d + c' by omega) (by omega),
    K.ins_comm ht ht' (by rw [shade_add_even _ _ hpar, ht']) hx hx' hy (by omega) hp,
    show i + b + d + c' + (c + b) = i + c + d + c' + (b + b) by omega,
    K.contract_contract hall (show i + c ≤ i + c + d + c' by omega) (by omega),
    show i + b + d + (c + b) = i + c + d + (b + b) by omega,
    K.contract_ins_right (m := i + c + d + b' + r) e.symm hx' hin (by omega) (by omega)]

/-- A box inserted after an action is an action on the inserted box. -/
theorem ins_actAt {p i c b r m : ℕ} {z : W t'} {f : W t} {y : W s} (ht : t = shade s p)
    (ht' : t' = shade t i) (hz : z ∈ K.gr t' (c + b)) (hf : f ∈ K.gr t (i + b + r))
    (hy : y ∈ K.gr s m) (hp : p ≤ m) :
    K.ins p (K.actAt i c b z f) y = K.actAt (p + i) c b z (K.ins p f y) := by
  rw [actAt_apply, actAt_apply,
    K.ins_contract ht (j := i + c + r) (K.mem_of_eq (K.ins_mem ht' hz hf (by omega)) (by omega))
      hy (by omega) hp,
    K.ins_ins ht ht' hf hz hy hp (by omega), Nat.add_assoc p i c]

/-- An action on the output strings of an action may be made in the box. -/
theorem actAt_actAt {p i c b r B R : ℕ} {z : W t'} {f : W t} {y : W s} (ht : t = shade s p)
    (ht' : t' = shade t i) (hz : z ∈ K.gr t' (c + b)) (hf : f ∈ K.gr t (i + b + r + B))
    (hy : y ∈ K.gr s (p + B + R)) :
    K.actAt (p + i) c b z (K.actAt p (i + b + r) B f y) =
      K.actAt p (i + c + r) B (K.actAt i c b z f) y := by
  have hz' : t' = shade s (p + i) := by rw [shade_add, ← ht, ht']
  have hfy : K.ins p f y ∈ K.gr s (p + (i + b + r) + R + (B + B)) :=
    K.mem_of_eq (K.ins_mem ht hf hy (by omega)) (by omega)
  have hall : K.ins (p + i) z (K.ins p f y) ∈ K.gr s (p + i + c + r + R + (B + B) + (b + b)) :=
    K.mem_of_eq (K.ins_mem hz' hz hfy (by omega)) (by omega)
  rw [actAt_apply K p (i + c + r) B,
    K.ins_actAt (r := r + B) ht ht' hz (K.mem_of_eq hf (by omega)) hy (by omega)]
  simp only [actAt_apply]
  rw [← K.contract_ins_left hz' hz hfy (show p + i ≤ p + (i + b + r) by omega) (by omega),
    show p + (i + b + r) + (c + b) = p + (i + c + r) + (b + b) by omega,
    K.contract_contract (K.mem_of_eq hall (by omega))
      (show p + i + c ≤ p + (i + c + r) by omega)
      (show p + (i + c + r) ≤ p + i + c + r + R by omega)]

/-- The identity of `n` strings acts trivially at every position. -/
theorem actAt_idn {i n r : ℕ} {y : W s} (hy : y ∈ K.gr s (i + n + r)) :
    K.actAt i n n (K.idn (shade s i) n) y = y := by
  induction n generalizing r with
  | zero =>
    rw [actAt_apply, contract_zero, idn_zero, K.unit_ins rfl hy (by omega)]
  | succ n ih =>
    have hy' : y ∈ K.gr s (i + n + (r + 1)) := K.mem_of_eq hy (by omega)
    have hz := K.ins_mem rfl (K.idn_mem (s := shade s i) n) hy' (show i ≤ i + n + (r + 1) by omega)
    rw [actAt_apply, idn_succ, K.ins_cup rfl (K.idn_mem n) hy' (by omega) (by omega),
      contract_succ, show i + (n + 1) + 1 = i + n + 2 by omega,
      K.contract_cup_left (m := i + n + (r + 1)) (K.mem_of_eq hz (by omega)) le_rfl (by omega),
      show K.contract (i + n) n (K.ins i (K.idn (shade s i) n) y) = y from ih hy',
      show i + (n + 1) = i + n + 1 by omega]
    exact K.cap_succ_cup hy' (by omega)

/-- Nested cups around nested cups. -/
theorem idn_add (a b : ℕ) : K.idn s (a + b) = K.ins a (K.idn (shade s a) b) (K.idn s a) := by
  induction b with
  | zero => rw [Nat.add_zero, idn_zero, K.unit_ins rfl (K.idn_mem a) (by omega)]
  | succ b ih =>
    rw [← Nat.add_assoc, idn_succ, ih, idn_succ,
      K.ins_cup rfl (K.idn_mem b) (K.idn_mem a) (by omega) (by omega)]

/-- A full turn of the box that acts, with the strings led around on the right. -/
theorem actAt_turn_left {i k r : ℕ} {x : W t} {y : W s} (ht : t = shade s i)
    (hx : x ∈ K.gr t (k + k)) (hy : y ∈ K.gr s (i + k + r)) :
    K.contract (i + k) (k + k)
        (K.actAt (i + (k + k)) k k x (K.ins i (K.idn (shade s i) (k + k)) y)) =
      K.actAt i k k x y := by
  subst ht
  have hn : Even (k + k) := ⟨k, rfl⟩
  have hX : K.ins (k + k) x (K.idn (shade s i) (k + k)) ∈
      K.gr (shade s i) (k + k + ((k + k) + (k + k))) :=
    K.mem_of_eq (K.ins_mem (by rw [shade_even _ hn]) hx (K.idn_mem _) (by omega)) (by omega)
  conv_rhs => rw [actAt_apply, ← K.turn hn hx]
  rw [actAt_apply, K.ins_contract rfl hX hy (by omega) (by omega),
    K.ins_ins rfl (by rw [shade_even _ hn]) (K.idn_mem _) hx hy (by omega) (by omega),
    show i + (k + k) + k = i + k + (k + k) by omega, ← K.contract_add (k + k) k (i + k),
    show i + (k + k) = i + k + k by omega, ← K.contract_add k (k + k) (i + k),
    show k + (k + k) = k + k + k by omega]

end SliceCalculus

namespace StarCalculus

variable (K : StarCalculus W) {s t : Bool}

/-- A full turn of a box in the other direction. -/
theorem turn' {n : ℕ} {x : W s} (hn : Even n) (hx : x ∈ K.gr s n) :
    K.contract 0 n (K.ins n x (K.idn s n)) = x := by
  have hs : s = shade s n := (shade_even s hn).symm
  have hX : K.ins n (K.adj x) (K.idn s n) ∈ K.gr s (n + 0 + (n + n)) :=
    K.mem_of_eq (K.ins_mem hs (K.adj_mem hx) (K.idn_mem n) (by omega)) (by omega)
  have h := congrArg K.adj (K.turn hn (K.adj_mem hx))
  rw [K.adj_adj] at h
  refine Eq.trans ?_ h
  change _ = K.adj (K.contract n n _)
  rw [K.adj_contract hX, K.adj_ins hs (K.adj_mem hx) (K.idn_mem n) (by omega), K.adj_adj,
    K.adj_idn, Nat.add_sub_cancel]

/-- A full turn of the box that acts, with the strings led around on the left. -/
theorem actAt_turn_right {i k r : ℕ} {x : W t} {y : W s} (ht : t = shade s i)
    (hx : x ∈ K.gr t (k + k)) (hy : y ∈ K.gr s (i + k + r)) :
    K.contract i (k + k)
        (K.actAt (i + (k + k)) k k x (K.ins (i + k) (K.idn (shade s (i + k)) (k + k)) y)) =
      K.actAt i k k x y := by
  subst ht
  have hn : Even (k + k) := ⟨k, rfl⟩
  have htk : shade s i = shade s (i + k + k) := by
    rw [Nat.add_assoc, shade_add_even _ _ hn]
  have hX : K.ins (k + k) x (K.idn (shade s i) (k + k)) ∈
      K.gr (shade s i) (k + k + ((k + k) + (k + k))) :=
    K.mem_of_eq (K.ins_mem (by rw [shade_even _ hn]) hx (K.idn_mem _) (by omega)) (by omega)
  have hI := K.ins_mem (s := s) (t := shade s i) rfl (K.idn_mem (k + k)) hy (by omega)
  have hI' : K.ins (i + k) (K.idn (shade s (i + k)) k) y ∈ K.gr s (i + k + r + (k + k)) :=
    K.ins_mem rfl (K.idn_mem k) hy (by omega)
  -- the box of the identity on `k + k` strings, partly contracted with `y`
  have hleft : K.contract (i + k + (k + k)) k (K.ins i (K.idn (shade s i) (k + k)) y) =
      K.ins (i + k) (K.idn (shade s (i + k)) k) y := by
    have hB := K.ins_mem (s := s) (t := shade s i) rfl (K.idn_mem k) hy (by omega)
    rw [K.idn_add, ← shade_add,
      K.ins_ins rfl (shade_add s i k) (K.idn_mem k) (K.idn_mem k) hy (by omega) (by omega),
      K.contract_ins_left (m := i + k + r) rfl (K.idn_mem k)
        (K.mem_of_eq hB (by omega)) le_rfl (by omega)]
    exact congrArg _ (K.actAt_idn hy)
  have hright : K.contract (i + k + (k + k)) k
      (K.ins (i + (k + k)) x (K.ins (i + k) (K.idn (shade s (i + k)) (k + k)) y)) =
      K.ins (i + (k + k)) x (K.ins (i + k) (K.idn (shade s (i + k)) k) y) := by
    have e : shade (shade s (i + k)) k = shade s i := by rw [← shade_add, ← htk]
    have hx0 : K.ins 0 x (K.idn (shade s i) k) ∈ K.gr (shade s i) (k + k + (k + k)) :=
      K.mem_of_eq (K.ins_mem rfl hx (K.idn_mem k) (by omega)) (by omega)
    rw [K.idn_add k k, e,
      K.ins_ins rfl e.symm (K.idn_mem k) (K.idn_mem k) hy (by omega) (by omega),
      show i + (k + k) = i + k + k + 0 by omega,
      ← K.ins_ins (q := 0) htk (shade_zero _).symm (K.idn_mem k) hx hI' (by omega) (by omega),
      Nat.add_zero,
      show i + k + (k + k) = i + k + k + k by omega,
      ← K.ins_contract htk hx0 hI' (by omega) (by omega)]
    exact congrArg (fun z => K.ins (i + k + k) z _) (K.act_idn hx hn)
  have hall : K.ins (i + (k + k)) x (K.ins i (K.idn (shade s i) (k + k)) y) ∈
      K.gr s (i + k + r + (k + k) + ((k + k) + (k + k))) :=
    K.mem_of_eq (K.ins_mem (by rw [shade_add_even _ _ hn]) hx hI (by omega)) (by omega)
  conv_rhs => rw [SliceCalculus.actAt_apply, ← K.turn' hn hx]
  rw [K.ins_contract rfl hX hy (by omega) (by omega), Nat.add_zero,
    K.ins_ins rfl (by rw [shade_even _ hn]) (K.idn_mem _) hx hy (by omega) (by omega),
    ← K.contract_contract (m := i + k + r) (q := i + k) (K.mem_of_eq hall (by omega))
      (by omega) (by omega),
    show i + k + (k + k + (k + k)) = i + k + (k + k) + (k + k) by omega,
    K.contract_ins_left (m := i + k + r + (k + k)) (c := i + k + (k + k))
      (by rw [shade_add_even _ _ hn]) hx (K.mem_of_eq hI (by omega)) (by omega) (by omega),
    hleft, SliceCalculus.actAt_apply,
    show i + (k + k) + k = i + k + (k + k) by omega, hright]

end StarCalculus

end PlanarEmbedding

end
