import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalModel

/-!
# Petals closed by twisted caps

Let every petal of a row carry an element `C` closing two strands such that two nested copies of
`C` turn a cup on either side into the cap on the other side, as a cap twisted by a symmetry of the
strands does. Closing all petals by nested copies of these elements is then a petal model: the
generators slide over the holes.

## Main definitions

* `Canon.StrandShift.twistedArcs`: nested copies of one element;
* `Canon.StrandShift.petalClosure`: the closure of the first petals of a row;
* `Canon.StrandShift.twistPower`: one endomorphism of a strand on each of a block of strands;
* `Canon.StrandShift.IsTwist.petalModel`: the model of the closures followed by a linear map.
-/

noncomputable section

namespace Canon.StrandShift

variable {K : Type*} [Field K] {δ : K} {R : Type*} [Ring R] [Algebra K R] (S : StrandShift δ R)
  {g : ℕ}

/-- Nested copies of an element that closes two strands. -/
def twistedArcs (C : R) : ℕ → R
  | 0 => 1
  | x + 1 => twistedArcs C x * S.sh x C

@[simp] theorem twistedArcs_zero (C : R) : S.twistedArcs C 0 = 1 := rfl

theorem twistedArcs_succ (C : R) (x : ℕ) :
    S.twistedArcs C (x + 1) = S.twistedArcs C x * S.sh x C := rfl

@[simp] theorem twistedArcs_one (C : R) : S.twistedArcs C 1 = C := by
  simp [twistedArcs]

/-- Nested arcs, cut in two. -/
theorem twistedArcs_add (C : R) (k r : ℕ) :
    S.twistedArcs C (k + r) = S.twistedArcs C k * S.sh k (S.twistedArcs C r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← add_assoc, twistedArcs_succ, ih, twistedArcs_succ, map_mul, S.sh_sh rfl, mul_assoc]

theorem twistedArcs_succ' (C : R) (x : ℕ) :
    S.twistedArcs C (x + 1) = C * S.shift (S.twistedArcs C x) := by
  rw [add_comm, twistedArcs_add, twistedArcs_one]
  rfl

theorem isHom_twistedArcs {C : R} (hC : S.IsHom 2 0 C) (x : ℕ) :
    S.IsHom (2 * x) 0 (S.twistedArcs C x) := by
  induction x with
  | zero => exact .one
  | succ x ih =>
    have h := (hC.sh x).stable x
    rw [show x + 2 + x = 2 * (x + 1) by omega, show x + 0 + x = 2 * x by omega] at h
    exact ih.mul h

/-- An element closing two strands that carries cups across a hole. -/
structure IsTwist (C : R) : Prop where
  /-- It closes two strands. -/
  isHom : S.IsHom 2 0 C
  /-- Two nested copies turn a cup on the left into a cap on the right. -/
  cupLeft : C * S.shift C * S.cup = S.cap
  /-- Two nested copies turn a cup on the right into a cap on the left. -/
  cupRight : C * S.shift C * S.sh 2 S.cup = S.cap

variable {S}

theorem IsTwist.twistedArcs_mul_sh_cup_left {C : R} (h : S.IsTwist C) (k r : ℕ) :
    S.twistedArcs C (k + 2 + r) * S.sh k S.cup =
      S.twistedArcs C (k + r) * S.sh (k + r + r) S.cap := by
  have h2 : S.twistedArcs C 2 * S.cup = S.cap := by
    rw [twistedArcs_succ', twistedArcs_one, h.cupLeft]
  have hr : S.twistedArcs C r * S.sh (2 * r) S.cap = S.cap * S.twistedArcs C r := by
    rw [isHom_twistedArcs S h.isHom r]
    rfl
  rw [twistedArcs_add, mul_assoc, S.sh_mul_sh_cup _ (i := k) (j := 0) rfl, add_zero,
    twistedArcs_add S C k 2, mul_assoc, ← mul_assoc (S.sh k (S.twistedArcs C 2)), ← map_mul, h2,
    ← map_mul, ← hr, map_mul, twistedArcs_add S C k r, mul_assoc,
    S.sh_sh (show k + 2 * r = k + r + r by omega)]

theorem IsTwist.twistedArcs_mul_sh_cup_right {C : R} (h : S.IsTwist C) (k r : ℕ) :
    S.twistedArcs C (k + 2 + r) * S.sh (k + 2 + r + r) S.cup =
      S.twistedArcs C (k + r) * S.sh k S.cap := by
  have h2 : S.twistedArcs C 2 * S.sh 2 S.cup = S.cap := by
    rw [twistedArcs_succ', twistedArcs_one, h.cupRight]
  have hr : S.twistedArcs C r * S.sh (2 * r) S.cup = S.cup * S.twistedArcs C r := by
    rw [isHom_twistedArcs S h.isHom r]
    rfl
  rw [twistedArcs_add, mul_assoc, ← S.sh_sh (show k + 2 + 2 * r = k + 2 + r + r by omega),
    ← map_mul, hr, map_mul, twistedArcs_add S C k 2, mul_assoc,
    ← mul_assoc (S.sh k (S.twistedArcs C 2)), ← S.sh_sh (rfl : k + 2 = k + 2), ← map_mul, h2,
    twistedArcs_add S C k r, mul_assoc, S.sh_cap_mul_sh _ (i := k) (j := 0) rfl, add_zero]

variable (S)

/-- The offset of a petal, one petal further. -/
theorem rowOffset_succ (a : Fin g → ℕ) {n : ℕ} (hn : n < g) :
    rowOffset a (n + 1) = rowOffset a n + 2 * a ⟨n, hn⟩ := by
  have : (Finset.univ.filter fun m : Fin g => (m : ℕ) < n + 1) =
      insert ⟨n, hn⟩ (Finset.univ.filter fun m : Fin g => (m : ℕ) < n) := by
    ext m
    simp [Fin.ext_iff]
    omega
  rw [rowOffset, this, Finset.sum_insert (by simp), add_comm]
  rfl

@[simp] theorem rowOffset_zero (a : Fin g → ℕ) : rowOffset a 0 = 0 := by simp [rowOffset]

/-- A change of one colour leaves the offsets up to that petal. -/
theorem rowOffset_update_of_le (a : Fin g → ℕ) (i : Fin g) (c : ℕ) {n : ℕ} (hn : n ≤ i) :
    rowOffset (Function.update a i c) n = rowOffset a n :=
  Finset.sum_congr rfl fun m hm => by
    rw [Function.update_of_ne]
    exact fun e => by simp [e] at hm; omega

/-- A change of one colour shifts the offsets behind that petal. -/
theorem rowOffset_update_of_lt (a : Fin g → ℕ) (i : Fin g) (c : ℕ) {n : ℕ}
    (hn : (i : ℕ) < n) :
    rowOffset (Function.update a i c) n + 2 * a i = rowOffset a n + 2 * c := by
  have hi : i ∈ Finset.univ.filter fun m : Fin g => (m : ℕ) < n := by simp [hn]
  rw [rowOffset, rowOffset, ← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hi,
    Finset.sum_congr rfl fun m hm => by rw [Function.update_of_ne (Finset.mem_erase.1 hm).1],
    Function.update_self]
  ring

/-- The closure of the first `n` petals of a row, the petal `i` by nested copies of `C i`. -/
def petalClosure (C : Fin g → R) (a : Fin g → ℕ) : ℕ → R
  | 0 => 1
  | n + 1 => petalClosure C a n *
      if h : n < g then S.sh (rowOffset a n) (S.twistedArcs (C ⟨n, h⟩) (a ⟨n, h⟩)) else 1

@[simp] theorem petalClosure_zero (C : Fin g → R) (a : Fin g → ℕ) :
    S.petalClosure C a 0 = 1 :=
  rfl

theorem petalClosure_succ (C : Fin g → R) (a : Fin g → ℕ) {n : ℕ} (h : n < g) :
    S.petalClosure C a (n + 1) = S.petalClosure C a n *
      S.sh (rowOffset a n) (S.twistedArcs (C ⟨n, h⟩) (a ⟨n, h⟩)) := by
  rw [petalClosure, dif_pos h]

theorem petalClosure_congr (C : Fin g → R) {a b : Fin g → ℕ} {n : ℕ}
    (h : ∀ m : Fin g, (m : ℕ) < n → a m = b m) :
    S.petalClosure C a n = S.petalClosure C b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [petalClosure, petalClosure, ih fun m hm => h m (by omega)]
    split
    · rw [h _ (Nat.lt_succ_self n), show rowOffset a n = rowOffset b n from
        Finset.sum_congr rfl fun m hm => by rw [h m (by simp at hm; omega)]]
    · rfl

variable {S}

/-- A cup on the left of a petal slides to a cap on the right of it. -/
theorem petalClosure_mul_sh_cup_left {C : Fin g → R} (hC : ∀ i, S.IsTwist (C i))
    (a : Fin g → ℕ) (i : Fin g) {c k : ℕ} (ha : a i = c + 2) (hk : k ≤ c) :
    ∀ {n : ℕ}, (i : ℕ) < n → n ≤ g →
      S.petalClosure C a n * S.sh (rowOffset a i + k) S.cup =
        S.petalClosure C (Function.update a i c) n *
          S.sh (rowOffset a i + c + (c - k)) S.cap
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, h, hn => by
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 h) with e | e
    · subst e
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [petalClosure_succ S C a hn, petalClosure_succ S C _ hn, mul_assoc,
        ← S.sh_sh (rfl : rowOffset a i + k = _), ← map_mul, ha,
        show k + r + 2 = k + 2 + r by omega, (hC _).twistedArcs_mul_sh_cup_left, map_mul,
        S.sh_sh (show rowOffset a i + (k + r + r) = rowOffset a i + (k + r) + (k + r - k) by omega),
        ← mul_assoc, rowOffset_update_of_le a i (k + r) le_rfl, Function.update_self,
        petalClosure_congr S C (a := a) (b := Function.update a i (k + r)) fun m hm =>
          (Function.update_of_ne (fun e => by rw [e] at hm; omega) _ _).symm]
    · have hoff := rowOffset_update_of_lt a i c e
      have hle : rowOffset a i + 2 * a i ≤ rowOffset a n := by
        rw [← rowOffset_succ a i.isLt]
        exact Finset.sum_le_sum_of_subset fun m hm => by simp at hm ⊢; omega
      rw [petalClosure_succ S C a hn, petalClosure_succ S C _ hn, mul_assoc,
        S.sh_mul_sh_cup _ (i := rowOffset a i + k) (j := rowOffset a n - (rowOffset a i + k) - 2)
          (k := rowOffset a n) (by omega), ← mul_assoc,
        petalClosure_mul_sh_cup_left hC a i ha hk e (by omega),
        mul_assoc, S.sh_cap_mul_sh _ (i := rowOffset a i + c + (c - k))
          (j := rowOffset a n - (rowOffset a i + c + (c - k)) - 4)
          (k := rowOffset a i + k + (rowOffset a n - (rowOffset a i + k) - 2)) (by omega),
        Function.update_of_ne (fun e' => by simp [← e'] at e), ← mul_assoc]
      congr 3
      exact congrArg _ (by omega)

/-- A cup on the right of a petal slides to a cap on the left of it. -/
theorem petalClosure_mul_sh_cup_right {C : Fin g → R} (hC : ∀ i, S.IsTwist (C i))
    (a : Fin g → ℕ) (i : Fin g) {c k : ℕ} (ha : a i = c + 2) (hk : k ≤ c) :
    ∀ {n : ℕ}, (i : ℕ) < n → n ≤ g →
      S.petalClosure C a n * S.sh (rowOffset a i + (c + 2) + k) S.cup =
        S.petalClosure C (Function.update a i c) n * S.sh (rowOffset a i + (c - k)) S.cap
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, h, hn => by
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 h) with e | e
    · subst e
      obtain ⟨r, rfl⟩ : ∃ r, c = r + k := ⟨c - k, by omega⟩
      rw [petalClosure_succ S C a hn, petalClosure_succ S C _ hn, mul_assoc,
        ← S.sh_sh
          (show rowOffset a i + (r + 2 + k + k) = rowOffset a i + (r + k + 2) + k by omega)
          S.cup, ← map_mul, ha,
        show r + k + 2 = r + 2 + k by omega, (hC _).twistedArcs_mul_sh_cup_right, map_mul,
        S.sh_sh (show rowOffset a i + r = rowOffset a i + (r + k - k) by omega),
        ← mul_assoc, rowOffset_update_of_le a i (r + k) le_rfl, Function.update_self,
        petalClosure_congr S C (a := a) (b := Function.update a i (r + k)) fun m hm =>
          (Function.update_of_ne (fun e => by rw [e] at hm; omega) _ _).symm]
    · have hoff := rowOffset_update_of_lt a i c e
      have hle : rowOffset a i + 2 * a i ≤ rowOffset a n := by
        rw [← rowOffset_succ a i.isLt]
        exact Finset.sum_le_sum_of_subset fun m hm => by simp at hm ⊢; omega
      rw [petalClosure_succ S C a hn, petalClosure_succ S C _ hn, mul_assoc,
        S.sh_mul_sh_cup _ (i := rowOffset a i + (c + 2) + k)
          (j := rowOffset a n - (rowOffset a i + (c + 2) + k) - 2) (k := rowOffset a n) (by omega),
        ← mul_assoc, petalClosure_mul_sh_cup_right hC a i ha hk e (by omega), mul_assoc,
        S.sh_cap_mul_sh _ (i := rowOffset a i + (c - k))
          (j := rowOffset a n - (rowOffset a i + (c - k)) - 4)
          (k := rowOffset a i + (c + 2) + k + (rowOffset a n - (rowOffset a i + (c + 2) + k) - 2))
          (by omega),
        Function.update_of_ne (fun e' => by simp [← e'] at e), ← mul_assoc]
      congr 3
      exact congrArg _ (by omega)

/-- Closing the petals behind `j` strands and reading off by a linear map is a petal model. -/
def IsTwist.petalModel {C : Fin g → R} (hC : ∀ i, S.IsTwist (C i)) (j : ℕ) {V : Type*}
    [AddCommGroup V] [Module K V] (ev : R →ₗ[K] V) : S.PetalModel j g V where
  v a := ev ∘ₗ LinearMap.mulLeft K (S.sh j (S.petalClosure C a g))
  slideLeft a i c k x ha hk _ := by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← mul_assoc]
    rw [← S.sh_sh (show j + (rowOffset a i + k) = j + rowOffset a i + k by omega), ← map_mul,
      petalClosure_mul_sh_cup_left hC a i ha hk i.isLt le_rfl, map_mul (S.sh j),
      S.sh_sh (show j + (rowOffset a i + c + (c - k)) = j + rowOffset a i + c + (c - k) by omega)]
  slideRight a i c k x ha hk _ := by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← mul_assoc]
    rw [← S.sh_sh (show j + (rowOffset a i + (c + 2) + k) = j + rowOffset a i + (c + 2) + k
      by omega), ← map_mul, petalClosure_mul_sh_cup_right hC a i ha hk i.isLt le_rfl,
      map_mul (S.sh j),
      S.sh_sh (show j + (rowOffset a i + (c - k)) = j + rowOffset a i + (c - k)
        by omega)]

/-- The same endomorphism of a strand on each of `j` strands. -/
def twistPower (S : StrandShift δ R) (f : R) : ℕ → R
  | 0 => 1
  | j + 1 => f * S.shift (twistPower S f j)

/-- A block joined to nested twisted arcs from the right. -/
theorem twistedArcs_mul_sh_arcCup {C : R} (hC : S.IsHom 2 0 C) :
    ∀ j : ℕ, S.twistedArcs C j * S.sh j (S.arcCup j) = S.twistPower (C * S.shift S.cup) j
  | 0 => by simp [twistPower]
  | j + 1 => by
    rw [twistPower, ← twistedArcs_mul_sh_arcCup hC j, twistedArcs_succ', arcCup_succ, map_mul,
      S.sh_sh (show j + 1 + j = 2 * j + 1 by omega), mul_assoc, ← mul_assoc (S.shift _),
      sh_succ', ← map_mul, isHom_twistedArcs S hC j S.cup, sh_zero, map_mul, map_mul,
      ← sh_succ']
    simp only [mul_assoc]

/-- A block joined to nested twisted arcs from the left. -/
theorem sh_twistedArcs_mul_arcCup {C : R} (hC : S.IsHom 2 0 C) :
    ∀ j : ℕ, S.sh j (S.twistedArcs C j) * S.arcCup j = S.twistPower (S.shift C * S.cup) j
  | 0 => by simp [twistPower]
  | j + 1 => by
    have hf : S.IsHom 1 1 (S.shift C * S.cup) := by
      have h1 := hC.sh 1
      have h2 := (isHom_cup S).stable 1
      exact (by simpa [sh_succ] using h1 : S.IsHom 3 1 (S.shift C)).mul h2
    -- the strand of the outer arcs on the other end
    have hcomm : ∀ x : ℕ, S.twistPower (S.shift C * S.cup) (x + 1) =
        S.sh x (S.shift C * S.cup) * S.twistPower (S.shift C * S.cup) x := by
      intro x
      induction x with
      | zero => simp [twistPower]
      | succ x ih =>
        rw [twistPower]
        conv_lhs => rw [ih]
        rw [twistPower, map_mul, ← sh_succ', ← mul_assoc, ← mul_assoc,
          (hf.comm (S.shift C * S.cup) (i := x + 1) (j := x) (k := x + 1) (by omega) (by omega))]
    rw [hcomm, ← sh_twistedArcs_mul_arcCup hC j, twistedArcs_succ', arcCup_succ, map_mul,
      ← sh_succ, mul_assoc, ← mul_assoc (S.sh (j + 1 + 1) _),
      S.sh_mul_sh_cup _ (i := j) (j := 0) rfl, add_zero, map_mul, ← sh_succ]
    simp only [mul_assoc]

end Canon.StrandShift

end
