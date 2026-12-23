/-
Iterated twisted commutators and the quantum Serre relations.
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Hom

/-!
# Iterated twisted commutators

For an element `x` of an algebra `B` over a commutative ring `k` and a scalar `t`, the twisted
commutator with `x` is `W ↦ x * W - t • (W * x)`.  Twisted commutators with a fixed `x` commute
with each other, so the iterate `twAd x ts z` over a list `ts` of twists does not depend on the
order of the list.  The quantum Serre element is such an iterate, with twists
`v^(1-n), v^(3-n), …, v^(n-1)` (see `Canon.Lemmas.QuantumGroup.SerreTwisted`).

The main results are pure algebra in `B`:

* `QuantumGroup.twAd_add_add`: the iterate for `x + y` on `z + w` splits as the sum of the
  iterates for `(x, z)` and `(y, w)`, when the four elements commute up to the right scalars.
  This is the computation of the coproduct of a quantum Serre element.
* `QuantumGroup.twAd_mul_right_eq_zero`: the iterate for `(x * g, z * h)` vanishes with that of
  `(x, z)`; this is the computation of the antipode of a quantum Serre element.
* `QuantumGroup.twAd_op`, `QuantumGroup.twAdR_units`: iterates in the opposite algebra.
-/

namespace QuantumGroup

variable {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B]

/-- The twisted commutator `x * W - t • (W * x)`. -/
def twComm (x : B) (t : k) (W : B) : B := x * W - t • (W * x)

/-- The iterated twisted commutator: `twAd x [t₁, …, tₘ] z` applies the twisted commutators
with `x` and twists `tₘ`, …, `t₁` (in this order) to `z`. -/
def twAd (x : B) (ts : List k) (z : B) : B := ts.foldr (twComm x) z

@[simp] lemma twAd_nil (x z : B) : twAd x ([] : List k) z = z := rfl

@[simp] lemma twAd_cons (x z : B) (t : k) (ts : List k) :
    twAd x (t :: ts) z = x * twAd x ts z - t • (twAd x ts z * x) := rfl

/-- Twisted commutators with a fixed element commute with each other. -/
lemma twComm_comm (x : B) (s t : k) (W : B) :
    twComm x s (twComm x t W) = twComm x t (twComm x s W) := by
  simp only [twComm, mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc, mul_assoc,
    smul_smul]
  rw [mul_comm s t]
  abel

/-- The iterated twisted commutator does not depend on the order of the twists. -/
lemma twAd_perm (x z : B) {ts ts' : List k} (h : ts.Perm ts') : twAd x ts z = twAd x ts' z := by
  have : LeftCommutative (twComm (k := k) x) := ⟨fun s t W => twComm_comm x s t W⟩
  exact h.foldr_eq z

lemma twAd_add_right (x z w : B) (ts : List k) :
    twAd x ts (z + w) = twAd x ts z + twAd x ts w := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [twAd_cons, ih, mul_add, add_mul, smul_add]; abel

lemma twAd_zero_right (x : B) (ts : List k) : twAd x ts (0 : B) = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [twAd_cons, ih]

/-- The twists of the quantum Serre relation: `c * p ^ (m - 1)`, …, `c * p`, `c`, in a
monoid. -/
def serreTwists {M : Type*} [Monoid M] (c p : M) : ℕ → List M
  | 0 => []
  | m + 1 => (c * p ^ m) :: serreTwists c p m

@[simp] lemma serreTwists_zero {M : Type*} [Monoid M] (c p : M) : serreTwists c p 0 = [] := rfl

@[simp] lemma serreTwists_succ {M : Type*} [Monoid M] (c p : M) (m : ℕ) :
    serreTwists c p (m + 1) = (c * p ^ m) :: serreTwists c p m := rfl

/-- Monoid homomorphisms carry the twists to the twists. -/
lemma map_serreTwists {M N : Type*} [Monoid M] [Monoid N] (f : M →* N) (c p : M) (m : ℕ) :
    (serreTwists c p m).map f = serreTwists (f c) (f p) m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [ih]

lemma serreTwists_eq_map (c p : k) (m : ℕ) :
    serreTwists c p m = ((List.range m).map fun s => c * p ^ s).reverse := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.range_succ, ih]

/-- If `p * p' = 1`, the twists `c, c p, …, c p^(m-1)` are the twists
`c', c' p', …, c' p'^(m-1)` with `c' = c p^(m-1)`, in the opposite order. -/
lemma serreTwists_perm (c p p' : k) (h : p * p' = 1) (m : ℕ) :
    (serreTwists (c * p ^ m) p' (m + 1)).Perm (serreTwists c p (m + 1)) := by
  rw [serreTwists_eq_map, serreTwists_eq_map]
  refine (List.reverse_perm _).trans ?_
  have : ((List.range (m + 1)).map fun s => c * p ^ m * p' ^ s) =
      ((List.range (m + 1)).map fun s => c * p ^ s).reverse := by
    rw [← List.map_reverse]
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp only [List.length_map, List.length_range] at h₁
      simp only [List.getElem_map, List.getElem_range, List.getElem_reverse, List.length_range]
      have hi : m = (m + 1 - 1 - i) + i := by omega
      have : p ^ m * p' ^ i = p ^ (m + 1 - 1 - i) := by
        conv_lhs => rw [hi, pow_add, mul_assoc, ← mul_pow, h, one_pow, mul_one]
      rw [mul_assoc, this]
  rw [this]

/-- If `x` commutes with `y` up to `p` and with `w` up to `c`, the `x`-part of the iterated
twisted commutator of `x + y` with twists `c, c p, …` on `w` vanishes. -/
lemma twAd_add_left_of_comm {x y w : B} {c p : k} (hxy : x * y = p • (y * x))
    (hxw : x * w = c • (w * x)) (m : ℕ) :
    twAd (x + y) (serreTwists c p m) w = twAd y (serreTwists c p m) w ∧
      x * twAd y (serreTwists c p m) w = (c * p ^ m) • (twAd y (serreTwists c p m) w * x) := by
  induction m with
  | zero => simpa using hxw
  | succ m ih =>
    obtain ⟨ih₁, ih₂⟩ := ih
    set V := twAd y (serreTwists c p m) w with hV
    have key : x * (y * V - (c * p ^ m) • (V * y)) =
        (c * p ^ (m + 1)) • ((y * V - (c * p ^ m) • (V * y)) * x) := by
      have e1 : x * (y * V) = (c * p ^ (m + 1)) • (y * V * x) := by
        calc x * (y * V) = (x * y) * V := (mul_assoc _ _ _).symm
          _ = p • (y * (x * V)) := by rw [hxy, smul_mul_assoc, mul_assoc]
          _ = (c * p ^ (m + 1)) • (y * V * x) := by
            rw [ih₂, mul_smul_comm, smul_smul, ← mul_assoc y V x]; congr 1; ring
      have e2 : x * (V * y) = (c * p ^ (m + 1)) • (V * y * x) := by
        calc x * (V * y) = (x * V) * y := (mul_assoc _ _ _).symm
          _ = (c * p ^ m) • (V * (x * y)) := by rw [ih₂, smul_mul_assoc, mul_assoc]
          _ = (c * p ^ (m + 1)) • (V * y * x) := by
            rw [hxy, mul_smul_comm, smul_smul, ← mul_assoc V y x]; congr 1; ring
      rw [mul_sub, mul_smul_comm, e1, e2, sub_mul, smul_sub, smul_mul_assoc, smul_smul, smul_smul,
        mul_comm (c * p ^ m)]
    refine ⟨?_, ?_⟩
    · rw [serreTwists_succ, twAd_cons, twAd_cons, ih₁, ← hV, add_mul, mul_add, ih₂]
      simp only [smul_add]
      abel
    · rw [serreTwists_succ, twAd_cons, ← hV]
      exact key

/-- **Coproduct of the quantum Serre element.** If `x y = p y x`, `x w = c w x`,
`y x = p' x y` and `y z = c p^m z y` with `p p' = 1`, then the iterated twisted commutator with
twists `c, c p, …, c p^m` satisfies `S(x + y, z + w) = S(x, z) + S(y, w)`. -/
theorem twAd_add_add {x y z w : B} {c p p' : k} (hp : p * p' = 1) (m : ℕ)
    (hxy : x * y = p • (y * x)) (hxw : x * w = c • (w * x))
    (hyz : y * z = (c * p ^ m) • (z * y)) :
    twAd (x + y) (serreTwists c p (m + 1)) (z + w) =
      twAd x (serreTwists c p (m + 1)) z + twAd y (serreTwists c p (m + 1)) w := by
  have hyx : y * x = p' • (x * y) := by
    rw [hxy, smul_smul, mul_comm, hp, one_smul]
  rw [twAd_add_right, (twAd_add_left_of_comm hxy hxw (m + 1)).1]
  congr 1
  rw [← twAd_perm _ _ (serreTwists_perm c p p' hp m), ← twAd_perm _ _ (serreTwists_perm c p p' hp m),
    add_comm x y]
  exact (twAd_add_left_of_comm hyx hyz (m + 1)).1

/-- Algebra homomorphisms commute with iterated twisted commutators. -/
lemma map_twAd {B' : Type*} [Ring B'] [Algebra k B'] (f : B →ₐ[k] B') (x z : B) (ts : List k) :
    f (twAd x ts z) = twAd (f x) ts (f z) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [twAd_cons, map_sub, map_mul, map_smul, ih]

/-- If `g` commutes with `x` up to `a` and with `z` up to `b`, `h` commutes with `x` up to `b`,
and `g`, `h` commute, then the iterated twisted commutator of `x * g` on `z * h` is a scalar
multiple of that of `x` on `z`, times `g ^ m * h`. -/
lemma twAd_mul_right_of_comm {x z g h : B} {a b : k} (hgx : g * x = a • (x * g))
    (hgz : g * z = b • (z * g)) (hhx : h * x = b • (x * h)) (hgh : g * h = h * g)
    (ts : List k) :
    g * twAd x ts z = (a ^ ts.length * b) • (twAd x ts z * g) ∧
      ∃ s : k, twAd (x * g) ts (z * h) = s • (twAd x ts z * g ^ ts.length * h) := by
  induction ts with
  | nil => exact ⟨by simpa using hgz, 1, by simp⟩
  | cons t ts ih =>
    obtain ⟨ih₁, s, ih₂⟩ := ih
    set W := twAd x ts z with hW
    set r := ts.length with hr
    have e1 : g * (x * W) = (a ^ (r + 1) * b) • (x * W * g) := by
      calc g * (x * W) = (g * x) * W := (mul_assoc _ _ _).symm
        _ = a • (x * (g * W)) := by rw [hgx, smul_mul_assoc, mul_assoc]
        _ = (a ^ (r + 1) * b) • (x * W * g) := by
          rw [ih₁, mul_smul_comm, smul_smul, ← mul_assoc x W g]; congr 1; ring
    have e2 : g * (W * x) = (a ^ (r + 1) * b) • (W * x * g) := by
      calc g * (W * x) = (g * W) * x := (mul_assoc _ _ _).symm
        _ = (a ^ r * b) • (W * (g * x)) := by rw [ih₁, smul_mul_assoc, mul_assoc]
        _ = (a ^ (r + 1) * b) • (W * x * g) := by
          rw [hgx, mul_smul_comm, smul_smul, ← mul_assoc W x g]; congr 1; ring
    have hgr : ∀ n : ℕ, g ^ n * h = h * g ^ n := fun n => by
      induction n with
      | zero => simp
      | succ n ihn => rw [pow_succ, mul_assoc, hgh, ← mul_assoc, ihn, mul_assoc]
    have hgrx : ∀ n : ℕ, g ^ n * x = a ^ n • (x * g ^ n) := fun n => by
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [pow_succ, mul_assoc, hgx, mul_smul_comm, ← mul_assoc, ihn, smul_mul_assoc, smul_smul,
          mul_assoc, pow_succ, mul_comm a]
    refine ⟨?_, s * (a ^ r * b), ?_⟩
    · rw [twAd_cons, ← hW, List.length_cons, ← hr, mul_sub, mul_smul_comm, e1, e2, sub_mul,
        smul_sub, smul_mul_assoc, smul_smul, smul_smul, mul_comm t]
    · rw [twAd_cons, twAd_cons, ih₂, ← hW, List.length_cons, ← hr]
      have f1 : x * g * (W * g ^ r * h) = (a ^ r * b) • (x * W * g ^ (r + 1) * h) := by
        calc x * g * (W * g ^ r * h) = x * ((g * W) * g ^ r * h) := by simp only [mul_assoc]
          _ = (a ^ r * b) • (x * W * g ^ (r + 1) * h) := by
            rw [ih₁, pow_succ']; simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
      have f2 : W * g ^ r * h * (x * g) = (a ^ r * b) • (W * x * g ^ (r + 1) * h) := by
        calc W * g ^ r * h * (x * g) = W * (g ^ r * (h * x)) * g := by simp only [mul_assoc]
          _ = b • (W * ((g ^ r * x) * h) * g) := by
            rw [hhx]; simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
          _ = (a ^ r * b) • (W * x * (g ^ r * (h * g))) := by
            rw [hgrx]
            simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, smul_smul]
            rw [mul_comm b]
          _ = (a ^ r * b) • (W * x * g ^ (r + 1) * h) := by
            rw [← hgh, pow_succ]; simp only [mul_assoc]
      rw [mul_smul_comm, smul_mul_assoc, f1, f2]
      simp only [smul_smul, smul_sub, sub_mul, smul_mul_assoc]
      congr 1
      congr 1; ring

/-- If the iterated twisted commutator of `x` on `z` vanishes, so does that of `x * g` on
`z * h`, when `g` and `h` commute with `x`, `z` up to scalars as in
`twAd_mul_right_of_comm`. -/
lemma twAd_mul_right_eq_zero {x z g h : B} {a b : k} (hgx : g * x = a • (x * g))
    (hgz : g * z = b • (z * g)) (hhx : h * x = b • (x * h)) (hgh : g * h = h * g)
    {ts : List k} (h0 : twAd x ts z = 0) : twAd (x * g) ts (z * h) = 0 := by
  obtain ⟨-, s, hs⟩ := twAd_mul_right_of_comm hgx hgz hhx hgh ts
  rw [hs, h0]; simp

/-- The right-handed twisted commutator `W * x - t • (x * W)`. -/
def twCommR (x : B) (t : k) (W : B) : B := W * x - t • (x * W)

/-- The iterated right-handed twisted commutator. -/
def twAdR (x : B) (ts : List k) (z : B) : B := ts.foldr (twCommR x) z

@[simp] lemma twAdR_nil (x z : B) : twAdR x ([] : List k) z = z := rfl

@[simp] lemma twAdR_cons (x z : B) (t : k) (ts : List k) :
    twAdR x (t :: ts) z = twAdR x ts z * x - t • (x * twAdR x ts z) := rfl

/-- Iterated twisted commutators in the opposite algebra are the right-handed ones. -/
lemma twAd_op (x z : B) (ts : List k) :
    twAd (MulOpposite.op x) ts (MulOpposite.op z) = MulOpposite.op (twAdR x ts z) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [twAd_cons, ih, twAdR_cons]
    simp only [MulOpposite.op_sub, MulOpposite.op_mul, MulOpposite.op_smul]

/-- For invertible twists, the right-handed iterated twisted commutator is a scalar multiple of
the left-handed one with the inverse twists. -/
lemma twAdR_units (x z : B) (us : List kˣ) :
    ∃ s : k, twAdR x (us.map fun u : kˣ => (u : k)) z =
      s • twAd x (us.map fun u : kˣ => ((u⁻¹ : kˣ) : k)) z := by
  induction us with
  | nil => exact ⟨1, by simp⟩
  | cons u us ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨s * (-(u : k)), ?_⟩
    simp only [List.map_cons, twAdR_cons, twAd_cons, hs]
    set W := twAd x (us.map fun u : kˣ => ((u⁻¹ : kˣ) : k)) z
    rw [mul_smul, smul_sub, neg_smul, neg_smul, smul_smul, Units.mul_inv, one_smul, smul_mul_assoc,
      mul_smul_comm, smul_sub, smul_neg, smul_neg]
    simp only [smul_smul, mul_comm]
    abel

/-- For twists `c, c p, …, c p^m` with `c` and `p` invertible and `c * (c * p^m) = 1` (so that
the set of twists is stable under inversion), the right-handed iterated twisted commutator is a
scalar multiple of the left-handed one. -/
lemma twAdR_serreTwists (x z : B) (c p : kˣ) (m : ℕ) (hc : c * (c * p ^ m) = 1) :
    ∃ s : k, twAdR x (serreTwists (c : k) (p : k) (m + 1)) z =
      s • twAd x (serreTwists (c : k) (p : k) (m + 1)) z := by
  obtain ⟨s, hs⟩ := twAdR_units x z (serreTwists c p (m + 1))
  refine ⟨s, ?_⟩
  have e1 : (serreTwists c p (m + 1)).map (fun u : kˣ => (u : k)) =
      serreTwists (c : k) (p : k) (m + 1) := map_serreTwists (Units.coeHom k) c p (m + 1)
  have e2 : (serreTwists c p (m + 1)).map (fun u : kˣ => ((u⁻¹ : kˣ) : k)) =
      serreTwists ((c : k) * (p : k) ^ m) ((p⁻¹ : kˣ) : k) (m + 1) := by
    have h1 : (serreTwists c p (m + 1)).map (fun u : kˣ => ((u⁻¹ : kˣ) : k)) =
        ((serreTwists c p (m + 1)).map (invMonoidHom : kˣ →* kˣ)).map (Units.coeHom k) := by
      rw [List.map_map]; rfl
    have h2 : c⁻¹ = c * p ^ m := inv_eq_of_mul_eq_one_right hc
    rw [h1, map_serreTwists, map_serreTwists]
    simp only [invMonoidHom_apply, Units.coeHom_apply, h2, Units.val_mul, Units.val_pow_eq_pow_val]
  rw [e1, e2] at hs
  rw [hs, twAd_perm x z (serreTwists_perm (c : k) (p : k) ((p⁻¹ : kˣ) : k) (by simp) m)]

end QuantumGroup
