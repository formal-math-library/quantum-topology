/-
Modular covers of odd prime power level: a normal complement of the kernel over the top layer.
-/
import Canon.Lemmas.ModularGroup.CentralCover

/-!
# Modular covers of odd prime power level: the step from `p ^ k` to `p ^ (k + 1)`

Let `p` be an odd prime, `2 ≤ k`, and let `π : E →* SL(2, ZMod (p ^ (k + 1)))` be a modular cover
whose kernel `Z` has exponent `p`.  Write `Γ i` for the group of the matrices congruent to the
identity modulo `p ^ i`, the kernel of `ModularGroup.levelMap`.  The theorem
`ModularGroup.IsModularCover.exists_complement_odd` gives a normal subgroup `W` of `E` that
contains `t ^ p ^ k`, meets `Z` trivially and maps onto `Γ k`.  Dividing by `W` then turns a
cover of level `p ^ (k + 1)` into a cover of level `p ^ k` with the same kernel.

## The matrix facts

Modulo `p ^ n` a matrix of `Γ i` is `1 + p ^ i X`
(`ModularGroup.exists_eq_one_add_smul_of_mem_ker_levelMap`), so that `Γ i` and `Γ j` commute
elementwise when `n ≤ i + j` (`ModularGroup.mul_comm_of_mem_ker_levelMap`) and commutators of
`Γ i` lie in `Γ (2 i)` (`ModularGroup.commutator_mem_ker_levelMap`).  Modulo `p ^ (j + 2)` with
`1 ≤ j` the `p`-th power of `1 + p ^ j X` is `1 + p ^ (j + 1) X`
(`ModularGroup.coe_pow_prime_of_eq_one_add_smul`): the `p`-th powers of `Γ j` lie in `Γ (j + 1)`
and an element of `Γ j` whose `p`-th power is trivial lies in `Γ (j + 1)`.  Finally a subgroup
that contains the conjugates of the class of `T ^ p ^ (j + 1)` contains `Γ (j + 1)`
(`ModularGroup.ker_levelMap_le_of_conj_mem`).

## The argument in the cover

In a group, if the commutator `w` of `y` and `x` commutes with both, then
`(x * y) ^ n = x ^ n * y ^ n * w ^ n.choose 2` (`ModularGroup.mul_pow_of_commute_commutator`), and
`p` divides `p.choose 2` because `p` is odd.  Put `k = j + 1` and call conjugates the conjugates
of `t ^ p ^ j` in `E`; they lie over `Γ j`.

* For `a`, `b` over `Γ j` the commutator `c` of `a` and `b` lies over `Γ (j + 1)`, and commutes
  with `b` up to `Z`; hence `a * b ^ p * a⁻¹ = c ^ p * b ^ p`.  As `b ^ p` lies over `Γ (j + 1)`,
  which commutes with `Γ j`, it follows that `a ^ p` and `b ^ p` commute.
* So the `p`-th powers of the conjugates commute pairwise and have order dividing `p`; they
  generate a commutative group of exponent `p` which, together with `Z`, is the whole preimage
  of `Γ (j + 1)`.  In particular that preimage has exponent `p`.
* Then `c ^ p = 1` in the first point: an element over `Γ j` commutes with the `p`-th powers of
  the conjugates, hence with the preimage of `Γ (j + 1)`.
* So on the preimage of `Γ j` the map `x ↦ x ^ p` is multiplicative.  The set `W` of the `p`-th
  powers of the elements of the normal closure of `t ^ p ^ j` is therefore a normal subgroup.  It
  contains `t ^ p ^ (j + 1)`; it maps onto `Γ (j + 1)` by the generation statement; and if `x ^ p`
  lies in `Z` with `x` over `Γ j`, then `x` lies over `Γ (j + 1)`, so that `x ^ p = 1`.
-/

open Matrix MatrixGroups ModularGroup Matrix.SpecialLinearGroup

universe u

namespace ModularGroup

/-- A class modulo `n` that vanishes modulo a divisor `m` of `n` is a multiple of `m`. -/
theorem exists_eq_mul_of_castHom_eq_zero {m n : ℕ} [NeZero n] (h : m ∣ n) {x : ZMod n}
    (hx : ZMod.castHom h (ZMod m) x = 0) : ∃ y : ZMod n, x = (m : ZMod n) * y := by
  rw [ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.natCast_eq_zero_iff] at hx
  obtain ⟨q, hq⟩ := hx
  exact ⟨(q : ZMod n), by rw [← ZMod.natCast_zmod_val x, hq, Nat.cast_mul]⟩

/-- A matrix that reduces to the identity modulo `m` is the identity plus a multiple of `m`. -/
theorem exists_eq_one_add_smul_of_mem_ker_levelMap {m n : ℕ} [NeZero n] (h : m ∣ n)
    {g : SL(2, ZMod n)} (hg : g ∈ (levelMap h).ker) :
    ∃ X : Matrix (Fin 2) (Fin 2) (ZMod n),
      (g : Matrix (Fin 2) (Fin 2) (ZMod n)) = 1 + (m : ZMod n) • X := by
  have key : ∀ a b, ∃ x : ZMod n,
      g a b - (1 : Matrix (Fin 2) (Fin 2) (ZMod n)) a b = (m : ZMod n) * x := by
    intro a b
    apply exists_eq_mul_of_castHom_eq_zero h
    have h1 : (levelMap h g : Matrix (Fin 2) (Fin 2) (ZMod m)) a b =
        (1 : Matrix (Fin 2) (Fin 2) (ZMod m)) a b := by
      rw [MonoidHom.mem_ker.mp hg, Matrix.SpecialLinearGroup.coe_one]
    rw [levelMap, SpecialLinearGroup.map_apply_coe] at h1
    rw [map_sub]
    fin_cases a <;> fin_cases b <;> simp_all
  choose X hX using key
  refine ⟨Matrix.of X, ?_⟩
  ext a b
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← hX a b]
  ring

/-- A matrix that is the identity plus a multiple of `m` reduces to the identity modulo `m`. -/
theorem mem_ker_levelMap_of_eq_one_add_smul {m n : ℕ} (h : m ∣ n) {g : SL(2, ZMod n)}
    {X : Matrix (Fin 2) (Fin 2) (ZMod n)}
    (hg : (g : Matrix (Fin 2) (Fin 2) (ZMod n)) = 1 + (m : ZMod n) • X) :
    g ∈ (levelMap h).ker := by
  rw [MonoidHom.mem_ker]
  apply Subtype.ext
  rw [levelMap, SpecialLinearGroup.map_apply_coe, hg, Matrix.SpecialLinearGroup.coe_one]
  ext a b
  have e : ∀ x : ZMod n, ZMod.castHom h (ZMod m) ((m : ZMod n) * x) = 0 := fun x => by
    rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, map_add, e, add_zero, Matrix.one_apply, Matrix.one_apply]
  split_ifs
  · exact map_one _
  · exact map_zero _

section MatrixRing

variable {R : Type*} [CommRing R]

/-- Two matrices congruent to the identity modulo `a` and modulo `b` commute when `a * b = 0`. -/
theorem one_add_smul_mul_comm {a b : R} (hab : a * b = 0) (X Y : Matrix (Fin 2) (Fin 2) R) :
    (1 + a • X) * (1 + b • Y) = (1 + b • Y) * (1 + a • X) := by
  have h1 : a • X * b • Y = 0 := by rw [smul_mul_smul_comm, hab, zero_smul]
  have h2 : b • Y * a • X = 0 := by rw [smul_mul_smul_comm, mul_comm b a, hab, zero_smul]
  simp only [add_mul, mul_add, one_mul, mul_one, h1, h2]
  abel

/-- Two matrices congruent to the identity modulo `a` commute modulo `a * a`. -/
theorem one_add_smul_mul_one_add_smul (a : R) (X Y : Matrix (Fin 2) (Fin 2) R) :
    (1 + a • X) * (1 + a • Y) = (1 + a • Y) * (1 + a • X) + (a * a) • (X * Y - Y * X) := by
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, smul_sub]
  abel

/-- The powers of a matrix congruent to the identity modulo `a`, when `a ^ 3 = 0`. -/
theorem one_add_smul_pow {a : R} (ha : a * a * a = 0) (X : Matrix (Fin 2) (Fin 2) R) (n : ℕ) :
    (1 + a • X) ^ n =
      1 + ((n : R) * a) • X + (((n.choose 2 : ℕ) : R) * a * a) • (X * X) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h3 : (((n.choose 2 : ℕ) : R) * a * a * a) • (X * (X * X)) = 0 := by
      rw [mul_assoc, mul_assoc, ← mul_assoc a a a, ha, mul_zero, zero_smul]
    rw [pow_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, Matrix.mul_assoc]
    rw [h3]
    push_cast
    module

end MatrixRing

/-- The class of `T ^ m` is congruent to the identity modulo `m`. -/
theorem map_T_pow_mem_ker_levelMap {m n : ℕ} (h : m ∣ n) :
    SpecialLinearGroup.map (Int.castRingHom (ZMod n)) T ^ m ∈ (levelMap h).ker := by
  rw [MonoidHom.mem_ker, map_pow, levelMap_map_intCast]
  apply Subtype.ext
  rw [coe_map_T_pow, ZMod.natCast_self, Matrix.SpecialLinearGroup.coe_one, Matrix.one_fin_two]

section Level

variable {p : ℕ} [Fact p.Prime]

/-- Modulo `p ^ n`, matrices congruent to the identity modulo `p ^ i` and modulo `p ^ j` commute
when `n ≤ i + j`. -/
theorem mul_comm_of_mem_ker_levelMap {n i j : ℕ} (hi : p ^ i ∣ p ^ n) (hj : p ^ j ∣ p ^ n)
    (hij : n ≤ i + j) {g h : SL(2, ZMod (p ^ n))} (hg : g ∈ (levelMap hi).ker)
    (hh : h ∈ (levelMap hj).ker) : g * h = h * g := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨X, hX⟩ := exists_eq_one_add_smul_of_mem_ker_levelMap hi hg
  obtain ⟨Y, hY⟩ := exists_eq_one_add_smul_of_mem_ker_levelMap hj hh
  apply Subtype.ext
  rw [coe_mul, coe_mul, hX, hY]
  refine one_add_smul_mul_comm ?_ X Y
  rw [← Nat.cast_mul, ← pow_add, ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow p hij

/-- Modulo `p ^ n`, the commutator of two matrices congruent to the identity modulo `p ^ i` is
congruent to the identity modulo `p ^ l` when `l ≤ 2 * i`. -/
theorem commutator_mem_ker_levelMap {n i l : ℕ} (hi : p ^ i ∣ p ^ n) (hl : p ^ l ∣ p ^ n)
    (hil : l ≤ 2 * i) {g h : SL(2, ZMod (p ^ n))} (hg : g ∈ (levelMap hi).ker)
    (hh : h ∈ (levelMap hi).ker) : g * h * g⁻¹ * h⁻¹ ∈ (levelMap hl).ker := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨X, hX⟩ := exists_eq_one_add_smul_of_mem_ker_levelMap hi hg
  obtain ⟨Y, hY⟩ := exists_eq_one_add_smul_of_mem_ker_levelMap hi hh
  have e : g * h * g⁻¹ * h⁻¹ = g * h * (h * g)⁻¹ := by group
  have haa : ((p ^ i : ℕ) : ZMod (p ^ n)) * ((p ^ i : ℕ) : ZMod (p ^ n)) =
      ((p ^ l : ℕ) : ZMod (p ^ n)) * ((p ^ (2 * i - l) : ℕ) : ZMod (p ^ n)) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, ← pow_add, ← pow_add]
    congr 2
    omega
  have h1 : (1 + ((p ^ i : ℕ) : ZMod (p ^ n)) • Y) * (1 + ((p ^ i : ℕ) : ZMod (p ^ n)) • X) *
      (((h * g)⁻¹ : SL(2, ZMod (p ^ n))) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) = 1 := by
    rw [← hX, ← hY, ← coe_mul, ← coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  rw [e]
  refine mem_ker_levelMap_of_eq_one_add_smul hl
    (X := ((p ^ (2 * i - l) : ℕ) : ZMod (p ^ n)) • (X * Y - Y * X) *
      (((h * g)⁻¹ : SL(2, ZMod (p ^ n))) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n)))) ?_
  rw [coe_mul, coe_mul, hX, hY, one_add_smul_mul_one_add_smul, add_mul, h1, haa, mul_smul,
    Matrix.smul_mul]

/-- A class modulo `p ^ (n + 1)` that is killed by `p ^ n` is a multiple of `p`. -/
theorem exists_eq_prime_mul_of_pow_mul_eq_zero {n : ℕ} {x : ZMod (p ^ (n + 1))}
    (hx : ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) * x = 0) : ∃ y : ZMod (p ^ (n + 1)), x = p * y := by
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [← ZMod.natCast_zmod_val x, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hx
  have hx' : p ^ n * p ∣ p ^ n * x.val := by
    rw [← pow_succ]
    exact hx
  obtain ⟨q, hq⟩ := (Nat.mul_dvd_mul_iff_left (pow_pos (Fact.out : p.Prime).pos n)).mp hx'
  exact ⟨(q : ZMod (p ^ (n + 1))), by rw [← ZMod.natCast_zmod_val x, hq, Nat.cast_mul]⟩

/-- Modulo `p ^ (j + 2)` with `p` odd and `1 ≤ j`, the `p`-th power of a matrix `1 + p ^ j X` is
`1 + p ^ (j + 1) X`. -/
theorem coe_pow_prime_of_eq_one_add_smul (hp : p ≠ 2) {j : ℕ} (hj : 1 ≤ j)
    {g : SL(2, ZMod (p ^ (j + 1 + 1)))} {X : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1 + 1)))}
    (hg : (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1 + 1)))) =
      1 + ((p ^ j : ℕ) : ZMod (p ^ (j + 1 + 1))) • X) :
    ((g ^ p : SL(2, ZMod (p ^ (j + 1 + 1)))) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1 + 1)))) =
      1 + ((p ^ (j + 1) : ℕ) : ZMod (p ^ (j + 1 + 1))) • X := by
  have hpp : p.Prime := Fact.out
  have h3 : ((p ^ j : ℕ) : ZMod (p ^ (j + 1 + 1))) * ((p ^ j : ℕ) : ZMod (p ^ (j + 1 + 1))) *
      ((p ^ j : ℕ) : ZMod (p ^ (j + 1 + 1))) = 0 := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, ← pow_add, ← pow_add, ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow p (by omega)
  obtain ⟨c, hc⟩ : p ∣ p.choose 2 :=
    hpp.dvd_choose_self (by norm_num) (lt_of_le_of_ne hpp.two_le (Ne.symm hp))
  have h2 : ((p.choose 2 : ℕ) : ZMod (p ^ (j + 1 + 1))) * ((p ^ j : ℕ) : ZMod (p ^ (j + 1 + 1))) *
      ((p ^ j : ℕ) : ZMod (p ^ (j + 1 + 1))) = 0 := by
    rw [hc, ← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    have e : p * c * p ^ j * p ^ j = p ^ (j + 1 + 1) * (p ^ (j - 1) * c) := by
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      ring
    rw [e]
    exact dvd_mul_right _ _
  rw [coe_pow, hg, one_add_smul_pow h3, h2, zero_smul, add_zero, ← Nat.cast_mul, ← pow_succ']

/-- Modulo `p ^ (j + 2)` with `p` odd and `1 ≤ j`, the `p`-th power of a matrix congruent to the
identity modulo `p ^ j` is congruent to the identity modulo `p ^ (j + 1)`. -/
theorem pow_prime_mem_ker_levelMap (hp : p ≠ 2) {j : ℕ} (hj : 1 ≤ j)
    (h₁ : p ^ j ∣ p ^ (j + 1 + 1)) (h₂ : p ^ (j + 1) ∣ p ^ (j + 1 + 1))
    {g : SL(2, ZMod (p ^ (j + 1 + 1)))} (hg : g ∈ (levelMap h₁).ker) :
    g ^ p ∈ (levelMap h₂).ker := by
  have : NeZero (p ^ (j + 1 + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨X, hX⟩ := exists_eq_one_add_smul_of_mem_ker_levelMap h₁ hg
  exact mem_ker_levelMap_of_eq_one_add_smul h₂ (coe_pow_prime_of_eq_one_add_smul hp hj hX)

/-- Modulo `p ^ (j + 2)` with `p` odd and `1 ≤ j`, a matrix congruent to the identity modulo
`p ^ j` whose `p`-th power is the identity is congruent to the identity modulo `p ^ (j + 1)`. -/
theorem mem_ker_levelMap_of_pow_prime_eq_one (hp : p ≠ 2) {j : ℕ} (hj : 1 ≤ j)
    (h₁ : p ^ j ∣ p ^ (j + 1 + 1)) (h₂ : p ^ (j + 1) ∣ p ^ (j + 1 + 1))
    {g : SL(2, ZMod (p ^ (j + 1 + 1)))} (hg : g ∈ (levelMap h₁).ker) (hgp : g ^ p = 1) :
    g ∈ (levelMap h₂).ker := by
  have : NeZero (p ^ (j + 1 + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨X, hX⟩ := exists_eq_one_add_smul_of_mem_ker_levelMap h₁ hg
  have h := coe_pow_prime_of_eq_one_add_smul hp hj hX
  rw [hgp, Matrix.SpecialLinearGroup.coe_one] at h
  have key : ∀ a b, ∃ y : ZMod (p ^ (j + 1 + 1)), X a b = p * y := by
    intro a b
    apply exists_eq_prime_mul_of_pow_mul_eq_zero
    have h' := congrFun (congrFun h a) b
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h'
    exact (add_eq_left.mp h'.symm)
  choose Y hY using key
  refine mem_ker_levelMap_of_eq_one_add_smul h₂ (X := Matrix.of Y) ?_
  have e : ((p ^ (j + 1) : ℕ) : ZMod (p ^ (j + 1 + 1))) =
      ((p ^ j : ℕ) : ZMod (p ^ (j + 1 + 1))) * (p : ZMod (p ^ (j + 1 + 1))) := by
    rw [← Nat.cast_mul, ← pow_succ]
  rw [hX]
  ext a b
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, smul_eq_mul, hY a b, e, mul_assoc]

/-- Modulo `p ^ (j + 2)`, a subgroup that contains the conjugates of the class of
`T ^ p ^ (j + 1)` contains every matrix congruent to the identity modulo `p ^ (j + 1)`. -/
theorem ker_levelMap_le_of_conj_mem {j : ℕ} (h₂ : p ^ (j + 1) ∣ p ^ (j + 1 + 1))
    (H : Subgroup SL(2, ZMod (p ^ (j + 1 + 1))))
    (hH : ∀ h : SL(2, ZMod (p ^ (j + 1 + 1))),
      h * SpecialLinearGroup.map (Int.castRingHom (ZMod (p ^ (j + 1 + 1)))) T ^ p ^ (j + 1) * h⁻¹
        ∈ H) :
    (levelMap h₂).ker ≤ H := by
  have : NeZero (p ^ (j + 1 + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  set q : ZMod (p ^ (j + 1 + 1)) := ((p ^ (j + 1) : ℕ) : ZMod (p ^ (j + 1 + 1))) with hq
  have hqq : q * q = 0 := by
    rw [hq, ← Nat.cast_mul, ← pow_add, ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow p (by omega)
  have hq' : (p : ZMod (p ^ (j + 1 + 1))) ^ (j + 1) = q := by rw [hq, Nat.cast_pow]
  set S' : SL(2, ZMod (p ^ (j + 1 + 1))) :=
    SpecialLinearGroup.map (Int.castRingHom (ZMod (p ^ (j + 1 + 1)))) S with hS'
  set T' : SL(2, ZMod (p ^ (j + 1 + 1))) :=
    SpecialLinearGroup.map (Int.castRingHom (ZMod (p ^ (j + 1 + 1)))) T with hT'
  have hSm : (S' : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1 + 1)))) = !![0, -1; 1, 0] :=
    coe_map_SB _
  have hTm : (T' : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1 + 1)))) = !![1, 1; 0, 1] :=
    coe_map_T _
  -- the conjugates of the matrices `!![1, q * r; 0, 1]` lie in `H`
  have hU : ∀ (h u : SL(2, ZMod (p ^ (j + 1 + 1)))) (r : ZMod (p ^ (j + 1 + 1))),
      (u : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1 + 1)))) = !![1, q * r; 0, 1] →
        h * u * h⁻¹ ∈ H := by
    intro h u r hu
    have e : u = (T' ^ p ^ (j + 1)) ^ r.val := by
      apply Subtype.ext
      rw [hu, ← pow_mul, hT', coe_map_T_pow, Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [e, ← conj_pow]
    exact H.pow_mem (hH h) _
  -- hence so do the matrices `!![1, 0; -(q * r), 1]`
  have hV : ∀ (v : SL(2, ZMod (p ^ (j + 1 + 1)))) (r : ZMod (p ^ (j + 1 + 1))),
      (v : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1 + 1)))) = !![1, 0; -(q * r), 1] → v ∈ H := by
    intro v r hv
    let u : SL(2, ZMod (p ^ (j + 1 + 1))) := ⟨!![1, q * r; 0, 1], by simp [det_fin_two]⟩
    have e : v = S' * u * S'⁻¹ := by
      apply Subtype.ext
      rw [coe_mul, coe_mul, coe_inv, hSm, hv, adjugate_fin_two_of]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [u]
    rw [e]
    exact hU S' u r rfl
  -- and the matrices `!![1 - q * r, q * r; -(q * r), 1 + q * r]`
  have hW : ∀ (w : SL(2, ZMod (p ^ (j + 1 + 1)))) (r : ZMod (p ^ (j + 1 + 1))),
      (w : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1 + 1)))) =
        !![1 - q * r, q * r; -(q * r), 1 + q * r] → w ∈ H := by
    intro w r hw
    let u : SL(2, ZMod (p ^ (j + 1 + 1))) := ⟨!![1, q * r; 0, 1], by simp [det_fin_two]⟩
    have e : w = T' * S' * u * (T' * S')⁻¹ := by
      apply Subtype.ext
      rw [coe_mul, coe_mul, coe_inv, coe_mul, hSm, hTm, hw]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [u, adjugate_fin_two_of]
      ring
    rw [e]
    exact hU (T' * S') u r rfl
  intro g hg
  obtain ⟨X, hX⟩ := exists_eq_one_add_smul_of_mem_ker_levelMap h₂ hg
  have hdet : q * (X 0 0 + X 1 1) = 0 := by
    have h := g.det_coe
    rw [hX, det_fin_two] at h
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, ne_eq,
      zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.one_apply_ne, zero_add] at h
    linear_combination h - (X 0 0 * X 1 1 - X 0 1 * X 1 0) * hqq
  let u : SL(2, ZMod (p ^ (j + 1 + 1))) :=
    ⟨!![1, q * (X 0 1 + X 0 0); 0, 1], by simp [det_fin_two]⟩
  let v : SL(2, ZMod (p ^ (j + 1 + 1))) :=
    ⟨!![1, 0; -(q * (X 0 0 - X 1 0)), 1], by simp [det_fin_two]⟩
  let w : SL(2, ZMod (p ^ (j + 1 + 1))) :=
    ⟨!![1 - q * (-X 0 0), q * (-X 0 0); -(q * (-X 0 0)), 1 + q * (-X 0 0)], by
      simp only [det_fin_two_of]
      linear_combination (X 0 0 * X 0 0 - X 0 0 * X 0 0) * hqq⟩
  have hu : u ∈ H := by
    have h := hU 1 u _ rfl
    rwa [one_mul, inv_one, mul_one] at h
  have e : g = u * v * w := by
    apply Subtype.ext
    rw [coe_mul, coe_mul, hX]
    simp only [u, v, w, Matrix.mul_fin_two]
    ext a b
    fin_cases a <;> fin_cases b <;> simp
    · rw [hq']
      linear_combination ((X 0 1 + X 0 0) * (X 0 0 - X 1 0) * (1 + q * X 0 0) -
        (X 0 1 + X 0 0) * X 0 0) * hqq
    · rw [hq']
      linear_combination ((X 0 1 + X 0 0) * X 0 0 -
        (X 0 1 + X 0 0) * (X 0 0 - X 1 0) * (q * X 0 0)) * hqq
    · rw [hq']
      linear_combination ((X 0 0 - X 1 0) * X 0 0) * hqq
    · rw [hq']
      linear_combination hdet - ((X 0 0 - X 1 0) * X 0 0) * hqq
  rw [e]
  exact H.mul_mem (H.mul_mem hu (hV v _ rfl)) (hW w _ rfl)

end Level

section ClassTwo

variable {G : Type*} [Group G]

/-- If `y * x = w * x * y` and `w` commutes with `y`, then `y ^ n * x = w ^ n * x * y ^ n`. -/
theorem pow_mul_eq_of_mul_eq {x y w : G} (h : y * x = w * x * y) (hy : Commute w y) (n : ℕ) :
    y ^ n * x = w ^ n * x * y ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc y ^ (n + 1) * x = y * (y ^ n * x) := by rw [pow_succ', mul_assoc]
      _ = y * (w ^ n * x * y ^ n) := by rw [ih]
      _ = y * w ^ n * x * y ^ n := by simp only [mul_assoc]
      _ = w ^ n * y * x * y ^ n := by rw [(hy.pow_left n).eq]
      _ = w ^ n * (y * x) * y ^ n := by simp only [mul_assoc]
      _ = w ^ n * (w * x * y) * y ^ n := by rw [h]
      _ = w ^ (n + 1) * x * y ^ (n + 1) := by
        rw [pow_succ, pow_succ']
        simp only [mul_assoc]

/-- The power of a product in a group of class two: if `y * x = w * x * y` and `w` commutes
with `x` and `y`, then `(x * y) ^ n = x ^ n * y ^ n * w ^ n.choose 2`. -/
theorem mul_pow_of_commute_commutator {x y w : G} (h : y * x = w * x * y) (hx : Commute w x)
    (hy : Commute w y) (n : ℕ) : (x * y) ^ n = x ^ n * y ^ n * w ^ n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc : (n + 1).choose 2 = n + n.choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
    calc (x * y) ^ (n + 1) = x ^ n * y ^ n * w ^ n.choose 2 * (x * y) := by rw [pow_succ, ih]
      _ = x ^ n * y ^ n * (w ^ n.choose 2 * (x * y)) := by simp only [mul_assoc]
      _ = x ^ n * y ^ n * (x * y * w ^ n.choose 2) := by
        rw [((hx.mul_right hy).pow_left (n.choose 2)).eq]
      _ = x ^ n * (y ^ n * x) * y * w ^ n.choose 2 := by simp only [mul_assoc]
      _ = x ^ n * (w ^ n * x * y ^ n) * y * w ^ n.choose 2 := by
        rw [pow_mul_eq_of_mul_eq h hy n]
      _ = x ^ n * (w ^ n * (x * y ^ n)) * y * w ^ n.choose 2 := by simp only [mul_assoc]
      _ = x ^ n * (x * y ^ n * w ^ n) * y * w ^ n.choose 2 := by
        rw [((hx.pow_left n).mul_right ((hy.pow_left n).pow_right n)).eq]
      _ = x ^ n * x * y ^ n * (w ^ n * y) * w ^ n.choose 2 := by simp only [mul_assoc]
      _ = x ^ n * x * y ^ n * (y * w ^ n) * w ^ n.choose 2 := by rw [(hy.pow_left n).eq]
      _ = x ^ n * x * (y ^ n * y) * (w ^ n * w ^ n.choose 2) := by simp only [mul_assoc]
      _ = x ^ (n + 1) * y ^ (n + 1) * w ^ (n + 1).choose 2 := by
        rw [← pow_succ, ← pow_succ, ← pow_add, ← hc]

end ClassTwo

namespace IsModularCover

variable {E : Type u} [Group E] {s t : E}

/-- The step for odd primes. Let `p` be an odd prime, `2 ≤ k`, and let `π` be a modular cover of
level `p ^ (k + 1)` whose kernel has exponent `p`. Then there is a normal subgroup `W` of the
cover that contains `t ^ p ^ k`, meets the kernel of `π` trivially and whose image under `π` is
the group of the matrices congruent to the identity modulo `p ^ k`. -/
theorem exists_complement_odd {p k : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hk : 2 ≤ k)
    {π : E →* SL(2, ZMod (p ^ (k + 1)))} (hc : IsModularCover (p ^ (k + 1)) s t π)
    (hZ : ∀ z ∈ π.ker, z ^ p = 1) :
    ∃ W : Subgroup E, W.Normal ∧ t ^ p ^ k ∈ W ∧ W ⊓ π.ker = ⊥ ∧
      W.map π = (levelMap (pow_dvd_pow p k.le_succ)).ker := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hj : 1 ≤ j := by omega
  have hpp : p.Prime := Fact.out
  have hp2 : 2 < p := lt_of_le_of_ne hpp.two_le (Ne.symm hp)
  obtain ⟨d, hd⟩ : p ∣ p.choose 2 := hpp.dvd_choose_self (by norm_num) hp2
  have h₁ : p ^ j ∣ p ^ (j + 1 + 1) := pow_dvd_pow p (by omega)
  have h₂ : p ^ (j + 1) ∣ p ^ (j + 1 + 1) := pow_dvd_pow p (j + 1).le_succ
  have hsurj : Function.Surjective π := hc.surjective
  have hcentral : ∀ z : E, π z = 1 → ∀ x : E, Commute z x := fun z hz x =>
    ((Subgroup.mem_center_iff.mp (hc.ker_le_center (MonoidHom.mem_ker.mpr hz))) x).symm
  -- the commutator of two elements over the matrices congruent to `1` modulo `p ^ j`
  have hcomm : ∀ a b : E, π a ∈ (levelMap h₁).ker → π b ∈ (levelMap h₁).ker →
      π (a * b * a⁻¹ * b⁻¹) ∈ (levelMap h₂).ker := by
    intro a b ha hb
    rw [map_mul, map_mul, map_mul, map_inv, map_inv]
    exact commutator_mem_ker_levelMap h₁ h₂ (by omega) ha hb
  -- the class two formula for `a * b ^ p * a⁻¹`
  have key1 : ∀ a b : E, π a ∈ (levelMap h₁).ker → π b ∈ (levelMap h₁).ker →
      a * b ^ p * a⁻¹ = (a * b * a⁻¹ * b⁻¹) ^ p * b ^ p := by
    intro a b ha hb
    have hcΓ := hcomm a b ha hb
    have hw1 : π (b * (a * b * a⁻¹ * b⁻¹) * b⁻¹ * (a * b * a⁻¹ * b⁻¹)⁻¹) = 1 := by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv,
        mul_comm_of_mem_ker_levelMap h₁ h₂ (by omega) hb hcΓ]
      group
    have hwc : b * (a * b * a⁻¹ * b⁻¹) =
        b * (a * b * a⁻¹ * b⁻¹) * b⁻¹ * (a * b * a⁻¹ * b⁻¹)⁻¹ * (a * b * a⁻¹ * b⁻¹) * b := by
      group
    have hpow := mul_pow_of_commute_commutator hwc (hcentral _ hw1 _) (hcentral _ hw1 _) p
    rw [hd, pow_mul, hZ _ (MonoidHom.mem_ker.mpr hw1), one_pow, mul_one,
      show a * b * a⁻¹ * b⁻¹ * b = a * b * a⁻¹ by group, conj_pow] at hpow
    exact hpow
  -- the `p`-th powers of two such elements commute
  have key2 : ∀ a b : E, π a ∈ (levelMap h₁).ker → π b ∈ (levelMap h₁).ker →
      a ^ p * b ^ p = b ^ p * a ^ p := by
    intro a b ha hb
    have hbp : π (b ^ p) ∈ (levelMap h₂).ker := by
      rw [map_pow]
      exact pow_prime_mem_ker_levelMap hp hj h₁ h₂ hb
    have hζ1 : π (a * b ^ p * a⁻¹ * (b ^ p)⁻¹) = 1 := by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv,
        mul_comm_of_mem_ker_levelMap h₁ h₂ (by omega) ha hbp]
      group
    have h0 : a * b ^ p = a * b ^ p * a⁻¹ * (b ^ p)⁻¹ * b ^ p * a := by group
    have h1 := pow_mul_eq_of_mul_eq h0 (hcentral _ hζ1 a) p
    rw [hZ _ (MonoidHom.mem_ker.mpr hζ1), one_mul] at h1
    exact h1
  -- the conjugates of `t ^ p ^ j` and their `p`-th powers
  have hconjΓ : ∀ g : E, π (g * t ^ p ^ j * g⁻¹) ∈ (levelMap h₁).ker := by
    intro g
    rw [map_mul, map_mul, map_inv]
    refine (MonoidHom.normal_ker (levelMap h₁)).conj_mem _ ?_ _
    rw [map_pow, hc.map_t]
    exact map_T_pow_mem_ker_levelMap h₁
  have hπconj : ∀ g : E, π ((g * t ^ p ^ j * g⁻¹) ^ p) =
      π g * SpecialLinearGroup.map (Int.castRingHom (ZMod (p ^ (j + 1 + 1)))) T ^ p ^ (j + 1) *
        (π g)⁻¹ := by
    intro g
    rw [conj_pow, map_mul, map_mul, map_inv, ← pow_mul, ← pow_succ, map_pow, hc.map_t]
  have hScomm : ∀ x ∈ {x : E | ∃ g : E, x = (g * t ^ p ^ j * g⁻¹) ^ p},
      ∀ y ∈ {x : E | ∃ g : E, x = (g * t ^ p ^ j * g⁻¹) ^ p}, x * y = y * x := by
    rintro _ ⟨g, rfl⟩ _ ⟨g', rfl⟩
    exact key2 _ _ (hconjΓ g) (hconjΓ g')
  have hSpow : ∀ x ∈ {x : E | ∃ g : E, x = (g * t ^ p ^ j * g⁻¹) ^ p}, x ^ p = 1 := by
    rintro _ ⟨g, rfl⟩
    rw [← pow_mul, conj_pow, ← pow_mul, show p ^ j * (p * p) = p ^ (j + 1 + 1) by ring,
      hc.t_pow, mul_one, mul_inv_cancel]
  -- the subgroup generated by these `p`-th powers is commutative of exponent `p`
  have hclcomm : ∀ x ∈ Subgroup.closure {x : E | ∃ g : E, x = (g * t ^ p ^ j * g⁻¹) ^ p},
      ∀ y ∈ Subgroup.closure {x : E | ∃ g : E, x = (g * t ^ p ^ j * g⁻¹) ^ p},
        x * y = y * x := by
    intro x hx y hy
    have hle : Subgroup.closure {x : E | ∃ g : E, x = (g * t ^ p ^ j * g⁻¹) ^ p} ≤
        Subgroup.centralizer {x : E | ∃ g : E, x = (g * t ^ p ^ j * g⁻¹) ^ p} :=
      (Subgroup.closure_le _).2 fun a ha =>
        Subgroup.mem_centralizer_iff.2 fun b hb => hScomm b hb a ha
    exact Subgroup.mem_centralizer_iff.1
      (Subgroup.closure_le_centralizer_centralizer _ hy) x (hle hx)
  have hclpow : ∀ y ∈ Subgroup.closure {x : E | ∃ g : E, x = (g * t ^ p ^ j * g⁻¹) ^ p},
      y ^ p = 1 := by
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem x hx => exact hSpow x hx
    | one => exact one_pow p
    | mul x y hx hy ihx ihy =>
      have hxy : Commute x y := hclcomm x hx y hy
      rw [hxy.mul_pow, ihx, ihy, one_mul]
    | inv x hx ih => rw [inv_pow, ih, inv_one]
  -- every element over the matrices congruent to `1` modulo `p ^ (j + 1)` is a product of an
  -- element of that subgroup and an element of the kernel
  have hK : ∀ x : E, π x ∈ (levelMap h₂).ker →
      ∃ y ∈ Subgroup.closure {x : E | ∃ g : E, x = (g * t ^ p ^ j * g⁻¹) ^ p},
        π (y⁻¹ * x) = 1 := by
    intro x hx
    have hle : (levelMap h₂).ker ≤
        (Subgroup.closure {x : E | ∃ g : E, x = (g * t ^ p ^ j * g⁻¹) ^ p}).map π := by
      refine ker_levelMap_le_of_conj_mem h₂ _ fun h => ?_
      obtain ⟨g, rfl⟩ := hsurj h
      exact ⟨(g * t ^ p ^ j * g⁻¹) ^ p, Subgroup.subset_closure ⟨g, rfl⟩, hπconj g⟩
    obtain ⟨y, hy, hyx⟩ := hle hx
    exact ⟨y, hy, by rw [map_mul, map_inv, hyx, inv_mul_cancel]⟩
  have hKpow : ∀ x : E, π x ∈ (levelMap h₂).ker → x ^ p = 1 := by
    intro x hx
    obtain ⟨y, hy, hz⟩ := hK x hx
    have e : x = y * (y⁻¹ * x) := by group
    rw [e, (hcentral _ hz y).symm.mul_pow, hclpow y hy, hZ _ (MonoidHom.mem_ker.mpr hz), one_mul]
  -- elements over the two congruence kernels commute
  have hclc : ∀ a : E, π a ∈ (levelMap h₁).ker →
      ∀ y ∈ Subgroup.closure {x : E | ∃ g : E, x = (g * t ^ p ^ j * g⁻¹) ^ p}, Commute a y := by
    intro a ha y hy
    induction hy using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      have h := key1 a _ ha (hconjΓ g)
      rw [hKpow _ (hcomm a _ ha (hconjΓ g)), one_mul] at h
      exact mul_inv_eq_iff_eq_mul.mp h
    | one => exact Commute.one_right a
    | mul x y _ _ ihx ihy => exact ihx.mul_right ihy
    | inv x _ ih => exact ih.inv_right
  have key4 : ∀ a x : E, π a ∈ (levelMap h₁).ker → π x ∈ (levelMap h₂).ker → Commute a x := by
    intro a x ha hx
    obtain ⟨y, hy, hz⟩ := hK x hx
    have e : x = y * (y⁻¹ * x) := by group
    rw [e]
    exact (hclc a ha y hy).mul_right (hcentral _ hz a).symm
  -- raising to the power `p` is multiplicative over the matrices congruent to `1` modulo `p ^ j`
  have key5 : ∀ x y : E, π x ∈ (levelMap h₁).ker → π y ∈ (levelMap h₁).ker →
      (x * y) ^ p = x ^ p * y ^ p := by
    intro x y hx hy
    have hwΓ := hcomm y x hy hx
    have hyx : y * x = y * x * y⁻¹ * x⁻¹ * x * y := by group
    have h := mul_pow_of_commute_commutator hyx (key4 x _ hx hwΓ).symm (key4 y _ hy hwΓ).symm p
    rw [hd, pow_mul, hKpow _ hwΓ, one_pow, mul_one] at h
    exact h
  -- the normal closure of `t ^ p ^ j` lies over the matrices congruent to `1` modulo `p ^ j`
  have hH₀Γ : ∀ x ∈ Subgroup.normalClosure {t ^ p ^ j}, π x ∈ (levelMap h₁).ker := by
    have hle : Subgroup.normalClosure {t ^ p ^ j} ≤ (levelMap h₁).ker.comap π := by
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ rfl
      have h := hconjΓ 1
      rwa [one_mul, inv_one, mul_one] at h
    exact fun x hx => hle hx
  -- the `p`-th powers of the elements of that normal closure form the complement
  let W : Subgroup E :=
    { carrier := {w | ∃ x ∈ Subgroup.normalClosure {t ^ p ^ j}, x ^ p = w}
      one_mem' := ⟨1, Subgroup.one_mem _, one_pow p⟩
      mul_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x * y, Subgroup.mul_mem _ hx hy, key5 x y (hH₀Γ x hx) (hH₀Γ y hy)⟩
      inv_mem' := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x⁻¹, Subgroup.inv_mem _ hx, inv_pow x p⟩ }
  have hW : ∀ w : E, w ∈ W ↔ ∃ x ∈ Subgroup.normalClosure {t ^ p ^ j}, x ^ p = w :=
    fun w => Iff.rfl
  refine ⟨W, ⟨fun w hw g => ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := (hW w).1 hw
    exact (hW _).2 ⟨g * x * g⁻¹, Subgroup.normalClosure_normal.conj_mem x hx g, conj_pow⟩
  · exact (hW _).2 ⟨t ^ p ^ j, Subgroup.subset_normalClosure (Set.mem_singleton _),
      by rw [← pow_mul, ← pow_succ]⟩
  · refine (Subgroup.eq_bot_iff_forall _).2 fun w hw => ?_
    obtain ⟨hw₁, hw₂⟩ := Subgroup.mem_inf.1 hw
    obtain ⟨x, hx, rfl⟩ := (hW w).1 hw₁
    refine hKpow x (mem_ker_levelMap_of_pow_prime_eq_one hp hj h₁ h₂ (hH₀Γ x hx) ?_)
    rw [← map_pow]
    exact MonoidHom.mem_ker.1 hw₂
  · refine le_antisymm ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨x, hx, rfl⟩ := (hW w).1 hw
      rw [map_pow]
      exact pow_prime_mem_ker_levelMap hp hj h₁ h₂ (hH₀Γ x hx)
    · refine ker_levelMap_le_of_conj_mem h₂ _ fun h => ?_
      obtain ⟨g, rfl⟩ := hsurj h
      refine ⟨(g * t ^ p ^ j * g⁻¹) ^ p, (hW _).2 ⟨g * t ^ p ^ j * g⁻¹, ?_, rfl⟩, hπconj g⟩
      exact Subgroup.normalClosure_normal.conj_mem _
        (Subgroup.subset_normalClosure (Set.mem_singleton _)) g

end IsModularCover

end ModularGroup
