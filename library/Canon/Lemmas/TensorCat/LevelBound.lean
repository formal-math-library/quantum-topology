/-
The order of the twists of a modular category is bounded in terms of the number of classes of
simple objects.
-/
import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
import Canon.Lemmas.TensorCat.CongruenceKernel

/-!
# The level of a modular category is bounded by its rank

Let `N` be the order of the diagonal matrix of the twists of a modular category with `r` classes
of simple objects, over an algebraically closed field of characteristic zero.  Then `N` divides
`(8 * (r ^ 2)!)!`, a number that depends on `r` alone
(`TensorCat.IsModular.orderOf_twistMatrix_dvd_factorial`).

The kernel of the projective modular representation contains `Γ(N)`
(`TensorCat.IsModular.Gamma_le_ker_modularRep`).  For `a` prime to `N` some `g ∈ SL(2, ℤ)` is
congruent to a diagonal matrix with entries `a`, `a⁻¹` modulo `N`, so `g T g⁻¹` and `T ^ (a ^ 2)`
have the same image (`ModularGroup.exists_mul_T_mul_inv_mem_Gamma`): a matrix `G` in the class
of the image of `g` conjugates the diagonal matrix of the twists `θ_i` to a scalar multiple of
that of the `θ_i ^ (a ^ 2)`.  Hence the finite set of the ratios `θ_j / θ_l` is stable under
`x ↦ x ^ (a ^ 2)` (`TensorCat.IsModular.exists_twistScalar_eq_mul_pow`), this map permutes it,
and `a ^ (2 * (r ^ 2)!) ≡ 1` modulo `N` for every `a` prime to `N`
(`ModularData.pow_modEq_one_of_forall_exists_eq_mul_pow`).  The exponent of the group of units
modulo a prime power `p ^ m` is at least `p ^ m / 4`, so every prime power dividing `N` is at
most `8 * (r ^ 2)!` (`ModularData.dvd_factorial_of_forall_pow_modEq_one`).
-/

universe w v u

namespace ModularGroup

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups

/-- For `a` prime to `N` some element `g` of `SL(2, ℤ)`, congruent modulo `N` to a diagonal
matrix with upper left entry `a`, conjugates `T` to `T ^ (a ^ 2)` modulo the principal congruence
subgroup `Γ(N)`. -/
theorem exists_mul_T_mul_inv_mem_Gamma {N a : ℕ} (ha : a.Coprime N) :
    ∃ g : SL(2, ℤ), g * T * g⁻¹ * (T ^ (a ^ 2))⁻¹ ∈ Gamma N := by
  obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, u * a + v * N = 1 := Nat.isCoprime_iff_coprime.mpr ha
  have hdet : (!![(a : ℤ), N; -N * v ^ 2, u + N * u * v]).det = 1 := by
    rw [Matrix.det_fin_two_of]
    linear_combination (1 + (N : ℤ) * v) * huv
  let g : SL(2, ℤ) := ⟨!![(a : ℤ), N; -N * v ^ 2, u + N * u * v], hdet⟩
  have hg : (g : Matrix (Fin 2) (Fin 2) ℤ) = !![(a : ℤ), N; -N * v ^ 2, u + N * u * v] := rfl
  have hT : ((T ^ (a ^ 2) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, ((a ^ 2 : ℕ) : ℤ); 0, 1] := by
    rw [← zpow_natCast, coe_T_zpow]
  have hu : (u : ZMod N) * a = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod N) huv
    simpa using this
  have key : SpecialLinearGroup.map (Int.castRingHom (ZMod N)) (g * T) =
      SpecialLinearGroup.map (Int.castRingHom (ZMod N)) (T ^ (a ^ 2) * g) := by
    apply Subtype.ext
    rw [SpecialLinearGroup.map_apply_coe, SpecialLinearGroup.map_apply_coe, coe_mul, coe_mul, hT,
      hg, coe_T]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    linear_combination (-(a : ZMod N)) * hu
  refine ⟨g, ?_⟩
  rw [Gamma_mem', map_mul, map_mul, map_inv, map_inv, key, map_mul]
  group

end ModularGroup

namespace ModularData

open Matrix

/-- If an invertible matrix `G` intertwines two diagonal matrices up to a scalar,
`G * diagonal d = c • (diagonal e * G)`, then every `c * e i` is an entry of `d`. -/
theorem exists_eq_mul_of_mul_diagonal_eq {n k : Type*} [Fintype n] [DecidableEq n] [Field k]
    (G : GL n k) (d e : n → k) (c : k)
    (h : (G : Matrix n n k) * diagonal d = c • (diagonal e * (G : Matrix n n k))) (i : n) :
    ∃ j, d j = c * e i := by
  obtain ⟨j, hj⟩ : ∃ j, (G : Matrix n n k) i j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 : ((G : Matrix n n k) * ((G⁻¹ : GL n k) : Matrix n n k)) i i = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq]
    rw [Matrix.mul_apply] at h1
    simp [hcon] at h1
  refine ⟨j, ?_⟩
  have h2 := congrFun (congrFun h i) j
  rw [Matrix.mul_diagonal, Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul] at h2
  have h3 : (G : Matrix n n k) i j * d j = (G : Matrix n n k) i j * (c * e i) := by
    rw [h2]; ring
  exact mul_left_cancel₀ hj h3

/-- Let `t` be a finite family, with `r` members, of `N`-th roots of unity in a field, one of
them equal to `1`, such that for every `a` prime to `N` the family of the `t i ^ (a ^ 2)` is,
up to one scalar, made of members of `t`.  Then `t i ^ (a ^ (2 * (r ^ 2)!)) = t i` for every
`a` prime to `N`: the map `x ↦ x ^ (a ^ 2)` permutes the set of the ratios `t j / t l`, which
has at most `r ^ 2` elements. -/
theorem pow_pow_eq_self_of_forall_exists_eq_mul_pow {ι k : Type*} [Fintype ι] [Field k]
    {t : ι → k} {N : ℕ} (hN : 0 < N) (ht : ∀ i, t i ^ N = 1) {i₀ : ι} (h₀ : t i₀ = 1)
    (hconj : ∀ a : ℕ, a.Coprime N → ∃ c : k, ∀ i, ∃ j, t j = c * t i ^ (a ^ 2))
    {a : ℕ} (ha : a.Coprime N) (i : ι) :
    t i ^ (a ^ (2 * (Fintype.card ι ^ 2).factorial)) = t i := by
  classical
  have ht0 : ∀ i, t i ≠ 0 := fun i h0 => by
    have := ht i
    rw [h0, zero_pow hN.ne'] at this
    exact zero_ne_one this
  let R : Finset k := Finset.image (fun p : ι × ι => t p.1 / t p.2) Finset.univ
  have hRcard : R.card ≤ Fintype.card ι ^ 2 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_prod, sq]
  have hRN : ∀ x ∈ R, x ^ N = 1 := by
    intro x hx
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
    rw [div_pow, ht, ht, div_one]
  have hRa : ∀ x ∈ R, x ^ (a ^ 2) ∈ R := by
    intro x hx
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨c, hc⟩ := hconj a ha
    obtain ⟨j, hj⟩ := hc p.1
    obtain ⟨l, hl⟩ := hc p.2
    have hc0 : c ≠ 0 := fun h0 => ht0 j (by rw [hj, h0, zero_mul])
    refine Finset.mem_image.mpr ⟨(j, l), Finset.mem_univ _, ?_⟩
    rw [hj, hl, div_pow, mul_div_mul_left _ _ hc0]
  -- an inverse of `a` modulo `N`
  obtain ⟨b, hb⟩ : ∃ b : ℕ, a * b ≡ 1 [MOD N] := by
    obtain ⟨b, -, hb⟩ := Nat.exists_mul_mod_eq_of_coprime 1 ha hN.ne'
    exact ⟨b, hb⟩
  have hpow : ∀ x : k, x ^ N = 1 → ∀ m m' : ℕ, m ≡ m' [MOD N] → x ^ m = x ^ m' := by
    intro x hx m m' hmm
    rw [pow_eq_pow_mod m hx, pow_eq_pow_mod m' hx, hmm]
  have hinj : ∀ x ∈ R, ∀ y ∈ R, x ^ (a ^ 2) = y ^ (a ^ 2) → x = y := by
    intro x hx y hy hxy
    have h1 : ∀ z : k, z ^ N = 1 → (z ^ (a ^ 2)) ^ (b ^ 2) = z := by
      intro z hz
      rw [← pow_mul, ← mul_pow]
      have : (a * b) ^ 2 ≡ 1 [MOD N] := by simpa using hb.pow 2
      rw [hpow z hz _ 1 this, pow_one]
    rw [← h1 x (hRN x hx), ← h1 y (hRN y hy), hxy]
  let f : R → R := fun x => ⟨(x : k) ^ (a ^ 2), hRa x x.2⟩
  have hf : Function.Injective f := fun x y hxy =>
    Subtype.ext (hinj x x.2 y y.2 (congrArg Subtype.val hxy))
  let σ : Equiv.Perm R := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  have hσ : ∀ (m : ℕ) (x : R), (((σ ^ m) x : R) : k) = (x : k) ^ (a ^ (2 * m)) := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply]
      change ((σ ^ m) x : k) ^ (a ^ 2) = _
      rw [ih, ← pow_mul, ← pow_add, show 2 * m + 2 = 2 * (m + 1) by ring]
  have hσ1 : σ ^ (Fintype.card ι ^ 2).factorial = 1 := by
    have h1 : σ ^ (Fintype.card R).factorial = 1 := by
      rw [← Fintype.card_perm]
      exact pow_card_eq_one
    have h2 : (Fintype.card R).factorial ∣ (Fintype.card ι ^ 2).factorial := by
      apply Nat.factorial_dvd_factorial
      rwa [Fintype.card_coe]
    obtain ⟨q, hq⟩ := h2
    rw [hq, pow_mul, h1, one_pow]
  have hmem : t i ∈ R :=
    Finset.mem_image.mpr ⟨(i, i₀), Finset.mem_univ _, by rw [h₀, div_one]⟩
  have := hσ (Fintype.card ι ^ 2).factorial ⟨t i, hmem⟩
  rw [hσ1, Equiv.Perm.one_apply] at this
  exact this.symm

/-- Let `t` be a finite family, with `r` members, of roots of unity in a field, one of them
equal to `1`, and let `N > 0` be their common order: `t i ^ m = 1` for all `i` exactly when `N`
divides `m`.  If for every `a` prime to `N` the family of the `t i ^ (a ^ 2)` is, up to one
scalar, made of members of `t`, then `a ^ (2 * (r ^ 2)!) ≡ 1` modulo `N` for every `a` prime
to `N`. -/
theorem pow_modEq_one_of_forall_exists_eq_mul_pow {ι k : Type*} [Fintype ι] [Field k]
    {t : ι → k} {N : ℕ} (hN : 0 < N) (ht : ∀ m : ℕ, (∀ i, t i ^ m = 1) ↔ N ∣ m) {i₀ : ι}
    (h₀ : t i₀ = 1)
    (hconj : ∀ a : ℕ, a.Coprime N → ∃ c : k, ∀ i, ∃ j, t j = c * t i ^ (a ^ 2))
    {a : ℕ} (ha : a.Coprime N) :
    a ^ (2 * (Fintype.card ι ^ 2).factorial) ≡ 1 [MOD N] := by
  rcases Nat.lt_or_ge 1 N with hN1 | hN1
  swap
  · rw [show N = 1 by omega]
    exact Nat.modEq_one
  have htN : ∀ i, t i ^ N = 1 := (ht N).mpr dvd_rfl
  have ht0 : ∀ i, t i ≠ 0 := fun i h0 => by
    have := htN i
    rw [h0, zero_pow hN.ne'] at this
    exact zero_ne_one this
  set e := a ^ (2 * (Fintype.card ι ^ 2).factorial) with he
  have he1 : 1 ≤ e := by
    apply Nat.one_le_pow
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0
      rw [Nat.coprime_zero_left] at ha
      omega
    · exact h0
  have hdvd : N ∣ e - 1 := by
    rw [← ht]
    intro i
    have h1 := pow_pow_eq_self_of_forall_exists_eq_mul_pow hN htN h₀ hconj ha i
    rw [← he] at h1
    have h2 : t i ^ (e - 1) * t i = 1 * t i := by
      rw [← pow_succ, Nat.sub_add_cancel he1, h1, one_mul]
    exact mul_right_cancel₀ (ht0 i) h2
  exact ((Nat.modEq_iff_dvd' he1).mpr hdvd).symm

/-- If `a ^ e ≡ 1` modulo `N` for every `a` prime to `N`, where `e > 0`, then every prime power
dividing `N` is at most `4 * e`, so that `N` divides `(4 * e)!`: the exponent of the group of
units modulo a prime power `q` is at least `q / 4`. -/
theorem dvd_factorial_of_forall_pow_modEq_one {N e : ℕ} (hN : 0 < N) (he : 0 < e)
    (h : ∀ a : ℕ, a.Coprime N → a ^ e ≡ 1 [MOD N]) : N ∣ (4 * e).factorial := by
  have : NeZero N := ⟨hN.ne'⟩
  have hexp : ArithmeticFunction.carmichael N ∣ e := by
    rw [ArithmeticFunction.carmichael_eq_exponent hN.ne']
    apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro x
    apply Units.ext
    have h1 := h (x : ZMod N).val (ZMod.val_coe_unit_coprime x)
    rw [Units.val_pow_eq_pow_val, Units.val_one, ← ZMod.natCast_zmod_val (x : ZMod N),
      ← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    exact h1
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p m hp hpm
  have hle : ArithmeticFunction.carmichael (p ^ m) ≤ e :=
    Nat.le_of_dvd he ((ArithmeticFunction.carmichael_dvd hpm).trans hexp)
  apply Nat.dvd_factorial (pow_pos hp.pos m)
  by_cases hp2 : p = 2
  · subst hp2
    by_cases hm2 : m = 2
    · subst hm2; omega
    · rw [ArithmeticFunction.carmichael_two_pow_of_ne_two hm2] at hle
      rcases Nat.lt_or_ge m 2 with hm | hm
      · have : 2 ^ m ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · have : 2 ^ m = 4 * 2 ^ (m - 2) := by
          rw [show m = (m - 2) + 2 by omega, pow_add]; simp; ring
        omega
  · rw [ArithmeticFunction.carmichael_pow_of_prime_ne_two m hp hp2] at hle
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp; omega
    · rw [Nat.totient_prime_pow hp hm] at hle
      have h2 : 2 ≤ p := hp.two_le
      have h3 : p ^ m = p ^ (m - 1) * p := by
        rw [← pow_succ, Nat.sub_add_cancel hm]
      have h4 : p ^ (m - 1) * p ≤ 2 * (p ^ (m - 1) * (p - 1)) := by
        have : p ≤ 2 * (p - 1) := by omega
        calc p ^ (m - 1) * p ≤ p ^ (m - 1) * (2 * (p - 1)) := Nat.mul_le_mul_left _ this
          _ = 2 * (p ^ (m - 1) * (p - 1)) := by ring
      omega

end ModularData

namespace TensorCat

open CategoryTheory MonoidalCategory Matrix MatrixGroups CongruenceSubgroup

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]

/-- In a modular category over an algebraically closed field of characteristic zero, let `N` be
the order of the diagonal matrix of the twists and let `a` be prime to `N`.  Then, up to one
scalar `c`, the `(a ^ 2)`-th powers of the twists are twists: for every class `i` some class
`j` has `θ_j = c * θ_i ^ (a ^ 2)`. -/
theorem IsModular.exists_twistScalar_eq_mul_pow {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) {a : ℕ}
    (ha : a.Coprime (orderOf (twistMatrix k θ))) :
    ∃ c : k, ∀ i : SimpleClass C, ∃ j : SimpleClass C,
      twistScalar k θ j.out = c * twistScalar k θ i.out ^ (a ^ 2) := by
  obtain ⟨g, hg⟩ := ModularGroup.exists_mul_T_mul_inv_mem_Gamma ha
  obtain ⟨-, B, -, hB, -, hT⟩ := h.exists_modularRep k
  obtain ⟨G, hG⟩ := ProjGenLinGroup.mk_surjective (modularRep k θ g)
  have h1 := h.Gamma_le_ker_modularRep k hg
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, map_pow, hT, ← hG,
    ← map_pow, ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul] at h1
  obtain ⟨c, hc⟩ := ModularData.exists_coe_eq_smul_one_of_mk_eq_one h1
  refine ⟨c, ?_⟩
  have h2 : ((G * B : GL (SimpleClass C) k) : Matrix (SimpleClass C) (SimpleClass C) k) =
      c • ((B ^ (a ^ 2) * G : GL (SimpleClass C) k) :
        Matrix (SimpleClass C) (SimpleClass C) k) := by
    have : G * B = G * B * G⁻¹ * (B ^ (a ^ 2))⁻¹ * (B ^ (a ^ 2) * G) := by group
    rw [this, Units.val_mul, hc, Matrix.smul_mul, Matrix.one_mul]
  rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, hB, twistMatrix_pow] at h2
  exact ModularData.exists_eq_mul_of_mul_diagonal_eq G _ _ c h2

/-- **The level of a modular category is bounded by its rank.**  In a modular category with `r`
classes of simple objects, over an algebraically closed field of characteristic zero, the order
of the diagonal matrix of the twists divides `(8 * (r ^ 2)!)!`. -/
theorem IsModular.orderOf_twistMatrix_dvd_factorial {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) :
    orderOf (twistMatrix k θ) ∣
      (8 * (Fintype.card (SimpleClass C) ^ 2).factorial).factorial := by
  have := h.1.1
  have hN : 0 < orderOf (twistMatrix k θ) := (h.isOfFinOrder_diagonal_twistScalar k).orderOf_pos
  have ht : ∀ m : ℕ, (∀ i : SimpleClass C, twistScalar k θ i.out ^ m = 1) ↔
      orderOf (twistMatrix k θ) ∣ m := fun m => by
    rw [← twistMatrix_pow_eq_one_iff, orderOf_dvd_iff_pow_eq_one]
  have key : ∀ a : ℕ, a.Coprime (orderOf (twistMatrix k θ)) →
      a ^ (2 * (Fintype.card (SimpleClass C) ^ 2).factorial) ≡ 1
        [MOD orderOf (twistMatrix k θ)] := fun a ha =>
    ModularData.pow_modEq_one_of_forall_exists_eq_mul_pow hN ht
      (h.1.2.1.twistScalar_unit_out k) (fun a ha => h.exists_twistScalar_eq_mul_pow k ha) ha
  have := ModularData.dvd_factorial_of_forall_pow_modEq_one hN
    (Nat.mul_pos two_pos (Nat.factorial_pos _)) key
  rwa [← mul_assoc] at this

/-- In a modular category with `r` classes of simple objects, over an algebraically closed field
of characteristic zero, every twist `θ_a` satisfies `θ_a ^ (8 * (r ^ 2)!)! = 1`. -/
theorem IsModular.twistScalar_pow_factorial {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ)
    (a : SimpleClass C) :
    twistScalar k θ a.out ^ (8 * (Fintype.card (SimpleClass C) ^ 2).factorial).factorial = 1 := by
  obtain ⟨q, hq⟩ := h.orderOf_twistMatrix_dvd_factorial k
  rw [hq, pow_mul, twistScalar_pow_orderOf_diagonal, one_pow]

end TensorCat
