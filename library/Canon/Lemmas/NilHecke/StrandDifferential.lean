import Canon.Algebra.PDG.Basic
import Canon.Lemmas.NilHecke.DotSquare
import Canon.Lemmas.NilHecke.StrandRep
import Mathlib.Data.Nat.Choose.Dvd

/-!
# The family of differentials on `NH_n`

For a domain of characteristic `p` and every natural number `a`, so for every residue modulo `p`,
there is exactly one derivation `D` of `NilHecke.StrandAlgebra k n` with `D x = x²` and
`D δ = a - (a + 1) x δ + (a - 1) y δ`, where `x` and `y` are the dots on the left and the right
strand of the crossing `δ`; it satisfies `D ^ p = 0` (`NilHecke.exists_strandDifferential`).
Its first iterates on generators are computed for every commutative ring and every scalar `a`.
-/

noncomputable section

open MvPolynomial

namespace NilHecke

section Iterates

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A] {D : A →ₗ[k] A}

/-- A derivation with `D x = x²` takes `x ^ m` to `m x ^ (m + 1)`. -/
theorem derivation_pow_of_sq (hD : PDG.IsLeibniz D) {x : A} (hx : D x = x ^ 2) (m : ℕ) :
    D (x ^ m) = m • x ^ (m + 1) := by
  induction m with
  | zero => simpa using hD 1 1
  | succ m ih =>
    rw [pow_succ x m, hD, ih, hx, smul_mul_assoc, ← pow_succ, ← pow_add, succ_nsmul]

/-- The iterates of a derivation with `D x = x²` on `x`. -/
theorem iterate_derivation_of_sq (hD : PDG.IsLeibniz D) {x : A} (hx : D x = x ^ 2) (m : ℕ) :
    (D ^ m) x = m.factorial • x ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_nsmul, derivation_pow_of_sq hD hx, smul_smul,
      Nat.factorial_succ, mul_comm]

variable (hD : PDG.IsLeibniz D) {x y d : A} (hxy : y * x = x * y) (hx : D x = x ^ 2)
  (hy : D y = y ^ 2) {a : k} (hd : D d = a • 1 - (a + 1) • (x * d) + (a - 1) • (y * d))

include hD hxy hx hy hd

/-- The second iterate on a crossing. -/
theorem iterate_two_derivation_crossing :
    (D ^ 2) d = ((a + 1) * a) • (x ^ 2 * d) - (2 * (a + 1) * (a - 1)) • (x * y * d) +
      ((a - 1) * a) • (y ^ 2 * d) - ((a + 1) * a) • x + (a * (a - 1)) • y := by
  have h1 : D 1 = 0 := by simpa using hD 1 1
  rw [pow_two, Module.End.mul_apply, hd, map_add, map_sub, map_smul, map_smul, map_smul, h1, hD,
    hD, hx, hy, hd]
  simp only [mul_add, mul_sub, mul_smul_comm, mul_one, ← mul_assoc, ← pow_two, hxy]
  module

/-- The third iterate on a crossing is `(a + 1) a (a - 1) (x - y)² ((y - x) d + 1)`. -/
theorem iterate_three_derivation_crossing :
    (D ^ 3) d = ((a + 1) * a * (a - 1)) • ((y - x) ^ 3 * d + (x - y) ^ 2) := by
  have hyx : ∀ z, y * (x * z) = x * (y * z) := fun z => by rw [← mul_assoc, hxy, mul_assoc]
  have e1 : D (x ^ 2 * d) = (2 : k) • (x ^ 3 * d) + a • x ^ 2 - (a + 1) • (x ^ 3 * d) +
      (a - 1) • (x ^ 2 * y * d) := by
    rw [hD, hd, derivation_pow_of_sq hD hx]
    simp only [two_nsmul, mul_add, mul_sub, mul_smul_comm, mul_one, add_mul, pow_succ, pow_zero,
      one_mul, mul_assoc]
    module
  have e2 : D (x * y * d) = a • (x * y) - a • (x ^ 2 * y * d) + a • (x * y ^ 2 * d) := by
    rw [hD, hD, hd, hx, hy]
    simp only [mul_add, mul_sub, add_mul, mul_smul_comm, mul_one, pow_two, mul_assoc, hyx]
    module
  have e3 : D (y ^ 2 * d) = (2 : k) • (y ^ 3 * d) + a • y ^ 2 - (a + 1) • (x * y ^ 2 * d) +
      (a - 1) • (y ^ 3 * d) := by
    rw [hD, hd, derivation_pow_of_sq hD hy]
    simp only [two_nsmul, mul_add, mul_sub, mul_smul_comm, mul_one, add_mul, pow_succ, pow_zero,
      one_mul, mul_assoc, hyx]
    module
  have c3 : (y - x) ^ 3 * d = y ^ 3 * d - (3 : k) • (x * y ^ 2 * d) +
      (3 : k) • (x ^ 2 * y * d) - x ^ 3 * d := by
    simp only [pow_succ, pow_zero, one_mul, mul_sub, sub_mul, mul_assoc, hxy, hyx]
    module
  have c2 : (x - y) ^ 2 = x ^ 2 - (2 : k) • (x * y) + y ^ 2 := by
    simp only [pow_two, mul_sub, sub_mul, hxy]
    module
  rw [pow_succ', Module.End.mul_apply, iterate_two_derivation_crossing hD hxy hx hy hd]
  simp only [map_add, map_sub, map_smul, e1, e2, e3, c3, c2, hx, hy]
  module

end Iterates

section Existence

variable (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [IsDomain k] [CharP k p] (n a : ℕ)

/-- The operator `P ↦ d P + a (∑ i, i x_i) P` on polynomials: its commutator takes `x_i` to
`x_i²` and `δ_j` to `a - (a + 1) x_j δ_j + (a - 1) x_{j+1} δ_j`, and its `p`-th power is zero. -/
theorem exists_twist_strand
    (ρ : StrandAlgebra k n →ₐ[k] Module.End k (MvPolynomial (Fin n) k))
    (hdot : ∀ i, ρ (dot k i) = LinearMap.mulLeft k (X i))
    (hcr : ∀ j P, (X (leftStrand j) - X (rightStrand j)) * ρ (crossing k j) P =
      P - rename (Equiv.swap (leftStrand j) (rightStrand j)) P) :
    ∃ e : Module.End k (MvPolynomial (Fin n) k), e ^ p = 0 ∧
      (∀ i, e * ρ (dot k i) - ρ (dot k i) * e = ρ (dot k i ^ 2)) ∧
      ∀ j, e * ρ (crossing k j) - ρ (crossing k j) * e =
        ρ ((a : k) • 1 - ((a : k) + 1) • (dot k (leftStrand j) * crossing k j) +
          ((a : k) - 1) • (dot k (rightStrand j) * crossing k j)) := by
  classical
  let D := mkDerivation k fun i : Fin n => (X i ^ 2 : MvPolynomial (Fin n) k)
  let g : MvPolynomial (Fin n) k := ∑ i : Fin n, (a * i) • X i
  have hD : ∀ i, D (X i) = X i ^ 2 := fun i => mkDerivation_X k _ i
  let e : Module.End k (MvPolynomial (Fin n) k) := D.toLinearMap + LinearMap.mulLeft k g
  have he : ∀ P, e P = D P + g * P := fun P => rfl
  refine ⟨e, ?_, fun i => LinearMap.ext fun P => ?_, fun j => LinearMap.ext fun P => ?_⟩
  · -- conjugate by a monomial with logarithmic derivative `g`
    let M : MvPolynomial (Fin n) k := ∏ i : Fin n, X i ^ (a * i)
    have hM0 : M ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (X_ne_zero i)
    have hM : D M = M * g := by
      have : ∀ s : Finset (Fin n), D (∏ i ∈ s, X i ^ (a * i)) =
          (∏ i ∈ s, X i ^ (a * i)) * ∑ i ∈ s, (a * (i : ℕ)) • X i := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
          rw [Finset.prod_insert hi, Finset.sum_insert hi, Derivation.leibniz, ih, smul_eq_mul,
            smul_eq_mul, Derivation.leibniz_pow, hD, nsmul_eq_mul, smul_eq_mul, nsmul_eq_mul]
          rcases Nat.eq_zero_or_pos (a * i) with h0 | h0
          · simp [h0]
          · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h0
            rw [hm, Nat.succ_eq_add_one, zero_add, Nat.add_sub_cancel_left]
            ring
      exact this Finset.univ
    have hconj : ∀ (m : ℕ) P, M * (e ^ m) P = D^[m] (M * P) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        intro P
        rw [pow_succ', Module.End.mul_apply, Function.iterate_succ_apply', ← ih, he,
          Derivation.leibniz, hM, smul_eq_mul, smul_eq_mul]
        ring
    have hpX : ∀ i, D^[p] (X i) = 0 := by
      intro i
      have hit : ∀ m : ℕ, D^[m] (X i) = m.factorial • X i ^ (m + 1) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Function.iterate_succ_apply', ih, map_nsmul, Derivation.leibniz_pow, hD,
            Nat.add_sub_cancel, smul_eq_mul, ← pow_add, smul_smul, Nat.factorial_succ, mul_comm]
      rw [hit, ← Nat.cast_smul_eq_nsmul k,
        (CharP.cast_eq_zero_iff k p _).mpr (Nat.dvd_factorial (Fact.out : p.Prime).pos le_rfl),
        zero_smul]
    have hleib : ∀ (m : ℕ) (u v : MvPolynomial (Fin n) k), D^[m] (u * v) =
        ∑ l ∈ Finset.range (m + 1), m.choose l • (D^[l] u * D^[m - l] v) := by
      intro m u v
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih, map_sum, Finset.sum_choose_succ_nsmul
          (fun l r => D^[l] u * D^[r] v), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [map_nsmul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ← smul_add,
          Nat.succ_sub (Finset.mem_range_succ_iff.1 hl), Function.iterate_succ_apply',
          Function.iterate_succ_apply', mul_comm (D^[m - l] v)]
    have hchar : ∀ Q, D^[p] Q = 0 := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C r =>
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Fact.out : p.Prime).pos
        rw [hm, Nat.succ_eq_add_one, zero_add, add_comm, Function.iterate_succ_apply]
        simp
      | add u v hu hv =>
        have : ∀ m : ℕ, D^[m] (u + v) = D^[m] u + D^[m] v := fun m => by
          induction m with
          | zero => rfl
          | succ m ih => simp only [Function.iterate_succ_apply', ih, map_add]
        rw [this, hu, hv, add_zero]
      | mul_X u i hu =>
        rw [hleib, Finset.sum_eq_zero]
        intro l hl
        rcases Nat.eq_zero_or_pos l with rfl | h0
        · simp [hpX]
        rcases (Finset.mem_range_succ_iff.1 hl).eq_or_lt with rfl | hlt
        · simp [hu]
        rw [← Nat.cast_smul_eq_nsmul k, (CharP.cast_eq_zero_iff k p _).mpr
          (Nat.Prime.dvd_choose_self (Fact.out : p.Prime) h0.ne' hlt), zero_smul]
    refine LinearMap.ext fun P => ?_
    refine (mul_eq_zero.1 ((hconj p P).trans (hchar _))).resolve_left hM0
  · simp only [pow_two, map_mul, hdot, LinearMap.sub_apply, Module.End.mul_apply, he,
      LinearMap.mulLeft_apply]
    rw [← mul_assoc (X i), ← pow_two]
    exact twisted_commutator_X hD g P i
  · have hne : leftStrand j ≠ rightStrand j := by simp [leftStrand, rightStrand, Fin.ext_iff]
    have hg : g - rename (Equiv.swap (leftStrand j) (rightStrand j)) g =
        -(a : MvPolynomial (Fin n) k) * (X (leftStrand j) - X (rightStrand j)) := by
      simp only [g, map_sum, map_nsmul, rename_X]
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_add (leftStrand j) (rightStrand j) hne]
      · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, nsmul_eq_mul]
        simp only [leftStrand, rightStrand]
        push_cast
        ring
      · intro c _ hc
        rw [Equiv.swap_apply_of_ne_of_ne hc.1 hc.2, sub_self]
      · simp
      · simp
    refine mul_left_cancel₀ (sub_ne_zero.mpr ((X_injective (R := k)).ne hne)) ?_
    have h0 := hcr j P
    have h := congrArg D h0
    rw [Derivation.leibniz, map_sub, map_sub, hD, hD, derivation_rename_of_sq hD hD, smul_eq_mul,
      smul_eq_mul] at h
    have h1 := hcr j (D P + g * P)
    simp only [map_add, map_mul] at h1
    simp only [map_add, map_sub, map_smul, map_mul, map_one, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, Module.End.one_apply,
      he, hdot, LinearMap.mulLeft_apply, smul_eq_C_mul, map_natCast, map_add C, map_sub C,
      map_one C]
    linear_combination h - h1 + g * h0 - rename (Equiv.swap (leftStrand j) (rightStrand j)) P * hg +
      (a : MvPolynomial (Fin n) k) * (X (leftStrand j) - X (rightStrand j)) * h0

/-- For every residue `a` modulo `p` there is exactly one derivation of `NH_n` with `x_i ↦ x_i²`
and `δ_j ↦ a - (a + 1) x_j δ_j + (a - 1) x_{j+1} δ_j`, and its `p`-th power is zero. -/
theorem exists_strandDifferential :
    ∃ D : StrandAlgebra k n →ₗ[k] StrandAlgebra k n, PDG.IsLeibniz D ∧
      (∀ i, D (dot k i) = dot k i ^ 2) ∧
      (∀ j, D (crossing k j) = (a : k) • 1 -
        ((a : k) + 1) • (dot k (leftStrand j) * crossing k j) +
          ((a : k) - 1) • (dot k (rightStrand j) * crossing k j)) ∧
      D ^ p = 0 ∧
      ∀ D' : StrandAlgebra k n →ₗ[k] StrandAlgebra k n, PDG.IsLeibniz D' →
        (∀ i, D' (dot k i) = D (dot k i)) → (∀ j, D' (crossing k j) = D (crossing k j)) →
        D' = D := by
  obtain ⟨ρ, hinj, hdot, hcr⟩ := exists_strandRep k n
  obtain ⟨e, hep, hex, heu⟩ := exists_twist_strand p k n a ρ hdot hcr
  have hrange : ∀ b, ∃ c, ρ c = e * ρ b - ρ b * e := by
    intro b
    induction (adjoin_range_dot_union_range_crossing k n ▸ Algebra.mem_top :
        b ∈ Algebra.adjoin k (Set.range (dot (n := n) k) ∪ Set.range (crossing (n := n) k)))
      using Algebra.adjoin_induction with
    | mem b hb =>
      rcases hb with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨_, (hex i).symm⟩
      · exact ⟨_, (heu j).symm⟩
    | algebraMap r => exact ⟨0, by simp [Algebra.commutes r e]⟩
    | add b c _ _ hb hc =>
      obtain ⟨b', hb'⟩ := hb
      obtain ⟨c', hc'⟩ := hc
      exact ⟨b' + c', by simp [hb', hc', mul_add, add_mul, add_sub_add_comm]⟩
    | mul b c _ _ hb hc =>
      obtain ⟨b', hb'⟩ := hb
      obtain ⟨c', hc'⟩ := hc
      exact ⟨b' * c + b * c', by simp [hb', hc', commutator_mul_leibniz]⟩
  choose f hf using hrange
  let D : StrandAlgebra k n →ₗ[k] StrandAlgebra k n :=
    { toFun := f
      map_add' := fun b c => hinj (by simp [hf, mul_add, add_mul, add_sub_add_comm])
      map_smul' := fun r b => hinj (by simp [hf, smul_sub]) }
  have hDρ : ∀ b, ρ (D b) = e * ρ b - ρ b * e := hf
  have hL : PDG.IsLeibniz D := fun b c => hinj (by simp [hDρ, commutator_mul_leibniz])
  refine ⟨D, hL, fun i => hinj ((hDρ _).trans (hex i)),
    fun j => hinj ((hDρ _).trans (heu j)), LinearMap.ext fun b => hinj ?_,
    fun D' hD' hx' hu' => linearMap_leibniz_ext (adjoin_range_dot_union_range_crossing k n) hD' hL
      (by rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩) <;> simp [hx', hu'])⟩
  · have hpow : ∀ (m : ℕ) b, ρ ((D ^ m) b) = (fun c => e * c - c * e)^[m] (ρ b) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        intro b
        rw [pow_succ', Module.End.mul_apply, hDρ, Function.iterate_succ_apply', ih]
    have : CharP (Module.End k (MvPolynomial (Fin n) k)) p :=
      charP_of_injective_algebraMap (R := k) (fun r s h => by
        simpa [Algebra.smul_def] using
          LinearMap.congr_fun h (1 : MvPolynomial (Fin n) k)) p
    rw [hpow, iterate_commutator_char e p, hep]
    simp

end Existence

end NilHecke
